import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2286179 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105564391079976) (lf 155653) (lf 155653)) (lf 1335331) (lf 44535120453701) (lf 7181459499)) (node (node (lf 95118293049477) (lf 15436636262) (lf 95118293049477) (lf 95118293049477)) (lf 468396903785332744) (lf 1827023) (lf 8523800679)) (node (lf 30238247673875) (lf 1433771) (lf 119311441666201) (lf 3244315)) (node (lf 981871590655615122) (lf 3959840811) (lf 141302345474265) (lf 3178861))) (node (node (node (lf 4630585349) (lf 11543371820) (lf 4630585349) (lf 4630585349)) (lf 55528088969251) (lf 8560262142083443769540) (lf 130307833036972)) (node (node (lf 1433745) (lf 819279) (lf 1433745) (lf 1433745)) (lf 32438613270563) (lf 5839167571) (lf 1007725)) (node (lf 100615985488019) (lf 106114751783081) (lf 53332555817045) (lf 3309863)) (node (lf 1302559) (lf 17114341535) (lf 6913024035) (lf 11543830572))) (node (node (node (lf 1237127) (lf 123157516910646) (lf 1237127) (lf 1237127)) (lf 1368103) (lf 1925325) (lf 140203773485287)) (node (node (lf 10805715085) (lf 126458870415456) (lf 10805715085) (lf 10805715085)) (lf 1053937981860438178) (lf 4353854988144777773126) (lf 17248821441)) (node (lf 84122774184073) (lf 3691405331) (lf 69825498701915) (lf 3350935)) (node (lf 14966579351) (lf 4362469408) (lf 4353927054535982596166) (lf 94568200896536))) (node (node (node (lf 110512261111941) (lf 109964048269376) (lf 110512261111941) (lf 110512261111941)) (lf 127005338443943) (lf 15906513101) (lf 1153051262549885104)) (node (lf 10403111059) (lf 792728653582860428) (lf 53332287348761) (lf 3162383)) (node (lf 7969822186296669536392) (lf 12416639143) (lf 123710025162911) (lf 3342667)) (node (lf 106113677910169) (lf 55531042021381) (lf 57731273269289) (lf 12215091254)))) (node (node (node (node (lf 1204357) (lf 13892911144) (lf 1204357) (lf 1204357)) (lf 6644080675) (lf 3837283095438648967176) (lf 16040943787)) (node (node (lf 918820095555379332) (lf 13422461000) (lf 918820095555379332) (lf 918820095555379332)) (lf 128104447402149) (lf 53331750395921) (lf 7986798647)) (node (lf 47832447000599) (lf 1958063) (lf 119311374549144) (lf 3244321)) (node (lf 121506840682651) (lf 532539) (lf 141302345474209) (lf 3211631))) (node (node (node (lf 9463472261) (lf 123156845821996) (lf 9463472261) (lf 9463472261)) (lf 55528088969221) (lf 8560262142083443769480) (lf 69826438324271)) (node (node (lf 1433759) (lf 17046683727) (lf 1433759) (lf 1433759)) (lf 10994736881380318609451) (lf 12470404365078758055954) (lf 2089087)) (node (lf 7896026205551489900678) (lf 97318390276241) (lf 6510321749) (lf 3326251)) (node (lf 2080595991) (lf 17114292399) (lf 59930162520101) (lf 1597575))) (node (node (node (lf 22541666164741) (lf 105565599039546) (lf 22541666164741) (lf 22541666164741)) (lf 30239724216359) (lf 1925315) (lf 16040960209)) (node (node (lf 11879587985) (lf 139653412798566) (lf 11879587985) (lf 11879587985)) (lf 3020251173) (lf 999917878962077846) (lf 3195139)) (node (lf 101715094462601) (lf 12416491669) (lf 69825498701855) (lf 3293509)) (node (lf 53328528793625) (lf 17248559281) (lf 130857454854342) (lf 13087473688))) (node (node (node (lf 110512261243017) (lf 117660629778496) (lf 110512261243017) (lf 110512261243017)) (lf 127005875298467) (lf 13758931085) (lf 974899)) (node (lf 46730922074117) (lf 1062946280693858444) (lf 53332287332425) (lf 3293455)) (node (lf 1270046982769172498) (lf 12953526455) (lf 9371950412022486253726) (lf 3293521)) (node (lf 106113677893785) (lf 109964384813188) (lf 7047028777) (lf 13423050824)))) (node (node (node (node (lf 1335431) (lf 11275108392) (lf 1335431) (lf 1335431)) (lf 3422904355) (lf 119310502125765) (lf 59930565189677)) (node (node (lf 385041) (lf 126457259802696) (lf 385041) (lf 385041)) (lf 128105521225897) (lf 14027432137) (lf 1007707)) (node (lf 10256632915856673923090) (lf 35737416605737) (lf 6376087635) (lf 3178789)) (node (lf 88521223348365) (lf 12953542839) (lf 9445746397716005191840) (lf 3309935))) (node (node (node (lf 10000375941) (lf 102266795671606) (lf 10000375941) (lf 10000375941)) (lf 95119098552483) (lf 876621) (lf 13503584176538449985582)) (node (node (lf 1187857) (lf 819284) (lf 1187857) (lf 1187857)) (lf 102816082665643) (lf 51133264076869) (lf 69827176546398)) (node (lf 13745439023113) (lf 11879686289) (lf 123709890977949) (lf 3326257)) (node (lf 10805829787) (lf 864793395251757214) (lf 486445941139456068) (lf 1106004))) (node (node (node (lf 40134926016521) (lf 13893058618) (lf 40134926016521) (lf 40134926016521)) (lf 56628540203047) (lf 5436448837) (lf 15906513073)) (node (lf 1543675923) (lf 3984712917445207425036) (lf 122060220711062) (lf 3285391)) (node (lf 119307280490633) (lf 12349374612) (lf 69825364418591) (lf 3260743)) (node (lf 53330676293657) (lf 1630403) (lf 1071984270166769830) (lf 10201235480))) (node (node (node (lf 7379454317793297612932) (lf 139650862661696) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8486322024707362447494) (lf 8707854109071898083468) (lf 811091)) (node (lf 10537312403) (lf 7449485359) (lf 48933972287513) (lf 3227925)) (node (lf 102815008792731) (lf 106115288719513) (lf 53332689952801) (lf 3244381)) (node (lf 123708011454621) (lf 1468220762757857351) (lf 15638012073) (lf 14362574934)))) (node (node (node (node (lf 873787397950718084) (lf 102266124582956) (lf 873787397950718084) (lf 873787397950718084)) (lf 11476983971) (lf 119310502125705) (lf 7315497005)) (node (node (lf 647215) (lf 14362001487) (lf 647215) (lf 647215)) (lf 8560118005452542083208) (lf 123709085524113) (lf 8523833403)) (node (lf 118207768879251) (lf 11215908654132681342992) (lf 14832853147) (lf 3162407)) (node (lf 990879889489084564) (lf 12953510063) (lf 6913040483) (lf 3219847))) (node (node (node (lf 13221666949) (lf 12214460470) (lf 13221666949) (lf 13221666949)) (lf 95119098552453) (lf 1486246157188972620) (lf 16040943791)) (node (node (lf 3288604689) (lf 14362116182) (lf 3288604689) (lf 3288604689)) (lf 129205167038635) (lf 396363501956268052) (lf 140754603065566)) (node (lf 396330512580509704) (lf 12953460881) (lf 121510666272924) (lf 3244349)) (node (lf 10671579287) (lf 1144019870683611294) (lf 486445941139210276) (lf 15436144742))) (node (node (node (lf 84122371432581) (lf 12483067962) (lf 84122371432581) (lf 84122371432581)) (lf 96218610196643) (lf 7315497029) (lf 1153052362330144944)) (node (lf 5570224147) (lf 130303739125925) (lf 5973401685) (lf 3178761)) (node (lf 119309428007049) (lf 64874877435942) (lf 123710025195735) (lf 3195211)) (node (lf 10625756967207516225552) (lf 55531042054213) (lf 57731273498697) (lf 126454038577176))) (node (node (node (lf 95117487743109) (lf 1597524) (lf 95117487743109) (lf 95117487743109)) (lf 26940786663433) (lf 778319) (lf 1040503)) (node (lf 10537312389) (lf 11879702695) (lf 6510288921) (lf 3277079)) (node (lf 120409073885339) (lf 12416524441) (lf 436899747296051232) (lf 3293535)) (node (lf 123708011454609) (lf 7896134315035445444742) (lf 7315742819) (lf 17046929534))))) (node (node (node (node (node (lf 286739) (lf 13087604776) (lf 286739) (lf 286739)) (lf 2617548835) (lf 57729259986953) (lf 4501501009324950700074)) (node (node (lf 112710479093893) (lf 17047249022) (lf 112710479093893) (lf 112710479093893)) (lf 468400752277372936) (lf 1958095) (lf 8523800663)) (node (lf 47830433718291) (lf 16040452267) (lf 123709622395033) (lf 3277083)) (node (lf 981886983952621714) (lf 549471593488007194) (lf 123709890961569) (lf 3244397))) (node (node (node (lf 2483200005) (lf 13892943916) (lf 2483200005) (lf 2483200005)) (lf 55528357404707) (lf 7969930299079227113608) (lf 1957999)) (node (node (lf 1695889) (lf 1695844) (lf 1695889) (lf 1695889)) (lf 32438747488291) (lf 6107603027) (lf 1007709)) (node (lf 118209782145171) (lf 11879702697) (lf 6510321755) (lf 3195179)) (node (lf 2214846491) (lf 12550856879) (lf 7181459491) (lf 12214919222))) (node (node (node (lf 1368199) (lf 12214632502) (lf 1368199) (lf 1368199)) (lf 25841275035683) (lf 1794255) (lf 9372022478413690945710)) (node (node (lf 14026940557) (lf 139653010145376) (lf 14026940557) (lf 14026940557)) (lf 1053944579064430763) (lf 4353854988144777773078) (lf 141304291655872)) (node (lf 119307280507029) (lf 3959840803) (lf 53332690034719) (lf 3178821)) (node (lf 1826975) (lf 12953526449) (lf 4353927054535982596134) (lf 100065759117336))) (node (node (node (lf 92919001391241) (lf 12885549120) (lf 92919001391241) (lf 92919001391241)) (lf 127005875314855) (lf 14027432077) (lf 1007735)) (node (lf 84672462880915) (lf 1062946280693907620) (lf 5973401673) (lf 3211535)) (node (lf 7969822190145161576584) (lf 12416639127) (lf 140202833862815) (lf 3178833)) (node (lf 123705863954585) (lf 11953868503918762827780) (lf 7047258185) (lf 12483526714)))) (node (node (node (node (lf 1335429) (lf 11274977320) (lf 1335429) (lf 1335429)) (lf 2886000675) (lf 3837319124235667931144) (lf 130857723322538)) (node (node (lf 918828891648401540) (lf 117661166649416) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716168335497) (lf 53331750363153) (lf 7986667575)) (node (lf 30238650327059) (lf 1450033) (lf 123159866572952) (lf 3277089)) (node (lf 86322065875085) (lf 483373) (lf 141302345441441) (lf 3244399))) (node (node (node (lf 10000343173) (lf 11543543852) (lf 10000343173) (lf 10000343173)) (lf 55528357404677) (lf 8560262142083443753096) (lf 69826438291503)) (node (node (lf 1695903) (lf 17047347326) (lf 1695903) (lf 1695903)) (lf 10994736881380184383522) (lf 51132995625029) (lf 572024230805094494)) (node (lf 7896026205551422750854) (lf 11879686313) (lf 6510321741) (lf 3178801)) (node (lf 6375596059) (lf 17114292383) (lf 55531981545509) (lf 13422878792))) (node (node (node (lf 40134925950981) (lf 13087752250) (lf 40134925950981) (lf 40134925950981)) (lf 56628540153895) (lf 1925339) (lf 16040960177)) (node (lf 14027071633) (lf 7315234859) (lf 122060287959190) (lf 3227907)) (node (lf 119307280507017) (lf 1515685) (lf 69825364451415) (lf 3342661)) (node (lf 53330676293663) (lf 17248559265) (lf 130857454854310) (lf 109961363914776))) (node (node (node (lf 6198790635083801870468) (lf 123158187999296) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005875364007) (lf 15906611405) (lf 1007715)) (node (lf 1243006692703223812) (lf 1433647) (lf 6510288981) (lf 3326223)) (node (lf 1270064574955216914) (lf 12416639145) (lf 1843297) (lf 3342673)) (node (lf 123705863938201) (lf 112163408068740) (lf 15638257865) (lf 1278031)))) (node (node (node (node (lf 1335443) (lf 126455112319016) (lf 1335443) (lf 1335443)) (lf 3615787041520735256611) (lf 128106595147973) (lf 7315742765)) (node (node (lf 647185) (lf 139651399532616) (lf 647185) (lf 647185)) (lf 6789194545579406164104) (lf 15101206733) (lf 1007675)) (node (lf 10256777031044749778962) (lf 26941055115281) (lf 6376087579) (lf 3227941)) (node (lf 121506840682637) (lf 12953542831) (lf 9445746397716005126304) (lf 3342703))) (node (node (node (lf 11074117765) (lf 105565330604086) (lf 11074117765) (lf 11074117765)) (lf 11342749859) (lf 745551) (lf 13503584176538181550126)) (node (node (lf 2214731785) (lf 15435874388) (lf 2214731785) (lf 2214731785)) (lf 129204361732267) (lf 51132995510293) (lf 69826908110942)) (node (lf 18143619768329) (lf 106114751733905) (lf 123709890863261) (lf 3277107)) (node (lf 10805829783) (lf 1144019870952112302) (lf 486445941139456036) (lf 14362402902))) (node (node (node (lf 40134926082057) (lf 12482936890) (lf 40134926082057) (lf 40134926082057)) (lf 10846928735012546469922) (lf 6241787981) (lf 17248886993)) (node (lf 3422724115) (lf 97318390292645) (lf 1777753) (lf 3293443)) (node (lf 119309428007061) (lf 1499191) (lf 105784551419033653416149022) (lf 3293511)) (node (lf 53330676293649) (lf 1613893) (lf 130857387475110) (lf 117657945423896))) (node (node (node (lf 7379454317793767399558) (lf 13423370312) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8486322024707295297670) (lf 1695823) (lf 811059)) (node (lf 86321931657349) (lf 7449468971) (lf 5973385241) (lf 3277077)) (node (lf 120407194837147) (lf 101717107875993) (lf 436900847076180048) (lf 3211615)) (node (lf 106113677861009) (lf 1468229558850879559) (lf 128108541313192) (lf 15033663584)))) (node (node (node (node (lf 1089541) (lf 105564659515436) (lf 1089541) (lf 1089541)) (lf 93469629776035) (lf 128106595147913) (lf 13429720636300764741676)) (node (node (lf 1216014783430770704) (lf 14362992726) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 8560118009301034123400) (lf 14027399313) (lf 8255266875)) (node (lf 100615985504407) (lf 97318524526761) (lf 14967070875) (lf 3211559)) (node (lf 990879889489084556) (lf 12953510047) (lf 7181475939) (lf 10201653272))) (node (node (node (lf 13221798021) (lf 13893025846) (lf 13221798021) (lf 13221798021)) (lf 11342749829) (lf 1695949) (lf 17114718439)) (node (node (lf 5436088337) (lf 126458199326806) (lf 5436088337) (lf 5436088337)) (lf 102816082649251) (lf 414379549934518292) (lf 17249067233)) (node (lf 396334361072549896) (lf 7084346957107568115856) (lf 123160135041180) (lf 3277117)) (node (lf 1302683) (lf 1144016572148727966) (lf 1892455) (lf 17046757502))) (node (node (node (lf 92918464454789) (lf 126456320278586) (lf 92918464454789) (lf 92918464454789)) (lf 100616656707747) (lf 7315628109) (lf 1071986469257216176)) (node (lf 3025491222364862709779) (lf 130303739125901) (lf 48934106603545) (lf 3211529)) (node (lf 6789122479188201341064) (lf 64874877435926) (lf 140202833862875) (lf 3244363)) (node (lf 88521357631641) (lf 46734143692805) (lf 57731273498665) (lf 139648178307096))) (node (node (node (lf 95118293082253) (lf 14362894422) (lf 95118293082253) (lf 95118293082253)) (lf 26940786647049) (lf 909391) (lf 974951)) (node (lf 702645114753925252) (lf 1450159) (lf 5973286937) (lf 3326231)) (node (lf 102815008776339) (lf 106115288604825) (lf 123710025212121) (lf 3318163)) (node (lf 7084274890716363292816) (lf 8486430125394151096454) (lf 7315742763) (lf 94569274638376))))) (node (node (node (node (node (lf 141839281831940) (lf 109962437656616) (lf 141839281831940) (lf 141839281831940)) (lf 2885984291) (lf 44535120437257) (lf 16040960235)) (node (node (lf 112711552835717) (lf 13422420040) (lf 112711552835717) (lf 112711552835717)) (lf 468400752277356552) (lf 1712209) (lf 8523800631)) (node (lf 30238650343447) (lf 1433767) (lf 123159866687688) (lf 3326235)) (node (lf 88521223397525) (lf 12550758555) (lf 141302345474257) (lf 3260781))) (node (node (node (lf 4630683653) (lf 11543412780) (lf 4630683653) (lf 4630683653)) (lf 24741763391493) (lf 8560226109437932765320) (lf 69826438324327)) (node (node (lf 1302663) (lf 15435874383) (lf 1302663) (lf 1302663)) (lf 58827831861283) (lf 5704933395) (lf 893021)) (node (lf 6715326495144419672198) (lf 12953460911) (lf 6241869909) (lf 3244331)) (node (lf 2214846487) (lf 12550856863) (lf 13060772241828668530722) (lf 12483354682))) (node (node (node (lf 1630343) (lf 126456051843126) (lf 1630343) (lf 1630343)) (lf 30239321546787) (lf 1925327) (lf 16040960233)) (node (node (lf 10805715081) (lf 15435874404) (lf 10805715081) (lf 10805715081)) (lf 1053944579064422562) (lf 4353827965996922093590) (lf 3162371)) (node (lf 101715631349911) (lf 3959840787) (lf 69825498701911) (lf 3195205)) (node (lf 1318945) (lf 12953526433) (lf 4353900032388126785574) (lf 102264782405656))) (node (node (node (lf 110511187435657) (lf 13893107776) (lf 110511187435657) (lf 110511187435657)) (lf 100617059360931) (lf 14832738501) (lf 974947)) (node (lf 1220629) (lf 1062946280693907596) (lf 48934106505241) (lf 3244303)) (node (lf 7969822190145161560200) (lf 12282290327) (lf 122610245099679) (lf 3211601)) (node (lf 123708011454623) (lf 11953940561512800755716) (lf 7047258153) (lf 12886179904)))) (node (node (node (node (lf 1597573) (lf 117659019165736) (lf 1597573) (lf 1597573)) (lf 3422871587) (lf 3837319128084159971336) (lf 1941613)) (node (node (lf 918828892453707908) (lf 123158724870216) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318121808009) (lf 12396576851988690042896) (lf 1040507)) (node (lf 47832446984211) (lf 26941189365801) (lf 1794139) (lf 3293473)) (node (lf 121506572230805) (lf 532525) (lf 9445746397716005191888) (lf 3260783))) (node (node (node (lf 11074084997) (lf 126455380754476) (lf 11074084997) (lf 11074084997)) (lf 10773096719422698307588) (lf 647245) (lf 13503584176538450182222)) (node (node (lf 1695919) (lf 14362001492) (lf 1695919) (lf 1695919)) (lf 10994736881380318601250) (lf 51132995624981) (lf 69827176611950)) (node (lf 1253401) (lf 106114751766673) (lf 6241820749) (lf 3211569)) (node (lf 6375596055) (lf 17114259631) (lf 59930430971973) (lf 1105999))) (node (node (node (lf 22541666230281) (lf 109963645616186) (lf 22541666230281) (lf 22541666230281)) (lf 30239724199971) (lf 1053962173398220994) (lf 17248919785)) (node (lf 7674638256168252833928) (lf 7315267629) (lf 118761685827734) (lf 3252619)) (node (lf 119309428007063) (lf 1515669) (lf 52232909938719) (lf 3211591)) (node (lf 35736342700049) (lf 1153027619828400288) (lf 1071984270166769830) (lf 10201194520))) (node (node (node (lf 7379382255801213173892) (lf 12885721152) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 6715398561535624495238) (lf 14832738445) (lf 1007699)) (node (lf 86321931657363) (lf 3288719403) (lf 53332287332377) (lf 3178773)) (node (lf 1270064576834289691) (lf 12416639129) (lf 53332690051153) (lf 3227987)) (node (lf 106113677893777) (lf 1630279) (lf 15638257833) (lf 1695900)))) (node (node (node (node (lf 1597587) (lf 139649252048936) (lf 1597587) (lf 1597587)) (lf 11208532131) (lf 119311039013063) (lf 7315693645)) (node (node (lf 385055) (lf 688207) (lf 385055) (lf 385055)) (lf 8560118009301034123428) (lf 14027432081) (lf 8523833451)) (node (lf 10256777044239291965458) (lf 35737416572945) (lf 4501428942933745877018) (lf 3309861)) (node (lf 121506572181645) (lf 12953542815) (lf 9445746397715736690848) (lf 3252619))) (node (node (node (lf 13221601413) (lf 13087719478) (lf 13221601413) (lf 13221601413)) (lf 11611185315) (lf 876623) (lf 16040943847)) (node (node (lf 3288473609) (lf 17046683732) (lf 3288473609) (lf 3288473609)) (lf 102815948431523) (lf 414379549934633028) (lf 17249067231)) (node (lf 18143619751945) (lf 12953460905) (lf 123160135155916) (lf 3309875)) (node (lf 1319071) (lf 1144019870952112286) (lf 468429893160960036) (lf 15033491552))) (node (node (node (lf 9740205143287027277828) (lf 117660227125306) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 10847144907794660253730) (lf 7315529805) (lf 17248886961)) (node (lf 1812127763) (lf 130304007577771) (lf 53332287348821) (lf 3326211)) (node (lf 101715631349897) (lf 30239992635415) (lf 105785658228184424664121374) (lf 3342663)) (node (lf 10625612834976808763408) (lf 46734412161093) (lf 1908841) (lf 123155503644696))) (node (node (node (lf 1155085) (lf 1597519) (lf 1155085) (lf 1155085)) (lf 1384489) (lf 663631) (lf 679987)) (node (lf 10537345173) (lf 7449468967) (lf 6510288969) (lf 3211543)) (node (lf 102814874558611) (lf 12953526441) (lf 436900847076180000) (lf 3244383)) (node (lf 123705863905425) (lf 1468229559387799623) (lf 1925227) (lf 1278052)))) (node (node (node (node (lf 1409359877) (lf 13087637548) (lf 1409359877) (lf 1409359877)) (lf 1351717) (lf 128107668971721) (lf 15906726061)) (node (node (lf 1187975) (lf 15033172047) (lf 1187975) (lf 1187975)) (lf 8560118009301034107016) (lf 15101206673) (lf 8255135803)) (node (lf 118208171548823) (lf 106114751783085) (lf 122060556427418) (lf 3227943)) (node (lf 990878240020267148) (lf 17114341559) (lf 6778806307) (lf 1278087))) (node (node (node (lf 7231862348606289805445) (lf 12214501430) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185285) (lf 1679555) (lf 16040911023)) (node (node (lf 5436219409) (lf 139652339056726) (lf 5436219409) (lf 5436219409)) (lf 129205167055019) (lf 1761367) (lf 17249067201)) (node (lf 396334361072533512) (lf 3959873587) (lf 1826911) (lf 3309885)) (node (lf 14966579355) (lf 1581121) (lf 61029808365639) (lf 10470227992))) (node (node (node (lf 92919001325701) (lf 139650460008506) (lf 92919001325701) (lf 92919001325701)) (lf 127004935774371) (lf 14027432133) (lf 1153052362329948336)) (node (lf 10134659219) (lf 97318390243469) (lf 53332287348809) (lf 3227913)) (node (lf 7969714099905612644488) (lf 531454995955236886) (lf 123710025195679) (lf 3260747)) (node (lf 106113677910173) (lf 55530236715013) (lf 7047274569) (lf 11275567144))) (node (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (lf 468400752277372964) (lf 1712335) (lf 974935)) (node (lf 1237015) (lf 16040468655) (lf 123709622509769) (lf 3162395)) (node (lf 120409073901723) (lf 864792845495894168) (lf 123710025212113) (lf 3342687)) (node (lf 8265006124671624773776) (lf 8486466157489704943750) (lf 7449960547) (lf 100066832859176))))) (node (node (node (node (node (lf 1106053) (lf 11274936360) (lf 1106053) (lf 1106053)) (lf 3422855203) (lf 3837319128084159971396) (lf 15906726059)) (node (node (lf 112711552966797) (lf 13893173320) (lf 112711552966797) (lf 112711552966797)) (lf 97318121824421) (lf 53331750395977) (lf 7986798679)) (node (lf 47830836387863) (lf 16040452263) (lf 123159866687640) (lf 3178785)) (node (lf 88521223397517) (lf 12550750362) (lf 123709890896033) (lf 3309933))) (node (node (node (lf 4630814725) (lf 117659287601196) (lf 4630814725) (lf 4630814725)) (lf 55528357437477) (lf 8560262138234951729288) (lf 61030076833839)) (node (node (lf 1433735) (lf 15436734566) (lf 1433735) (lf 1433735)) (lf 10994736874783114616866) (lf 6107619411) (lf 8188166236)) (node (lf 7895918115861830975622) (lf 106114751766697) (lf 53332555767885) (lf 3309867)) (node (lf 6375612447) (lf 17114292407) (lf 59930162520133) (lf 12886007872))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 56627600613411) (lf 1794243) (lf 17248936173)) (node (node (lf 11879456905) (lf 17046683748) (lf 11879456905) (lf 11879456905)) (lf 1417261) (lf 122060287959238) (lf 3187075)) (node (lf 119307817394327) (lf 11289668611578869858322) (lf 53332690001951) (lf 3227973)) (node (lf 35736342749209) (lf 17248559289) (lf 4353927053985891008550) (lf 105563317338136))) (node (node (node (lf 110512261177481) (lf 12885590080) (lf 110512261177481) (lf 110512261177481)) (lf 127005338427555) (lf 15906480325) (lf 974931)) (node (lf 46730922074131) (lf 1062944631225090188) (lf 5973401625) (lf 3260687)) (node (lf 1269787) (lf 101167352037526) (lf 9371954918371161129118) (lf 3244369)) (node (lf 88521223381137) (lf 112163609419970) (lf 57731139051561) (lf 1597596)))) (node (node (node (node (lf 1204359) (lf 123156577386536) (lf 1204359) (lf 1204359)) (lf 6644097059) (lf 3837319128084159954952) (lf 7315742821)) (node (node (lf 253969) (lf 13422592072) (lf 253969) (lf 253969)) (lf 128104984289445) (lf 12396644407632502292496) (lf 1007723)) (node (lf 47832447049751) (lf 35737416622121) (lf 6376104027) (lf 3326241)) (node (lf 121506572230797) (lf 173727132631084) (lf 8302034753247350751392) (lf 3285391))) (node (node (node (lf 13221568645) (lf 139649520484396) (lf 13221568645) (lf 13221568645)) (lf 10773348923200854310916) (lf 745549) (lf 13503516619794991923246)) (node (node (lf 927837191354318982) (lf 15033172052) (lf 927837191354318982) (lf 927837191354318982)) (lf 96218878664867) (lf 46734814781461) (lf 69827176611934)) (node (lf 18143619768341) (lf 12953460909) (lf 12839366271999406669900) (lf 3309873)) (node (lf 423355959239458838) (lf 17114259615) (lf 59930162274341) (lf 1695879))) (node (node (node (lf 40133852274697) (lf 12482895930) (lf 40133852274697) (lf 40133852274697)) (lf 56628540137507) (lf 1679437) (lf 15906709681)) (node (lf 1204243) (lf 7315234853) (lf 999917878962077846) (lf 3260675)) (node (lf 88520954912905) (lf 1351829) (lf 69825364451359) (lf 3227975)) (node (lf 53328528744465) (lf 1614019) (lf 127558852591782) (lf 13892780056))) (node (node (node (lf 7379454313395251101828) (lf 126456722931776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8486285992611741450374) (lf 15906480269) (lf 1007667)) (node (lf 10268876947) (lf 3288719399) (lf 5973385289) (lf 3195157)) (node (lf 87421711769747) (lf 106115288719529) (lf 53332690051105) (lf 3178845)) (node (lf 123705863938193) (lf 56630687899719) (lf 128108608430249) (lf 1278036)))) (node (node (node (node (lf 1597603) (lf 100067101294636) (lf 1597603) (lf 1597603)) (lf 11476967587) (lf 128107668906183) (lf 7315693613)) (node (node (lf 647199) (lf 1695828) (lf 647199) (lf 647199)) (lf 8560081976655523119240) (lf 15101206729) (lf 8523833435)) (node (lf 100615582834835) (lf 11215841098488869093392) (lf 14967087323) (lf 3326245)) (node (lf 720662262378037388) (lf 17114341563) (lf 9445746396616225063072) (lf 3187075))) (node (node (node (lf 11074183301) (lf 109963377180726) (lf 11074183301) (lf 11074183301)) (lf 11611218085) (lf 876635) (lf 17114718443)) (node (node (lf 5435957257) (lf 123159664394326) (lf 5435957257) (lf 5435957257)) (lf 129204227498147) (lf 414379549934632980) (lf 17114718431)) (node (lf 396334361072549908) (lf 11879653521) (lf 123160135155868) (lf 3195197)) (node (lf 14966595743) (lf 1144019870952046750) (lf 486444291670442020) (lf 1106020))) (node (node (node (lf 9740205152083120300036) (lf 123157785346106) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 10847144912193109418018) (lf 6241755205) (lf 1153052362330144976)) (node (lf 3422740499) (lf 95119232770189) (lf 48934106603593) (lf 3350935)) (node (lf 119309428072601) (lf 30239925518358) (lf 105785658223678075989245982) (lf 3162443)) (node (lf 10625756950164884619280) (lf 55530505183301) (lf 7047274597) (lf 10201366552))) (node (node (node (lf 86321394720901) (lf 1695939) (lf 86321394720901) (lf 86321394720901)) (lf 22542605918217) (lf 647239) (lf 549504032302579762)) (node (lf 10268876933) (lf 495422350444281894) (lf 53332287234073) (lf 3227927)) (node (lf 120407060603027) (lf 12953526425) (lf 436900846807679008) (lf 3277151)) (node (lf 123708011454617) (lf 127008023060679) (lf 7449976939) (lf 15436316774)))) (node (node (node (node (lf 2483101701) (lf 109962706092076) (lf 2483101701) (lf 2483101701)) (lf 24741763391523) (lf 128107668906121) (lf 15906480301)) (node (node (lf 1302673) (lf 15034081376) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 8265082710607389065360) (lf 8255283293)) (node (lf 118209782161559) (lf 11879702701) (lf 1810525) (lf 3260711)) (node (lf 990879889489035404) (lf 17114341551) (lf 7181492323) (lf 11275395112))) (node (node (node (lf 1122439) (lf 117659958689846) (lf 1122439) (lf 1122439)) (lf 774711505958748292) (lf 1794253) (lf 17114718383)) (node (node (lf 9731940489) (lf 15033204832) (lf 9731940489) (lf 9731940489)) (lf 129205167022243) (lf 52232641372183) (lf 141304358772929)) (node (lf 88520954929301) (lf 3691405347) (lf 53332690034775) (lf 3326269)) (node (lf 1302679) (lf 4362477601) (lf 61029808136231) (lf 92369177608216))) (node (node (node (lf 110511187370117) (lf 13087801408) (lf 110511187370117) (lf 110511187370117)) (lf 100617059377319) (lf 14832771277) (lf 1153052362061512880)) (node (lf 10403094675) (lf 130303739076749) (lf 6510288983) (lf 3326217)) (node (lf 7969822190145161576596) (lf 64874877337622) (lf 140202833862871) (lf 3293515)) (node (lf 123705863954589) (lf 55531042086981) (lf 7047274537) (lf 11544002604))) (node (node (node (lf 112711552868493) (lf 1597540) (lf 112711552868493) (lf 112711552868493)) (lf 3837138962656239321096) (lf 1695943) (lf 974903)) (node (lf 17044108140563) (lf 11745452199) (lf 123709622509721) (lf 3195163)) (node (lf 120409073868947) (lf 1531963) (lf 123710025179297) (lf 3342691)) (node (lf 8265006124671624741008) (lf 1646665) (lf 7449960491) (lf 102265856147496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232e45684df115d 0x2336261867506b5 0x1312087c10f0a8e 0x233e345810909c2) (w 0x170c468c67306b1 0x112400c48d38496 0x23561ec84b48893 0x235e426885910a6)) (q (w 0x23662f682630535 0x236e0f781df015d 0x17ca46ec38505c9 0x1e5c39548df846e) (w 0x238604d83170dc2 0x238e00286d70da9 0x10e436587950eb5 0x239e1ef88e5800a))) (q (q (w 0x1b2a474c0fd06b5 0x1b3600286cb8d9a 0x26c36487990dc5 0x4c11f48eb800a) (w 0x89c2d948ed8012 0xba2478c59911df 0x12742c948f380f6 0xb9410b82c491eb)) (q (w 0x1a2446948f785d2 0x23e61e984b891a7 0x9ca47dc24b06b1 0x1ec06642738432) (w 0x26c36b86ea91fb 0x1a9a375c7550daf 0x177c44848ff8a3e 0x240e0fa80ae9203)))) (q (q (q (w 0x2182482c0f50fd1 0x139c4454907871a 0x14cc298844c9213 0x14740dd83b09217) (w 0x24360dd851c8763 0x492487c5450ae9 0x38a488c1b901c2 0x6fc093491381fa)) (q (w 0x1e643ac491586ce 0x26c21c86e3122f 0x1c7e3c7871e9233 0x200248dc3350cbd) (w 0xa6a48ec37706f2 0x7dc0b1491f866a 0x1e9400c49218a06 0x125c2cb49239096))) (q (q (w 0x1ec444b80ae924b 0x24a624b8428924f 0x20aa43cc8790031 0xde414c492b846e) (w 0x1c8e3cc8722925b 0x24be19583351035 0xc9c11b83750525 0x1bfe3cc86fe9263)) (q (w 0x128425c49338dea 0xfaa49bc4d9126b 0x1176214842708ba 0x10a2190c321015d) (w 0x2ba49cc47d08fe 0x24f617d893b836a 0x22249fc395015d 0x250617082e308de))))) (q (q (q (q (w 0x109e1e783d1084d 0x250e2cc85d70b69 0x21b24a2c25b06cd 0x8dc14e49479286) (w 0x1e3c3a84949864e 0x8dc195829c8ea3 0x253618080ae9297 0xb8a4a7c3230535)) (q (w 0x85414e4951856a 0xe8405749538536 0x6d44a64955873e 0x255e0d8894d870e) (w 0x24fa4acc5450d5d 0x7ac0ae493f8726 0x257615a838692b7 0xb824afc5290975))) (q (q (w 0x125c2c74961810e 0xea41d580ae92c7 0x1806300838292cb 0x20a24b3c5f10535) (w 0x1d6421c4969871a 0x25b60ba80e292d7 0x25224b7c3f709a1 0xe94057494986ea)) (q (w 0x140c4ad49718746 0x25ce342835a92b7 0x25d60f481eb10d5 0x1aba4bbc07b12e1) (w 0x1ac24bcc6690cde 0x101a358c6b30cc6 0x130a359c40b016e 0x146c2b3497b8942)))) (q (q (q (w 0x17f42d8497d837a 0x2cc1e0497f8bee 0x17bc1fc40b3816a 0x1e64364498187fa) (w 0x26162cc85b29307 0x1b1e36387570871 0x261e06482fd015d 0x2ba4c4c49b015d)) (q (w 0x2ba4c5c339064a 0x18d42e443238646 0x263e0e180ae931b 0x197c4c8c3a11315) (w 0x47426549938c76 0x6dc06480ae823b 0x37c28c8180836f 0x92c2f08280932b))) (q (q (w 0x176c125827c932f 0x266e34488fa9333 0x240a4cec11f06cd 0x19ac2d9490383c6) (w 0x14c27d8138933f 0x268e0dc81829343 0xba24d2c24906b1 0x9042e249a7810e)) (q (w 0x1d724d5c5991353 0xa12368c4390da2 0x19ec464475d844a 0x26be0f4819e935b) (w 0x26c627880530279 0x24d24d9c3d90975 0x13a44d9493587b2 0x16d433884b8936b)))))) (q (q (q (q (q (w 0x268e07089a2936f 0x26e627681d1026d 0x4da4ddc24104f9 0x47c26649bd8ade) (w 0x27062cc85b0937f 0x10e24e1c4a10969 0x19fc423475b8eb6 0x271e0918366938b)) (q (w 0x272612083ed0b9d 0x19824e5c4a1096d 0x6f40c149cd8922 0x273e2cc85c0837b) (w 0x20ba371c6e30135 0x42409b49d185d2 0x2756311865c93a7 0xc76196831d015d))) (q (q (w 0xd6a4ebc3ef0b89 0x24524ecc1090d16 0x90414149db84b6 0x277e12385c493bb) (w 0x27024f0c53d09a1 0x9041b349c187b2 0x41408088ea93c7 0x279e33684b693cb)) (q (w 0x12da4f4c3f70b91 0x168447249eb8a52 0x185c4e849ed8b3e 0x106426849d18c1a) (w 0xc1449d49ef8996 0x122c206493b86ce 0x1d863b0843893e3 0x1b24f9c37506a1)))) (q (q (q (w 0x53e062802b029e 0x1b724fac63b0b91 0x40409c46dd8f2a 0x27e607e84c493ef) (w 0x4e24fdc0690535 0x1e543a349fd8212 0x1e5c36280048e8f 0x1ec0f3819e8d8b)) (q (w 0x280634686ae93ff 0x1302501c66f0d4d 0x172a253c4a70a7e 0xa6a502c63b0bd6) (w 0x172a503c33700ce 0x662504c2610c7a 0x18241604a0b82ea 0x3f429e84ca941b))) (q (q (w 0x28463d280ae941f 0x14de29d843f0a6d 0x14d229dc3330799 0x12842624a138896) (w 0x285e33684b4942b 0x2866241847d0cbd 0x58a50dc0630199 0x47c2654a1d823e)) (q (w 0xeb41d780ae943f 0x288e19983209443 0x28963cf85e90f55 0x1082480c9011009) (w 0x204a513c3cf07a2 0x240648085e90bba 0x28a6401890b0fb9 0x28ae02180450ba1))))) (q (q (q (q (w 0x2ba516c47f13e9 0xc82517c39b0732 0x1082190c3cd037e 0x26b2518c46508be) (w 0x145c26349ad8cf2 0x28d60df80ae9467 0x113251bc6230d59 0x197c330846b0c0a)) (q (w 0x28ee08b815a9473 0x57a51ec39110b9 0x4642654a3f81ca 0x19c425785b49483) (w 0x29162d386769487 0x38a523c66d0d4d 0x19fc1ad4a49837e 0x293615b860a9497))) (q (q (w 0x293e25084d90969 0x2552474c8e901c5 0x187432e4a5183f2 0x18ec32f4a538c6e) (w 0x242c3f14a558bd6 0x14f4357484b9096 0xfae1e783ea9217 0x2172513ca271471)) (q (w 0x28e650087bb127e 0xf3252bc61f0cb9 0x296e1978a598d82 0x23f252ec07b032d) (w 0x151442a48fd8936 0x20fa52fc85710ba 0x14d2530c67d0cfe 0x22da531c43b0886)))) (q (q (q (w 0x14d2532c4eb09b2 0x15145004a6788d6 0x13ac27987d494d3 0x271633c89c494d7) (w 0x29b619781ed11f9 0x29be12086230ba1 0x1712538c60d0d4d 0x1e3c37344bf897e)) (q (w 0x133e1fb84ce8dcf 0x29ce050809f0775 0x172a53ac32d127d 0x1e5c3834a778c46) (w 0x26c0ea8a798dc2 0x29f6122821294f7 0x29fe27784eb1119 0x196253cca790135))) (q (q (w 0x12d2540c6bd0c76 0x152c48c4a839486 0x12940894a858aa2 0x1ec47b4a878942) (w 0xce424e865c9513 0x117c235865c9517 0x19642c2865a951b 0x2a460348164951f)) (q (w 0x1322508c8511421 0x11b41724a93823e 0x13cc3e94a9588d6 0xe141704a9789b2) (w 0x2a6e28189629533 0x18bc3ac87990f11 0x2a41d947598872 0x1b2c38040a9876a))))))) (q (q (q (q (q (q (w 0x23f21d9c16b000a 0x18e430543b580ca 0x1b543a0877e8d97 0x2ba2d2c0050b4a) (w 0x95236ac331063e 0x291c4f5477f8c4a 0x1e0430d48fd8a52 0x1d5e21c87570f2e)) (q (w 0x1a9a3c0c50302bd 0x19cc2d94a478d1a 0x24f6064893c953b 0x179454fc3d90b71) (w 0x2a8e1ec84069543 0x170a552c5290d4d 0xadc1714aa78c46 0x2aae05b82849553))) (q (q (w 0x102a556c24b0501 0x3940cc4aaf87b2 0x2ace3468aa49563 0x1dca364c6c90009) (w 0x245e2a98439122e 0x18bc37d87410f25 0x15142fb82490226 0x1ab41ac835b1336)) (q (w 0x1bd255ac68d1402 0x26a4c1c0051306 0x1b043f946e78dce 0x128408484c2956f) (w 0x2aee2af85909573 0x16642e14abd8d7e 0x9242fe8758957f 0x17f64cd83590d5a)))) (q (q (q (w 0x25f2488c0411221 0x6344ca497d8902 0x53e01f814e932b 0x1c2506c3031419) (w 0xf441fd4071807e 0x190e241864287f7 0xff21fcc3d107f1 0x12042b443fd87a2)) (q (w 0xfa61e783e88ad3 0x159a1f3c3cf07cd 0x299446545678902 0x9b6021826c9197) (w 0x9c2137c04304dd 0xbfc13942718086 0x4a6020812884e7 0x4aa092c0410249))) (q (q (w 0x104093412b8082 0x127e23e849e824f 0x1b2039c03f00e5 0xfc035406d807e) (w 0x1be01f806e80d7 0x261a0dbc481036d 0x17b450449878906 0x123e23a848e9413)) (q (w 0x154a2aac4790aa9 0x11e42ab455388f2 0x18b623d862c8aaf 0x1232317c47b0c5d) (w 0x11ec318448d88ea 0x18ce23d86328c63 0x26024b9c33d12e5 0x175c4c2498187a2))))) (q (q (q (q (w 0x212e428884a930b 0x281a514c8091451 0x136c55c4a078be2 0x23c62ed88f094cb) (w 0x255a213c42708b9 0x13644e5445d8156 0x1d6623d875892af 0x264a087c68b021d)) (q (w 0x286451349938d7e 0xc860208320944f 0x12367c6cf0009 0x1b9404d40058da6) (w 0x1b86370809a8da7 0xd1a04dc6e90135 0x1cd41a346e58e66 0x10e63af8438868f))) (q (q (w 0x1bf2254c76d0951 0x1e5c38c46e98f2e 0x1b863cb86e08dfb 0x1cda377c7990ddd) (w 0x1e643a247198f32 0x1b263cc86c88e67 0x1d3a39ac79912d5 0x1e5437847378f2a)) (q (w 0x1bde3ca86f68de3 0x1c72389c7950e25 0x1e54254471d8f2a 0x1d163c787848953) (w 0x1b3a3a7c78f0f19 0x1dec3a946cf8f1e 0x1d7e3bd87788ea7 0x1c323b4c77b0ed1)))) (q (q (q (w 0x1dec3a4470d8ef6 0x163bd80048e93 0x10e204dc77b0135 0x1d0436f44398ef6) (w 0x1bee3a086fa8dbf 0x1c3a382c7410e09 0x1d0438b470f8e82 0x1ca63a087288e2f)) (q (w 0x1cfa398c7410e61 0xf3c00c473f8e82 0x10f621e8018879f 0x621e8c3d10031) (w 0x21d400c4447888e 0x1db643b80188e83 0x623bcc8730031 0x200c00c477b903a))) (q (q (w 0x1e3644180188f0b 0x623c7c87f0031 0x220400c47958fce 0x1e6643d80188f2f) (w 0x623f3c85f0031 0x1f2400c4803906a 0x6643e80188f93 0x113200ac0150899)) (q (w 0x5c226400d801a 0x11363d4844c802f 0xfca1f8c47707e1 0x11dc1fa43f388ee) (w 0x1db63d7876c87eb 0xfe21fdc47f07f5 0x11fc1fe43f988fe 0x9ce021827287fb)))))) (q (q (q (q (q (w 0x1d021e8c04507a1 0x1ebc22647418f5a 0x1ea623f8980889b 0x1dea3bcc7ab0ef1) (w 0x1e7c3c2477b8f42 0x1e363dd878c8f0b 0x1e523c7c7b70f1d 0x1ee43cb47958f3a)) (q (w 0x1e663d987988f2f 0x1f9a3cec7b110f1 0x1e8c40147a18f4e 0x1f263cd87c88fcf) (w 0x299200cc7b50031 0x29422e48038d16 0xae400a87a088bb 0xae40068865056a))) (q (q (w 0x1db4057481d90ca 0x1e3a41ac2b1056a 0x1e7242fc61d002e 0xae40068873802a) (w 0xe1a43ac897056a 0x167433b48778a32 0x21ee02d80cc90f3 0x21f616d82d90079)) (q (w 0x21fe032849b0199 0x220627184fb0fa5 0x220644089090f95 0x1f0a441c4df1135) (w 0x332484c84109f2 0x13d444f496b8932 0x220c44f4981910e 0x227c27c87ce9107)))) (q (q (q (w 0x2ae6320860a94cb 0xb82560c89d11d5 0x3840954ac380f6 0x179440741b98372) (w 0x1a141ac4ac5917e 0x11dc37583f4958f 0x91410f82808dd7 0x2b2e1ed84ba9593)) (q (w 0x2b36124824513c9 0x1e52439c01710e5 0x248a567c017002a 0xd62568c017002a) (w 0x1a1419e8973159a 0x5ac499811295a7 0x5c3bd493381aa 0x3c40c14ad5802a))) (q (q (w 0xa9a56bc19f0336 0x2b662ff80050e4e 0x2aba56dc3ed0991 0x1e443174add8bce) (w 0xbcc2ff8adf8136 0x2b8634c86ad0706 0x2152558c1671561 0x343d04ae39006)) (q (w 0x12da572c017002a 0x3456a4ae7894a 0x129408080da95ab 0x2bae024828095d3) (w 0x4f409b804d13c9 0x1340e7813c95db 0x15042a4891895df 0x2bce0b5838295e3))))) (q (q (q (q (w 0x345684af5854e 0x2bde1ec89b695a3 0x16642e24af98bce 0x1a2412585db15f7) (w 0x1b4c39b83f295fb 0x2c06341895895ff 0x2c02581c3d90b69 0xc141374b058d32)) (q (w 0x3400a87e6960f 0x1fca584c83b002e 0xf642074b0b83a2 0x6fc06e8126961b) (w 0x3f409c412786ce 0x12343638762961f 0xfb431185c89623 0x2b3e0068ace9627))) (q (q (w 0xc72572c86515c9 0x21ca58ac3cd0736 0x1ec0354873801a 0x9f412085ca962f) (w 0x2c6e29e851c9633 0x12da58ec3c706cd 0x262a58fc4a30a42 0x543c24b218736)) (q (w 0xd42591c00d002e 0x20245914b25847a 0x19dc2d584b89647 0x8a436484a5164f) (w 0xf843644b298442 0x290c33b4b2b8972 0x1aba596c2210b3a 0x2cc634c8b2f8a92)))) (q (q (q (w 0x1aaa599c3431659 0xeca59ac47b08f2 0x29e40ec4b3781aa 0x2ce60d386ae94f3) (w 0x12dc25c845707c9 0x1b8c3a186c9094a 0x6b43574b3b8dc2 0x144c59b4b3d8d32)) (q (w 0x260e4c18114966f 0x145259fc4a1094a 0x2d0625185210a82 0x2d0e251850f096d) (w 0x2d160e381ad026d 0x2d1e18a81cd0781 0x1a6459c8b3d026d 0x2d2e3b985529693))) (q (q (w 0x154a5a6c30b04f9 0x27643578b4f9686 0x266c5704b518d32 0x9f2570c699166a) (w 0xa86150820b0632 0x95a5a9c6ff02d5 0x2d5638d877316a2 0x2d5e25b84570971)) (q (w 0x2d6602480270509 0x15da5adc4590975 0xf925aec47508f2 0x238c3a1834310f2) (w 0x19da5afc7610d8e 0x12409e46018c02 0x114c22884ba96c3 0x2d96246857896c7)))))))) (q (q (q (q (q (q (q (w 0x17125b3c5430ae9 0x14842ba4b698b42 0x2db6029828096d7 0xf025b7c5ff0705) (w 0x1f225b8c285026a 0xa0a5b9c0f101f2 0x5a5bac27d003e 0x4f25bbc235134e)) (q (w 0x248a5bcc04d039a 0x16ca5bdc0f101f2 0x7240d74b7d8442 0x2dfe4f286e30a92) (w 0x21a25c0c07b12a9 0x125c2c94b8389fa 0x25ee33e897a970b 0xa1255ec4fd1579))) (q (q (w 0x2aec54b4b878626 0x21ca55dc4d314d6 0xacc1714873912e 0x222449288ae9713) (w 0xd14366492589f2 0x39c07f81369717 0x39c47240ff89e6 0x2e3e0438470971b)) (q (w 0x2ca61108b8b1651 0x1a6c34e83df0ec1 0x16741108b330b6a 0x1a6e36b86d30d9a) (w 0x16c234ec6791691 0x17ec2cd8601095e 0xa0a5c5c383054e 0xf25c8c2850406)))) (q (q (q (w 0x8a41424b938102 0x23d45104b958092 0x2b5a5ccc55f172f 0x158c2ad80af00f6) (w 0x2e761f885c49737 0xd6a5cfc711045d 0x9f2566c359159a 0x1d725d0c21f048a)) (q (w 0x2e84366875d8092 0x2e8e19e8acc9743 0x2c861b48b210799 0x4045708b530dc5) (w 0x1a643578b4312e6 0x2e9619e83590492 0x23d25d3cb5711c9 0x2ea651786af0a7a))) (q (q (w 0x24625d5c9370229 0x208448c4bad9142 0x2df62ce8b7c975f 0xf925d8c59b11c9) (w 0x2af441b4bb396b2 0x19fc53089c51082 0x11d423c8572957b 0x2ede07887de976b)) (q (w 0x21020d1c1a30705 0x2ee633f89c50d7e 0x2df45d8cbb10b61 0x14c2064bbb90da) (w 0x3c407c8018977b 0x1245664bbf8fe6 0x3541c14bc1809a 0x1c8c36482a7068a))))) (q (q (q (q (w 0x4f4024804d0dc6 0x22225e1c895026e 0x9241414bc589f6 0x724082813a978f) (w 0x2f2e03d8a2e9793 0x2ca62cd8b290b65 0x2cec1f280031755 0x1ccc37b80491652)) (q (w 0x1b4c4d88137027a 0xe2798a790dc6 0xa399c6290d59 0x1a7433c8733174a) (w 0x189412b400389e6 0xe0436486030e36 0x12ac33b833d068a 0x2ca62cd8b950b62))) (q (q (w 0x2e45c8828310da 0x218c001804d027a 0x2e9627986790e66 0x39c07484b31775) (w 0x40c5af4bab90c6 0x1242a984a1126e 0x26c409b813d0d5e 0x13cc34e867903b2)) (q (w 0x1cd43b987610e1e 0x19dc2cc8b548e1f 0x2e543668345094a 0x19d45a8811496ab) (w 0x45ac84b9126e 0xa0c1428b55045e 0x4f409c80b91722 0x1dcc3878091009a)))) (q (q (q (w 0x1cd43ad86fb0e2e 0x1c5e34e8ba50ec2 0x1aec43886791756 0x14a4292852d10d6) (w 0x218c27986930d4e 0x7242ab4ba58716 0x1dcc24685790ae6 0x2bbc4da87350eca)) (q (w 0x2eee2798b1f12ae 0xa8611082a10705 0x26c36486690e5e 0x29325e6c6e30d36) (w 0x5bc57287a10c6e 0x1d942464a4d82e6 0x150c09d873500a6 0x7242ba8579035a))) (q (q (w 0x3a407384f3179a 0x128c25a4bcd9776 0x238c2d78761179f 0x15e405e8b91050a) (w 0xbac5e6804d039e 0x21c0b38a4d015e 0x67c0cc807b0102 0x2eec07280e701d2)) (q (w 0x13cc2b586c30d52 0x18343d3886510c6 0x2e4405c813c949b 0x1d8438788e3009a) (w 0x12ec25184a507c2 0x258a5e6c4f3096e 0x14f42a588611706 0x128c25a851507b2)))))) (q (q (q (q (q (w 0x66447181670ec2 0x39407380e91666 0x1aec4388679179a 0x183c30a8a4d10d6) (w 0x1f945d286a510da 0x13cc349838b1036 0x22fa4b1c38910c6 0x2e45c882831652)) (q (w 0xc399804d027a 0xef435e88c30cf2 0x2bca526c4f3086a 0x29325c1c5ff0dfe) (w 0xcf43004a4d8d82 0x2f2c0b38bb91082 0x1fcc414819f0332 0x12b4360889f0f6a))) (q (q (w 0x22fa526ca4d01ca 0x2e45c8828316aa 0x1c3c048804d027a 0x1af446186790d3a) (w 0xef444e87350eb6 0x22fa5aac6c109e6 0x22743ad86cd16fa 0x39c07486c1174b)) (q (w 0x14942968a4d16aa 0x1a4c353838b0a52 0x231c33c86ac949b 0x1b0445f4bb98d7a) (w 0x17dc3078bb8979b 0xe0a5e8ca4d0d26 0x238c48c816b0546 0x186c5dd83e11662)))) (q (q (q (w 0x1d8421c87050f0e 0x11645aa8bb515de 0x19d433384a3094a 0x1e1e27984b70976) (w 0x20bc5aacbcb033d 0x27143dd88ab0ff2 0xcf45224bd38cf2 0x2f2c2518847096a)) (q (w 0x20bc366819f0eb6 0x29163dd88ab0ff2 0x23945eac5411401 0x1af45e98b33148a) (w 0x1a941c586930c2a 0x1cbc18c4bd781ca 0xbd45edc09b17b3 0xd4410e8281050a))) (q (q (w 0x15e40e78135078e 0x2cc45ea875708aa 0x2ee435e88c717a6 0x13cc1de8bb517ae) (w 0x1e1c07480e701ca 0x29341c586a517a2 0x2445c54bd78d26 0x2104393833d15a6)) (q (w 0x2ccc5e58167000a 0x230c5e9819f0332 0x22743da87f31052 0x1a4c36086bd113e) (w 0x2f3407480e701ca 0x1a945e8878717ae 0x258c52686930716 0x258e1c488668f0f))))) (q (q (q (q (w 0xd144d080d90ced 0x16c45ca86c907c6 0xc644588b7d0b36 0x1b84371872f0e86) (w 0xef444a8aef0136 0x19e43998b3109f2 0xcf45b786ac949b 0x6645e58167107a)) (q (w 0x225c52680e5033e 0x1fbc41286790f62 0x20f45368a2e949b 0x11c0298ad31112) (w 0xbd4178813d16ea 0x1b5c35786ad0ade 0x22543d8889715de 0x9141534a6d9662))) (q (q (w 0x2b841ac83830122 0x2f2c0b3883d067a 0x29b4072819f0332 0x1fbc52687610e52) (w 0xe2c2958523104a 0x1ec444b86930d4e 0x19e459884f9112a 0x20f45e582e8949b)) (q (w 0x2dd413e8ad3043a 0x1ec444b82f505e2 0xcf44cd4a6d912a 0x2bc430a88b095c3) (w 0x1fbc306889514da 0x29b6412832f0bee 0x1d64141824b1079 0x67c24480bd1796)))) (q (q (q (w 0x2bbc0e780e50af2 0x15045368091009a 0x1fbc35685f70d5e 0x1a4c1c586a5104a) (w 0x2934536c7b1112e 0x22bc45a84f90cf2 0x1e1c4b186c10d7a 0x2e2e159860a8f0f)) (q (w 0x2e425e6c1150275 0x26c364872f0632 0xe243e34bd18dc6 0x2f7619e838297af) (w 0x1f0a5efc60f0fad 0x8044b98b7316aa 0xf8437d88e30226 0x116425287570ec2))) (q (q (w 0x1e6c25d8957096e 0x2f863e087cf0f9a 0x25cc55ac0d11569 0x67c5e587c3067a) (w 0x1ef45ef8be101ca 0x1a9c1c58bd50f82 0x1f6c29486791662 0x1b0435e8a6b0faa)) (q (w 0x1f3c3e6879b0d26 0xf8411489b697c7 0x1f445f18bd697cb 0x69459f47878f0e) (w 0xf644d089b10972 0x8742dc4be389e6 0x3942598be786a2 0x2fae13485ca97d3))))))) (q (q (q (q (q (q (w 0x21c491817715a1 0x2dec0cf81990102 0x17ac5f54bed90a2 0x18945f8c85b17df) (w 0x17d45f686ad0c46 0x2040cf4bf39032 0x3fa5facb7b1246 0x18ac5f840ff838e)) (q (w 0x3fc37186ad0c46 0x1cd447180cf17ea 0x2f8c4268bf30ec2 0x20644278b7917ca) (w 0x13cc5be83530cf2 0x3a42598bb097e3 0x213c5be8bf101ce 0x1b8c31487609763))) (q (q (w 0x2b341a086c911c6 0x2fa45f8cbe5168a 0xdf45a386af0d5a 0x217433c8bb11062) (w 0x149429688570d76 0x212442786a70a52 0x2fa63e284f316fa 0x12dc01283df1719)) (q (w 0x1a8c34786910b62 0x2df45f4866b0cda 0x213c1c687e310b2 0x214c42487c509e6) (w 0x9e41e04b8d8f0e 0xaa40e38213027a 0x1ec50882eb1232 0x2fd40cf819902de)))) (q (q (q (w 0x1ca4471820116f6 0x128c25285af0ec2 0x12ec5f286750ce2 0x20644278b79096e) (w 0x19e4510885c8553 0x128c25a85a70cee 0x238c0028761068e 0xd4c42788510f4a)) (q (w 0x21443d28a20868f 0x24642a883f08e53 0x21525f4c75b0e6e 0x2fa42a5842309fa) (w 0xc542e286af07da 0x8342f5827d10b6 0x19e424b8b2d0cb6 0x18e4394885d0d86))) (q (q (w 0xf6436a8a1105d6 0x290c2da816f11ae 0x8842ce8bed17ea 0x21443d283470402) (w 0x183442484f3109e 0x214c07480e710b2 0x21c1f5819900f6 0x1ca6072819f0102)) (q (w 0x2fd40b786cb1421 0xd4416b823517da 0x204035872906fa 0x3940cf819900f6) (w 0x216430786150552 0x1a8435287e31032 0x1f1442984f3071a 0x2e3430687871092))))) (q (q (q (q (w 0x215c559885c8d97 0x2d02394c6c10d7a 0x1cec3688b1f1562 0x2ac642787e3071e) (w 0x1a8430b860f0c2a 0x1af442b885d10b2 0x1ca41de84f30d82 0x2ce408281368e53)) (q (w 0x214c39486ca9567 0x2b5a365c7870f8a 0x156c2b18ae5010e 0x3f41f684d08e53) (w 0x218402989a1081a 0x164424284970a12 0x2e6a394c7290b26 0x1e1e2c98a53063e))) (q (q (w 0x14c20783d910d9 0x1e1c242849710c2 0x1e9c43284f30e52 0x21c433c87168e53) (w 0x1f944358bab0e52 0x149429688631036 0x1a9c1c4838b0a52 0x1c5e27986930d96)) (q (w 0x1ec1a88a2106f9 0x16743664a53833e 0x3e43a04ad78eb6 0x1a9438b4b2d81e2) (w 0x90c1518212971b 0x12942d786cd0547 0x12ec5f286750ce2 0x16741514bab896e)))) (q (q (q (w 0x1b34151c3430442 0x2eae5d580e701d2 0x21c45dd872910d5 0x1ca643184f30d3a) (w 0x1b340b383430541 0x1ca407280e70332 0x206c48c8319172a 0x218c3b087310eb6)) (q (w 0x1ca605c82848543 0x13425d813d0b5e 0x2f3605c8bcc8e63 0x2ccc5c8867d0cfe) (w 0x1cc407380e90d9a 0x2eac150808f009a 0x218c279875b0dee 0x2fce31b86b88543))) (q (q (w 0x2e14435854110e2 0x59c57285150a7a 0x21840cf8199010e 0x12d425b83d901ca) (w 0x1854150850d0946 0x1f9440d886d0c1e 0x1c5c5c683890716 0xa8627986930d96)) (q (w 0x25544218bd31745 0x1ec45187b716aa 0x1c5e41587f5033e 0x2e4414286c5173d) (w 0x2e7e5be88e4971b 0xe741e6832f105d 0x2e6c5c24bf786d2 0x1e8c41d8837073e)))))) (q (q (q (q (q (w 0x1f8440b88471082 0x19dc19e8bf997ee 0xa0a5fdcbf7157a 0x13409e80b91652) (w 0x2fec33c80030e66 0x166c2d884ab07b2 0x13cc21a83bd16fa 0x171431986028e67)) (q (w 0x9142d182a507e2 0x2fe455e8b3b126e 0x1d2c3c9804907ca 0x1b5c09e89b10eaa) (w 0x13cc21a83bd14f2 0x19fc42142a597ee 0x1d2e21a8ba28c67 0x2af64d081a51361))) (q (q (w 0x2ca619e810506b5 0x255255ecabd17f2 0x2ff65cd8b3b91ea 0x205c42087a31076) (w 0x2ffe5fb88470fc2 0x2ffc600c33d1349 0x18cc55e82a505d6 0x10d41de800317ee)) (q (w 0x19e45fb86328007 0x228c3db8954854b 0x1d241f24633918e 0x8bc59f87150972) (w 0x95c31285c08e93 0x1be43a8871f07e2 0x12e449b8671022a 0x13cc3a4800116b2)))) (q (q (q (w 0xd142cf86768e3f 0x1c4437e86c504ae 0x103c2558b59045e 0xa145c884f30e3e) (w 0x2e0c356459f8506 0xcf45a881010ee6 0x2e415286330b3e 0x13409c813d0176)) (q (w 0xc048808f0162 0x16c2001c4f30e66 0x10d438b459f8b36 0x231c1cf8bfe8dfb) (w 0x18060b586008e2f 0x19dc2d186cd0e02 0x8bc12b82808b47 0x180c38887210c4a))) (q (q (w 0xe0438b86c5000a 0x168c339833d0686 0x1bf4048808f009a 0x12cc256859f054a) (w 0xc07280e701d2 0x19fc5f18bfa8007 0xe0633286670cf2 0x29522d1cbe317f1)) (q (w 0x2214452832f092e 0x2ebc44e86fd9152 0x264566471f9232 0xe7c5fe4733867a) (w 0x22743f588a90e93 0x24645d784730f5a 0x168e55e85a30e66 0x168c387cb350e1d))))) (q (q (q (q (w 0x13cc5f28381077a 0x129459382848b47 0x4f436680b9068a 0x168c049804d0eb6) (w 0x13cc5be8be50702 0x2ffc17589188703 0x2eb22d1cbf71072 0x2af42d1833d134a)) (q (w 0xa941de870f054a 0x1c3e33a83828b47 0x45ac816b0972 0x2e4414282a7045e) (w 0x1c9c38a87030172 0x13421c86d1027a 0x168c0498091011e 0x1bf2117c4f30702))) (q (q (w 0x19942cc84070d56 0x11dc23d84791042 0xe065cf85b108ea 0x1c5a2d1c2f10eb1) (w 0xa042d18bc10d5a 0x27b4107820904fa 0x1d6c36683430cee 0x2e941c082a51142)) (q (w 0x39c07484b3095a 0x14942968003045e 0x1a4c353838b0a52 0xe74421400389e6) (w 0xa9633f8bd3045f 0x2af21c0c6a50005 0x2eac48c869d1776 0x128c33387310eb6)))) (q (q (q (w 0x1c7a34ec4f3096e 0x2645da8b350b82 0x1a7423b847b012e 0x199c33884a307b2) (w 0xe0425b84bb0e62 0x183c30b84f30d26 0x196234ec0030c2a 0x205c31d85eb065e)) (q (w 0x2fdc42283d9106e 0x19fc33d8bd3096a 0x67a37ec6670cf2 0x1e8c41d87179702) (w 0xcf438fc7e1102e 0x2fdc52285a70cee 0x1a4c2518bd5096a 0x1cc630b86150c1e))) (q (q (w 0x1cce17a82f104f9 0x1b2414286f51799 0x153c399869b009a 0xcf43568a010a96) (w 0x16bc1ec867717f6 0x128c39884b50b4e 0x183c37e8b3311ca 0x1a94074861501ce)) (q (w 0xc306861701ca 0x1a6e279869d0d26 0x1fac41087171151 0x1a6c59a84730f5a) (w 0x1a7407286a50dfa 0xc30686930c2e 0x129433b469b89e6 0x2fda1a2c3450d3b))))))))) (q (q (q (q (q (q (q (q (w 0xbbc5ed46fd8d5a 0x9c09c8281020a 0x1cc63a5804916b2 0x1cc405886ad0c65) (w 0x1d5c2fb86fd1086 0x199c25184591142 0xe0425b84bb0716 0x13cc00183bd0d26)) (q (w 0xcf442143818d36 0x17dc2fc86fd0cee 0x18ce35688c68bf3 0x9141d947318e3e) (w 0x2e8c04783590706 0x17e437e86750e62 0x39421b85f70bf6 0xbc437e87308bf3))) (q (q (w 0xef45e88ba3171a 0x7240e7813501ca 0x3a407384550af2 0x82610482808dfb) (w 0xcf433b86cd041e 0x231c1f2871f00a6 0x2f543a384b517ee 0x186c3ab87830946)) (q (w 0xe2c2fc80e50dfa 0x83e34980e701d2 0x228c3db8ba9117d 0x1c9457a46fd97ee) (w 0xd6412286cd0e02 0x19d45d18091011e 0x39c3ab8459096a 0x914104470181d2)))) (q (q (q (w 0x186c02687830d9a 0x10bc25186771746 0x1bf44218701067a 0x3a407385f9041e) (w 0xa9445086930716 0xe0407286a50716 0x13cc15080030d36 0x2e6441e40038d96)) (q (w 0x19f433f88b5115a 0x8263d888970cf2 0x1e72107c34310f1 0x2492150c0f901e2) (w 0x258a152c4d309f6 0xda458a43818006 0x12a438186008bf3 0x14ac48c86d30dce))) (q (q (w 0x1a6e349852315de 0x1dbc25486e90c01 0x10dc218852f0ee2 0x18bc3a787768863) (w 0x1ab421bc50f0aa6 0x2c44aa88b50d5e 0x1a6c2188bc314f2 0x22543d888970d26)) (q (w 0x10c421b44a9877a 0x22d452686af0d5a 0x3940cf807b12aa 0x40412282490952) (w 0x27641ad83591336 0x20f433f833d1652 0xe2c59088250fde 0x1ec444b86930d4e))))) (q (q (q (q (w 0x10de1a482e88863 0xf344aa807b033e 0x20943f788b5065e 0x20f433f838b14da) (w 0x18343d888971642 0x183c45844a98862 0x1e242898b528a5f 0x1ab414f862f0706)) (q (w 0x87445a82e30d5e 0x4cc058828512aa 0x14bc5e18a790172 0xd644cd8101048a) (w 0xe2c412832f06b6 0x20f419e8b291802 0x1ec444b86931642 0x82430683bd112a))) (q (q (w 0x82621884a9115e 0x12a639187890c5d 0x9142fd82a70d5a 0xd644cd8383116a) (w 0x66403d816712aa 0xe2c41287ef033e 0x20f433f833d1802 0x1ec444b86931642)) (q (w 0xa9410480e50862 0xe36580030702 0x44c2a986fb0ef9 0x2cf433b83450942) (w 0x1d243ed86af0bfa 0x2a94292852d0faa 0xd6c3e686930d4e 0x17e43e1833d0cfe)))) (q (q (q (w 0x1f5a104c7cf0f36 0x255405889190c2a 0xa963e787cd0f36 0xa943ed8ab517c1) (w 0x19fc1ad8c010f9a 0x1f042fc87c3067a 0x15d2152c7cf0f36 0x16921c0c1a5035a)) (q (w 0x19dc06880250b4e 0xa942518b1f096a 0x266c1ad86930702 0xcf433f8359048a) (w 0x1e6c3e085f90f86 0xf6435942a58f9e 0x1b5c25e87d707ea 0x1e4c3e585090e6e))) (q (q (w 0x18bc5c285910f16 0x1abc3568b3d0a7a 0xa943ea87490fb6 0x266c10486a517be) (w 0x19fc19e8c0106b6 0x1f043de85f90f86 0x1f443cd86930716 0x1aba104c7cf0f9a)) (q (w 0x16443ed853d0cf2 0x8242698a6b1576 0x1b2c00187d117ae 0xdf41a840038d26) (w 0x80411a83470413 0x1972152c7c509e6 0x5bc50886d50c72 0x1ec1528bed17ea)))))) (q (q (q (q (q (w 0x39c074819f0332 0x216430782a901ca 0x1a9c24284550c1a 0x1e940e885290af2) (w 0x1f8c3e284f310a2 0xd1e424838d1032 0x21443d283ad1735 0x10c642887a5172e)) (q (w 0x14be29e855f15c5 0x167c1ec884d170a 0x1f14218883110b2 0x17ee29e8a008b4b) (w 0x167c1ec884d170a 0x169442e867910b2 0xc42988190d96 0x196455c88de8b4b))) (q (q (w 0x18dc16e82d7092e 0x67c529861d0f0e 0x21443d28b7b17da 0x18060b68ae88bfb) (w 0x216207fc34101fe 0x3fc10088e317ca 0x17f411a8a5301ca 0x1e9436584311062)) (q (w 0x1f1442984f310a2 0x1c1400187e31092 0x39c07488e281ff 0x2d1c50086ad17e2) (w 0x19e45be8bb11062 0x16943b080ff10ba 0x213c35385250a5a 0x1f8c40c88591092)))) (q (q (q (w 0xc3e2885309e6 0x125c52188d681ff 0x18e4171865d043a 0x5bc50886d50566) (w 0x1ec1528bed17ea 0x39c074819f0332 0x183435282a901ca 0x216407f860f0c2a)) (q (w 0x1e94365834710ae 0x1f1442984f310a2 0x21241c688190fc6 0x2df447340ff8006) (w 0x12d407380e910b2 0x1a3c34886a1096e 0x213c07f866d0d46 0xc3e2885309e6))) (q (q (w 0x12f41fa840c81ff 0x2134242850900a6 0x18945c285930b22 0x217450086ad0a7a) (w 0x14b442b86d10e92 0x213c3538aa50a4a 0x19fc3e2885309e6 0x21443d285f91062)) (q (w 0xaa63078858854b 0x1c5a1a3c07b033d 0x2ac45dd885d01ca 0x213c42887a50c36) (w 0xe3c39d874509e6 0x2162218c3bd058e 0x17ec42e45a58c2a 0x215c46b8749170a))))) (q (q (q (q (w 0x169436884310946 0x1cdc15286a50552 0x213c1c787390e76 0x20c433f82c709e6) (w 0xef442887a50bf2 0xa963f188530f8a 0xe742af8ae31061 0x166c47742a98a7a)) (q (w 0x1e941548b3a8863 0x26845d942a990a2 0x2e8425281010972 0x10322d2c4f30e8e) (w 0x21622fcc05307da 0x238a2fec6130862 0x12cc1f08ab30c02 0x89c2d985b90ce6))) (q (q (w 0xc3448c460196fa 0x13cc55985a50626 0x2b322d2c75b0cfe 0x2e844718313067e) (w 0x18042d280e701d2 0x1d6c154870310ba 0x14b442b86d10ec2 0x213c3538aa50a4a)) (q (w 0x2c84418867f09e6 0x21622d2c7a510a2 0x20642fe85a50c2e 0xa963e28853054a) (w 0x1f8c42887a51701 0xf940298ac88b4b 0x1b1c3b0874311c6 0x2b2412488ea87cb)))) (q (q (q (w 0x73c097813506ba 0xf9422885790392 0x2064154885711de 0x1f8c418819f0b4a) (w 0x39407380e9073a 0x1a8425b84b510ba 0x1a8c346868f0d22 0x19bc331866b0cda)) (q (w 0x213c36580ff054a 0xc3e2885309e6 0x3fe19688f28007 0x1232152c38910d9) (w 0x14a42bc84b508a2 0x3c43cb42a983a2 0xfdc4fa43e58fee 0x22341fb88b68b4b))) (q (q (w 0x125c27e85968bfb 0x18064618893117a 0xa9234dc6230d55 0x2ee2152c0030bca) (w 0x2d5442146cb8d26 0x12ec09780e512e6 0x1d5c24284590af2 0x1b2c31185f70cb6)) (q (w 0x291c30687f517aa 0x228c3db88c70cf2 0xb1c35e84f31142 0x17545628529065e) (w 0xe2c41546cb8d82 0x1b2e2f286cb0dd3 0x1964311863b0c65 0x210c33f8aa50c1a))))))) (q (q (q (q (q (q (w 0x1a6c4634633918a 0x2e144c9865f0a7a 0x18cc33f8ac5092e 0x1edc44788c51086) (w 0xcbc1e68a1906d2 0x179436586e90baa 0x1f5c34985df0bd2 0x22c400185e5054a)) (q (w 0x179442c80030bca 0x10742c840038006 0x13b44f542a58b26 0x130c09785748c67) (w 0x1284341854513d6 0x136c4e5469b8a52 0x1f8407c87e68d97 0x1fdc07c83e48dd3))) (q (q (w 0x16c433884b487cb 0x1c061ec85e70dfb 0x23ba38bc30704d9 0xcbc1e6471f8c2e) (w 0x255431b8a888e4b 0x1aaa398c309065e 0x1d2634184c11626 0x1d2e34185450d55)) (q (w 0x1a343a7c6850d5d 0x1dc612582828edf 0x1a9c34786910ec1 0xcc424a8a568efb) (w 0x1e1e084835e8f07 0x1ec619f83410d91 0x41e083810311d5 0x21e63ad854d0da5)))) (q (q (q (w 0xd9a46fc2bf0435 0x184421848e786da 0x249633786ac8863 0x4924c9c4970855) (w 0x1cdc3ad49a58366 0xc8a522c3f11397 0x8641604323866e 0x160429b4a4d85fe)) (q (w 0x1b243a683f094a7 0x128425285c514af 0x1a4c4184a6d8cce 0x276e1b589da9513) (w 0x128442684d711ad 0x2ace0f6853a9563 0x2b3255ac1d10781 0x4f255dc6750cce))) (q (q (w 0xbf43214abd84f6 0xa4a17ec6610cae 0x2462571c0470616 0x25e41ac4af58d2e) (w 0x2c9e25084c09627 0x49257ac69515e9 0x133426381c101ba 0x2cfe31d85d29677)) (q (w 0x1a9a5a8c3d30b61 0xfbc2064b538cd6 0x2d66068811096ab 0x4f409d80e70229) (w 0xb8430382c49703 0x27aa5c6c2e91707 0x147c25b4b978942 0x2e6e5a985b09733))))) (q (q (q (q (w 0x16c25cfc1ed145d 0x14fc48c4ba38cd6 0x143c3ac4ba58a8e 0x2eae3d8835c9753) (w 0x2ebe07380e90d91 0x1a2408483ef1429 0x183c11088e49763 0x2ee633a84c49767)) (q (w 0x15d25ddc7b10dc5 0x7445e0c4ed0a52 0x3f41f684cc9787 0x4e25e6c35d0b8a) (w 0x9144754bd184ee 0x1ddc2ab48eb8492 0xcac32c4bd38da2 0x2f6e1f784c097af))) (q (q (w 0x2f7e31d81c30d71 0x157c5f0c6bb0d71 0x29545ef898897c7 0x21342f188589313) (w 0x1b0424b865e97db 0x65c236808a97e3 0x1a343564bf58332 0x188c31d885d17ef)) (q (w 0x27a4580885497f3 0x1af45fdc85d0d1a 0xcd45f888570cbe 0x2ffe3468b0097fb) (w 0x2fea601c9e910a9 0x215c5fe849b12aa 0x21443d28bf917e2 0x179442d87ff066a)))) (q (q (q (w 0x2fb42ea88590bae 0x9742eb885a97e3 0xa541a88b7b10b2 0x206411b87e30baa) (w 0x188c5fb4bf9871a 0x28142e5885d17f7 0x188c0848c0297fb 0x300e34686ad06be)) (q (w 0x215c46784a110a5 0x27a435d83ed10aa 0x217431d898913ea 0x28245fe82411806) (w 0x1f1442c85d710b6 0x2fe41b583791062 0x175442887a50656 0x21241c6881917da))) (q (q (w 0x179442c47a597e2 0x2ba3d2c7a50ffe 0xcac4d34bed83ba 0x98c2f487fe97e3) (w 0x17544f485cb109a 0x2154418885d0c76 0x19f433f867910b6 0x172a3d2c7a50cf6)) (q (w 0xdd414a4bf98c6a 0x18d44f44bfd866a 0x2fb60f68bec9807 0x103c20484e307e9) (w 0xbc417785c28813 0x5840d98322980b 0xdcc131829b02ca 0x5940d98160980f)))))) (q (q (q (q (q (w 0xdcc08d81629813 0x1b143a183e29817 0x295424d89548e87 0xccc5174c0d8d7a) (w 0x2b5e2cd8ad6981f 0x304625c86710b61 0xd72609c9e70d4d 0x18745544bd197a2)) (q (w 0x131c27f81249553 0xf443cc855f09a2 0x134260ac015002e 0x86a60bc47f0902) (w 0x174260cc301060a 0x2b3a2e8c5ef07ee 0x31c14c47ed8fda 0xbc1f54acf852a))) (q (q (w 0x307613483669837 0x174a60fc6350ba5 0xa72610c5cb082e 0x306c2104c2380ce) (w 0x309621d847d08fe 0x1ae2613c4db10d1 0x1b8a614c4830902 0xb02615c685165e)) (q (w 0x119c1f54c2d8602 0x1e3c07887f4985f 0x8cc11d878c9863 0x30d623386609867) (w 0x30de340862b0d59 0x1c742e3820b04a5 0x1b4c30786250c06 0x1664340868d1232)))) (q (q (q (w 0x94e13183668417 0xd9a61cc2390539 0x2fb261dc0410086 0x30c261ec3cd073e) (w 0x134261fc7f501f2 0x70c2684c4192fa 0x31160df83669887 0x1514580866d0981)) (q (w 0xf5c1ee88e4988f 0x275e2cc89d687af 0x5d40ce4c498bb2 0x122c0e985789897) (w 0x313e09184d0989b 0x172a57dc5d915f5 0x1141fc4c5184ba 0x245661d891487f3))) (q (q (w 0x2912629cab3145d 0x132a522c5450a82 0x12e262ac4d1082e 0xccc6114c5787b2) (w 0x112c616838698b3 0xb02616c17f0026 0x316e1c98387042e 0x22ac00b80150f19)) (q (w 0x317e1f7889298bb 0x582630c2b9070d 0x17645814c6381ca 0x145c2b44b038b32) (w 0x319e18083b898cb 0x2eee02680491775 0x264a634c21904dd 0x3462e4c6b8a06))))) (q (q (q (q (w 0x5d43c64c5d9156 0x31b60cf81990102 0x63c1c1829f05c9 0x1141fd4c6f82ce) (w 0xff602283fc87f7 0x2b423d4c0450f51 0x208c56a4ad190a2 0x2dce07a8b7295ab)) (q (w 0x1172601c5eb1805 0x13644bd445d813e 0x2d0634b8b4092f7 0x2702612cc251271) (w 0xd0457445d98bb2 0x2ba630f8bf09383 0x24ea5d8c4d71761 0x187c42f493b9876))) (q (q (w 0x2fc63f5891890bf 0x276a638c8a91231 0xdbc62949db8026 0x2e5e26a8b9698a7) (w 0x2912639c00f145d 0x11e45784a4588f2 0x1aae34186aa95e3 0x21e2542c4791509)) (q (w 0x1a2c3c3487988f2 0x233634588cc8f0f 0x311a5d2c4791749 0x135434d4c758d06) (w 0x301e2f68c068d37 0x29b25f4c47917d1 0x120c3984a6d8ce2 0x11fc24185cc8e63)))) (q (q (q (w 0x270607389c098ef 0x1cc24edc01113b5 0x13b41544731872e 0xdec031815a8553) (w 0x31ee0bc851c98f3 0xae430e86350c15 0x29de1208a7698fb 0xeda63fc9791335)) (q (w 0x3206622821b0602 0x452641c5db0e3d 0x452642c6e70df2 0x7ac5054c8781a2) (w 0x31c51a4c8981de 0x28d601f83cd05f6 0x2e32645c51f148d 0x8f404082e10602))) (q (q (w 0x20c41c58817065e 0xac41704c8d8016 0x324607887e6991f 0x2c2443b8c93856a) (w 0xb9264ac46b0c3a 0xcbc0ca8c951926 0x85c6484c9381f2 0xcbc0ca82e505d2)) (q (w 0x183447f4c9181f2 0x3c411a87e6992b 0x32445448c94992f 0x185c5234c919926) (w 0x20c41cb88471086 0x324440b851f0716 0x14c42998b089923 0x325615982e49927)))))))) (q (q (q (q (q (q (q (w 0x197432c85f1093d 0x65c019808a9933 0x326e1e181bb06a2 0x1e424c8c9910799) (w 0x185c3534c9d8136 0x327e11e8843102e 0x32864218617102d 0x327c651c3c706a1)) (q (w 0x327e3468c910a3e 0x73c652c04d0275 0x328e6488ca2994f 0x65a654c60f1085) (w 0x2d0429a816708da 0x18544214cab8a1a 0x1b3452289de995b 0x166406783e107b2))) (q (q (w 0x8d43ac87e71286 0x185c2f288170e66 0x1a3450086ad1086 0x32ac3ad8c9f043a) (w 0x32b464886a9138a 0x210441e8a471952 0x327e41c8ca30a3e 0x2e02650c2371941)) (q (w 0x2bc43ad80b70dee 0xbac2a085490a8a 0x2fb42bc85750f86 0x1ff464f81c503d2) (w 0x291c6548cad1942 0x147c3d1883b1072 0x328c420883d09d6 0x327e62a849e9703)))) (q (q (q (w 0x2bc32c865d037e 0xc0441f853d0c46 0xb8c5828a010d5a 0x1c941a58a73134e) (w 0x291c30687a31076 0x21043468b810a3e 0x20c419786a9138a 0x1214181865c9943)) (q (w 0x2fb40c9857905ca 0x64e197851f038a 0x1cfc1c7837f1941 0x205c0c98cab0ec2) (w 0x20e430b86150c1e 0x32441de87a31076 0x13ac28f8a470c1a 0x210c4208b81107a))) (q (q (w 0x26440ee898a8327 0x20c25c0c6bd187a 0xe5c650c8170716 0xe2c40b4ca3865e) (w 0x14640cb807b1957 0x205a657ca8d0a6a 0x2a941c5860d0e62 0xe5c4188a89195e)) (q (w 0x2e0465183c512aa 0x21040c988470d7a 0x20f464887a31076 0x2a2c30e8caa8327) (w 0xe5c31b89551062 0x1b0464987a31076 0xf6442147318326 0x125c41b8053081e))))) (q (q (q (q (w 0x2a3c32e85d5090a 0x291c30686ad0c46 0x1cc442389c50d1a 0xdd43e187fd09e6) (w 0x20f428f83cd06ee 0x1cc60c981f10d82 0x326a544c171032d 0x1cc44c5832f0672)) (q (w 0x32440c9853303e2 0x32820c9c7a31076 0x1cc63d1883b127e 0x32461ec84ef1821) (w 0xafc1c34c938bc6 0x1b042fd88f49937 0x328e30b8aa49943 0x21043468843107a))) (q (q (w 0x27146504cab902e 0x1aa439881931956 0xdd400187fc8e63 0x1e8c1cb8b8106ee) (w 0x1cc442381931076 0xddc0c980028e63 0x2c22650c3750ffa 0x1f9c18481770c16)) (q (w 0xb5c11a82df015e 0xd4404380810376 0x1e8c41d819f0332 0x30644c7851c9957) (w 0x325c3f38aa91612 0xc4043807b01e2 0x1e8c41d819b0332 0x263e3988193065e)))) (q (q (q (w 0x325c657c30105c1 0x6ec65580af0316 0x32346508b8114e6 0x64c3d1883b131e) (w 0x2c224c7c731065e 0x23740bc861f0c3a 0x20ec49f807b0336 0x1cc419781930f46)) (q (w 0x62c21b4193931e 0x197c2308658886f 0x2bc405e8aaa88c3 0x2f042bc8ca9195a) (w 0x179441e8529154a 0x1cc610e82370ffa 0x1cc41a8819105c1 0x7141c588171086))) (q (q (w 0x242434c82eb0f86 0x21044188b81108e 0x2fb40ee898b03e2 0x64c0f487a31076) (w 0x1cc615782e083bb 0xf1449f830103b9 0x20ec0c98bed03da 0x8741a841938f46)) (q (w 0x16cc484c0e503bb 0x14a44c7cb531826 0x39c5734aab89d6 0x2e060748be495cf) (w 0x284a646c17912b9 0x3040454a138882 0x27c264bc199033a 0x41c09b49f180a2)))))) (q (q (q (q (q (w 0xbec53a83b89943 0xc2416f860a9953 0x6ec4b883b91832 0x5c49f8965070e) (w 0x44646808700f6 0x8742d94cab856a 0x32b617282e10c1a 0xd62658ca0f0d5d)) (q (w 0x1312659c6730cca 0x9fa65ac4a10212 0x22c213fc2f505e2 0x86a65bc80b0bca) (w 0x32e615a8269046a 0x4c11a885f05cd 0x2c64682b51956 0x15436f877c90bf))) (q (q (w 0x2dd42d8870107be 0xd5a3becb530506 0xa0a1abc35f0cd2 0xd42099c3570266) (w 0x187400b435f81ea 0x1b541724669991a 0x32ac1c381710cd2 0xb9a334c011056a)) (q (w 0xad465582350c3e 0x5c45fa46698cd2 0x19a4008800b015e 0x31141d180ae991b) (w 0x32ee559893e9957 0x214265ec5d9103d 0x53c3924cbf8712 0x27cc49885f10c9a)))) (q (q (q (w 0x3ea660cbfd06ea 0x1b041e681f103ee 0xd4444b8aa5113e 0x2b1e19e8ac69987) (w 0x92c60b87871135 0x1f3c09288091076 0x2ac661837706d2 0x330e3068cc10d26)) (q (w 0x330c662c5d3114d 0x86416a8cbf10ca 0xb0c009800b042e 0x11142418851058a) (w 0x1fb2161c47f015a 0x110c222843b03d2 0xe140cd87ec858b 0x147c22184450876))) (q (q (w 0x330e268889a997f 0x1d64663c2f51965 0xf64296859f0b62 0x1ab4500850f112e) (w 0x179433f868d0d4e 0x229c63b85eb110e 0x332661488aa8a1f 0x9b463b864d0a1e)) (q (w 0x229c30680ad04ea 0x188416182b51076 0x225a287c4450876 0x33363468ccb954a) (w 0x134c2778c25110d 0x4243e74ccf912e 0x163c26481eb1136 0x3f423f847d0902))))) (q (q (q (q (w 0x5d407c876c99a3 0xd5a669c19b033e 0x1fb4669858b19a2 0x111421d8ccd113e) (w 0x1a34353851f0886 0x28b44558c770482 0x17b4241847d0cbe 0xb5416d850f1012)) (q (w 0x111421d8621056a 0x20ec45382c30c1a 0x120c23f85c88a1f 0x39443e876c945b) (w 0x14246088073189e 0x16341ec84ef03d6 0x227c44b83e719a6 0x11f421d8ccb0fda))) (q (q (w 0x11fc22180a3088a 0x221c16d82b51146 0x1a3430686a70a3e 0x1ce24083a71156) (w 0x1ca668c39110c9 0x17542f5864d0bda 0xb0c451850f145a 0x111421d88a70c42)) (q (w 0x143e2ec889680e7 0x328266ac5f1110e 0x7ac44d87cf16f2 0xa942c684fd038a) (w 0x8a428f84b3113e 0x2df43538ccb0962 0x225c61b89850b62 0x120421d85f30fda)))) (q (q (q (w 0x11cc221844508fa 0x175445185990b76 0x3354152c8090d1a 0xe9c4558cd11146) (w 0x12c42598aec9943 0x4041ae44b188e6 0x12c43a18cd18682 0x32fc0e282c50f9e)) (q (w 0x1a3431586a708ae 0x2df4114824b0d12 0xffc2e189850b62 0x228c2cc85bb0be6) (w 0xe5c45586890baa 0xb6c66088090496 0x16ec650883b04e6 0xb1630682d90c9a))) (q (q (w 0x219466a82a51991 0x1cc306864d058a 0x1aa162c8a30586 0x1fb20a8c1510056) (w 0x1b0c2c58581033e 0xd440ac837d074e 0xf4c612842502a2 0x10ec2ec85b1110e)) (q (w 0x110c051844508fa 0x176c44b859908fe 0x1fb20a8c8a31012 0x299c0ff84b199a6) (w 0x2ac05184450876 0x160425847438886 0x111421d87430b16 0x309421280690886))))))) (q (q (q (q (q (q (w 0x17642d8888707a6 0x183423f847d0bae 0x54444b88a30b32 0xb6416182b50c1a) (w 0x54616a8a1905b6 0x1b044558ccd113d 0x28640a882c38d7a 0x1cc30682d5058a)) (q (w 0x1fb40f8859280e7 0x10ec353851f02a3 0x110c222847d0902 0x1cc31042c58d1a) (w 0x31da039c4450876 0x120c2e942d58bda 0x261445342d988fe 0x1d0e35483b88963))) (q (q (w 0x208a50cc21d1309 0x10ec3104ca1871a 0x3441ae4cbf888a 0x33360c583869983) (w 0x1094669c5d9110d 0xd4412e828b114e 0xe1c0ba818b0eda 0x11f40408897185e)) (q (w 0x8dc451860d08fe 0x240c083868517 0x28c170828b1282 0x2611b84430156) (w 0x1b0444f8529112d 0x1a4c353838910ca 0xcac306800910a2 0x202465f80730c9a)))) (q (q (q (w 0xa2e263889a8013 0x221c2f6850f114d 0x120c23e865f0be2 0x202430680090656) (w 0x22aa004ccbf1146 0x1a4c3468ad1074e 0x143e22184450876 0xe1c0ba821b0ed9)) (q (w 0x2ff4432838915a2 0x193414b80291282 0x110c05184450876 0xcac10e82e10012) (w 0x1ce0398809197e 0x120c23e8cd50cbd 0x18344c280730656 0x2445182d5114e))) (q (q (w 0x220a004c809197e 0x26ec63b40739526 0x229a428c8a705ab 0x2de40834941945a) (w 0x226c02387cf0272 0x309427e84250a06 0x333c2ec84b3110e 0xf4c665889f112e)) (q (w 0x261461b85b10452 0x2df435389410b32 0x11fc239847d0d1a 0x219445185e50c1a) (w 0x1aec61449418012 0x3096665889f1377 0x19bc28788fb1075 0x229a47dc67b184a))))) (q (q (q (q (w 0x250445588fb13ea 0x2506004860d08fe 0x12c445185e505a9 0xc2c1978823044e) (w 0x183423e84830cbe 0x92c56342d59146 0x250416182d48963 0x227a161c0090c1a)) (q (w 0x120421d8aa502a2 0x147c221844508fa 0xb5639f838e82a3 0x3f466149418ec2) (w 0x225a612c97317fe 0x193434686a702a2 0x193466482c30c1a 0x3f41ab41518586))) (q (q (w 0x221c54f8896997f 0x17544c288a70bd6 0x332633c8cc89987 0x1b340f580e70f9d) (w 0x167c608875b0b26 0x13bc2968525113e 0x1fb444b8ccb07b2 0x22ac34686a70a3e)) (q (w 0x10ec2f588871852 0x110c222847d0902 0x22aa665c5d508e6 0x332c45388fb054a) (w 0x183466182210452 0x228c161864d04ea 0x26004815110ca 0x10ec1c5839115a1)))) (q (q (q (w 0x1ca0a8c443088a 0x1ce23f848109a6 0x11fc240811f09a1 0x22ac5ff889e854b) (w 0xa9444d42c3873a 0x54441142a58586 0x546360865d065e 0x2423e8483054a)) (q (w 0xb0e30b88a2854b 0x11f4004848302a1 0x134c273828a82a3 0x2aaa145c47f0902) (w 0x225c1b488a30c2e 0xfc44ef88a691f7 0x221c338874d0bd6 0x26d431988e50e6a))) (q (q (w 0x2b9c2ea8473163e 0x8f43b646338a52 0x18cc0728351046a 0x143c55286150c1e) (w 0x228c4558b810cf2 0xda447d8823073a 0x120425e8c4f112e 0xa2c0a8889f08fe)) (q (w 0x175443282a50f9e 0xa965ff88aa8517 0x227c145889b073a 0x30920a8c86502a2) (w 0x30a2145c47f0902 0x20ec14588ab0d7a 0x92c16c88a68517 0xb660a8883b0482)))))) (q (q (w 0xa9643283970549 0xa9444d8cbf182d 0x110c21d828b15a2 0x21940a8883b088a) (w 0xa2e30b898482a3 0x33120a8c2d902a1 0x22aa152c2410496 0x228c30b8c29058a)) (w 0x197419788230d82 0x120c0a8889f0d82 0x546432800908fa 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8117405154332609019945),(2,222653386473476),(4,1941711),(6,1053962173398220933),(10,1053962173398220947),(11,1053962173398220963),(12,1008895386771816544),(53,756688309946753156),(54,900803498022609028),(55,900812294115631236),(56,900812294652502148),(57,1008920128266641497),(77,1824000733125787664),(84,139650863153334),(89,4362215433),(127,8707732492637753811089),(131,215425142586392244015402713092),(135,436897548205482015),(142,999917878961758361),(146,819742003801809042),(147,7896035226495579521173),(148,963870386419859607),(149,963870386419851410),(153,31434100668023791245598745),(167,109961968525449),(168,128106996695081),(201,106115087179830),(209,4501271293853754990623),(219,1004400035360940166),(220,117659959255191),(222,1004422576154566802),(238,12349243429),(260,7084369471806633083028),(261,1416237533225195052924974868279543062038036496),(263,4501537034272000925731),(279,140200685371446),(297,1040432681274646678),(310,819750800968704162),(311,1035923583082487970),(312,1035927981531660455),(313,126456052408487),(319,4095645584566042001416),(325,56631627194404),(336,89070979162196),(337,454896001111892003),(338,8781582533063954735143),(340,831925025987217026776547139600),(353,13892427821),(362,224854423322668),(382,77380624464303882124443856),(398,7600927850414807957638),(400,633887566915096821853643268240),(401,927838841360072838),(418,4501537032622934810643),(419,8117346603139205333137),(427,3691298838),(431,101166076895385),(448,436899747295649815),(472,67103500542398235393048750),(473,3320567072149536391172),(474,60755016468759768793817233),(487,887298196832829572),(488,109412279795844),(491,262473817026211141840735059986),(498,126454710050918),(499,13691846853),(500,13423386756),(501,13691822212),(504,179226167279687),(505,179227241021511),(506,179227241136199),(508,14362935495),(509,15436677319),(510,15436792007),(516,98531291680770756681695240),(531,8560262138234951237764),(536,481942341511651369),(539,71333449445299046552133781),(540,1824016129241759820),(542,923326993851793540),(547,986377388634980484),(548,1058434982672908420),(550,128657491853447),(558,12550676639),(560,1153052362061488304),(582,1513254010118275088),(583,1513262256791060496),(591,1008921229187940496),(595,4353868500592994476102),(596,1346637318593495086),(600,572013781484757033),(607,292185285143130409415026720791),(615,8523395679932774949014),(647,13893034107),(663,631417430340982836227918454809),(667,15034196124),(669,9445602261633785397393),(681,12913153249393756520478),(682,12913288357932669026334),(683,12913288357382577635358),(691,1144037465621479582),(692,1144036915530088606),(719,486447590608248900),(721,4095654622005155168305),(722,1148545463832207561),(744,8781690628810659405990),(748,486445391383535689),(764,60147896844955885601366041),(765,14966317174),(766,8523404677778193956936),(768,633902075020948267349203140680),(790,1648386740300103782),(791,1648378493627318318),(792,1648386740300103726),(801,1144045712696983726),(820,927844339186688157),(845,572010484829167641),(846,4501537032622934736915),(853,572024230268092503),(856,8523726942),(857,3837319124235667931153),(866,213857293451268),(867,1751958535203831884),(868,216056316706820),(869,414379000178352148),(870,218255339962372),(871,220454363217924),(872,1806001730732277836),(873,1783468336479453200),(874,927838841628508294),(875,1842015131635269648),(878,3252489),(879,3350793),(880,1751943139087859728),(881,1765453937969971216),(882,14757656497436265562130),(883,1805986334616305680),(884,819744202623696950),(885,3763523139640452431888),(887,3219733),(888,3252501),(891,3252503),(893,3350807),(894,32644834507276465109377092),(895,3219739),(896,32644723786277426981052457),(898,3350811),(902,3318049),(903,549484788231520282),(905,3252517),(907,1076460377775333538),(908,3219773),(910,3252519),(911,468429893160771625),(913,3219755),(914,1153027619828375712),(916,3837107434709732958216),(920,6494042138999314997388),(921,499956736397221924),(922,1769972933713313868),(923,3252551),(927,3350845),(928,89070240825423),(929,864791195691499647),(930,3285357),(931,3252549),(932,574473998380521677947751030866),(933,572024230268117079),(935,69827176415287),(936,3285319),(937,3318087),(939,32947139744651717431099436),(940,4095654622005155168302),(941,1783483732595425356),(942,3837138964855463813125),(943,3318111),(944,1837526928123871308),(948,3318097),(950,113810326306948),(951,8523595831),(952,3837386668332997222408),(956,900808995714924616),(957,774708206148550700),(958,1204381814968662406414967865451280495607480336),(959,727947130590235460932083179554),(960,68009493773190824952250516),(961,1153052360249286801),(962,756693807639068712),(963,47832447107097),(966,1144003375592931454),(967,89070240825444),(970,89070912028804),(971,1035916984536039526),(972,963859390498111574),(974,89070240825428),(976,864780198695960640),(978,12483108922),(980,128107467563177),(984,216057726263300),(996,729666712316706840),(1011,819744202422255670),(1014,128657491853468),(1025,423386199433338905),(1038,65893984305373307922112576),(1050,463041867043928677747883294852),(1061,1053966022695403578),(1064,70125334958125447448436772),(1071,7600900826617349382244),(1081,128657491853396),(1082,8043699253277296517204),(1083,121510733242538),(1084,119687567279481713177509904),(1085,62870636635070970534658181),(1086,71636086715060426458071173),(1087,7416383839136856023180),(1088,117661167190105),(1089,123159665303641),(1125,15034138713),(1126,423386749323370518),(1127,3579060208551909056537),(1128,64877830266918),(1129,495453140528062505),(1130,3726656682439264059465),(1131,7379535349597952688186),(1132,8523224525002375504008),(1133,8301962670360853979270),(1134,8707705472689860993164),(1135,1058448727910678691),(1136,23575861470594267242283024),(1137,224852409729028),(1138,32039854985043495507607556),(1139,100616455266454),(1140,5682263788269416669234),(1141,193135270371347694958948777988),(1142,94569275629715),(1143,3984965149814423920681),(1144,486445391383207977),(1145,8707655931444088512657),(1146,9445746397716004733073),(1147,71335257271255916770336908),(1148,887257510808535060),(1150,486442091976237076),(1151,14832058476),(1152,126457260343401),(1153,8301962670360853946502),(1154,109961431654472),(1155,109964048269357),(1156,12348334101),(1157,122604070322294),(1158,122060556427423),(1159,4685909894469522219040),(1160,100065961246871),(1161,84672328654871),(1162,7896035226495579521170),(1163,262472306053458114634320543774),(1164,32039854985043496313012240),(1165,9445804950007913652393),(1166,101715093749800),(1167,8560158546095726968968),(1168,68009493813736415738118280),(1169,837758600931737658),(1170,69826908110899),(1171,95668115996756),(1172,8560302678878136615048),(1173,92919806328876),(1174,8560050449808729776264),(1175,97318120980524),(1176,869289847181066376),(1177,3320801259330159706135),(1178,3726638667490998689812),(1179,47834460618772),(1180,1044953874698936456),(1181,7600887321315891134608),(1182,113261577248902),(1183,927847638660939910),(1184,32039854985043497521201196),(1185,56631627382820),(1186,828762948092846230),(1187,864747757867892772),(1188,1044941228033253512),(1189,1044936280230928520),(1190,7600900820019675529350),(1191,8560118008751278309512),(1192,8707705472689861066915),(1193,8560118009301034098824),(1194,1148531167630327942),(1195,50583374045204),(1196,572024230804987991),(1197,68009493651589786521206920),(1198,102815948365978),(1199,436897548071370772),(1200,7563957798874499023005),(1201,12885590075),(1202,1148531167227674758),(1203,7416419876731041923208),(1204,123156845822017),(1205,68009493737162027396333704),(1206,842259452048605331),(1207,1040453574143320214),(1208,927844339857621126),(1209,69822948237334),(1210,725165861937872960),(1211,62266579616690819971522694),(1212,8523595827),(1213,51682885672982),(1214,139653010940059),(1215,499958389490360388),(1216,123159195484249),(1217,25993897523213369436422148),(1218,59380540940324),(1219,1076457628526428294),(1220,633902377658438747448021467270),(1221,927847637989965958),(1222,129208187412678),(1223,55614572667422756058103893),(1224,77380661222661497512263814),(1225,8560302678878136598664),(1226,121506639339669),(1227,3800358072196287201288),(1228,3800484172986323378212),(1229,56628540227625),(1230,968375087236694169),(1231,554002134774620196),(1232,328785314464317460),(1233,119859250946199),(1234,819743653069250706),(1235,8707786537483153735837),(1236,6161744002556537618502),(1237,6161744002556537643078),(1238,17047535735),(1239,8117436673482216865932),(1240,3136275277845557878804),(1241,3726656682439263985684),(1242,3726679202636424093716),(1243,31435797948646748888268820),(1244,3579051192003785310228),(1245,17114603727),(1246,29319956425911907836411924),(1247,972895730301067417),(1248,382836206641291283),(1249,414379550068875332),(1250,17047142519),(1251,968375087236694163),(1252,127558851551271),(1253,1472735358306861132),(1254,9445795942808457650352),(1255,4353927054535982620742),(1256,76773283538110211515326565),(1257,3247018800379179769876),(1258,1153051260939010159),(1259,35667149065325185036001318),(1260,47832447205401),(1261,963870936913961112),(1262,752158315597078536),(1264,118210788769887),(1265,101167351906343),(1266,193135270555792614949463916548),(1267,553993337607725076),(1268,1071984270166909129),(1269,436897548071485460),(1270,31133492715770148257153028),(1271,999917328266346633),(1272,31435650374687562276347921),(1273,106114214822036),(1274,140203303690438),(1275,3246874668697624141832),(1276,5571448183400665071686),(1277,70125113957525223174881433),(1278,3247018800378709966856),(1279,8117346601489669456017),(1280,8523792478),(1281,7248511027),(1282,140203236335782),(1283,905324691513983121),(1284,15503581353),(1285,8117409653533988520083),(1286,131403183644834),(1287,118761684983831),(1288,837765198806908986),(1289,15772418269),(1290,4353827965997123420182),(1291,553993337607725124),(1292,90716957892709),(1293,62870636635070971071570060),(1294,65289927187904618030112904),(1295,999917878961954969),(1296,1148531166959239302),(1297,7600927850414539522182),(1298,109962438172777),(1299,633895425966095133300089233584),(1300,1053966022695256104),(1301,130857454854279),(1302,15571149007),(1303,927847638392504454),(1304,8560284664479895593158),(1305,995415928669397190),(1306,77378853383190529407377545),(1307,131400163344502),(1308,76774390473361221768429626),(1309,55617339931263982684496008),(1310,1144020420506140730),(1311,7969822190145161576469),(1312,999917878961709203),(1313,3837377677628765667349),(1314,38387305919409498479984711),(1315,8523710556),(1316,87421510385811),(1317,3691397142),(1318,128654404575399),(1319,50583374045252),(1320,9408852900770680676486),(1321,141302077005980),(1322,9445881510651823202480),(1323,3173164278886158188548),(1324,1013416031379914912),(1325,1013416031379890336),(1326,6383294111765882896529),(1327,9371954913421210411066),(1328,14362787959),(1329,15034196175),(1330,123159195091033),(1331,130307162087642),(1332,69826908004439),(1333,123155503587413),(1334,257522661147534504764931063812),(1335,1044962120431427623),(1336,15905800284),(1337,139650460467345),(1338,7600927855912634654854),(1339,127558851878951),(1340,29017097651082266016989200),(1341,23576414872910430543740944),(1342,29620711947609596695445539),(1343,123158724812885),(1344,9408902454662783312048),(1345,257522056942901639629253148693),(1346,38387305910397901178519568),(1347,10256772556582583205911),(1348,6899802946929463296140),(1349,9445804952208077758609),(1350,1153052361323290800),(1351,8781713156156256133296),(1352,65289410679062857581273236),(1353,8191327264457341984921),(1354,995408229403304106),(1355,117657945448533),(1356,6899875012220552437900),(1357,8302034753246343725209),(1358,486445941139071012),(1359,3984965149813551734820),(1360,3984951630217771032612),(1361,31435797948646749693878342),(1362,67077457846357),(1363,8818075149170713051174),(1364,1058442681066487971),(1366,3837386668332527419400),(1367,31435797948646749224091656),(1368,7379535349597885603898),(1369,9445602261633785372817),(1370,53330676416537),(1371,141300197458016),(1372,1148547663124029610),(1373,25088088696799575236804612),(1374,26598175997108993214586900),(1375,4353927054535982620710),(1376,554626153516774707917492453380),(1377,6494033130150792765585),(1378,123156577460320),(1379,69822948237350),(1380,3837170490052855488520),(1381,3394597273063909392389),(1382,292177425354199280776185511940),(1383,8560118005452542083217),(1384,1053962173263855674),(1385,314460346208932596312183013380),(1386,1053962173263740972),(1387,30529029805962833669799940),(1388,33549388792942766262992900),(1389,999917878961684551),(1390,30528623955072464741277704),(1391,33551602663459632055566352),(1392,56628808704041),(1393,6789163018732611969033),(1394,1053962173263904832),(1395,414379549934166035),(1396,923333042709495965),(1397,3837107435809445978117),(1398,14623090117770467913338498048474644484),(1399,3579064689608527872017),(1400,38387305919409498479771664),(1401,698235057715132394369278263314),(1402,38387933023129164310626320),(1403,31435797948646749223813140),(1404,30528623955072462795079700),(1405,4353895527687310065702),(1406,463926291654434857),(1407,30830486416546751565774864),(1408,69827176439895),(1409,463926292661215268),(1410,69825498636347),(1411,126455112851618),(1412,1053962173263822902),(1413,1008892082800304153),(1414,31435797948646749693878280),(1415,680091923922452488),(1416,32039854998555396720361488),(1417,572022030170775590),(1418,633887566915096829551097151622),(1419,52292240511490192059736196),(1420,71939646596709328875757604),(1421,120960977158239),(1422,1157531219388579990),(1423,436899197540278292),(1424,9445660813377683062918),(1425,1053962173263708200),(1426,101166680801413),(1427,4353854988144777797702),(1428,531457195313979417),(1429,973051399502263973480839151634),(1430,89070979162191),(1431,572024230804987935),(1432,572022030372134943),(1433,2474746156930573076588095393259541),(1434,69827176611919),(1435,3505034512886631948292),(1436,572024230804463647),(1437,7969961822626277163157),(1438,572022027821768727),(1439,140203236311206),(1440,572010485097603098),(1441,427891998285537300),(1442,3505277726508231893012),(1443,35736879570961),(1444,38387748600715076633305108),(1445,14462679751585358856222),(1446,797194311400996900),(1447,866587045224714681586307809300),(1448,887268507200036962),(1449,7248568412),(1450,31435871735624144043712520),(1451,396363501956341780),(1452,10256632915856673923093),(1453,4021804587618616844308),(1454,53332220174368),(1455,1360506088001651258648640794274103314287312900),(1456,3246811622151467204613),(1457,396363501889232916),(1458,831925026245498467605738160144),(1459,3579082731499056005151),(1460,4353900032386247475235),(1461,3579091738698311180320),(1462,3837251552646923583513),(1463,4501505512371600637978),(1464,31434469602905265302347797),(1465,89070979162136),(1466,468400752277372933),(1467,584378428746855199988344184989),(1468,3246919713490326421521),(1469,837758601670074426),(1470,486445941138989091),(1471,533583854794051463074821556128477234724868),(1472,31435797948646747076239365),(1473,586839800165919965958496338060),(1474,9445746397716005068960),(1475,3837125451857222836232),(1476,8707921645472109142180),(1477,1071986469458272429),(1478,56221544649715656311455884),(1479,71334740861516989100040349),(1480,468400752277348360),(1481,59243748473242993550229637),(1482,3837377657284981891077),(1483,53332153114644),(1484,995343901865426964),(1485,486445941139406916),(1486,807172572763133262769930436646),(1487,7600927853712537526406),(1488,982955825293259964260374749202),(1489,554002134774620228),(1490,32040113316027771239383056),(1491,17614096578917603579824665605880037380),(1492,33551602663468981058895918),(1493,14499672296930857369604),(1494,32040223973968166032490512),(1495,1769961385082691605),(1496,3800421139085892444185),(1497,2211032737889676698726549285912580),(1498,53332488683599),(1499,94568000413740),(1500,4353827965996116631574),(1501,193135270740314107678650736649),(1502,31435318297265438485454873),(1503,123156175167584),(1504,436900846605959193),(1505,436900846606229529),(1506,109957136154649),(1507,3837170491702525632520),(1508,3579064697305511960584),(1509,62266800977619704486142086),(1510,4381532824272802590414346522083366),(1511,414381199403425860),(1512,2393542227302386215730607370190868),(1513,311992929939422362203222278174),(1514,69826908004443),(1515,9445804952208547356841),(1516,14905257468874591666192),(1517,35667112131297494145056841),(1518,549471593823551514),(1519,140754603008159),(1520,140203706294494),(1521,140203706294487),(1522,31435797948646747076198405),(1523,6789068411250573877316),(1524,2576128491667399616553449010085904),(1525,1071984270166646947),(1526,7600927848764735201414),(1527,1071983718397567139),(1528,47152018080079915230937104),(1529,140754603040990),(1530,51989713908682455394680964),(1531,8523792494),(1532,129208187412646),(1533,16040058998),(1534,1044941227764793508),(1535,8523620439),(1536,531457195314110505),(1537,129208120172745),(1538,4353900032388126613551),(1539,4685771470806939131887411260358790),(1540,7969822189595405746312),(1541,65288746528717261757423752),(1542,77077544324046700810731654),(1543,7600927853713611366534),(1544,32644834507274265884655636),(1545,486439343197167636),(1546,42373889006630359676255567456345555030),(1547,14430101654),(1548,11745394851),(1549,13691822217),(1550,1040432681274597526),(1551,129208120033446),(1552,1071983719471456422),(1553,70125113957525223174865041),(1555,7896071203610115440665),(1556,17181958351),(1557,970583378695953346030840692752),(1558,120409074008211),(1559,15906414724),(1560,89070442152036),(1561,1144007225158811774),(1562,9445777915215808602288),(1563,69827176489007),(1564,70124486732196270763475077),(1565,12349530247),(1566,633902376736042987621539094662),(1567,10872856676),(1568,9371954913971772022934),(1569,118210788843670),(1570,101167352037535),(1571,4686004472810476068934),(1572,4353895527688249614374),(1573,8117409651884117090444),(1574,3579082729848782200849),(1575,999917328065290387),(1576,1071984270166532259),(1577,77378853383189980255592582),(1578,1049460773398061206),(1579,3726638666391285735444),(1580,70125113998062017867710609),(1581,8633945524040033935514),(1582,1144042962843959422),(1583,9371846778646071795783),(1584,129205167038618),(1585,7969822186296669437973),(1586,1144036915731415198),(1587,1144019870683586718),(1588,1035923583283822759),(1589,8560302670631463493768),(1590,5152276789468475225108085965226110),(1591,4787195889158277701776605744422962),(1592,628911625031406149845175746576),(1593,927847638392529040),(1594,572010484896292934),(1595,127558852665510),(1596,58336906516562834594365585),(1597,999920078253678749),(1598,129208119943341),(1599,572013783833567273),(1600,628931575259332240216985731235),(1601,463926293533401129),(1602,212949262803023434589264822288),(1603,10256777044239291965461),(1604,8302025727902194278547),(1605,14832099436),(1606,510087819887844769534009573520),(1607,6899875013320668119180),(1608,3984965149813551734804),(1609,486444290798067732),(1610,8707921645472109142156),(1611,66498447125092136012382340),(1612,633897239908253892453684551824),(1613,129205166956698),(1614,1652863947285708816),(1615,576947766344208384896357548176),(1616,13892943937),(1617,549494686386659373),(1618,3246811622151467221009),(1619,3579064689608527888401),(1620,628935806536585369069196394630),(1621,62266579621199917761036422),(1622,53199119402182096639008866),(1623,792729753295814796),(1624,7969961783589587566615),(1625,6644228134),(1626,35666558697448435058401305),(1627,11275149396),(1628,1040434330542121123),(1629,633887566915110340899466616966),(1630,60452637147138206204600364),(1631,10133889062),(1632,4353679326865300561939),(1635,61029539569711),(1636,17181565047),(1638,842266599343956109),(1640,531454995149824019),(1641,7637852825821769408597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2286179,get4 s2286179 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2286179 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb16072821d13e5 0x14a41ec89b51286 0x18ce11b89f285b3 0x1db441a823105c5) (w 0x23ee3d780ab0146 0x277e11c803105d1 0x202443282d9112d 0x221c32e86c1113e)) (q (w 0x17c419a88a3114e 0x21940a888090bda 0x546004847d0906 0x16bc141840700a9) (w 0x1cdc36e83f50452 0x1d6c61b873305ea 0x291c30a860f15e2 0x1ab42a0856f0ae2))) (q (q (w 0x11cc0e88a011602 0xc2c1e0868d0cf2 0xb640e983c085b3 0xe34411832b1012) (w 0xb662ea88a30616 0x20ec555c24b06ad 0x1cc07e88a71012 0x299426485eb0be2)) (q (w 0xb6426989811106 0x120c35486c30cba 0x2423f847d0902 0x1ce2b58151077a) (w 0x7fa16cc6551851 0x5d41a8819906f2 0x14a44da88fb01ca 0xba444b8a630102)))) (q (q (q (w 0x208c56887ed046e 0x228c443838d0712 0x28c222843b0be2 0xef400484430156) (w 0x23ee45582d90ad6 0x38c0cc814506f9 0x20d4078817506a2 0x28c17482e30102)) (q (w 0xe1a4c0c7af0156 0x5d46258a6585ae 0x8d411e876d01e2 0xe9c53189819302) (w 0xe244118ad10fda 0x110c222843b071a 0x22ac16c88fb077a 0x544004856b00e6))) (q (q (w 0x332435d88aa80e7 0x333417342d98cf2 0x3e441a876d046a 0x1ebc05580a301e2) (w 0x65c2c4819c91f7 0xb4e16982d70cba 0x8d43b68175070e 0x120c47d8351047a)) (q (w 0xb4a47dc00908fa 0xb4e004847d0906 0xe1a1b1c36301c5 0x8d43b6817505a6) (w 0x5d41b142d3847a 0x71418583c086c7 0x20d4040819705d2 0x1ebc05580a3070e))))) (q (q (q (q (w 0xb9c040876c94c7 0x298c1b083850436 0x23ec00482d306c6 0x6540c8859285a7) (w 0x20d417182e70caa 0xb4c1a480f101f2 0x208c56887ed11f6 0x120421d838d0712)) (q (w 0x2ac051844508fa 0x54400487af0886 0x2462169c073113e 0x22045aa476d8172) (w 0x17c41bc84bd110e 0x2d43bb88090aa6 0x24643688315017a 0x1ab42fb82f10b46))) (q (q (w 0x197435d88ab0d5e 0x11cc23e84830616 0x227c16c85d50012 0xde43b888088f5f) (w 0x246405981cd0f9e 0x1dc61e084730eb2 0x24417a878703ad 0x1c1c3bb85530ee2)) (q (w 0x1ab42fb86c70da2 0x1c1e1e084730d5e 0x1c1c3b8c9bb1155 0x23ec16c85d50f5e) (w 0x110c21d8ad10fda 0x1dc2383c89f088a 0x1cac18b47af9672 0x168c1ab86c70496)))) (q (q (q (w 0x1abc35681ad0bee 0xc2c32e86bb1156 0x25404787af0782 0x11cc23e84830e0e) (w 0x227c16382d90012 0x13ec46a8896811f 0xde445188870f9e 0xa941ab47078be2)) (q (w 0x120c27f84c901fa 0x1dc2152c47f0902 0xdf4152889b0a96 0xef428887071012) (w 0x28043b842a59076 0x2b443f688fb054a 0x54416c82d30712 0x227c22284430876))) (q (q (w 0x185404742a580e6 0xe2445186a7054a 0x54403982d31076 0x7ac32a8592811f) (w 0x11f4240837d1302 0x229a152c8fb0012 0xa942f685f119a6 0x2b4445183bd112e)) (q (w 0x1114221843b0712 0xb4c3f686a50a3e 0x10ec0a88073113e 0x1dc2152c4450886) (w 0x208c152808f0d1a 0x544039889f071a 0x134c263888280e7 0x54628f8198811f)))))) (q (q (q (q (q (w 0x1b0c1c483a715a1 0x185c411832f10ca 0x10ec4518897154a 0x143c44f8443088a) (w 0xb4e08b8366854b 0x229c2d7824b0ef9 0x225c2e48529149e 0x179423f84730906)) (q (w 0x2664428450f9146 0x53426345118bca 0x143c1a8889b182e 0x3d44518511043a) (w 0x10ec1e081d30fda 0x11fc22184450902 0xcac404812d0616 0x1204047832f10ca))) (q (q (w 0xa9441d889f08fe 0x11f4241865b0cae 0x2a92047c0730012 0x208c44f88970586) (w 0x219435e88ab0d1a 0x195c04782a59942 0x120c23e800900e6 0x196c1958ca0811f)) (q (w 0xb0e241847d0012 0x2b443f6836d11f5 0x110c222843b0712 0x14462e488a68a1f) (w 0x196c056850f0675 0x195c36088650146 0xee4241847d0012 0x1b0435d88650586)))) (q (q (q (w 0x195c05680ab011e 0x120c23e800900e6 0x102c1ec88a2811f 0x90463b88a707de) (w 0x2ae02985e90506 0x2612056c6cf0dc9 0x2b9c09c86a504ee 0x91c05680d301ae)) (q (w 0x109406988f881af 0xa0c1108047015a 0x166433b80d704fa 0x11fc23e85df172a) (w 0x2ac44388a30a22 0xc2c23f84830942 0x202435d88ab0d1a 0x21941c482d90656))) (q (q (w 0x1b8a055c3530d82 0x7344808b91175e 0x14c4d0813b1672 0x3f426384fd110e) (w 0x28b44538c37182e 0x11cc24080ab1136 0x22ac346830b08fe 0x196c19588090d76)) (q (w 0x195c360886505b2 0x225c241847d0012 0x2b443f688fb06fa 0x110c222843b0712) (w 0x1b04432808f0f9e 0x1cc32d832b0cae 0x2ae004847d0906 0x24e4210802f00d5))))) (q (q (q (q (w 0x2ac26984fb110e 0x196c23f80a30656 0x2423e848300e6 0x2194650808f0f9e) (w 0x2403986570d82 0x2192017c48308fa 0x1f3c185832f156a 0x196c01782a5113e)) (q (w 0x11f400480730cae 0x9b2004c08f0906 0x1674109402f8432 0x23e36e805480e7) (w 0x28e0cb802900dd 0x2ae07c80810339 0x8b2056c06d0525 0x1d5206bc0050e2a))) (q (q (w 0x1cdc1f842a591c6 0x15d422985768587 0x10ee13c813a85b3 0x31ea221c3ed0815) (w 0xdc0cf44458a62 0x114e04382e1152a 0x60a239c97d0995 0x11f60cb819f0a32)) (q (w 0x6d417082b10771 0x120600488da88ff 0x24fa057c009015d 0x244b844838012) (w 0x1446004894c8a1f 0x25da32ac0091205 0x244c546e58012 0x1c56004893a8e0f)))) (q (q (q (w 0x28e236ac0090da9 0x2419047718012 0x1df60048a508643 0x25923d7c00912a9) (w 0x2451047cf8012 0x208e004893c9013 0x5a41dc009145d 0x2453a40178012)) (q (w 0xc76004831c90a3 0x3200ac0090029 0x2458a400d8012 0x22060048b2090cb) (w 0x2dda441c0091795 0x2419148878012 0x225e0048bec8647 0x262244dc009180d))) (q (q (w 0x245cf489f8012 0x229e0048c529147 0x3032455c00918e5 0x2460a48db8012) (w 0x23ee0048c0e91f3 0x32a2481c0091321 0x2461e49398012 0x24f60048a229277)) (q (w 0x217a49fc0091469 0x24334485f8012 0x25360048c8c8cd3 0x32ea4aac0091955) (w 0x18ec2e540098012 0x25c610a826c92cb 0x13324bbc3fb098d 0x1de24c0c041008a))))))) (q (q (q (q (q (q (w 0x17ac2d24989802e 0x262e2f589f48b4b 0x195a4c8c0fd0275 0x24524ddc63b0bd6) (w 0x18ec5f1491584d2 0x288624b89ba93eb 0x4e2511c5eb0b91 0x343cb4a2d81ca)) (q (w 0x15ca517c015002e 0x17944474a35891a 0x5c00c4a398bd2 0x1e62528c015001a) (w 0x298e0068015002e 0x7fa53ac4fd0b29 0x6640ce81b30182 0x2c562f689648367))) (q (q (w 0x22ea590c1930fc1 0x174a5aac67b0cfa 0x1ea42e54b778c82 0x13cc5e247a98ba6) (w 0x2e561b982529723 0x2ba5cfc1e702c9 0x1945cf4bc580ca 0x22b426e8888973f)) (q (w 0x1354274888a89bb 0xfec4df44dd89ba 0x2fb605081fc9797 0xed619881e70769) (w 0x23e2603c32311b1 0x5c3c748f9801a 0x2ba606c00d002a 0x543e44c0f83ce)))) (q (q (q (w 0x2f5e2f68bd6982b 0x305e0f981e1015d 0x1032612c4650a69 0xed42874c298dd6) (w 0x2e5608f8b94987b 0x572629c399182d 0x14cc5314c7383ce 0x5c60a4c778a62)) (q (w 0x1f40cf4c15801a 0x32860318c06991b 0x320248ac0131229 0x32a61b582630466) (w 0x11ce091847301c5 0x32ae11a823d0f19 0x8741428311105e 0x38c4be8c4e9977))) (q (q (w 0x79c38a4cc38246 0x25b2664c157198b 0x51c6624ccb822e 0x333661d850e828f) (w 0x333e622814b180d 0x334e13185ed0b9d 0x56c66ac02d00dd 0x28a66bc09f036a)) (q (w 0x28e1db809f0376 0x2ccc362c6c50dd9 0x72c2ba46ed81d6 0xf6e1ed84b499b3) (w 0x336e1ec8a831369 0x13425a6c2411699 0x159c2684cdd87a2 0xf0266fc3d1088e))))) (q (q (q (q (w 0x338e2b88ce18b46 0xd9c0ad826b0145 0x3396040879c8147 0x1b32673c31104f9) (w 0x11444e54ce98442 0x15cc34a869707e6 0x15145808c75149e 0x3c00387989397)) (q (w 0x33ae33483b50a1e 0x2c9a57fc47715fd 0x148439a4ced8a8a 0x334a677c57505b2) (w 0x188c6104cd387f2 0x47c678c50517ee 0x15465d4cf391ce 0x2bc2e780b10baa))) (q (q (w 0x30ec09683a306a2 0x45c1b68c4501ea 0xe2442e4cf591ce 0x1d5436f8cf519ef) (w 0xfb452783f3004a 0x285429483ff13d6 0x22f445a85050942 0x16ec2698cf3102a)) (q (w 0x33ce473811f01fa 0x47c6798cf11185 0x111c29a4cf191ce 0x2fc02c819f087a) (w 0x56c61d850f1996 0x33ce1b6814701ea 0x47c28080a38146 0x9a41b6814701ea)))) (q (q (q (w 0x8f44134cf599e2 0x33ca67cc799071a 0x297a679c26906ca 0x33cc67dca010712) (w 0x20ba679ccf119ea 0x231c11e85e519ce 0xd44665821d0f1a 0x205467b80f506da)) (q (w 0x33c4134824119e6 0x6411e896899cf 0x3d41b683511996 0x33ce1c4885699e3) (w 0x47c2808c1d0145 0x28e1b6814701ea 0x141425085eb0e91 0x151434684d310ce))) (q (q (w 0x21c4051886b10d2 0x3dc3ca40a399ce 0x3dc66f474981de 0x14a466d4cdf81de) (w 0x28e43f787e90fea 0x337c1a8821d0fba 0xdb408f8c3b074a 0x1d2466b835099bf)) (q (w 0xdb408f8cdf076e 0x140405184d30fe6 0x239c135836d183a 0x14a44e54cdf823e) (w 0x14141ff87ef0fe2 0x16ec5fb847b09a6 0x25ea66fc0a319be 0x1fbc3f88ce78a8a)))))) (q (q (q (q (q (w 0x28c66f87f899eb 0x1e82051c0a30fe6 0x1ea266fc0ef01ee 0x333c4734cfd8612) (w 0xdb461d80a304c6 0x333e36a82e48147 0x33fe23e81bb032d 0x5a680c6d505d1)) (q (w 0x29740574d0380fa 0x2f1252ec00f02ea 0xc545884bc5807e 0x34161e082d90aee) (w 0x1b9c5ab86f916b1 0x2bd60e581d315ea 0x341418783ef0eb1 0x2bd423b83c105b2))) (q (q (w 0x1ac434a86970c56 0x11dc25085451602 0x2bd6673882685b3 0x2d5e13282af0435) (w 0x2802682c1db032d 0x1404683c3fb13c2 0x342e4f086ae9a13 0x182a686cbff10d1)) (q (w 0x2c1c1b34d0f8572 0x70c1c383b69a23 0xc1463484d112fa 0x47c28088e707f6) (w 0x332c67c835092fb 0x1fc441380f50cd2 0xe241c68a0114be 0x2ffc1b680a312fa)))) (q (q (q (w 0x25f6051897c94bf 0x215c3f9866919e1 0x297e52f89690712 0x21a2583cb0711cd) (w 0x21ac346897d12b2 0x332c655495994be 0xe341a8885d105e 0x3943fc836d0712)) (q (w 0x25f445e84a113d6 0x256443888c309a6 0x2ba4acc959116a 0xc140ad80631886) (w 0xdcc61d8367028e 0x27842ba4147823e 0x30dc3128af092fb 0x19b468549e18d5a))) (q (q (w 0x303e0ed8c0e94bf 0x56a621ccc902b5 0x2ba634c06303ce 0x19b43574cab83b6) (w 0x3d40a34cc98982 0x332e0518d08828f 0x3d46214cf18a0a 0x1a41b987f11887)) (q (w 0x25646658a010a8a 0x8ec3cc4ccb99e2 0x33e61a88cf18466 0x342e119823b0f39) (w 0xdcc67c8ce706a2 0x47c08b81431a27 0x50e4ac8ccb01fa 0x332e1b980691885))))) (q (q (q (q (w 0x1e8268ac0f50fc9 0x6268bc2330476 0x31a46554d1981da 0x34660798d189957) (w 0x1fca68dc0f70031 0x34761fd8505028e 0x347e119823b0031 0x256468e8ccb0fe5)) (q (w 0xa72665c1430146 0x141468ec5f10646 0x45c08d814b1a3e 0x50c3da8ccb023e) (w 0xeda0a1c95906e6 0x1fe20a5c1b517da 0x51e28083fb028e 0x2ba5f6c3650535))) (q (q (w 0x8c4149831b0652 0x1fe41b98c429997 0x28c0a3850500d2 0x3472621c9590286) (w 0x310c08b811b1866 0x51c28280690f76 0x25640a183730146 0x50e2a08b6a8147)) (q (w 0x31ca0a3c4850af1 0xe941d180af178a 0x25665e584cd008a 0x25625e5c0bd0aed) (w 0x28c3f28d0d023e 0x31438a49598b76 0x47c621c16102be 0x344408b879898e7)))) (q (q (q (w 0xd44413823d046a 0x31cc2dd8a69071a 0x34865ff88ac9a3b 0x3476051836d1a39) (w 0x177c2e2867113d5 0x79c3f787dd09d6 0xe940578bc502c6 0xfb41fd824104ca)) (q (w 0x133461d83671a22 0x1fc2688c5bb023e 0x28c68880f514d2 0x344668e80e506da) (w 0x58c691c1c313dd 0xf44132814b076e 0x3bc07a80f711ce 0x28c08f84cd07f6))) (q (q (w 0xe24429414b8b76 0x34440a58cfa9a4b 0x320a0a5c36d1a3a 0x52c4ac4c838b32) (w 0x71467786f492b3 0x18941a2815f0222 0x25ec3a585bd01fa 0x4b42758b3119da)) (q (w 0x21a443385450d32 0xd4c4ac884918e6 0x52c431836d0146 0x31ca088c14b1a2a) (w 0x2c4542414b86da 0x185430786af015e 0xe9445f83a3130a 0xd4410e868d0f6a)))))))) (q (q (q (q (q (q (q (w 0x33cc1b6868d186e 0x1fca2dec14b116e 0x21ac2de874b81ea 0x3412088c0a30222) (w 0x33ac41345bd82e2 0x179466d838d1116 0x232c10e88b90a52 0xdb43f88351115a)) (q (w 0x28c1b68c7317fe 0xdb46398cfa92b3 0x20324acc9590146 0xdb46398ceb94d2) (w 0xf424acc0a312b2 0x33be08f84cd183a 0x33d407e8c1d0e91 0x3d407b87f719de))) (q (q (w 0x444051836d01de 0x287c434411192b2 0x1abc29e85450e93 0x44608880a30d1a) (w 0x3bc4acc0f707a1 0x31cc2668c1d143f 0x57a677c36d023e 0x8d400c8117198a)) (q (w 0xe344148351047a 0x21ac3f9836d01ea 0x239a088c0a30222 0xfbc6644cc58482) (w 0x45c07681609993 0x251407983d099eb 0xdcc08f8c73137e 0x311e1f78c469a0b)))) (q (q (q (w 0x3412688c03f02c1 0x34161b98c7301da 0x31141848ca1015d 0x30ec5ca82630f52) (w 0x311c44747a986e6 0x33e25cac4dd1172 0x1fc41b980f519ea 0x33e607e8d129943)) (q (w 0xdcc07a8cf502c2 0x8745818d0a99eb 0x312468ac2410526 0x30240b08323022e) (w 0x9044eb4d1d86e6 0xc8c68a49d791ce 0x3bc4eb811b1892 0x33d43f483731a3a))) (q (q (w 0x275e2ea8b951942 0x25ec49b80fd18c5 0x22cc448854507b2 0xdcc4eb88c51176) (w 0x46c38a8c0a93af 0x2e561b98323066e 0x302e077811702c1 0x33c43cb8c470ef1)) (q (w 0x2e5414e89530476 0x13741b98c0b13ae 0xdcc1fd89bf1876 0x346a4ebc0a30222) (w 0x285407e8161128a 0x223445b88cb07de 0x26fc4eb88c1115e 0x28c08883731816))))) (q (q (q (q (w 0x25144ac49d787f6 0xdcc08f8c73137e 0x109c11d829c92b3 0xff41b985f1172a) (w 0xdcc6058c3b12b2 0x25664eb80a30222 0x98c61d8c45180d 0x2566088837312b2)) (q (w 0x251407e81411a25 0x50602e83730f32 0x1de44828cf91289 0x151426e83731992) (w 0x2554582885a89bb 0xdcc26e879704b6 0x18c02e803f0282 0xfbc557414180d2))) (q (q (w 0x22dc45f88cb0bae 0x50446088af111a 0x1a41fd89bf008e 0x506051811112b2) (w 0x3bc08b871502bd 0x18c1b980a30282 0x2ba0a0c11112b2 0x33bc1318c4519fa)) (q (w 0x256401f80630282 0x44608883730146 0x50624284231125 0x714262857907de) (w 0x13760b0816501fa 0x32ec14081171989 0x3d41b68351043a 0xf4c26e8047120b)))) (q (q (q (w 0xff429484a1149e 0x13ac07a8c73117a 0x23242ef836d1186 0x50226ec7f9102a) (w 0x13142bc83ed0802 0x5840b280fd038a 0x1794463414187a6 0x50402387f9120a)) (q (w 0x14a44f58a4f01ca 0x137467788bd0942 0x21c4051881506da 0x137608888c309d6) (w 0x293c25b80e50281 0xdcc29484a109d6 0x230c3fc8d05117a 0x50608880a309ba))) (q (q (w 0x1be465582eb0dcd 0x12dc0728b5902be 0x151c07e856d0916 0xfbc2608a15081a) (w 0x11c03488930bba 0x341445e84a10282 0x28c1a9812d1192 0x13741b987bb1152)) (q (w 0x44446184eb0ff2 0x1bd2051c4dd0f52 0x945ac80eb0dde 0x12dc25a81ad01a2) (w 0x12841f784c50982 0x122e20d83fa8283 0x28e08880a31169 0x12d2088cc4101c5)))))) (q (q (q (q (q (w 0xc545ba44dd8a52 0x1be43d885478dce 0x18ac2a481130dea 0x234c1a0897908f6) (w 0x1ea6125899b1556 0x13761ec8a5f09b9 0xffc28283ff1a0d 0x24043d44905829a)) (q (w 0x1ea24acc837100a 0x20fc40687a98bbe 0x256609689590a02 0x2564430850110d1) (w 0x2312482c0a3120a 0x14041fd889109ba 0x134c48288bb1166 0xb6441e44dd829a))) (q (q (w 0x25e4336899b0986 0xb662a28b0118ea 0xd6467685bf0d61 0xb62482c74f0cde) (w 0x202a4acc4d3025a 0x275e2a287fd120a 0x13744eb80a312b1 0x20024acc0a309a6)) (q (w 0x28c4ac883318fe 0x1d624acc4dd0a8a 0x149c35883590492 0x272c33786950d2e) (w 0x204c45988450e9e 0x14141ff8959114a 0x28c26e84bd0a8a 0xc5437144dd89a6)))) (q (q (q (w 0x1ab439a83c10e66 0x19ac2cd85270ade 0x15041ec85b519b6 0x338c35649598a92) (w 0x291c3078615080e 0x13441f6868d0a52 0x17a4500853d0a82 0x140441b884307b2)) (q (w 0x534269883f107a 0xf6440f4a5f8b76 0x19ac3a74aaf9056 0x207c55789590b6a) (w 0x256651c882b1042 0x12941ad80d1096d 0x21625acc6c90f62 0x2e563c7896d0712))) (q (q (w 0x102c2b8827b0781 0x207c5578959080e 0x13441f6838d1472 0x3092605ca010a7a) (w 0x67c0cb803d0a32 0x217c42c4c258102 0x336a42fcb950712 0x15c42b683c104f6)) (q (w 0x15c61ec84070816 0x21344b686690ef1 0xfb442f85710712 0x3094500853d09a2) (w 0x33725caca391816 0x14f44b68669184a 0xe345008853104a 0x14041a58b950712))))) (q (q (q (q (w 0x5640ab815309a6 0x2f9252fca5f029a 0x1b4c36e8055003a 0xa140e581d30492) (w 0x1b762f283c104fa 0x1ec45cac3e10b69 0x1bdc089835b0ce6 0x1e6436986e3019e)) (q (w 0x280411e82350a92 0xc541878311104e 0x179444c821d0dba 0x1d64175826c8623) (w 0x18542a08c210cd2 0x280431188270c1e 0x2fdc346838d154a 0x141445688b919f6))) (q (q (w 0x2b7a52fc5bb14be 0x1d3c358869508f6 0x13740518a5e95bf 0x302e11e8c2494bf) (w 0x272c3a685270e69 0x11dc1f986950d2e 0x1732293cced1602 0x9041f686230bd6)) (q (w 0x19b41ac84c10d62 0x20f42a2874f0cde 0x272e1ff85bb0a4e 0xd641ad810d11d5) (w 0x28c26989ca9883 0x297c25e850509ba 0xbd438e82549397 0x1674659875b0d5a)))) (q (q (q (w 0x116c290866b0b36 0xf642dc8cdb0b6a 0x129437880ea94bf 0x311e25a875b0046) (w 0x183c30a8541136a 0x28043468529154a 0x20442f18a5f07b2 0x4b42dd88071016)) (q (w 0x28c3fe84dd09a6 0x272c4068501100a 0x149c1ff8504900f 0x272c4058807097a) (w 0x201e26e85bb09a6 0x88411484a511c5 0x336c25a85410ec2 0x2a94500860f0c2a))) (q (q (w 0x21b41ec868d0a52 0x17a443384d310c6 0x18ba4e5c50110c2 0x1ac434a83590492) (w 0x297e2a28b0112f2 0x297a5e5c0b91795 0x33b41f987370f16 0x272c282886907fe)) (q (w 0x201c419880110ce 0x134c05184dd0b76 0x1be42a386c889bb 0x6b431581130dea) (w 0x2aac469833f0682 0x151e125899b18fe 0x25b43348c0b0031 0x21ac1c6882919e6))))))) (q (q (q (q (q (q (w 0x2aac65984be900f 0x12fe12585df18fe 0x173c2e482150e2d 0x17dc1ef8a848e2f) (w 0x16d418a830f0d5a 0x32cc13e866f153a 0x272e1ac897906b2 0x293c52fc45b0b71)) (q (w 0x54c4034c6387be 0x13740a6815902ae 0x1bdc0008112829b 0xe0437186d316b2) (w 0xb642934001989a 0x1b3c37980ea82a7 0x88411484a502b3 0xf6466d89b5096a))) (q (q (w 0x13760da83b885b3 0x210a379c2a507e5 0x20dc2f4852905b2 0x31d629482d8900f) (w 0x15c442f4c7f8f1e 0x46408883ed1402 0x31fc07a8351047a 0xe344ac823d046a)) (q (w 0xd4410e812d1472 0x150439a457181ea 0xc3c615860f0c2a 0x1a345528a01062a) (w 0x15c4442888f0dba 0x3d40968351043a 0x34922b8c12d100e 0x8d43ce811912da)))) (q (q (q (w 0xe344128351047a 0x3d426985050ae2 0x22e418883508ae3 0x134c0968153107e) (w 0x15c428083ff01ea 0xc462a2876e82a7 0x14040a9883d115a 0x4644b641538ae2)) (q (w 0x53405181528ae3 0x17a463a886c82a7 0x21842808d0c900f 0x54c433812d100e) (w 0x275c293415389a6 0x134c1ff8501101a 0x8f43c248079016 0x1fec1a885710cd2))) (q (q (w 0xe241c680f50ffe 0x54c40088070a0a 0x12d20a9c14d0146 0x217e52188078d4a) (w 0x17a41ec8a9f15f2 0x256626988af111a 0x272c46082411841 0x2b1428088b7097e)) (q (w 0xd4445f821d12b2 0x1a34356862301ea 0x210440788af029a 0x5360a9886b0146) (w 0x20320a9c1710331 0x1ab24acc7fd0622 0xb643fa49cb942e 0x14044ebc7e90bd2))))) (q (q (q (q (w 0x1fbc2948a690fe2 0x1f740a684d3025a 0x5360a687f3029a 0x15c257cc24b1891) (w 0x1ccc3ac457181da 0xba408e86d498ff 0x1f9c08ec23d0102 0x205c29e85710cd2)) (q (w 0xe34500860d1062 0x20fc3468aa50712 0x20f43f087a3029a 0x174a41fca690146) (w 0x90433786ad0c46 0xf02534c35706b6 0xf6a650c1c5062a 0x1b8c1ad87b10cea))) (q (q (w 0x30a2000cc4d0002 0x15b41e0831504f2 0x8f43c743db8ade 0x9141ed80008adf) (w 0x29a2000c4790492 0xf6e1fb84cf01fa 0xd5c267c0fd0995 0x152429e84bd0002)) (q (w 0xa0c5ba80548003 0x168c04882490db2 0x1ab430787590d8e 0x1a3455286d98c2a) (w 0x13ac51c8001111e 0x150423c84bd0f52 0x2a942f286d88003 0xffc1ed88c50d1a)))) (q (q (q (w 0x14f423c85410002 0x4b425e87a91402 0x22ca000c83f029a 0x17dc1eb46d98f52) (w 0xd0454e86ad0b6a 0xf5e3378673067e 0x14f41eb84cf06b5 0x32c44b943d78a82)) (q (w 0x51461244cf8d32 0x1e741a884cb0292 0xf5c2b88669043a 0xf6c1c4888910a6) (w 0x28041c6853d104a 0x225436c8cb71162 0x20fc0a6812d0002 0x2e52000c4bd01ea))) (q (q (w 0xfb42e241458452 0x92c55580fd0992 0x4720a4c5990bb6 0x15c43348785000e) (w 0x183429e87ff0ff6 0x2a945008389071a 0x534000880b0d1a 0xbac13685ca8003)) (q (w 0x19a444587590bd6 0x209c16c86150c1e 0x1a342948aa50c46 0x22ec5fb838d0bca) (w 0x15042a287a91172 0x34844658cfb1402 0x441f80a3025a 0x6051800112b2)))))) (q (q (q (q (q (w 0x14f43fb83db13ad 0x2ffc50087f10f52 0x1f743f784eb0a52 0x534096883f0002) (w 0x47611a89508003 0xd621ebc0bd11c1 0x31d443046d9924a 0x21a40a4886f07b6)) (q (w 0x1794500853d0a8a 0x13ac419812d10da 0x16d20a4c8670146 0x92c55f47a995ae) (w 0x20040a68148907f 0x318400a40018002 0x179c16c414982ea 0x254607b8b249197))) (q (q (w 0xf20c0c1bb0301 0xd04475495980be 0x29a61c4881893af 0x283e1ad8a0f1401) (w 0x1d643c984890dad 0xbd42df84898c5e 0x43c26086b10aee 0x19b434a869706b2)) (q (w 0x137c2a2874f0cde 0x6060c0838689bf 0x151e2ef84bf0a8d 0x16d4205827706ad) (w 0x132c33983ed01fa 0x22341ec8a0f098e 0x151c46083db14fe 0x280429e812d113a)))) (q (q (q (w 0xb5c43b853484ef 0xb5e0cb8199010e 0x9b429682eb0eb1 0xf642e98a4f12fe) (w 0x22fc460888d07f2 0x15de45b8623158a 0x25fc1e0852d0b45 0x302c1e981c5149e)) (q (w 0x8f4040805f007a 0x6fc633469581ea 0x640ba80e3070e 0x22bc33485770d2a) (w 0xe344148ac5117e 0x33cc07a88b710d6 0x9dc45b854b0fe6 0x22fc5628a010d5a))) (q (q (w 0x53409685470d1a 0x203c0518841113a 0x600088af10d6 0x110a0a6c31b191d) (w 0x9de14c85cf008e 0x15de23d84790d61 0x3ac17a80251395 0x1bd437c86ef0dce)) (q (w 0x1a562bb80d10226 0x1ab437c82f50dcd 0x1a5425b866d150e 0x241429346958aee) (w 0x2f42bc45278a8a 0x2b7a34bc1d30782 0x1ac40e983ef05ea 0x137c293810f19da))))) (q (q (q (q (w 0x137e27585770a8a 0xf042bc82f107ad 0x149e2a48cd887af 0x12dc25a83e102b1) (w 0xd6a358c675067e 0x2c4a34ac3590d2a 0x1a5226fc54509be 0x336a34ac6970a4e)) (q (w 0x273a377c4eb0bc6 0x15c43bd48778bae 0x8ec119838d14d2 0x24161bc80f506a2) (w 0x24144e5c38d0fbd 0x273e11b835e920b 0x8dc1a84a0f86f2 0x8dc651881a957f))) (q (q (w 0xde407a835110da 0x2c4e072835095bf 0x8dc592c38d102d 0x1f841bc80f506a2) (w 0x19d434a4b959066 0xd4407289eb0a52 0x4b44828379046e 0x209a34ac4bd172a)) (q (w 0x3d41a8838d046e 0x137c3f8890586f2 0x137e2758b950d2a 0x1a563468adf0fc9) (w 0xe1c60c81bb0771 0x137c34a4adf856a 0x209226fc0010146 0x219c3f7838d141e)))) (q (q (q (w 0x25a226fc00109be 0x1fcc1bc80f5157e 0x137c43580010d2b 0x137e3a683f28003) (w 0x2852028c05111d5 0x3dc3c644df89be 0x1a8433b4b9581de 0x2f1a605cb7d0b3a)) (q (w 0x2d6436d86e300aa 0x1a5c0e582290442 0x179427583c10dba 0x5d435888e88dbb) (w 0xac426e46b1819e 0x20423f8c2491d3 0x1ac43c6823d00be 0x19a444986dd0616))) (q (q (w 0x4b43fc82d901ea 0xe2442e84eb0a52 0xe3441788c70bca 0x21c40518847116a) (w 0x28e00088a91186 0xe343fc89cf105d 0x28c40a82d986f2 0x1f42000c00110e2)) (q (w 0x1aba051c4f914d6 0x115c52f447f8a82 0x1b7604087c888af 0xf0252fca5d033e) (w 0x1ab2571c13d15c6 0xcc447943d787ae 0x1b7c3b54b598a1e 0x2d8c202848d00ae))))))))) (q (q (q (q (q (q (q (q (w 0x12ec2bc813d016e 0x1dac51a40b789da 0x1f62202c6d715e2 0xc0c32146df93c2) (w 0x1dae2f38cda8c87 0x1e124f0c7b11599 0x1fec33480f101f2 0xa7c1c14a358fba)) (q (w 0x105c20a865a96c7 0x105666184730a16 0xcfc35682f51581 0x4bc1ad83570cde) (w 0x23da239c0e901ce 0x149c1eb43038606 0x1854399840487af 0x17dc3eb85e50dde))) (q (q (w 0x2a9435686970a4e 0x1efc346852914d6 0x51c32e45278f9a 0x188c2948aa50c1a) (w 0x744276868d0d5a 0x1b0c2938ab50616 0x185435341478002 0x2b0630786a68a4f)) (q (w 0x17a41424bc79232 0x185436f4c2980a6 0x1a5c31187d717ae 0x2a943068a010d5a) (w 0x1f04346852914d6 0x1abc23c83d68dbf 0x744346852907af 0xe3413a86df09da)))) (q (q (q (w 0xd443348b728dbf 0x1b0c36f814697af 0x48c26541478002 0x2d860748b608dbf) (w 0x1fd441586691861 0x1aa41de81469863 0x2c4e58984ba828f 0x1854623cc470975)) (q (w 0x2f543eb85af0c1e 0x43e68a6b148e 0x14a40a386a9077a 0xc3c22a8af0828f) (w 0x2ad434b85790bee 0x13b43578a470d5a 0xf5c294868d03a2 0x51c0e884ed071a))) (q (q (w 0xd5a0a3c5290d1a 0x3f44b643d78876 0x5d40d980e289db 0x2b1c53b86ac989b) (w 0x105454288b694ef 0x7141e0830b062a 0x1ccc00c817505ae 0x17dc5ac821d047a)) (q (w 0x1ed4354860d0c2a 0x9d456286690c46 0x18745284415917e 0x7fc06482e90f06) (w 0x2ac0cf817102f2 0x313400c823d0102 0xe1a064c669077a 0x640ba82d711d2))))) (q (q (q (q (w 0x10541be8351047a 0x2efc064851f148e 0xef436182750cd2 0x1ab467986230d52) (w 0x51c34687f31402 0x20a41de86a90002 0x1b8a064c38d028e 0x17dc48b41ff839a)) (q (w 0x2d0c52386cb0c2a 0x31340408018882b 0x11cc20a851f033e 0x22740e281c7039a) (w 0x22fc34686ad1402 0x2efc1a8836b1082 0x29ac3ea87f30cd2 0xef441482370002))) (q (q (w 0x51c064880f0d52 0x23cc4d38c98882b 0x2a6405544738c1a 0x147c62680190102) (w 0xf041858473148e 0x8dc3348bbf082a 0x1ab431186c30fe6 0x203c41480010d1a)) (q (w 0x51c35483bd0192 0x3261c6814719e6 0x1fec11e82350f09 0x8cc11d877a828f) (w 0x264a0a3c147046e 0x2f6a20ac02b0072 0x20aa239c4a109ae 0x26a2474c7f5139e)))) (q (q (q (w 0x2a4c47389a987da 0x1acc1054a51823e 0xfbc2a585510c2a 0x1fd43f883d90bb2) (w 0x250c10e835e8417 0x24a2549c8b907b2 0x2d661fe89298be2 0x1fa41c689cf103d)) (q (w 0x26fe27f89be97b7 0x31cc4df8945143d 0xeda4dfc4ff023e 0x273c4164a1f84d6) (w 0x2f124e7c7f7071a 0x19540af81650236 0xfb42624c4d8a06 0x2440eb4c678ba6))) (q (q (w 0x75e4ff8ccc8123 0x58a4f1c9e315f5 0x3d40b249ff8caa 0x47c1fe4afb83d6) (w 0x140c034892902c2 0x31d627f8cd282c3 0x2ba647c25b0529 0x308e2f883231846)) (q (w 0x486090816f01c5 0xc8c611825f0529 0x3c4374425f8be2 0x14c429981489933) (w 0x32c603d85109957 0x66265dc0530505 0x1d62661c1751956 0xe140cb4cc58a26)))))) (q (q (q (q (q (w 0x312c0438148999b 0x336617a875899a7 0x1aaa66ec1ef0a21 0x332355c47b08f2) (w 0x1aac44c4ce380b2 0x5400689888d57 0x135e26b89349313 0x9520ffc1c703fd)) (q (w 0x167465987350e36 0x131249ac5b10b3e 0x136c08483571392 0x27e44f149c98942) (w 0x183432b49e387de 0x149e296852693f3 0x33b60cf80810f09 0x167c2d984b31579))) (q (q (w 0x1a9c29285a30b36 0x8dc5eb4abd8a4e 0x2f5e3de87c106d6 0x297a677c06915f5) (w 0x283c3f1415382a6 0x246252fc38914d2 0xb8a678cb451686 0x2d145a549399272)) (q (w 0x16c429284b30e6a 0x120267ac5270d4e 0x269c15882b9089a 0x12cc4e94cf985c6) (w 0x175c2cc85b119ea 0x1a3435384f30c4a 0x33be2818cee93a7 0xba67dc7b106b5)))) (q (q (q (w 0xddc1af402f85fe 0x28e2b580a285ff 0x31e2545c6c11515 0x1aec5104c7983e6) (w 0x31263438c489443 0x240a239c68708e5 0x4466549038d7a 0x2be63458af89997)) (q (w 0x23a22edc5db107d 0x9d4001483f86f2 0x23a63348c6c8007 0x335a4aacc3b12a9) (w 0xdb44df4c6d837e 0x31d62818c74937f 0x122225fc683097d 0x1a141ed448988f6))) (q (q (w 0x1a0e3458c4087b7 0x1012620c67d18cd 0x1a242ed4405976a 0x297e1c68a5e8bb7) (w 0x336a633c5e3153d 0x1a421344e989d2 0x54e3348152884f 0x145266bc1170f29)) (q (w 0x25e41ad45158946 0x25b266dc1ab0352 0x12041a34cfd8246 0x341e27e83fa9a0b) (w 0x2496342892513b1 0x16c2129c36b04a5 0x2dcc6664d0d8c2a 0x166436a8481195a))))) (q (q (q (q (w 0xe941d186e50cd2 0x1f143e087d71876 0x177c3de8389071a 0x1f12689c6790192) (w 0x1efc1c4838d17ae 0x13fc5284bd79a26 0x344e54287f094a3 0x8745818a851115)) (q (w 0x344c07a8351189a 0x19e42cc852714a2 0x330c2b74a518a7a 0x3d41af856f8cd2) (w 0x2c452887f51056 0x1abc32a80af0c4a 0x30ec1d183a50d5a 0x30dc33c80c9071a))) (q (q (w 0x45c3c0884c8cab 0x8d410e89231606 0x3d40f5835f047a 0xe3442c87e31032) (w 0x177c06486550712 0x2d6232ac68d0cf2 0x1e06406888b00d2 0xe8c1d28bc513fd)) (q (w 0x47c4df8c3b100a 0x134c26c84ef0f02 0x17c420a84268f03 0x51a0b0c1610a06) (w 0xe341a887fb1986 0x10563ee80f503d6 0x82e3f8820b08e5 0x278c28f8c890f1d)))) (q (q (q (w 0x12840a0823b0466 0x82c07a8a9306a2 0xff40b08bdb0bba 0x30dc59a8415137e) (w 0x19e406485bb0f02 0x5065eb86550d1a 0x223a0b0c3890ffd 0x582105c5dd0bae)) (q (w 0x2f5c0a0865514be 0x1f240f78a5c8283 0x8f41d2850f0746 0x109e3348b7306a2) (w 0x109c32ac3890f89 0x3243de838d0f82 0x1e5a213cc3b0cf2 0x3d40f5823d1986))) (q (q (w 0x20b43fb835f0cd2 0x1f7c65c87948f03 0x26fe07a80ef01ee 0x1fa463383d9100d) (w 0xd4410e83a3189a 0x3243f884a109b2 0x2abc25a48078cf2 0x2bec0cf85030a3e)) (q (w 0xd440f5802d0066 0x3f451b8c4093c7 0x278c11f8c1d04d2 0x19e441384a109b2) (w 0xf6452749e386a2 0x8f428f87790f32 0x19a40eb8cc3187a 0x201c0f5835113c6))))))) (q (q (q (q (q (q (w 0x30ec34682750192 0x75e33c838d137e 0x26fc0eb84ff18e5 0x19e4064838d0f02) (w 0x15bc1c6882a83af 0x1fd407a81eb06a2 0x75e33c80c903ae 0x32022b7c38910b5)) (q (w 0x1f7c3ca8269046a 0x1e0607a80ef01ee 0x248a403c3890fc5 0x287c47349bf8712) (w 0x8f44df81170242 0x29a4403835f046a 0xef41c6856f0f02 0x75e21381d70d52))) (q (q (w 0x2552213c9cf1025 0x98c6548233159e 0x3dc3ee87950bda 0x25523c0c0f501de) (w 0x31d4131889b00c6 0x1aa43c08c3b082a 0x32a466b4415877a 0x31d4129889b00ba)) (q (w 0x1e041a8489b8fba 0x1424dfc3bd0d52 0x14cc006404b8096 0x19a415040518a62) (w 0x24945378356939f 0xf7420549e38212 0x124c30f8b8e93ff 0x29465dc89d8943f)))) (q (q (q (w 0x2942537c68514ed 0x1d8c2474a518212 0x3334561448f8dc2 0x184c3b04a7780f6) (w 0xcf44ec4a938c32 0x2bee3038386959f 0xd5a5acc5af0e65 0x13844874b8f8b7e)) (q (w 0x94412789e4921f 0x1aba5dcc35906b6 0x2d2e59a87351696 0x75a5ebc0691295) (w 0x1f420ebc36d0282 0x1aa41de80010192 0x10542134c3d8cf2 0x10561b681d70282))) (q (q (w 0x313600780070f91 0x147c0cb8a7111b9 0x1204057815300f6 0xe8c1d28c4d0daa) (w 0xe343e0866916e6 0x19543de868d187a 0xd4c20a8c3c82a7 0x31b41db441582a6)) (q (w 0x57c12983050a06 0x51c0f5811711ce 0x1e044df8c3b1136 0x1aa41de838d084e) (w 0xdb40eb814106da 0x54c20a8353187a 0x54e2f8865e8283 0x1f24661817519b9))))) (q (q (q (q (w 0x2dcc6268351047a 0x1ef41c487c50cd2 0xdf461e838d0f82 0x2ba20ebc3bd04ea) (w 0x94e1c687c1046e 0x17642d88cc71269 0x178c2a58a4f0d4a 0x1ac436e441587b2)) (q (w 0x2dcc30686a505d2 0x1d62213c7bd0cd2 0x1494358cb4b012a 0x105421386a70bb2) (w 0x178c27783d912fe 0x19e43568a010f9a 0x8dc195868d0a4e 0x147c63d44278f7e))) (q (q (w 0x183430e86a7182a 0x1f2c24b85f10cb6 0x14f4311832b084e 0x280435687c50f82) (w 0x15ac1c4838d04a6 0x19e43de868d0f7e 0x75e61e87c303ae 0x1a9c584860d1a1d)) (q (w 0x67c28f85310a66 0x19a466187e70102 0xe24311883101ea 0xe340f586ad102e) (w 0x94e33c87e10d1a 0xf02213c6790a8d 0x168c3ac870b0122 0x15dc2a585510da2)))) (q (q (q (w 0x1b762928bce8123 0x19e435680910d61 0x13bc1ec897f0dba 0x1a3435685271402) (w 0x1440cf46b18cf2 0x330c63e87790102 0x22440f580f50cd2 0x1463f4884d103e)) (q (w 0x14cc04885f515a9 0xf6c54d88270a62 0x15ac3ef882d03d6 0x343a3c0c5030a7a) (w 0x14cc006889b8c3a 0x330c54d87970a62 0x15bc0f580f50cd2 0x328437149bf8fee))) (q (q (w 0x19dc28f87b11536 0x166c31486a7028a 0x12842a880910c1e 0x14f434686ad0a4e) (w 0xe2435880511402 0x17942bb8427071a 0x2a6a048c56b0cf2 0x21540f58c7d18ee)) (q (w 0x26fc1ed80910fe2 0x280429e85270f02 0x140c34686ad0c46 0xe341c486b100a2) (w 0x19e42f28577084e 0x75c61e82530ad6 0x1b743528c468123 0x13bc1ec85d91606)))))) (q (q (q (q (q (w 0x163c44d8a2884a7 0x1f74281849703d6 0xf6e3fd88050ffe 0x24b2213c37917b5) (w 0x17144a18241043a 0x24a463583ed07a6 0x109c28185f100d2 0x1664312825307b6)) (q (w 0x19e42938389071a 0x1f7a129c6230d1a 0x17c41bc8cef1296 0x1441ed842780d2) (w 0x14f431182530d62 0x15ac2bb8a010d5a 0xe241c6868d0cf2 0xf6e1c6842684a7))) (q (q (w 0x19a45148cc319d9 0x1f7463e8a3503d6 0xf6c3fd88130ffe 0x94c2eb85e300a2) (w 0x75c61e838d0712 0x3032028c1410122 0x2040cf85310a66 0x19a463e8cc30f1e)) (q (w 0xe34415838910b2 0x1f5c3fa81eb01ea 0x210c2a388c5187a 0x14433c88a10282) (w 0x1f5c1c6883e8123 0x14602880911022 0x24624b85f10cb5 0x5061bc85f117ad)))) (q (q (q (w 0x1a9c43a860d1271 0x14c4299817106da 0x67c0cb835f0a3e 0x1e740038081047a) (w 0x214c07a86691986 0x1a341c688250712 0x1f443f781eb0d52 0x29a2028c051187a)) (q (w 0x1b2c5a741d7871a 0x1b9c67887770a5a 0x3242b58b79168a 0x19e4279868d166a) (w 0xf6e0ef819684a7 0x280461b862504a5 0x109e33c868d0d5a 0x1c040823d1a01))) (q (q (w 0xac468288348a8f 0x1e5c25f8a628d63 0x2c2409285d309a2 0x1ec057850f060a) (w 0x10f422486b105ca 0x188c500853d0daa 0xf4433c868d0d5a 0x19a40ba81710a8e)) (q (w 0x1d6c67485b48893 0x1dde36e897f15ae 0x2a1402683150509 0x16bc27e87330f32) (w 0x291c24b84230c1e 0xf4c1ec84b30ef2 0x4b4224803f0eee 0x1ab45008b350192))))) (q (q (q (q (w 0xf4407480e701ca 0x151c3c785270bca 0x1a340ba866902e2 0x19723c0c67909e6) (w 0x1de424b84230b16 0x1794293877707b2 0xf041e8878f0616 0x7140a483eb00d6)) (q (w 0x2ac0cc808700f6 0x3240968781033a 0x188c59a82750cd2 0x19e4279868d0d5a) (w 0x31ec07480e701ca 0x1e0633c8a010a7a 0x196c2c7841f00e1 0xb9441a849d019a))) (q (q (w 0x1b5422481850316 0x188c500853d04ea 0x5e433c868d0d5a 0x11260b8854702ea) (w 0x28ac50f85eb07d1 0x31f4224889b889a 0x5c40ba85470f2e 0x188c33480c902f2)) (q (w 0x112633c868d0d5a 0x7bc0ef8835199d 0x9b42e949298336 0x19a41e882b10a1e) (w 0x9d4494838700f6 0x1e5c63e889b0156 0x334a44dc0ab0cd2 0x112463d889b01e2)))) (q (q (q (w 0x14f43118781084e 0x3240968a010d5a 0x2df2224c68d0cf2 0x17944ab81070d4a) (w 0x324435284ba8f03 0x1de42f1889b87b2 0x1e143c7832b0122 0x312c6588cc29253)) (q (w 0x33e2496c00f01e2 0xcac072819918f6 0x24b40a387851252 0x2804356853d0c46) (w 0xb1c33c80c90156 0x20d2494c68d0cd2 0xb8c47982b9089a 0x51c3c28ae90656))) (q (q (w 0x5e40b881750a8e 0xb1c27984491252 0x2c5c21144498cd2 0x19742c48581032e) (w 0x125c0728b710616 0xf64399877904a6 0x1ab431187770b5e 0x2e04293860f1402)) (q (w 0xfac1e8878f0bca 0x32ac2998669025a 0x291c13a8ae70192 0x13cc3468b350a3e) (w 0xf6c2a349298cf2 0x24a41edc0f90102 0x2642494c6790192 0x1e6421184c9008e)))))))) (q (q (q (q (q (q (w 0xefc32e8a850b02 0x125c5b8830b062a 0xf64399877904a6 0x14f431187770b5e) (w 0x149c3078a010d5a 0xf443c785e51702 0x24a40b8854707d6 0x19a43468a47166a)) (q (w 0x2b9c0648cab0a66 0x24a627986790a3e 0x298c04884150ef1 0x1d3c35684d10c46) (w 0x20d458481c3037e 0xae41a8844d06d6 0xba417188f3032a 0xf443c7832b0a4e))) (q (q (w 0x14cc29886690f0a 0xb1c0a3868d166a 0xf6c33c80c91956 0xb9a1edc6790192) (w 0xf6c0c78939870a 0x11246558929028e 0xf6e16386790192 0x2af216dc2db070d)) (q (w 0x71407283c1084e 0x1ab416d819b033a 0x2ac496878f0bca 0x1a3433486790192) (w 0x18342798a470a3e 0x62c37282088893 0x1664670492985be 0x67c65681c50b36)))) (q (q (q (w 0x288c3bc49918d62 0x3942138c910f2e 0x1ab431189291322 0x11341e885e50daa) (w 0x5c40ba800d181a 0x1494296844902f2 0x4b43468a470a3e 0x19a433c80c9077a)) (q (w 0x9d430f861d0c1a 0x29440848b8e8893 0x13442e98a630f2e 0x4b40578125060a) (w 0x24a6226862307a2 0x2d1417880b511c1 0x71407283c1027a 0x1ab416d819b033a))) (q (q (w 0x1a3459a82c71402 0x13cc523851f0cf2 0x14f449442db8c1a 0x1b94584874f0d5a) (w 0x11340b8867900f6 0x5d43348179001a 0x19c64987788dcb 0x1204072849d019a)) (q (w 0xb8415886b1106a 0x2c8c36a81470dca 0x5d40068c0d089a 0x147c16d817902e2) (w 0x187c3468a470892 0x19a41ed860d0c3a 0xb1c33c84f30192 0xf6e4ae879485b7))))) (q (q (q (q (w 0x11261a8850f06f9 0x8f4003803100f2 0x1fb42ae851c8d63 0xba417386d50572) (w 0x1b96003823d0d62 0x183c0e68b5917e1 0x1a9c1e081a10eee 0x147c18586d515ce)) (q (w 0x8f435886e505d2 0x3241de812d000e 0x2e0413a85270fd6 0x1ab428687f50bca) (w 0x13cc3468c610fda 0xc545f441cd8cf2 0x1d641238b710b8a 0x1d6c39986cd04a6))) (q (q (w 0x147c353860f0b5e 0x2b5c3bb851d07b2 0x14f40e683db019e 0x1fb42868a010d5a) (w 0x2e0434685270fd6 0x19e427987f50bca 0xe941be41cd98c2 0x128c5a546b186a2)) (q (w 0x1a9c36584b70c1e 0x39401c84710a3e 0xba436a81a10d62 0x4b4003823d010a) (w 0x1a34293856b077a 0x324249827509e6 0x299422446b18cf2 0x1f82372c00f077a)))) (q (q (q (w 0x1b541f683a514a2 0x25bc32d84250fe2 0x1fdc1ec87e90bd6 0x109c29e86230eee) (w 0x39406e8a010d5a 0x11a403f806b0dca 0x2e0413a868d0a4e 0x32424984f30bca)) (q (w 0xf6c067800f0cf2 0x1fac3fa81cd0d62 0x2ecc2d846e5825a 0x1dde36e8ad70b6a) (w 0x1f8455580e51225 0x17ac2c086df0fee 0xc54547865d1a26 0x1ccc1298b710616))) (q (q (w 0x2804356853d0c46 0x147c353860f0b5e 0xf4c1ec84710fd2 0xf6c06786e50eee) (w 0x3240e684930d62 0x2e0434685270fd6 0x19e427987f50bca 0x4740dd86d4839b)) (q (w 0x2ba358c7950022 0xd441be83a30376 0x8f4003803100f2 0x4b411e89390dcb) (w 0x20d60e68275077a 0x14f468984fd0b1d 0x31f43fb8a01186e 0x14e405880c10bea)))))) (q (q (q (q (w 0x1a3433c80890fda 0x12fc3f84539892e 0x17ac2c787f709fa 0x28043f0865b0a7a) (w 0x7ec05783a30612 0xef429c846d00fe 0x125c00786d50cf2 0x33424584c883f7)) (q (w 0x344c2c485810bd6 0x188c3998a8d0cb6 0x183c50086ad0a7a 0x2c4238851f0d4e) (w 0xac415c80af0fda 0x7ec17482e5043a 0xf4c1ec87e9092e 0x5ec0bf87770daa))) (q (q (w 0x1ac400780cf01c2 0x17945c081cd106a 0x149c3f580c9025a 0x13cc16d868d0fea) (w 0x13443f841cd8cf2 0x17b43f483fb082a 0x14743118a8f0122 0x6fc3f08a010d5a)) (q (w 0x2bc3f6836b0aba 0x277c03c808506a2 0x1a343f58679000e 0xb8c15c82b105d2) (w 0x7ee3ee832b046e 0x1fa4072851f1365 0x14f461183510a3a 0x27c1dc8a0106d6)))) (w 0x8dc35480890fda 0x415801e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(1,990894183341555753),(2,222653386473476),(4,77378373740823015798841478),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(23,100067035119783),(37,193140711054053807001964789769),(40,8523358232),(53,756688309946753156),(54,900803498022609028),(55,900812294115631236),(56,900812294652502148),(57,3726467505962992566307),(71,14647039066893768007684),(72,8781713152306354454697),(77,1824000733125787664),(81,10201342041),(84,139650863153334),(85,990887036314665093),(86,4056937535863762914958918949142660),(87,95668115996806),(89,4362215433),(91,240188176051341563911030865924),(100,1008876143438897217),(107,1623493642814782324740),(127,8707732492637753811089),(131,215425142586392244015402713092),(135,436897548205482015),(136,76775054655256756076314771),(142,1062952328209211555),(144,824246153520513171),(146,819742003801809042),(147,7896035226495579521173),(148,963870386419859607),(149,963870386419851410),(153,31434100668023791245598745),(160,110512529809561),(161,4685909893919766388768),(162,3837377684775725506565),(163,90719507546152),(164,8043699253277296402579),(165,972895729294188692),(166,6899870508621260685452),(167,109961968525449),(168,720662262378037341),(169,9445804936813304217769),(172,153135582879563780),(176,102265856204840),(192,981887534513750162),(201,106115087179830),(209,4501271293853754990623),(217,554663635604186041877978603668),(219,1004400035360940166),(220,117659959255191),(222,1004422576154566802),(230,584364222207911927056091652121),(235,12483657793),(238,12349243429),(253,2631794218631056019936012869928773439833341992),(255,14462598670296438546457),(260,7084369471806633083028),(261,13422633063),(263,4501537034272000925731),(279,140200685371446),(297,2576128491667215099558820348895252),(303,60755311661705892692476038),(310,819750800968704162),(311,1035923583082487970),(312,1035927981531660455),(313,126456052408487),(315,38552297569994021548034675799656833092),(319,4095645584566042001416),(325,56631627194404),(336,89070979162196),(337,454896001111892003),(338,179772432990212),(340,831925025987217026776547139600),(353,218258830065735),(354,106114213781525),(361,828762947891437715),(362,224854423322668),(363,554653661265233978482213732500),(364,1144007224353341505),(365,56523665347568383612690457),(382,77380624464303882124443856),(383,106113879220377),(385,591806674035683027318484590732),(392,69825498636343),(398,869292046472691846),(400,77378373727303969975492752),(401,97318121750662),(418,4501537032622934810643),(419,8117346603139205333137),(427,3691298838),(431,101166076895385),(433,6899915550114287091859),(448,436899747295649815),(472,67103500542398235393048750),(473,3320567072149536391172),(474,905318643394617489),(487,887298196832829572),(488,109412279795844),(491,26598397394068873771425814),(493,6899861492075150327940),(498,126454710050918),(499,13691846853),(500,13423386756),(501,13691822212),(504,179226167279687),(505,179227241021511),(506,179227241136199),(508,14362935495),(509,15436677319),(510,15436792007),(514,21103644608691702721597055422102224912),(516,98531291680770756681695240),(522,11751985108692565670936588727756634077088524069162611854999637),(531,38387195184885365670617108),(536,481942341511651369),(539,71333449445299046552133781),(540,1824016129241759820),(541,26598175997110092726214678),(542,923326993851793540),(545,7342272564081059201032),(546,1013431976647418013),(547,986377388634980484),(548,475425498566497692153296322694),(550,128657491853447),(553,61963942288379895728021637),(555,468429892825489444),(558,12550676639),(560,1153052362061488304),(569,463922444504834121),(574,56220954281838906400981132),(575,572024230804987995),(576,1013405584475791494),(577,106115422617734),(580,274854729019146898384798203934),(581,128108541304969),(582,1513254010118275088),(583,29017208394613596604317712),(591,1008921229187940496),(595,4353868500592994476102),(596,1346637318593495086),(600,572013781484757033),(607,572013783363805225),(615,7969961783589318647863),(619,454911396825079828),(622,1144019870683611297),(623,970580657874948922719985008662),(628,31435797989182994966454308),(630,842259451914379287),(647,102816619298950),(648,842261651340263558),(650,4501428942933745901594),(659,67076987985997),(663,631417430340982836227918454809),(667,15034196124),(669,9445602261633785397393),(675,1062944630419726469),(681,12913153249393756520478),(682,12913288357932669026334),(683,12913288357382577635358),(691,1144037465621479582),(692,1144036915530088606),(695,126456320278593),(696,968376734759198867),(699,1040463),(719,486447590608248900),(721,4095654622005155168305),(722,140203236450505),(734,6899798442230055862412),(744,8781690628810659405990),(748,486445391383535689),(749,495452590638030889),(764,60147896844955885601366041),(765,14966317174),(766,8523404677778193956936),(768,633902075020948267349203140680),(790,1648386740300103782),(791,1648378493627318318),(792,1648386740300103726),(793,106114483298452),(801,1144045712696983723),(810,102264782463000),(820,102815948365981),(833,215425142918505703732775354372),(842,1008899235531980865),(843,436899747295928337),(845,572010484829167641),(846,4501537032622934736915),(853,117656267997263),(856,71333523218755196525101188),(857,3837319124235667931153),(866,152284642295812),(867,1751958535203831884),(868,216056316706820),(869,414379000178352148),(870,218255339962372),(871,220454363217924),(872,1806001730732277836),(873,1783468336479453200),(874,97318390186118),(875,1842015131635269648),(876,572022031244517414),(878,50033685340228),(879,999917878961954963),(880,1751943139087859728),(881,1765453937969971216),(882,475425498750983148938437173381),(883,1805986334616305680),(884,819744202623696950),(885,3763523139640452431888),(886,166077403279976486038812077759233739866116),(887,3726679202636424093732),(888,3252501),(889,3763460089244863840260),(891,3252503),(893,3350807),(894,32644834507276465109377092),(895,3219739),(896,32644723786277426981052457),(898,3350811),(899,106114751643782),(902,3318049),(903,549484788231520282),(905,3252517),(906,828762947555868816),(907,8560329690579020873893),(908,3219773),(910,3252519),(911,468429893160771625),(913,3219755),(914,1153027619828375712),(916,3837107434709732958216),(920,6494042138999314997388),(921,499956736397221924),(922,1769972933713313868),(923,3252551),(927,3350845),(928,89070240825423),(929,864791195691499647),(930,3285357),(931,3252549),(932,67103352846843505759928384),(933,123155571187808),(935,69827176415287),(936,3285319),(937,3318087),(939,32947139744651717431099436),(940,4095654622005155168302),(941,1783483732595425356),(942,3837138964855463813125),(943,3318111),(944,1837526928123871308),(948,3318097),(949,250093207781369743351019282468),(950,262470492037476323446537592862),(951,8523595831),(952,9371815263345291542586),(955,17282012686477014632390436164749901828),(956,900808995714924616),(957,774708206148550700),(958,1148541612990931078),(959,727947130590235460932083179554),(960,137488533314711249060001346847531631509508),(961,1153052360249286801),(962,756693807639068712),(963,47832447107097),(966,1144003375592931454),(967,89070240825444),(970,89070912028804),(971,1035916984536039526),(972,963859390498111574),(974,89070240825428),(976,864780198695960640),(978,12483108922),(980,2109620689871418346621656369348612),(983,140200685731974),(984,216057726263300),(996,729666712316706840),(999,140200283078790),(1011,819744202422255670),(1014,128657491853468),(1025,423386199433338905),(1027,12483526721),(1028,140200014643334),(1038,65893984305373307922112576),(1041,11879587974),(1053,106115154182278),(1055,92919001022508),(1061,1053966022695403578),(1064,869297544299389062),(1071,269902364362161546676897349653),(1074,77378373727311667429376134),(1081,128657491853396),(1082,8043699253277296517204),(1083,531485236082286662),(1084,119687567279481713177509904),(1085,62870636635070970534658181),(1086,71636086715060426458071173),(1087,7416383839136856023180),(1088,1153027619761160326),(1089,7121267466301988774022),(1091,71335257415371104779002013),(1099,869290396399935622),(1101,3837377679278167629844),(1103,77380661335255885706281094),(1105,869295344202260614),(1107,9445602261084029558918),(1109,106115154206864),(1125,250093207781369743351019282456),(1126,423386749323370518),(1127,3579060208551909056537),(1128,64877830266918),(1129,495453140528062505),(1130,3726656682439264059465),(1131,7379535349597952688186),(1132,8523224525002375504008),(1133,9408879919619665952902),(1134,8707705472689860993164),(1135,1058448727910678691),(1136,23575861470594267242283024),(1137,224852409729028),(1138,32039854985043495507607556),(1139,100616455266454),(1140,628940037776913478527738871934),(1141,193135270371347694958948777988),(1142,94569275629715),(1143,3984965149814423920681),(1144,486445391383207977),(1145,8707655931444088512657),(1146,9445746397716004733073),(1147,71335257271255916770336908),(1148,631420150498008126055739801686),(1149,869295345276100742),(1150,486442091976237076),(1151,14832058476),(1152,126457260343401),(1153,1148524020200898694),(1154,7895967658206644846657),(1155,109964048269357),(1156,12348334101),(1157,122604070322294),(1158,122060556427423),(1159,4685909894469454659609),(1160,100065961246871),(1162,8523359633541422145688),(1163,262472306053458114634320543774),(1164,32039854985043496313012240),(1165,9445804950007913652393),(1166,101715093749800),(1167,8560158546095726968968),(1168,68009493813736415738118280),(1169,837758600931737658),(1170,572017631654502425),(1171,95668115996756),(1173,92919806328876),(1174,68010194762983571891372179),(1175,97318120980524),(1176,869289847181066376),(1177,3320801259330159706135),(1178,147019264542846490786640585676070653902888),(1179,47834460618772),(1181,77380661164109754017226886),(1182,869292046204256390),(1183,9445602261633181343881),(1184,32039854985043497521201196),(1185,56631627382820),(1186,828762948092846230),(1187,864747757867892772),(1188,1044941228033253512),(1189,1044936280230928520),(1190,56523702268096275570393232),(1191,8560118008751278309512),(1192,101166680842373),(1193,8560118009301034098824),(1194,842274297670320272),(1195,50583374045204),(1196,60755754297986471634763909),(1197,68009493651589786521206920),(1199,436897548071370772),(1200,7563957798874499023005),(1201,12885590075),(1202,140203303690406),(1203,7416419876731041923208),(1204,123156845822017),(1205,68009493737162027396333704),(1206,842259452048605331),(1207,1040453574143320214),(1208,819750800968704165),(1209,69822948237334),(1210,725165861937872960),(1211,1035949974583173320),(1212,8523595827),(1213,51682885672982),(1214,64987068390532783717154848),(1215,499958389490360388),(1216,14497276039),(1217,25993897523213369436422148),(1218,59380540940324),(1219,1076457628526428294),(1220,1053962173263970376),(1221,140203236335814),(1222,129208187412678),(1223,55614572667422756058103893),(1225,8560302678878136598664),(1226,121506639339669),(1227,3800358072196287201288),(1228,3800484172986323378212),(1229,56628540227625),(1230,968375087236694169),(1231,554002134774620196),(1232,328785314464317460),(1233,119859250946199),(1234,819743653069250706),(1235,8707786537483153735837),(1236,7342556307352338620514),(1237,6161744002556537643078),(1238,17047535735),(1239,8117436673482216865932),(1240,3136275277845557878804),(1242,3726679202636424093716),(1243,31435797948646748888268820),(1244,3579051192003785310228),(1245,9445881513402145833161),(1246,29319956425911907836411924),(1248,382836206641291283),(1249,414379550068875332),(1250,17047142519),(1251,968375087236694163),(1252,70126220464883136436035609),(1253,11544002625),(1254,9445795942808457650352),(1255,842268248611397716),(1256,76773283538110211515326565),(1257,11601907084691658731878333771577114866942812094489),(1258,1153051260939010159),(1259,193135270740291588581002182660),(1260,47832447205401),(1261,963870936913961112),(1262,752158315597078536),(1263,8707655931444423991429),(1264,973056537067927323651227123716),(1265,70126220825193096992448537),(1266,193135270555792614949463916548),(1267,553993337607725076),(1268,1071984270166909129),(1269,436897548071485460),(1270,31133492715770148257153028),(1271,999917328266346633),(1272,31435650374687562276347921),(1273,106114214822036),(1274,140203236532439),(1275,3246874668697624141832),(1276,1153052362061512813),(1277,70125113957525223174881433),(1278,3247018800378709966856),(1279,31435797948640151952490501),(1280,8523792478),(1281,7248511027),(1282,140203236335782),(1283,905324691513983121),(1284,15503581353),(1285,8117409653533988520083),(1286,131403183644834),(1287,95119098486937),(1288,837765198806908986),(1289,15772418269),(1290,4353827965997123420182),(1291,553993337607725124),(1292,90716957892709),(1293,62870636635070971071570060),(1294,65289927187904618030112904),(1295,8302025737800416338077),(1296,1148547662855545033),(1298,109962438172777),(1299,633895425966095133300089233584),(1302,671084724667727880),(1303,1053968771273293926),(1304,8560284664479895593158),(1305,995415928669397190),(1306,842265499294597160),(1307,131400163344502),(1308,13422633001),(1309,55617339931263982684496008),(1310,1144020420506140730),(1311,7969822190145161576469),(1312,999917878961709203),(1313,3837377677628765667349),(1314,38387305919409498479984711),(1315,8523710556),(1316,87421510385811),(1317,3691397142),(1318,128654404575399),(1319,50583374045252),(1320,4353827965996116664345),(1321,141302077005980),(1322,9445881510651823202480),(1323,3173164278886158188548),(1324,1013416031379914912),(1325,1013416031379890336),(1326,463042169349179571497212215443),(1327,102265924034625),(1328,14362787959),(1329,1053962173935091798),(1331,130307162087642),(1333,123155503587413),(1334,257522661147534504764931063812),(1335,8560329651542330662967),(1337,139650460467345),(1338,77379554490086765215948960),(1339,463042773812107394309820678289),(1340,29017097651082266016989200),(1341,23576414872910430543740944),(1342,29620711947609596695445539),(1343,123158724812885),(1344,9408902454662783312048),(1345,257522056942901639629253148693),(1346,38387305910397901178519568),(1347,10256772556582583205911),(1348,6899802946929463296140),(1349,1071986468787331217),(1350,1153052361323290800),(1351,8781713156156256133296),(1352,65289410679062857581273236),(1353,1837528577391312941),(1354,995408229403304106),(1355,117657945448533),(1356,6899875012220552437900),(1358,486445941139071012),(1359,3984965149813551734820),(1360,3984951630217771032612),(1361,31435797948646749693878342),(1362,67077457846357),(1363,8818075149170713051174),(1364,1058442681066487971),(1365,56628540153878),(1366,3837386668332527419400),(1367,900814489178906668),(1368,7379535349597885603898),(1369,9445602261633785372817),(1370,53330676416537),(1371,141300197458016),(1372,1148547663124029610),(1373,25088088696799575236804612),(1374,1360496560427968474576897249055370932945944601),(1375,101166680973460),(1376,67077390770268),(1377,6494033130150792765585),(1378,123156577460320),(1379,69822948237350),(1380,3837170490052855488520),(1381,3394597273063909392389),(1382,292177425354199280776185511940),(1383,47832715681817),(1384,1053962173263855674),(1385,314460346208932596312183013380),(1386,1053962173263740972),(1387,30529029805962833669799940),(1388,33549388792942766262992900),(1389,999917878961684551),(1390,30528623955072464741277704),(1391,76773873937526454549250211),(1392,56628808704041),(1393,3732381840981658258955001108045844),(1394,1053962173263904832),(1395,414379549934166035),(1396,923333042709495965),(1397,3837107435809445978117),(1398,14623090117770467913338498048474644484),(1399,3579064689608527872017),(1400,38387305919409498479771664),(1401,698235057715132394369278263314),(1402,64683877601354501627150358),(1403,31435797948646749223813140),(1404,3800484190580187258921),(1405,130307900006554),(1406,463926291654434857),(1407,3763460089245669244944),(1408,69827176439895),(1409,463926292661215268),(1410,69825498636347),(1411,8486326525008052166806),(1412,1053962173263822902),(1413,1008892082800304153),(1414,31435797948646749693878280),(1415,680091923922452488),(1416,32039854998555396720361488),(1417,6789140460047444910148),(1418,140203236073638),(1420,71939646596709328875757604),(1421,120960977158239),(1422,1157531219388579990),(1423,436899197540278292),(1424,12953501750),(1425,1053962173263708200),(1426,100067101384758),(1427,4353854988144777797702),(1428,531457195313979417),(1429,973051399502263973480839151634),(1430,89070979162191),(1431,572024230804987935),(1432,572022030372134943),(1433,2474746156930573076588095393259541),(1434,69827176611919),(1435,3505034512886631948292),(1436,572024230804463647),(1437,7969961822626277163157),(1438,572022027821768727),(1439,140203236311206),(1440,572010485097603098),(1441,427891998285537300),(1442,3505277726508231893012),(1443,35736879570961),(1444,38387748600715076633305108),(1445,2576168112700570597398611401211934),(1446,797228950245154852),(1447,866587045224714681586307809300),(1448,887268507200036962),(1449,7248568412),(1450,15436791927),(1451,824254950687408291),(1453,4021804587618616844308),(1454,53332220174368),(1455,1360506088001651258648640794274103314287312900),(1456,3247009785483343634437),(1457,770182610449481754),(1458,831925026245498467605738160144),(1459,3579082731499056005151),(1460,4353900032386247475235),(1461,3579091738698311180320),(1462,3837251552646923583513),(1463,4501505512371600637978),(1464,31434469602905265302347797),(1465,89070979162136),(1466,468400752277372933),(1467,1148547113099509926),(1468,3246919713490326421521),(1469,837758601670074426),(1470,486445941138989091),(1471,533583854794051463074821556128477234724868),(1472,31435797948646747076239365),(1473,586839800165919965958496338060),(1474,9445746397716005068960),(1475,3837125451857222836232),(1476,8707921645472109142180),(1477,1071986469458272429),(1478,56221544649715656311455884),(1480,13422501913),(1481,59243748473242993550229637),(1482,1144003376062832766),(1483,53332153114644),(1484,995343901865426964),(1485,486445941139406916),(1486,807172572763133262769930436646),(1487,65289410679056260041703569),(1488,982955825293259964260374749202),(1489,554002134774620228),(1490,32040113316027771239383056),(1491,17614096578917603579824665605880037380),(1492,33551602663468981058895918),(1493,14499672296930857369604),(1494,32040223973968166032490512),(1495,1769961385082691605),(1496,3800421139085892444185),(1498,53332488683599),(1499,94568000413740),(1500,292184981989144622545105977348),(1501,193135270740314107678650736649),(1502,31435318297265438485454873),(1503,123156175167584),(1504,436900846605959193),(1505,436900846606229529),(1506,905319193217540233),(1507,2474704063342054054929388481527824),(1508,3579064697305511960584),(1509,436900846807425041),(1510,4381532824272802590414346522083366),(1512,2393542227302386215730607370190868),(1513,311992929939422362203222278174),(1514,69826908004443),(1516,14905257468874591666192),(1518,549471593823551514),(1519,140754603008159),(1520,140203706294494),(1521,140203706294487),(1522,31435797948646747076198405),(1523,6789068411250573877316),(1525,1071984270166646947),(1526,70124486763723117422633096),(1527,1071983718397567139),(1528,47152018080079915230937104),(1529,140754603040990),(1530,51989713908682455394680964),(1531,8523792494),(1532,129208187412646),(1533,16040058998),(1534,1044941227764793508),(1535,8523620439),(1536,531457195314110505),(1537,129208120172745),(1538,4353900032388126613551),(1539,69822255308815611099938950),(1540,7969822189595405746312),(1541,35667149056307537937506339),(1542,128657491853412),(1543,783714856385847430),(1544,32644834507274265884655636),(1545,486439343197167636),(1546,1053962173263577112),(1547,869290396399902854),(1548,11745394851),(1549,13691822217),(1550,1040432681274597526),(1551,129208120033446),(1552,1071983719471456422),(1553,60755311621173496046141574),(1554,554649429692801414305321910405),(1555,7896071203610115440665),(1556,328789163828871193),(1557,970583378695953346030840692752),(1558,120409074008211),(1559,15906414724),(1560,842255052793741356),(1561,1144007225158811774),(1562,9445777915215808602288),(1563,69827176489007),(1564,70124486732196270763475077),(1565,12349530247),(1566,123153825669144),(1567,10872856676),(1568,71939609410478412202131478),(1569,7969822202789545296020),(1570,101167352037535),(1572,463926292795432998),(1574,89070643503128),(1575,999917328065290387),(1576,1071984270166532259),(1577,869295344202227846),(1578,1049460773398061206),(1579,3726638666391285735444),(1580,70125113998062017867710609),(1581,8633945524040033935514),(1582,1144042962843959422),(1583,9371846778646071795783),(1584,129205167038618),(1585,3837377678728411848740),(1586,1144036915731415198),(1587,486444290798067748),(1588,55616823408919120069165201),(1590,60453080139246041629401236),(1591,4787195889158277701776605744422962),(1592,628911625031406149845175746576),(1593,7969961814929762885780),(1596,7121204404911619604625),(1597,999920078253678749),(1598,129208119943341),(1599,274854729092956392677437677604),(1600,628931575259332240216985731235),(1601,56631627194409),(1602,212949262803023434589264822288),(1603,10256777044239291965461),(1605,14832099436),(1606,8117490718327281189009),(1607,70124486763723117422739619),(1608,3984965149813551734804),(1609,486444290798067732),(1610,8707921645472109142156),(1611,66498447125092136012382340),(1612,819744203160592438),(1613,129205166956698),(1614,1652863947285708816),(1615,576947766344208384896357548176),(1617,549494686386659373),(1618,3246811622151467221009),(1619,3579064689608527888401),(1620,76775312806084401725513891),(1621,8302030231502895423635),(1623,792729753295814796),(1625,6644228134),(1626,35666558697448435058401305),(1627,11275149396),(1629,3837251556495415623705),(1630,60452637147138206204600364),(1631,10133889062),(1632,4353679326865300561939),(1634,33551602663468979917799451),(1636,38387748668288316323061833),(1637,55616971036922052972101768),(1640,531454995149824019),(1641,66498963701488990584733843),(1642,900812295524974729),(1644,4095654622005155168295),(1645,572022027553333275),(1646,8301877094820839899270),(1647,864780199165861952),(1649,62870636594534725597626501),(1650,6383303118964600709204),(1651,572010484829167638),(1653,7895963138111994339368),(1656,144295509941990372889344758557740498059280),(1657,123157785346113),(1658,91301104592370573247626341804528106872510088812699673),(1659,139650460008513),(1661,1769979528433811460),(1662,7932942225441276723347),(1663,6862909457681928568972),(1665,8634058100835571867789),(1667,1035951623917723847),(1668,69521241483127210082558070),(1669,92919806705748),(1670,468429893161033796),(1672,7969822186296669536391),(1675,864784048261840960),(1676,8264871014483444801632),(1679,1008899236337696864),(1681,968384431474786441),(1682,12482936897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2286179 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196c3f485d51135 0x39435686230122 0x124c03f80af1492 0x7ec1ed800f082a) (w 0x1fd429380c9077a 0xba433c84f30d1a 0x8dc17182b90562 0x1fb20fdc7dd0656)) (q (w 0x1e404280af02fa 0x1fc3f64085800e 0x3c0bd817f015e 0xae40fd80850d62) (w 0xcac17482e30562 0xb6c0e687dd046e 0x19e458d8a0082f7 0x1834523851f039b))) (q (q (w 0x7ee30e861f0fda 0xd4456f83610435 0x1e5407d82b5046a 0x9d43728a9887b7) (w 0xf6c00386d5047a 0x4b41de86a902fe 0x187c3f681fb02fa 0x17643f444158c3a)) (q (w 0x282414b87f70be2 0x18340148085060a 0x1fb40be80070daa 0x1fc2042c61d0c3e) (w 0x17c43fb89c912de 0x21f40e283e713a6 0x2bc24e805b10f6 0x1ab404282e10562)))) (q (q (q (w 0xdac3f089110e9e 0x19e4064856b06a2 0x183434687f50fd6 0x1c36a823d0a36) (w 0xef4354817f07b6 0x1fb40fd817d025a 0x10543ee861d0c3e 0x2140188a98810b)) (q (w 0xf6c003823d0daa 0x1fb40fd817f02fa 0xb6c0bd861d0c3e 0x21635483bd025a) (w 0x66403e853115a9 0x237c0088481015e 0xe941d183610ef6 0x5ee1a8837d06c6))) (q (q (w 0x8fc0bec217070d 0x5ee1c683bd02f6 0x2abc28880450845 0x2b9c1f5806b0eee) (w 0x14cc2c381ef0b06 0x5ec0ce81970a3e 0x149c59a80c9025a 0x17945c082750d1a)) (q (w 0x19e4279838d1056 0x2aec55784b882f7 0xe9432d88170bd6 0x22c057833b0926) (w 0x147456a417f84ea 0x20b460c817f00fa 0x1ab4213853d0c46 0x2cd406483bd1402))))) (q (q (q (q (w 0x20ac2f28b810d1a 0x13cc33c80e516f2 0x3c43bd8c9b0022 0x5fe0bd8195071a) (w 0x66c2988533002d 0x5f40bf8c190902 0x3c43bd80111936 0xe3433c80c902f6)) (q (w 0xcc03b844882f7 0x65a0bec0f9000e 0x1c07c817d19ba 0xef4096827502f6) (w 0x22a0bdc6790192 0xee40cc809f0a66 0xdac1c3830109ba 0x293c413417d86a2))) (q (q (w 0x24467e851f155e 0x7bc19b83b90332 0x6620bfc0a1013e 0x5fc04585330a22) (w 0x51c00786ad0c46 0x1fec33c86a902fa 0x5fe28e801682fb 0x109441383ed14a1)) (q (w 0x1a9464841fb89fa 0x2abc40f84bb0bc6 0x11c4fe42db9056 0xcde27e882703f6) (w 0xcdc19183a5102d 0x163c16d80910be2 0x188c0bf849308d2 0x326c50086ad0a7a)))) (q (q (q (w 0x6440ca877b0022 0xef40be80e501e2 0x1fec34684f30192 0xe34042867902f6) (w 0x1444007877a82fb 0x14cc0f78ad51936 0x5fe0ce81970a62 0x66c298853315a9)) (q (w 0x1ab431180911046 0xb6c3bd80111936 0x5f40bf80e501e2 0x1fec34684f30192) (w 0xe34042867902f6 0x17c40fd899282fb 0x293c48b41fb892e 0xa40fd8aaf0dba))) (q (q (w 0x17d40d0851f006a 0xb041dc8199032e 0x205c180874f09ba 0x8ec1a8836b070e) (w 0x1fec0be800b01f2 0x15ac35483bd02f6 0x20ac2938b350192 0x13cc3468085071a)) (q (w 0x44288417b8cf2 0xe340bf80f10ef6 0x5f633c80c903de 0x66c0be80f90339) (w 0x147c57d862108de 0x2140bd860d148e 0xd5c0848b4a82f7 0x5f635682f50c52)))))) (q (q (q (q (q (w 0x175c61b8a8519e9 0x18345f5882d0b32 0x188c47a860b0c9a 0xee450086ad0a7a) (w 0x22c15f80b10142 0x15ac35483bd0ef6 0x1a342938b350192 0x5fe2fa867909e6)) (q (w 0x14940fd8cbd0eb1 0x291c356881706fa 0xaf4305860d0746 0xd4405782eb0c72) (w 0xcc03b80350052 0x2b542fa817f000e 0x149c06483bd025a 0x13cc346838d1056))) (q (q (w 0x12fc413417f8cf2 0x2abc61084fd105a 0x3243fd8b810eee 0x1a344158527166a) (w 0xe3440b867909e6 0xaf6119821a83f7 0x17544e0858f03f6 0x280432d88170a7a)) (q (w 0xbec1d183050612 0x20c3bd894d0576 0x5fc249846f00fa 0x19e4064818f030e) (w 0x5d40b8817902ce 0x2864317407d871a 0x12043c482eb1832 0x147c292819f0e6a)))) (q (q (q (w 0x188c305860d148e 0x2cd400882bf0d5a 0x17d433c868d0a4e 0x5fe26588268107) (w 0x179418a81fb150a 0xe3441585270ff6 0x1ab43118a010a7a 0x274a0fdc6790d1a)) (q (w 0x2824305882d0c1a 0x205c48889c103f6 0xf0417583a3060a 0x15ac09681c50902) (w 0x1c2fa8b3502ce 0x1ab43118a01070a 0x32441580830ef6 0x1a3403e838d02ea))) (q (q (w 0x183430540838cf2 0x20c0cf851f0d4e 0x19e41c286ad0c46 0x1a9a041c07d0d1a) (w 0xbee25986770b4e 0x1ddc30784b3148d 0x7ec2f28b8115da 0x20ac2938b350ff6)) (q (w 0x19e427983c10d1a 0x270415e838d102e 0xe8c18288171222 0x80424082eb0576) (w 0x19e4064812d0022 0x7ee0e2838d02ce 0x183415ec9851579 0x13cc10e803b08e2))))) (q (q (q (q (w 0x293c0bf43158bca 0x11c432e83d30b16 0x5fe4e9860d0d4a 0x1fec1be831506a1) (w 0x5fc4164315825a 0x244429e83151412 0x280435683c1102e 0x120441183a30612)) (q (w 0x7140fd877b000e 0x2b542998493033e 0xef4096807d0106 0x5d40bc80c90ad6) (w 0x20ac33c868d166a 0x2bfc528407d871a 0x13f440b882702fa 0x188c416858f17de))) (q (q (w 0x109c29e8b451686 0x15ac5bc8a010d5a 0xffc346882b0a4e 0x13cc1c682db092e) (w 0x97a041c6790192 0x30bc19b417d86d6 0x14f4311858f0122 0x5f440b874f0d5a)) (q (w 0x1fec0a383230be2 0x1dec24b80110106 0x3e44ca818505b6 0x1a341c6807d01ca) (w 0x5c433c84f30192 0x272c042817b02ea 0x18e45c5407d810a 0x65c42584810c3a)))) (q (q (q (w 0x20e00380810156 0x1ec30e8b89015d 0x1b5400181971096 0x12cc0268bc6810b) (w 0x120409b813b05d6 0x152c2a88085038a 0x3f4091885512f6 0xd441be812101c6)) (q (w 0x13cc3468527166a 0x3c09687ff0cf2 0x2bf436f8830810b 0x216c21183ed07fa) (w 0x2a3c32e85eb0b02 0x2804356853d0c46 0xb7c03d82dd00d6 0x75c0968003032e))) (q (q (w 0xf64426849707a6 0x1e945c080cf0eee 0x1a3459a85270ffe 0x3241c4885909e6) (w 0x1b7c1fe40918cf2 0x19742f5858b0846 0xaf2090c4970cb6 0x484054417b89e6)) (q (w 0x14f4311817b0c1a 0x1b5450086ad0782 0x7140f781df00d6 0x2134042821d0122) (w 0x33c3bb83d307b2 0x2e040418923001e 0x1aa41de812d0ffe 0x1e9459a81d70192))))))) (q (q (q (q (q (q (w 0x13cc34688590a4e 0x1f41c48b7b0cf2 0xd441b580a880d7 0xef45bd806b046e) (w 0xe2403e81d70d52 0x16bc5a6821a80d7 0x1a9c15b8aa90eee 0x149c28f884b15ce)) (q (w 0x1202041c4f31702 0xdf4041819916ae 0x8d4008812d06a2 0x1b5439840858ffe) (w 0x77c0c880918902 0x1ffc04280830006 0x20e11a8011025a 0x1202042c1cd002d))) (q (q (w 0x212c04240a98e62 0x20c1958ae91552 0x3241de806b046a 0x19e43468b3503ae) (w 0x1f41c487a510b2 0x2dc4399825280d7 0x16bc1858a010d5a 0x17d430e877705d2)) (q (w 0x212c0c78ae70d4e 0x2cd40eb80c90a3e 0x2e04035868d0a4e 0x1f41c487a510b2) (w 0x32ba041c67909e6 0x77c0c38a11063e 0x4b4041800303de 0x1ac33c81d70192)))) (q (q (q (w 0x21603e83890ffe 0x2a1420d84c910a9 0x1ccc05880cd0b02 0x2844547865d0a7a) (w 0xacc3048a010d5a 0x63c2fa861d05ca 0x75c09680031096 0xf64426849700d6)) (q (w 0x149c3d28b810eee 0x2164279868d166a 0x19e4064838900fa 0x2b4430e8c948243) (w 0x6240c38481143e 0x1b543bb83d30242 0x33c070817702de 0x87411e8923001e))) (q (q (w 0x2cd40eb80c9010a 0x2e04035868d0a4e 0xe243d288590ffe 0x21633c84f300fa) (w 0xc0ef81870121 0x21400882350106 0x19e4064812d0ffe 0x1ac1c4807d03ae)) (q (w 0x2b4430e8b888107 0x3c0bb816f015e 0x216040807b1246 0x16cc33b820701ad) (w 0x6c49a8ad70956 0x5dc0e2892313a6 0x212c5688525033e 0xbac306861d148e))))) (q (q (q (q (w 0x27040428b8d05d2 0xdac4188a010d5a 0x3242b58b7b06a2 0x149c3d28b35058e) (w 0x59c346838910b2 0x2ba4195827500d6 0x75c33c8083046e 0x96410d408580fa)) (q (w 0x67c03d80af055e 0x332048c011046e 0x213424e812180ce 0x18341578c911422) (w 0x3940c582e905c2 0x2aa400b81730122 0x24611b8ae90656 0x212c04881870151))) (q (q (w 0xcac04280111552 0x1e940358083046e 0x19e4064838910b2 0x1f4403807d03ae) (w 0x1f63468b3480d7 0x1fcc3fb89f50fe1 0x14f440140838ff2 0x1a442928514810b)) (q (w 0x2a634886768123 0x32320b9c61f0a8d 0x5c24080af0a66 0x2c9a0bbc2bb057e) (w 0x7445ae417b8cfa 0xc8c090417f913a 0x11c211884c8243 0x4ec1e9840107da)))) (q (q (q (w 0x12840848a4f119e 0x13cc096850710aa 0x22620c2c48510ae 0x24620c3c477164e) (w 0x100c1f841899132 0x12da0e6c5c70b86 0x14242c841fb8946 0x2ebc5954207970a)) (q (w 0x5d4655892c84a7 0xd5c65389d684b3 0x97e08489d9021e 0x1aec24b855f14e9) (w 0xaee29e897a8567 0x102c20683d5091d 0xb760338424857b 0x132a16fc68b14a1))) (q (q (w 0x31541fd43159a0e 0xc54268433789a2 0xd8e1f085b0862b 0x28521eac9f50629) (w 0xeac61143db87e6 0x142c4bb44018752 0x16c11c803c8807 0x106e5a985b2882b)) (q (w 0x109e265841109a1 0x44224c38d0ef5 0x209a237c00f000e 0xe340a3448f871a) (w 0x326c00b44bf84ea 0x3e4078818d0892 0x674060819889bb 0x14e650982c08a2b)))))) (q (q (q (q (q (w 0x12ec09e8021016d 0x1cb418b45818a52 0xd5c67d82ef062f 0x100416d45838cfe) (w 0x13cc072846f071a 0xf562af83d485b7 0xb6e25f834d05b5 0x14f42af8803091d)) (q (w 0x293c21388268803 0x147c29983d307ce 0x1dc02d819f007a 0xe341d587cf024a) (w 0x11bc22483a90902 0x97410d4587897e 0x1116222831502ee 0xe140bb85310a29))) (q (q (w 0x4241ab82410436 0x27c0928445091e 0x12fc16d8587129a 0x10041d48481025a) (w 0x2f820bbc46f164a 0x4c0ba8387141a 0xe9c592840102ee 0x135c611877882ef)) (q (w 0xac4334843d11f2 0xca456142db8572 0x19a422380af05b6 0x10c195829285b7) (w 0xea41d582db007e 0x3941a680f9187e 0xb6e11b82590cd2 0x2bc240832914ed)))) (q (q (q (w 0x14cc298844c888b 0x11342ad8c7a8b0f 0xe142c3819d010e 0x157c18a419d8572) (w 0x3a40598056862b 0x1b6c0ff81370276 0xd5c19f825104a6 0x128408489d91762)) (q (w 0x13cc3cb83150f32 0x1134148896080af 0x270402b8b770b9e 0x6741c3816702f2) (w 0x10c02287b70f46 0x49422280070f5a 0xb6c1a883a90756 0x9643348275025a))) (q (q (w 0x15e1d38177046e 0x5de0cd8c7b1a05 0x676299853109b9 0x5de1c282bf02ed) (w 0xd5c08489f5091d 0x5dc10d824104e2 0x3e40788449033a 0xea42408b25069e)) (q (w 0x25aa0bbc46f0f9e 0x12d45b88aaf0616 0x20ac55d85e5096e 0x2c427987fb1042) (w 0x67c28f838d033b 0x2c9400d8033005a 0xef41be8351043a 0x1aec2c9401b825a))))) (q (q (q (q (w 0x200a148c19f0186 0x123c1ef830f10f2 0x1c44f784b5050a 0x1b340ce8abb008e) (w 0x208441585e51702 0x13cc058812d0ff6 0x63c00b85f5071a 0x2704148851f0a66)) (q (w 0x4941c3816702f2 0x8fc0098201042e 0x5dc1a8821d0036 0xea424083ab0f9e) (w 0x4b4592837d0802 0xe9c2378057077a 0x1c65a285548037 0x200c3cc855f09a1))) (q (q (w 0x12dc3b9852500e2 0x2e045a38abb13c2 0x2cb41e8867f0bca 0x3e43748a351862) (w 0x15ac279806b01ca 0x1e5c4f28aaa80e3 0x1de45b88a05061e 0x16d435283d9096e)) (q (w 0x2b34339833f153a 0x17945c08b471576 0x1f9c3c787410cfe 0x82410e823d028e) (w 0xeac136812500e2 0x13cc1de812d0752 0xe9c12c8669058e 0x142a00dc0570036)))) (q (q (q (w 0x14f424784cb084e 0x4b42948bc3149e 0x16c01e83d312d2 0x49422480f900ee) (w 0x6ca02bc12d097e 0x5d407183870a72 0xef4096805701e2 0xaa433a835880af)) (q (w 0x35c3b282ef0dde 0x3a45d7858313ca 0x14a42c0882b15ce 0x13cc1e0867f071a) (w 0x2c402b820103a2 0x9d41d483ab0f9e 0x13cc592817f08de 0xaa202bc01b12d2))) (q (q (w 0x1d9425a805b87b2 0x20ac5b089e11576 0x13cc1c685290ff6 0x1f3c058867f03a2) (w 0x11bc592817f00ae 0x15e00d84f312d2 0x3945df81d10b01 0x23041208b1480e3)) (q (w 0x3a43378bb906b2 0x145428f8c130d4e 0x23cc561860d070a 0x1ed405780b10652) (w 0x1eca03bc3ab0752 0x10520bbc04509a2 0x299c25a844707a6 0x2a9428a80e30cda)))))))) (q (q (q (q (q (q (q (w 0x23cc561860d070a 0x4240bb80af00f6 0x1604074858301fa 0xf0434b853d0616) (w 0x1dc0e885291786 0x13cc33f817f00e2 0x8dc13a8669058e 0xaa203bc3ab0752)) (q (w 0xf7c1ec86c70ec6 0x1a9c336868f096a 0x326428a8a670a1a 0x23cc561860d070a) (w 0x14a405780b10652 0x21043d188391086 0x8dc33484f300ee 0x15c00d83ab0752))) (q (q (w 0x7445b08aba80ef 0x2efc51a89eb15de 0x10ec1e0419d81ca 0x13b452e8357038a) (w 0x6ce334880f0032 0x2d84268825f0f31 0x4b4092814707a2 0x9e42c1421783a2)) (q (w 0xd5c4dc813b01d2 0x85c0ba80e301fa 0x2f0c1e086970a7a 0x8f40d981d10a52) (w 0x4b40bf819d0412 0x19a416384f3077a 0x1714161876682ff 0x166452182790552)))) (q (q (q (w 0x26e409d84bd0cf6 0x281407e8129108a 0x20dc0ba80e3156a 0x87411e86ef0fce) (w 0x2bc2f282090162 0x210c64c81d10a52 0x5fc42087a30ffa 0x4b41d483ab04da)) (q (w 0x1dc33484f3077a 0x6e1d3801b00ae 0x2a7202bcb471599 0xec203bc33f01ae) (w 0x1ae4568884b0c7e 0xef435d8ae917e6 0xe24418852f046e 0x216c4d5829682ff))) (q (q (w 0xfb41fb84170832 0x216426584d10a16 0x614074858301fa 0x15e429e830b0b02) (w 0x14a45e183c10d2e 0x8dc0bf885703a2 0x1e94163812d04ea 0x13cc1c488310cfe)) (q (w 0x2954555885a82ff 0xc3c35d849713ca 0x2d1c42783c10616 0xd5c09784b6830b) (w 0x71c00188eb0a3e 0x2d1c55d812d038a 0x19fc02b834109e6 0x6141548856833b))))) (q (q (q (q (w 0x1ddc1ec884d033a 0x19bc1a0833f0a4e 0x278402b8abb0eca 0x1ffc5a388591702) (w 0x213c3d2867f02fe 0x75c27983891062 0x96c571417f8036 0xdac1a880e516f6)) (q (w 0x7bc0014185846e 0x18fc1d7884b1422 0x1aec2af8be317e6 0x4dc3c08858833b) (w 0xc3c5b08b47109e 0x6ce1c484f30782 0x318c35c89ed154d 0x9e4029853d07e6))) (q (q (w 0x25ec50a854d04f6 0x41c3a686e30276 0x19f42798b610d92 0x1974553885a842f) (w 0x83446b84971442 0x1674605860d0d4a 0x39c42c821716fa 0x2154250867d0366)) (q (w 0x2d1c18786bb033a 0xf0418581850ffe 0x213c0bf81d7025a 0x13cc00d83890f4a) (w 0x332c0238138830b 0x96c4a28c4501fa 0xdac1a880e516f6 0x4bc4bd420d846e)))) (q (q (q (w 0x2fcc42a853d12ae 0x147c42586bb033a 0x4b40c281c50006 0x75c0bf820d0ffe) (w 0x6161c4801b09e6 0x26e40d98b451909 0x2f0c0e88b47109e 0x2ad4187852915ce)) (q (w 0x32120cec4f30712 0x183c39a41b38702 0x1b343708b7d0a86 0x1d9c3b2876307be) (w 0x14c52182a9096a 0x14a45738bc304f6 0x16a10bc30f09e6 0x1b842508a4f0ec6))) (q (q (w 0x85c09d83810366 0x2b9c187819d10b2 0x7442948ab516c2 0x1ffc0c28b4710ae) (w 0xe2442787a5041a 0x5fc1a981d709e6 0x843d8401b8036 0x73433a874d0972)) (q (w 0xbc41778cb306b2 0x4243f5808311c2 0x4f409b80b3020a 0x19fc1c684f300d6) (w 0x16e1e082750ad6 0x3f408483d50fe1 0xbbc059831682ff 0x5fc1ab813b19f6)))))) (q (q (q (q (q (w 0x13cc02d80e90782 0x16e1c682750cfe 0x1fd20bfc17f0fc1 0x1a9401085d500ee) (w 0x11c25b84b9052e 0x4e412086750682 0xcac0bf835706b6 0x9d43f0867f09e6)) (q (w 0x1de1c687df046e 0x1fdc04185ed1391 0x33ec1ab81ff04a2 0x16c03b80e9025e) (w 0x1f8433f87eb00d6 0x27941eb405b8ad6 0x1de5a383c1061e 0x71c1df88eb0265))) (q (q (w 0x15c1a0833f00ee 0x2d1c3fa85e51702 0x19fc3f584f30fba 0x175c4d540838fc2) (w 0x25bc62a87f7052e 0x132c1f6850b13de 0x3f408487f109a2 0x14f407485830fea)) (q (w 0x2f0c18585810d2e 0x2c2c3f983c10a52 0x20c13a823700b6 0x13cc09687e10cfe) (w 0x6c1d3838d0fbe 0x2ba00dc01b100e 0xee202dc8f700f6 0x534240819702e2)))) (q (q (q (w 0x8f404080f90412 0x19a43dd82590f1a 0x104420c8b928107 0x25b4268850b0f1a) (w 0x3f408488bd0996 0x160411b80e90b06 0xf04334881500e2 0x14f4294869703a2)) (q (w 0x20bc04188c31786 0x211c09683bd071a 0x1c6279806b0036 0x2d8403b833f00ad) (w 0x20c46181d100e2 0xef40968847138a 0xe3441784f31152 0xf202bc01b00d6))) (q (q (w 0x18340638b5316a2 0x317415c82e705c2 0x23a40bc851f0a66 0x20540f785e5032e) (w 0xd44463836b0a1e 0x1e3411e808101f2 0x1c633487bb04b2 0x1de07c80f10f19)) (q (w 0xaa2041c36b157d 0x1c043368baf0eca 0x14a460986a716fa 0x4ea097c4f30bca) (w 0x33c45d282170366 0xc3c097860f0c2a 0x2ad45a38ae71786 0x20c40a85e51702))))) (q (q (q (q (w 0x7442948077118e 0x15c1a980711186 0x22a41c6882f0cd2 0x1fe4279806b0036) (w 0x6c67b801b00d6 0xb041c3401b80d6 0x187400640578752 0x1c61c6882480d7)) (q (w 0x4be23d8c9d0c61 0x19f41f785dd0b89 0x7d460b80008267 0x206c1c5884882ff) (w 0x250c416418583ae 0x89c400419d9056 0x34420d9c86d1036 0x5d402b41c78082))) (q (q (w 0x34e069867680af 0x25ec260810d0de5 0x13120e6c4d90942 0x239439b810d07e6) (w 0x12840e6854b0eb6 0xe4c44b41cd89b2 0xae442882e483af 0x82624d865e83ff)) (q (w 0x2b02106c2a10fdd 0x6d467f42178d1e 0x18ec2ed886e847f 0x9044b2425f8c46) (w 0x178465d429190de 0xaa60748aca852f 0x13e02781cf0275 0x12d215cc6930ced)))) (q (q (q (w 0x43450a42bf8a5a 0x1a64356410d87e6 0x21bc478886c8587 0x3744d242db9002) (w 0x7cc241413f827e 0x4642664315879a 0xd423483ea862f 0x6f628d81bc806b)) (q (w 0x19f443785a510d1 0x17bc14c43b18cf6 0x32cc099429980d2 0x92c64241338496) (w 0xf643bb43bf8dd6 0x2f414243d58a4e 0xf5e0e7804d0af2 0x101457881c91781))) (q (q (w 0x1ccc35644018a52 0x16bc1eb84010823 0x149c10b83d50eee 0x2b9c43685e51702) (w 0x19e434680010f8e 0x13ac2b5886310e2 0x2d9220ac8670a52 0x1b3458f8767026a)) (q (w 0x9f4142824311ca 0x2f4a121c3d715ce 0x15e409a8b1f12ae 0xe3a20bc4eb0ae6) (w 0x1b3438c82130686 0x105c24687670eca 0x90c17682ef0502 0x14a41eb8ae7012a))))))) (q (q (q (q (q (q (w 0x7245b2421389d6 0x1cac39786e10ed2 0x15e40e484168487 0x4d45b342ed89d6) (w 0x2c443b18b1f0dc2 0xc6414282ed091a 0x16bc1eb82130486 0x179457387770b4e)) (q (w 0x1f1c436852909d6 0x1aa4163886710c6 0x76c6124243882a 0x3d402f823d0a8e) (w 0x9f44cc829085db 0x14343b685788523 0x2aa432d8ae5090a 0xd0e431830b134e))) (q (q (w 0x16a42d783450eed 0xabc02d44178d26 0xd0c1718aa90342 0x97c20b82910616) (w 0xdb41d888331802 0x19a411a884906be 0x183429487a710c6 0x13ac43685e5082a)) (q (w 0x23c384429190ce 0x2e447581d50502 0x12142b98579034e 0xc2c431825f0cb6) (w 0xfdc25388688687 0x21bc2e688e507da 0x9f44cc8241048a 0x20cc33f825f0686)))) (q (q (q (w 0x33c3bb85af1012 0x1e9c43182910f42 0xed409684150a52 0x17942b5860d05da) (w 0x219c275886110da 0x2d4047878a84bf 0x266439982810c62 0x29b425a408f8496)) (q (w 0x92c04782210b5e 0x1e9c404408f8bb6 0x17ac047886e8523 0x1794148883304be) (w 0x90c09683b510da 0x1aa4433852909d6 0x26da047c861082a 0x2a0c4db424381d2))) (q (q (w 0x14a427583e10452 0x23a12fc5e510ce 0x21b4307825f0c2a 0x13ac09688ca811f) (w 0x2b9c1ea425f8a52 0x97c3e38b810d42 0x218c04785e910da 0x23e433852909d6)) (q (w 0xa4616682cf1851 0x23c40d861710d9 0x1c7c1ef8940811f 0x19b43478691096a) (w 0x2a94176c5e516a6 0x13ac047886306fe 0x2a921a1c8670a52 0x219c1a188490d26))))) (q (q (q (q (w 0x1940ad408f811e 0x23e047886c8687 0x130a16fc3ef05bd 0x41e2708107174a) (w 0x4c319826f1639 0xf340cb847d01c2 0x20ec1cc831d00f6 0x1ee41b4839b0722)) (q (w 0x12a4153435f83e2 0xec220ac2450763 0x9141c186ad0bfe 0x1a1419e868d158e) (w 0x8f411a87968763 0x1ec5c180fe882f 0x1f6221dc31d015e 0x3d4222c8b30036))) (q (q (w 0x4c08b8b068893 0x11a61c6882c889b 0x28ea240c351082e 0x3d4240448d81de) (w 0x1f641b6844d0fee 0x120643788b30036 0x12043fb8a0f08d1 0x21bc459801b0fb2)) (q (w 0x31cc07a87f688d3 0x47c684846906d2 0x11a41ce89ad1192 0x123e1c5882c8903) (w 0x11a41c8885b046e 0x20b41af88c0894f 0x85c1c583d50802 0x7b4001851f15ce)))) (q (q (q (w 0x1ab429387330fee 0x129c40985e51702 0x13cc452821d069e 0x231424087d91166) (w 0x1ee441d80b1135a 0x23241c8885b0d26 0x2392200c469073a 0x147c57384a7842e)) (q (w 0xf940018b430402 0x1fdc1a881ed01ca 0x17945c08a010a4e 0x22cc2798369114a) (w 0x20ec46284810fb2 0x216c34989ad0f72 0x11a41ce88c90722 0x1b0420144a98802))) (q (q (w 0x229c12d829300ce 0x12041b487f707ca 0x204c49e84011076 0x1ee4234839b0952) (w 0x216c34989ad1216 0x11a41ce88c90722 0x11a41b4840106a2 0xf5c10981068803)) (q (w 0x2c0410b83e10b4e 0x13a425a820f0fb2 0x12842268529154a 0x22cc46085e50a4e) (w 0x3c41af88c51026 0x20b43fb8417046e 0x11a41de88a50716 0x1a4c2008b551176)))))) (q (q (q (q (q (w 0xcb42474107843a 0xf343dc84691076 0xda43dc883b03f2 0x84e23486c108d2) (w 0xd4445980e5172d 0x100445d846906d2 0xd7c10988c086bf 0x13644594107820e)) (q (w 0x41e20088bb020e 0x216a109c8fb0799 0x41e23481070722 0x20b21afc3e10d99) (w 0x100e19784019946 0x31fa234c6c11181 0x183c50086ad0a82 0x19fc2f28aa50c2a))) (q (q (w 0x283c20044818d1a 0xbfc10e84811026 0x41c42287d9118a 0x10063fb868d1166) (w 0x1ee420089031191 0x2482200c4690796 0x8fc6368bf50052 0x23b40dd8395037e)) (q (w 0x1ee419787070672 0x7a41e682ff01ea 0xa613a84010fb2 0x1a3442d83971191) (w 0xc840ad423f8d26 0xa4409828d1566 0xbfc1e684031182 0x1f6446281e901ea)))) (q (q (q (w 0x1fdc11f84011166 0x2a942d684ba8053 0x229412284a6851b 0xc8633f867506b2) (w 0x1006356821719b1 0x19c35a83370535 0xe843d7893d1566 0xc8440984011192)) (q (w 0xd6444880fd0482 0xf7c1ec83e106b6 0x12ec45d86750946 0x8fc3dc8957096e) (w 0xc86279867f15ce 0x1ee41cf88971205 0x19dc3d887888807 0x85c2d382f50c5e))) (q (q (w 0x100c4648a470d5a 0x12d419080e9047e 0x51a201c4f30cfe 0xa0442d861712da) (w 0x3f4098833d153a 0x290c201835706b2 0xc840728351043a 0x2114014867f0fee)) (q (w 0x25e44644321820e 0x216c3b983970aa6 0x42419f833d04a6 0xd5c1ac81050202) (w 0x4da201c4f30cfe 0x2e043bb81a70966 0x25e417a82550dc6 0x120c46480b10d5a))))) (q (q (q (q (w 0x94c42d871b072e 0xcfc1a08355067a 0x14b411f88a50f72 0x19fc29485250806) (w 0x3a425c41a789e6 0x166c08088e507c2 0x69c33b835b0b3a 0x13cc33f823f114a)) (q (w 0x20b20d3c5250a5a 0x12ac608861714b6 0x23040f881a7095a 0x41c42283210a52) (w 0x69e3fb802909e6 0x20b2129c1f114b1 0xa3430b80e50c66 0x94c4608529154a))) (q (q (w 0x69c2f28813066a 0x8fc01484f30fee 0xbbc37540299166 0xa601488c4834f) (w 0x22ca129c77d0565 0xa41bb87d909e6 0x2ebc3af8b4e84ab 0x17dc31787890f22)) (q (w 0x22cc001851f148e 0x1ab412287f703e2 0x2ca46008ac71402 0xdd440983770fb2) (w 0x15ac08388450cfe 0x8fc25e82550052 0xefc15e428d90b6 0xd6408087af0162)))) (q (q (q (w 0x22cc5948c0106b6 0x94c448890100a6 0x22943dc828d1192 0xdd440983770fb2) (w 0x954014856b0cfe 0x211442d833d097a 0x18345234253820e 0x2a2c159c51f051b)) (q (w 0x188c1e2848311ea 0x232450086ad0a7a 0x1ee411f8253072e 0xa408388450cfe) (w 0x76409d42538d82 0x15443738bbb0e16 0xe5c24188c90162 0x233419e824910b6))) (q (q (w 0x22943dc89d906ae 0x15ac4098109077a 0x1f6412a82531176 0x2114014837506ee) (w 0x14a44594253820e 0xaf612988c104ab 0xef445982ed1189 0x1a9c34983751026)) (q (w 0xddc3ec84f9057a 0x183412988c10052 0xf5c58842bd914a 0x13e43098291059e) (w 0xb94321865c85db 0xbb44168087065e 0x15b417e8a470baa 0x113c22088a5090a))))))))) (q (q (q (q (q (q (q (q (w 0x23da176c8c90a82 0xc040cb816f14ba 0x269c17283e5082e 0xaf4043832f110e) (w 0xc863fb8441087e 0xb3c13e82491231 0xc8441682cd0c26 0x291c2bc81c5039e)) (q (w 0x13e41ba8813114a 0xddc3ec82531182 0x113c08388450052 0x23042ea825584aa) (w 0x240412a42cf84a6 0xbb416782fd0922 0xdd440985490a82 0xddc3ec82531182))) (q (q (w 0x1fdc22082bd0052 0x211433f8a011192 0xc8212ac8c9020e 0x216c1c5882d078a) (w 0x9560148255072e 0x279444880490819 0x1754242849b0dd6 0x196432e80b1048a)) (q (w 0x1ebc4ec835b06b2 0x1ee451786370786 0xcf412a82bd114a 0x13e442d8c011652) (w 0xddc3ec82531182 0x211433f83751026 0x123a167c029020e 0xf0c1d0839f00b6)))) (q (q (q (w 0xb3c225885b0f72 0x1972167c029057a 0xf0c5398659193e 0x3f445d853d0c46) (w 0x25cc5828a010d5a 0x94c46082cf1192 0x95415e80290cfe 0x216c3498107108a)) (q (w 0x9561e1802884a7 0x196432e849b0be5 0x120c46486ad0c46 0xdd43dc823f072e) (w 0x41c42280290cfe 0x1fdc12a8253057a 0x185c113841a847f 0x8fa12ac5e504a7))) (q (q (w 0x1b5a014c029078e 0x1d642958579039e 0x1e4c2a085490912 0x1a64357423f8c5e) (w 0xb3e01680cc857b 0xbb634885230d4d 0xbf6014856f10dd 0x1f641d48c0f05ad)) (q (w 0x32400d81751192 0x11241a888b3082e 0x1ee41c687f7105a 0x19fc17e802910de) (w 0xb5e2b58107108a 0x97c44883b50f9d 0x23243ec83791026 0x19fc3dc80c90036))))) (q (q (q (q (w 0xb5c2b58107108a 0x1fdc1c6882d118a 0x22cc17e802910de 0xa4222886e8193) (w 0xb5e30b8c66820f 0x1f3c24e833119c5 0x1443cb88c90102 0xe34416866904b2)) (q (w 0x1fdc083812d03d6 0x21bc3dc80c91182 0x2352014c2fd0052 0xce424140c98942) (w 0x9660eb8107879a 0x287217ec8510799 0x14040b243218a02 0xefe0f4837b00d2))) (q (q (w 0x249a1f2c6c11709 0x31341b487a10036 0x10400788e71876 0x2740218011000e) (w 0x100e3d180a7014a 0x1eea206c1e90f29 0x132429e855f1402 0x13ac3d987b5082f)) (q (w 0x104007879d09b2 0x19fc0228011000e 0x1eca222c4d30806 0x108c26483d3149e) (w 0x15e43d5853d090a 0x104294825f0aea 0x1e7c2228045007e 0x1edc07a81c706f2)))) (q (q (q (w 0x29404e81c503fa 0x1c00780190f3a 0x3d43ca41c78022 0xfc02081c702ba) (w 0x576008800f000e 0x5741bb840d02c5 0x3c003803f0082 0x4244de415d8022)) (q (w 0x14a449341c79006 0x6405380a5013a 0x7f60088007001e 0x2a4c12fc739071d) (w 0xcf435386cd11c6 0x100c3d6866f067e 0x14fc07380e913b2 0x100c40186cb0036))) (q (q (w 0x7f4003800f0032 0x249c008815d189a 0x57604e80a7014a 0x1eca0fec1cf0af1) (w 0x16c20aec15d1302 0x141a206c985004e 0x259a224c15d097a 0x10c01f8375066a)) (q (w 0x12062f287b688d3 0x1edc244cb811599 0x1e74234879f0902 0x73c33f84450f5a) (w 0x3c00c81d10f4e 0x446268403000e 0xa02234c15d0a16 0x14c6148997034e)))))) (q (q (q (q (q (w 0x12060298aac834f 0x1114022804112f9 0x11a422487b30a52 0x1c00780190f3a) (w 0x14f40bb44698022 0x19fc35780410892 0x112620184690cde 0x1e7400d83970f4d)) (q (w 0x3c224878d189a 0xcf45088011000e 0x274053840308d2 0x2d41404449814a) (w 0xddc0ad40b584fa 0x7a401f804101ea 0x123e59f87b888d3 0x1a0c2d7866f1549))) (q (q (w 0x14043d9810f149e 0x1edc11488cb0f56 0x8741a883790f3e 0x1a5c096815d0f5a) (w 0x112407a8529088a 0x100c3ce80190f42 0x1c00780110f2a 0x12d40128158894f)) (q (w 0x19d419f8341096e 0x283c23741598806 0x344254c8eb0f3e 0x443ca84030f5a) (w 0x12a2256c007001e 0x1eb425689eb094a 0x3c00887950806 0xf843db44a9800e)))) (q (q (q (w 0x1dac3db44ad8976 0x140450787ab0f3e 0x57452787b308de 0x111429487950892) (w 0x3c00c879d0f42 0x5762538011000e 0xe0425480250959 0x5641ad835902ba)) (q (w 0x14a4224812d0d2e 0x6422287a10f3a 0x19fc0088007001e 0x11243ca84690806) (w 0x566008800f000e 0x247a0aec3e51449 0x1754021803f06ea 0x1ee431a85cc87cb))) (q (q (w 0x5742ef85870893 0x10c2ea83e50f3e 0x14f40ac81f1008a 0x1e542348c4d1006) (w 0x100c0088007001e 0xfc24b842482bb 0x2ec422443e5808a 0x11402183e50f56)) (q (w 0xf643db43e58806 0x97e366825e8893 0x19cc19f833d0e3e 0x1e7a237c40313b2) (w 0x1eac3db846f0be2 0x3a41e983e50892 0x161c5738a4f12ae 0x11a4626815d0a3e))))) (q (q (q (q (w 0x44003800f0f2a 0x5762228159077a 0x14f425e820702b1 0x100c0088c4d1006) (w 0x11a40ae81f10d82 0x1c00780110f2a 0x2dcc4ad415d82b2 0x1e6c01f80110082)) (q (w 0x44003800f0f2a 0x2be424742078036 0x1eac02280430f6e 0x56c1bc879f040e) (w 0xfc020815903d6 0x1e6c201879516e6 0x1e340ae87a10036 0xfe0088007001e))) (q (q (w 0xfc021c01b00a1 0x3c003815d0f42 0xaf43b840078022 0x5dc29e855f0f76) (w 0x1ecc33f809d0082 0x1e9c0ac8403000e 0x1e6c27f8416801f 0x1c3d9800f0036)) (q (w 0x100c33f80450082 0x29c052892702b2 0x14940fd4007813a 0x4646c8028801f) (w 0xff201fc5bb07f5 0x18ec01440418b76 0x2762e48028808b 0xa2052c5cf0051)))) (q (q (q (w 0x173401440a78b96 0x5762e9802882b3 0x9c20bbc5bb04dd 0x16ec13941fb8b76) (w 0x9be2f58028840f 0xa2138c5bb0be5 0x17b401442738bde 0x98e131802887cb)) (q (w 0xa21fdc6410051 0xfdc01443fd8c7a 0x9a6134802887ef 0xa212ec25d0051) (w 0x9ac014426184c2 0x99e133802884d7 0x2402201ca050051 0x282401444178b76))) (q (q (w 0x112655c8028888b 0xa2234cb190051 0x2a04014446f97de 0x129e2fe8028891f) (w 0xa2254cbdf0051 0x300c01444ad97f2 0x13064f48028897f 0xa2262c89f0051)) (q (w 0x307c01444dd91b6 0x13a62e8802889c3 0xa2276c96f0051 0x1694014450798fa) (w 0x146e4c580288a1f 0xa2297c9bb0051 0x24540144539980e 0x153665480288a87))))))) (q (q (q (q (q (q (w 0xa22aacc1d0051 0x16ec245456d8e2e 0x9de13b80288917 0xa22b7cc410051) (w 0x278c014458198a2 0x161e4c680288b07 0xcda2c4ca6f0051 0x259401443378b76)) (q (w 0x6762dd819c8b17 0xa22d2cb150051 0x16ec16d40298532 0xb6e2dd844c8533) (w 0xb72226c3750799 0x1e7216ec5f10936 0x2ce42ba45ad8036 0x2c8441945b58a92))) (q (q (w 0x3c57388e48b77 0xfc45b445c79702 0x172e1138c668b93 0x120a057c007015d) (w 0x1c2884483800e 0x6de00381b68a23 0x261a2e6c0070e0d 0x1c36a45cf800e)) (q (w 0x174e00387ae8ba3 0x208a2eec0070f9d 0x1c41d45eb800e 0x10f6003843c8bdb) (w 0xf3a223c007088d 0x1c18e43cf800e 0x17be0038864863b 0x220a2f9c0071101)))) (q (q (q (w 0x1c19145fd800e 0x182e00388968647 0x228a262c0070989 0x1c4534629800e) (w 0x137600384dc8c63 0x24ea31ac0071205 0x1c49e4639800e 0x2600380088c77)) (q (w 0x14e231ec00718a5 0x1c60b4539800e 0x190e00388fa8c83 0x5f2345c0071845) (w 0x1c090417d800e 0x16e003805a8243 0x303a18ac0070629 0x1c0eb46b1800e))) (q (q (w 0x7fe00381fe83af 0x10ea0bfc00702fd 0x1c083443b800e 0x9660038258820f) (w 0x84a17ec00705f9 0x19a40c04007800e 0x286a0c0c013056a 0x78418e42138666)) (q (w 0x25ca0f0c2fd062a 0xce42f643158212 0x1ad61b88333879a 0x1ad236ac0630bd9) (w 0x175c24746b58c7a 0x11c58746df8baa 0x1b86131801106ce 0xeea372c64102c5))))) (q (q (q (q (w 0xf940ac46e9985a 0x1bce02286b88dd7 0x2efa18bc3f7062d 0x2b0a380c7f30cd2) (w 0x29741c28019047a 0x19a403d8701032e 0x120c0f683950726 0xdec4fd47018fe6)) (q (w 0xdbc50385ec8e0f 0x34640ad470b84c6 0x31e42f6471792ea 0xe2c1c888568e33) (w 0xe2c42b471b9052 0x1cbe64188be8e57 0x1cc638d896910d5 0x16e464183e10399))) (q (q (w 0x149c2e58c0b0862 0x22fc5628617153a 0x12843f982ff043a 0x20a444e88b7115e) (w 0x19fc00088c30d1a 0x1d3e3988841101e 0x129c2b6c26f0ad9 0x185c2e58985111a)) (q (w 0xbfc10e88af117e 0x203c33f80011052 0x1d3c25e87311082 0x284c0cc474f8fe6) (w 0xe2c42b817518b6 0x25d417f80f51a3e 0x41de874f0fe6 0x1cc4420867f1052)))) (q (q (q (w 0x215c1cb886a8e63 0x1cc4414838b12d2 0x12a42e684c48e63 0xcf442b44a9873e) (w 0x174a262c3971336 0xae23a7c63503e6 0x3ec4f9475f867a 0x1692009c00b0026)) (q (w 0xf945fe45a584ba 0x27623b1c23304ba 0x7744c24765953a 0x185c478880f06ea) (w 0x230a3b3c829117e 0x2b5c2928a4709ba 0x33c44683e107be 0x347c63385b90b66))) (q (q (w 0x22bc44e89f3043a 0x1d9c41488bf0c2e 0x5445234769866a 0x1fcc461860b02ea) (w 0x185c1c5885709ba 0x1d9c22283351052 0x22fc3b485e3111a 0x230a0a8c9f31a3e)) (q (w 0x9bc28784c117f6 0x172c3b2888d116e 0x5444078ac5044e 0x1f54457867f0ece) (w 0x20a445f86170e62 0x54438d884082a3 0x20a4397880e82a3 0x1cbe1208bfc8e37)))))) (q (q (q (q (q (w 0x120a3b3c38b1051 0x223410e85f118b2 0x166442b8c910b66 0x22fc3b386170bae) (w 0x22bc414871b06ea 0x2efa38dc15101ca 0x1d9e38d81510ec6 0x2234253826f0149)) (q (w 0x185c11385cb0eca 0x22bc41488bf158a 0x203c38d87310faa 0x129e3b383911082) (w 0x2f9454e80b51599 0x22fc5628617044e 0x20a444e88410cfe 0x54407288af09e6))) (q (q (w 0x1cc43ea8767101e 0x2efa2e5c4a70482 0x54425385cb04d2 0x546414872b0e36) (w 0x21ac253c01b115d 0x54639887d502a2 0x129e25386950fa9 0x172e28a85110331)) (q (w 0x230a34aca0f02a1 0x96c2e98841158e 0xb8410d807b0482 0xc9c11b8633177e) (w 0x1c6e0a884a710d6 0xf8425d86a51821 0xcf408083830766 0x69407e89451082)))) (q (q (q (w 0x175409e8139001e 0x8644988295008e 0x13cc45f871b053e 0x3945df88af0402) (w 0xc9c11b863306ea 0x1f540a884a710d6 0x18ca34ac6930d2a 0x215c3348151177e)) (q (w 0x544253886b0d2a 0x1b5400844a78fe6 0xca418d80ae8023 0xf6422181108637) (w 0x194269888d0a0a 0xf2c0ad815f008e 0x6445781170bda 0x1d2c1a88235047a))) (q (q (w 0x2b1445f839d0d6a 0x446253886b02a2 0x2102194c3770e9d 0x129c40783a71336) (w 0x91c3a68b9c8887 0xf642e387350d2b 0x19c400784bb042e 0xe74435471b896e)) (q (w 0x1314420472b8036 0x203c00d886b0e56 0x131645787d5094e 0x544435832f0e01) (w 0xe641cd805a8e57 0x147c5098a470c1a 0x1fcc253880f0006 0x1cac0a8886b065e))))) (q (q (q (q (w 0x1cc645787d50036 0x210443587f30c52 0x6c39588570962 0x131446188af0faa) (w 0x1caa262c4a7101e 0x1cae45787d50036 0x185420085130761 0x28045638c01117e)) (q (w 0xc420851f148e 0x54416386790e62 0x1a4c26284a7101e 0x12221d8c72b10ae) (w 0x19fc19e88bf158a 0xe742e988410162 0x203c44e83b11186 0x1f5400d886b094e))) (q (q (w 0x22bc535872b10ae 0x6c1cf886a8763 0x26c407383d48803 0x18bc356448996c2) (w 0x1ddc3c484b3042e 0x17940738b33175e 0x1cc633c86930a4e 0x13456983991081)) (q (w 0x129c407889d027a 0x1d2c39888be8e97 0xbac20088c316c2 0x29ac1d881c50c16) (w 0x1fcc253880f113a 0x22bc3ea801b10d6 0xec63958857098a 0xd044468a7f07a9)))) (q (q (q (w 0x177422183b50cde 0x210445f8599028a 0x40a8889d074e 0x129c40785df0cf6) (w 0x215a000c86b19e6 0x230c38088410962 0xcbc1bb83290222 0x203c0a88001077a)) (q (w 0xec43f988af094e 0x3f403787168003 0xcf42c4835b04de 0x1c04539868d10ae) (w 0x230c11a8841138a 0xca41a8811112a2 0xef425380f506ee 0xec43f98151065e))) (q (q (w 0x16461240018002 0x1ac452e8019047a 0x19a41d583a90bba 0x30f446180f502a2) (w 0x1fcc000886b025a 0x44358cf30762 0x661bb89508003 0x446243852b0af1)) (q (w 0x54623b847b0b81 0x2ef21d8c5291769 0xcd438343d589f6 0xf562f483d48803) (w 0x2a8a03ec07d1151 0xfdc05244438bc6 0x121e1cf860a88f7 0x20f8c1f10001)))))))) (q (q (q (q (q (w 0x1b0400044a78d7e 0x13ee2bd8000898b 0x20f7c1ef0001 0x1aec00041eb83d6) (w 0x14ce29980008af7 0x2249c4930001 0x156c000455f8abe 0x15762ae80008ab7)) (q (w 0x22b1c5630001 0x15f400045618ac2 0x125e24b80008afb 0x224cc4990001) (w 0x1614000449d893a 0x140e28180008b0b 0x227ec4fd0001 0x15fc00044ff89fe))) (q (q (w 0x7de0fb80008aff 0x2298c5310001 0x79400045598ab2 0x78e0f1800083cb) (w 0x20efc1df0001 0x7d400041f983f2 0x165e2cb800083eb 0x22c6c58d0001)) (q (w 0x164c00045918b22 0x163e2c780008b27 0x14da000c5950001 0x15ac2b345378ad6) (w 0x127e2b5849e8acf 0x142a29ac56b0a69 0x15ac282450b8ad6 0x15ae2b586c28a0b)))) (q (q (q (w 0x1a0bfc0a102fd 0x1a1415e400786de 0xb0e34282c2857b 0xc5a109c1f30425) (w 0x17c420043178a02 0x48604f81208803 0x42027c4f7009d 0x1a1466d401186f6)) (q (w 0x12062f0848089ef 0x332216fc4e505bd 0x1a1426744e58d02 0x16563448bb8899f) (w 0x178628181f70b2d 0x13f40bdc17b1131 0x17341fe865e8d0b 0xbc0ac46bb815e))) (q (q (w 0x11dc23a8442805f 0x622360c4ef0d7f 0x125c33046c38abe 0x1c1e24e85d28e03) (w 0x175c2cc867b02a1 0x19f436188a882a3 0x26404b80930cf2 0x1b0e21a8433085a)) (q (w 0x15de2bb857b1151 0x1f238bc3b11129 0x1d0203ec7170af6 0x2904639855501ee) (w 0x1f3427f836d023e 0x20e425388630036 0x19fc36188a90312 0x1f433c867b0cfa))))) (q (q (q (w 0x26404b80930e2e 0x225421a8433085a 0x19e428d88a880fb 0x10cc33e818907ee) (w 0x24c04c8097085a 0x13ac2bb40f7886a 0x225203ec89500fa 0x125c210451b8d82)) (q (w 0x10822bbc3f709fa 0x61c361c3f709fa 0x125c137889508f2 0x15dc0c441878e2e) (w 0x25c04984d909d6 0x10d4219842d0132 0x16322bbc26f112a 0x221427e8597036e))) (q (q (w 0x22a434686ab0d82 0x195c330804507fa 0x1f444a846508ce 0x13f426341b79142) (w 0xfdc0bd46ab87ee 0x225423c84770852 0x6dc1f38c1b0d0a 0x5ee44a847908ee)) (q (w 0x5ec137851b1109 0x22120bdc8a10e2e 0x11d42ea826f1546 0x6de450889508ee) (w 0x178c1ec89f90b61 0x3dc4548885008a 0x1f444a86650cf2 0x7bc1b71142)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9445732883617782431840),(1,990894183341555753),(2,222653386473476),(3,1153027619761234080),(4,9445602263284059545757),(6,128657491853445),(7,50033685340180),(8,7121267467952061620326),(9,7121204410959806038168),(10,128657491853459),(11,128657491853475),(12,106114483167365),(13,5704785945),(20,60755311598653848641806438),(23,71939646448133430381445222),(26,1613965),(31,13423403111),(32,14362927207),(33,8523522113),(34,17114718310),(37,193140711054053807001964789769),(39,436889297707253777),(40,8523358232),(43,77077654918926805148868755),(45,584378427566128470182600097949),(53,1067472972145860741),(54,900803498022609028),(55,900812294115631236),(56,11543412801),(57,3726467505962992566307),(59,1144003376331268222),(62,2105423),(65,100616925159572),(66,1004350551364132889),(71,864777446627999785),(72,51683154108442),(77,1824000733125787664),(78,130857454583910),(81,10201342041),(82,127556637737062),(83,130857454321766),(84,531478638207057970),(85,990887036314665093),(86,4056937535863762914958918949142660),(87,11678236816),(89,4362215433),(90,468396903785332753),(91,240188176051341563911030865924),(100,3726656682439398301769),(105,4501537032622733172755),(107,1623493642814782324740),(123,936814150280740943),(127,8707732492637753811089),(131,1153027620029792416),(134,6612357715470571326941598606352403),(135,436897548205482015),(136,436897547534540832),(142,1062952328209211555),(144,7674750851107746095244),(146,819742003801809042),(147,7896035226495579521173),(148,963870386419859607),(149,963870386419851410),(151,4649079464410648657936),(153,463918595274367017),(159,100066363891861),(160,110512529809561),(161,4685909893919766388768),(162,3837377684775725506565),(163,90719507546152),(164,8043699253277296402579),(165,972895729294188692),(166,6899870508621260685452),(167,109961968525449),(168,6913040463),(169,9445804936813304217769),(172,1071984267951915110),(174,130855172620390),(176,102265856204840),(185,923333041971241093),(187,783718705347706983),(189,936857031234224207),(190,905324141758152862),(191,1144002826306986102),(192,119859318202531),(194,12886425772),(195,7416473888036236230735),(196,529870376669163829950157144080),(201,106115087179830),(206,774675765320319012),(209,4501271293853754990623),(211,17281708413190526589696146536373886992),(217,864785697729937445),(220,117659959255191),(222,122608030015634),(227,240188478393688630332139708436),(230,1416257950998221217799239996843932277461499908),(235,106115422757021),(238,12349243429),(239,88521357631584),(240,9445602263284059578521),(241,88521357598816),(242,106113677910112),(245,88521223381088),(247,88521223315552),(248,106113677893728),(250,88520954880096),(251,106113677860960),(252,106113677795424),(253,819750800968704103),(254,3579082729849251635217),(255,8707921654818763284620),(259,100067035111527),(260,9445804950007443751057),(261,13422633063),(262,10872856660),(263,4501537034272000925731),(265,7674714822310257369228),(267,7181475932),(279,140200685371446),(287,21103746043025664333762027197412261913),(289,257522056795314166892698214405),(297,468429892758118441),(298,55531511586857),(300,1153027620029792413),(302,92919941062758),(303,2361444474404747755524),(304,96218610196582),(305,100616656707686),(307,96218475946086),(308,100616522457190),(309,100617059360870),(310,819750800968704162),(311,15638012006),(312,128106527785063),(313,128106594902118),(315,38551344259603541972541437687999569988),(319,4095645584566042001416),(325,56631627194404),(326,15905841244),(328,490932494578032665),(331,3800358068347996520473),(332,7084306388422406701101),(336,89070979162196),(337,454896001111892003),(338,179772432990212),(340,3394597273063909433349),(345,15906611327),(348,531478637602889778),(349,122601385664534),(350,69825297080375),(351,396363501956341828),(353,69826370822199),(354,106114213781525),(359,62870636617056572025176197),(361,828762947891437715),(362,224854423322668),(363,454910296507916324),(364,1144007224353341505),(365,824251101054394471),(366,905332389907341457),(367,463918595274367001),(374,7248552027),(381,302093036623936572578303721493),(382,9445602263284059578528),(383,106113879220377),(385,591806674035683027318484590732),(392,69825498636343),(394,572004985391734809),(395,968384431072108646),(397,97318390276254),(398,106114751766686),(400,64987179224166896868991112),(401,11879653534),(404,17114341529),(409,1153027619828457632),(411,1049460773397643367),(417,60755311558114304230326417),(418,4501537032622934810643),(419,8117346603139205333137),(427,3691298838),(431,14647169704821623373842),(433,3984965149814424248325),(448,436899747295649815),(472,53332220223567),(473,3320567072149536391172),(474,905318643394617489),(479,64987179264691596732604564),(487,108312768168068),(488,109412279795844),(490,360328107062009881),(491,257520848017082000808675057681),(493,807172572689278726433300611094),(498,15637749862),(499,13691846853),(500,13423386756),(501,13691822212),(504,179226167279687),(505,179227241021511),(506,179227241136199),(507,118210990497894),(508,14362935495),(509,140203773485158),(510,16040452198),(512,905329639316308121),(513,140201222783078),(514,21103644608691702721597055422102224912),(516,98531291680770756681695240),(518,3984965150914137309189),(520,38387896309800395216330788),(522,2251609940123301666887350513639463),(523,109962437927015),(525,486445941139406884),(531,999917328266731670),(536,481942341511651369),(539,71333449445299046552133781),(540,1824016129241759820),(541,477901076635015016924971253917),(542,112710814679172),(545,3726638666391151517766),(546,11745435750),(547,120407396073604),(548,1148547663123529830),(550,1153027619291472032),(553,61963942288379895728021637),(555,468429892825489444),(558,12550676639),(560,1153052362061488304),(564,71939646024751076688076836),(567,1071967224515027046),(569,463922444504834121),(573,1044953324540182630),(574,56220954281838906400981132),(575,572024230804987995),(576,3800358072196287201305),(577,12953542800),(579,140200685871261),(580,20272836556409234275483298991360442393),(581,128106460422247),(582,6789226065828122878088),(583,9408902454660233035878),(585,14027432032),(587,14027399264),(588,114912455172192),(590,14026940512),(591,941364485729419361),(595,141304358510688),(596,1153061705829851238),(598,129208186880102),(600,572013781484757033),(607,129207046316134),(608,1071984269093052518),(610,17248559200),(615,972895725535322167),(619,454911396825079828),(622,1148528418851520614),(623,970580657874948922719985008662),(624,129205905178726),(626,4685936917166798069833),(628,8781618563517892575334),(630,999917328266346598),(635,69822679605275),(637,122610379333728),(638,119311441666144),(639,119311441272928),(641,119310501748832),(642,119311374549089),(643,129205167038566),(645,119310434631777),(647,140202162593894),(648,102815142985872),(650,990878240020267153),(659,67076987985997),(663,9445881513400602271846),(664,121510732996704),(665,121509793472608),(666,121510666272865),(667,14832336993),(668,6789226070776260657254),(669,9445602261633785397393),(673,7896035226495378194534),(675,1062944630419726469),(678,76773873933023404409249894),(681,12913153249393756520478),(682,828762947690086502),(683,12913288357382577635358),(684,122610245099616),(685,140202699612256),(686,122610244640864),(687,140202699579488),(688,122609976205408),(689,140202699120736),(691,1144036915529629793),(692,1144036915530088606),(693,141304291393633),(694,7416482930424292876390),(695,71937211045518453808709654),(696,968376734759198867),(699,905331284086825039),(701,17249067104),(702,122610379268192),(703,122610110439520),(704,1071984266005733478),(705,70125003020314914723389465),(706,141302076940384),(707,129208187142246),(708,8559861274430962884663),(709,140203303157862),(710,9445732885817342951520),(711,8191345279406278180960),(712,9445732885817342558304),(713,9445732885816805687392),(714,31132717794877668912660484),(715,9445723876418527690848),(719,486447590608248900),(721,4095654622005155168305),(722,140199075274854),(726,729663412841750553),(730,38387896309796549945917471),(733,12214337590),(734,6899798442230055862412),(739,1182081069770131783273432147304732923399446548),(740,807172572763133256171920867363),(741,990894732896059540),(742,12953460894),(743,131403519107230),(744,11879686302),(745,17114341520),(748,486445391383535689),(749,495452590638030889),(750,17114292368),(752,77379369959587935748825184),(757,1450145),(758,12953510032),(759,9445602261634725028000),(761,140750441865376),(764,60147896844955885601366041),(765,14966317174),(766,869295345007566989),(768,633902075020948267349203140680),(773,106114550341789),(788,106115154321565),(790,1648386740300103782),(791,1648378493627318318),(792,1153027619761234077),(793,106114483298452),(794,140200686059680),(796,9445881489759491457181),(797,106114751733918),(798,106115154321561),(800,106114550341785),(801,106115154452649),(810,102264782463000),(820,102815948365981),(833,215425142918505703732775354372),(837,7416419875631530279070),(842,7950996749916597936591788721905699),(843,436899747295928337),(845,572010484829167641),(846,4501537032622934736915),(853,999917328265953376),(856,95668317429913),(857,3837319124235667931153),(858,140750441865369),(861,77379812681441304382668902),(863,454911946580942921),(865,70125630574459423805980768),(866,152284642295812),(867,1751958535203831884),(868,216056316706820),(869,414379000178352148),(870,218255339962372),(871,220454363217924),(872,1806001730732277836),(873,1783468336479453200),(874,869295344739098761),(875,1842015131635269648),(876,572022031244517414),(878,50033685340228),(879,9408902433218614861925),(880,455617249307282388811407106068),(881,1765453937969971216),(882,65289115531160426537730184),(883,1805986334616305680),(884,76774870039184038614515859),(885,1071965574308085862),(886,166077403279976486038812077759233739866116),(887,3726679202636424093732),(888,3252501),(889,140754602934374),(891,3252503),(893,3350807),(894,32644834507276465109377092),(895,3219739),(896,9445795942808189010016),(898,3350811),(899,140201759875168),(901,905329640255856742),(902,3318049),(903,549484788231520282),(905,3252517),(906,828762947555868816),(908,7121267464102697156756),(909,10779734354278851155228553986347839271927728513044),(910,3252519),(911,468429893160771625),(913,3219755),(914,1153027619828375712),(916,3837107434709732958216),(919,1044941227764776999),(921,499956736397221924),(922,1769972933713313868),(923,3252551),(927,3350845),(929,864791195691499647),(930,3285357),(931,3252549),(932,67103352846843505759928384),(935,140200686059673),(936,3285319),(937,3318087),(939,32947139744651717431099436),(940,4095654622005155168302),(941,1783483732595425356),(942,3837138964855463813125),(943,531478637602889783),(944,1837526928123871308),(945,106114214813798),(949,250093207781369743351019282468),(951,8523595831),(955,17282012686477014632390436164749901828),(956,900808995714924616),(957,774708206148550700),(959,727947130590235460932083179554),(961,1153052360249286801),(962,756693807639068712),(963,47832447107097),(966,1144003375592931454),(967,89070240825444),(970,89070912028804),(974,89070240825428),(976,864780198695960640),(980,2109620689871418346621656369348612),(984,216057726263300),(996,729666712316706840),(1011,819744202422255670),(1014,128657491853468),(1025,423386199433338905),(1027,12483526721),(1038,65893984305373307922112576),(1055,92919001022508),(1071,269902364362161546676897349653),(1081,128657491853396),(1082,8043699253277296517204),(1083,531485236082286662),(1087,7416383839136856023180),(1091,71335257415371104779002013),(1109,106115154206864),(1128,64877830266918),(1129,495453140528062505),(1134,8707705472689860993164),(1137,224852409729028),(1138,32039854985043495507607556),(1140,628940037776913478527738871934),(1141,193135270371347694958948777988),(1142,94569275629715),(1143,3984965149814423920681),(1144,486445391383207977),(1147,71335257271255916770336908),(1150,486442091976237076),(1151,14832058476),(1154,7895967658206644846657),(1155,109964048269357),(1156,12348334101),(1157,122604070322294),(1158,122060556427423),(1159,4685909894469454659609),(1160,100065961246871),(1164,32039854985043496313012240),(1165,9445804950007913652393),(1166,101715093749800),(1169,837758600931737658),(1170,572017631654502425),(1173,92919806328876),(1175,97318120980524),(1176,869289847181066376),(1177,3320801259330159706135),(1179,47834460618772),(1183,9445602261633181343881),(1186,828762948092846230),(1187,864747757867892772),(1188,1044941228033253512),(1189,1044936280230928520),(1191,8560118008751278309512),(1192,101166680842373),(1193,8560118009301034098824),(1194,842274297670320272),(1195,50583374045204),(1196,60755754297986471634763909),(1199,436897548071370772),(1201,12885590075),(1208,819750800968704165),(1209,69822948237334),(1212,8523595827),(1215,499958389490360388),(1217,25993897523213369436422148),(1218,59380540940324),(1220,1053962173263970376),(1223,55614572667422756058103893),(1228,3800484172986323378212),(1229,56628540227625),(1230,968375087236694169),(1231,554002134774620196),(1232,328785314464317460),(1233,119859250946199),(1236,7342556307352338620514),(1239,8117436673482216865932),(1240,3136275277845557878804),(1242,3726679202636424093716),(1243,31435797948646748888268820),(1248,382836206641291283),(1249,414379550068875332),(1250,17047142519),(1251,968375087236694163),(1254,9445795942808457650352),(1255,842268248611397716),(1256,76773283538110211515326565),(1258,1153051260939010159),(1260,47832447205401),(1261,963870936913961112),(1262,752158315597078536),(1263,8707655931444423991429),(1266,193135270555792614949463916548),(1267,553993337607725076),(1269,436897548071485460),(1272,31435650374687562276347921),(1273,106114214822036),(1275,3246874668697624141832),(1279,31435797948640151952490501),(1280,8523792478),(1281,7248511027),(1283,905324691513983121),(1285,8117409653533988520083),(1287,95119098486937),(1290,4353827965997123420182),(1291,553993337607725124),(1293,62870636635070971071570060),(1299,633895425966095133300089233584),(1302,671084724667727880),(1304,8560284664479895593158),(1305,995415928669397190),(1307,131400163344502),(1308,13422633001),(1310,1144020420506140730),(1311,7969822190145161576469),(1313,3837377677628765667349),(1314,38387305919409498479984711),(1315,8523710556),(1317,3691397142),(1318,128654404575399),(1319,50583374045252),(1321,141302077005980),(1323,3173164278886158188548),(1326,463042169349179571497212215443),(1327,102265924034625),(1328,14362787959),(1329,1053962173935091798),(1334,257522661147534504764931063812),(1340,29017097651082266016989200),(1341,23576414872910430543740944),(1342,29620711947609596695445539),(1345,257522056942901639629253148693),(1346,38387305910397901178519568),(1347,10256772556582583205911),(1348,6899802946929463296140),(1350,1153052361323290800),(1352,65289410679062857581273236),(1354,995408229403304106),(1355,117657945448533),(1358,486445941139071012),(1359,3984965149813551734820),(1360,3984951630217771032612),(1362,67077457846357),(1364,1058442681066487971),(1365,56628540153878),(1367,900814489178906668),(1368,7379535349597885603898),(1371,141300197458016),(1379,69822948237350),(1380,3837170490052855488520),(1382,292177425354199280776185511940),(1383,47832715681817),(1387,30529029805962833669799940),(1388,33549388792942766262992900),(1389,999917878961684551),(1390,30528623955072464741277704),(1392,56628808704041),(1394,1053962173263904832),(1395,414379549934166035),(1396,923333042709495965),(1397,3837107435809445978117),(1398,14623090117770467913338498048474644484),(1399,3579064689608527872017),(1400,38387305919409498479771664),(1401,698235057715132394369278263314),(1402,64683877601354501627150358),(1403,31435797948646749223813140),(1406,463926291654434857),(1408,69827176439895),(1409,463926292661215268),(1410,69825498636347),(1412,1053962173263822902),(1414,31435797948646749693878280),(1416,32039854998555396720361488),(1417,6789140460047444910148),(1422,1157531219388579990),(1423,436899197540278292),(1425,1053962173263708200),(1427,4353854988144777797702),(1428,531457195313979417),(1431,572024230804987935),(1432,572022030372134943),(1433,2474746156930573076588095393259541),(1435,3505034512886631948292),(1437,7969961822626277163157),(1438,572022027821768727),(1440,572010485097603098),(1444,38387748600715076633305108),(1447,866587045224714681586307809300),(1453,4021804587618616844308),(1455,1360506088001651258648640794274103314287312900),(1456,3247009785483343634437),(1457,770182610449481754),(1461,3579091738698311180320),(1462,3837251552646923583513),(1463,4501505512371600637978),(1466,468400752277372933),(1470,486445941138989091),(1471,533583854794051463074821556128477234724868),(1472,31435797948646747076239365),(1475,3837125451857222836232),(1478,56221544649715656311455884),(1480,13422501913),(1482,1144003376062832766),(1484,995343901865426964),(1485,486445941139406916),(1486,807172572763133262769930436646),(1487,65289410679056260041703569),(1488,982955825293259964260374749202),(1489,554002134774620228),(1491,17614096578917603579824665605880037380),(1492,33551602663468981058895918),(1493,14499672296930857369604),(1494,32040223973968166032490512),(1495,1769961385082691605),(1499,94568000413740),(1501,193135270740314107678650736649),(1506,905319193217540233),(1508,3579064697305511960584),(1509,436900846807425041),(1510,4381532824272802590414346522083366),(1512,2393542227302386215730607370190868),(1514,69826908004443),(1516,14905257468874591666192),(1518,549471593823551514),(1522,31435797948646747076198405),(1523,6789068411250573877316),(1526,70124486763723117422633096),(1528,47152018080079915230937104),(1529,140754603040990),(1530,51989713908682455394680964),(1531,8523792494),(1533,16040058998),(1534,1044941227764793508),(1535,8523620439),(1536,531457195314110505),(1538,4353900032388126613551),(1540,7969822189595405746312),(1542,128657491853412),(1544,32644834507274265884655636),(1545,486439343197167636),(1546,1053962173263577112),(1549,13691822217),(1555,7896071203610115440665),(1556,328789163828871193),(1557,970583378695953346030840692752),(1558,120409074008211),(1561,1144007225158811774),(1562,9445777915215808602288),(1564,70124486732196270763475077),(1567,10872856676),(1569,7969822202789545296020),(1570,101167352037535),(1572,463926292795432998),(1575,999917328065290387),(1579,3726638666391285735444),(1580,70125113998062017867710609),(1581,8633945524040033935514),(1582,1144042962843959422),(1583,9371846778646071795783),(1584,129205167038618),(1586,1144036915731415198),(1587,486444290798067748),(1588,55616823408919120069165201),(1590,60453080139246041629401236),(1591,4787195889158277701776605744422962),(1592,628911625031406149845175746576),(1593,7969961814929762885780),(1596,7121204404911619604625),(1599,274854729092956392677437677604),(1600,628931575259332240216985731235),(1601,56631627194409),(1603,10256777044239291965461),(1605,14832099436),(1607,70124486763723117422739619),(1608,3984965149813551734804),(1609,486444290798067732),(1611,66498447125092136012382340),(1617,549494686386659373),(1618,3246811622151467221009),(1619,3579064689608527888401),(1625,6644228134),(1626,35666558697448435058401305),(1627,11275149396),(1631,10133889062),(1632,4353679326865300561939),(1634,33551602663468979917799451),(1640,531454995149824019),(1641,66498963701488990584733843),(1642,900812295524974729),(1647,864780199165861952),(1650,6383303118964600709204),(1651,572010484829167638),(1653,7895963138111994339368),(1659,139650460008513),(1661,1769979528433811460),(1662,7932942225441276723347),(1663,6862909457681928568972),(1669,92919806705748),(1670,468429893161033796),(1675,864784048261840960),(1681,968384431474786441),(1682,12482936897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2286179 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6de45086bf1129 0x3dc0db81871109 0xec424b40f782f6 0x221207bc0f7112a) (w 0x11dc23a80f70886 0x173a07bc8a1112a 0x165c32b86610ac2 0x306c23284670b1a)) (q (w 0x9bc24b85770852 0x13bc0c4888507ee 0x3dc26984d909d6 0x10b404c80970126) (w 0x1f444a84350866 0x25c0498bad02a2 0x10d4219842d0132 0x12640fc800080fb))) (q (q (w 0x25e0f280ae8127 0x2663e0801b1035 0x3c43e486690ca9 0x26400d80f501f2) (w 0x1dfc39a40f781ea 0x2d3c3ba87730e3a 0x276416182bd05ea 0x291c2968b29158e)) (q (w 0x1f433c84f3067a 0x5ee2eb886c82a3 0x30441a2802701ad 0x5ec2cc867b130a) (w 0x9d410085a502f7 0x19a4424869309e6 0x8040bd418790da 0x20cc552815082f7)))) (q (q (q (w 0x61c438817b0a9a 0x2ba4572850d10da 0x8d4100892f1552 0x212434984f304ea) (w 0x3e43d080e50cd2 0x3dc3e3809901e2 0x169c15c415181ea 0x19f425084f30972)) (q (w 0x21b44ed8833067a 0x21243e380e510d2 0x3c407c87a10cd2 0x54407b80f50132) (w 0x14742b280ae82f7 0x62c03d8195055e 0x2aa444382e905c6 0x3e43d08235125e))) (q (q (w 0x5440bd860d01e2 0x54607b80f50132 0x86a0bdc5d105c1 0x40412083b316c6) (w 0x2e402681390506 0x30040078aed14f2 0xcf433f8b811652 0x179427986930402)) (q (w 0x27741b3418780fa 0x4e409e80fd0172 0x1ec0bd40b9809a 0x1b2437181a1015e) (w 0x9a41328599068a 0x212434982010432 0x13cc2f28b810cd2 0x163a0bdc07d0f8e))))) (q (q (q (q (w 0x13f424c86751732 0x14c53c88610346 0x157c0f78139026e 0xa7c15780af01fa) (w 0x49c62283671902 0x2e4349817b0436 0x19a442481871066 0x3943e384f30bca)) (q (w 0x147c573417b80fa 0x13f424c86cd0b1e 0x14c0ec88610e12 0x157c0f78139026e) (w 0xd9c64080af01fa 0x1f1c0728127188a 0x29b45d341278402 0x30142e182970c4e))) (q (q (w 0x9041348599068a 0x5ec04a82eb024e 0x20cc34982010172 0x2e043348849030e) (w 0x1f1c279800f0bca 0x218204ac07d01ca 0x150c1ec855f0d56 0x19e433d84b910e2)) (q (w 0x20cc27980950cce 0x1f1c3348849030e 0xd34436808f01ca 0x1e8411a81511002) (w 0x3e407a809901ee 0x18a42f7409581e2 0x85c29385c68173 0x1794279852913ce)))) (q (q (q (w 0x424555412780fa 0x129422d877682a3 0x1f42f284b91822 0x19cc1aa85c482f7) (w 0x6260fc85ec830f 0x27920c5c21502ed 0x1f436941a180fa 0x6de03e875a8347)) (q (w 0x1b8a04dc07d0135 0x1f437341d980fa 0x99603e86d68433 0x1cd215cc07d0ec1) (w 0x1f4368434d80fa 0x10b603e86c68763 0x2462219c07d0871 0x1f43ab443580fa))) (q (q (w 0x110e03e8b5e8873 0x2dfa22dc07d1599 0x1f453c446780fa 0x11de03e88ea88eb) (w 0x2eea23cc07d1855 0x1f453d451b80fa 0x153603e86828a87 0x12a2b2c07d15ad)) (q (w 0x1f42ca404b80fa 0x165603e87a88aef 0x1dda2e3c07d11c9 0x1f458845cf80fa) (w 0x73603e81cc8c4f 0x1c6a11fc07d047d 0x1f4244462980fa 0x63c02c803c80fb)))))) (q (q (q (q (q (w 0x524630879d0bba 0x3d41c488530cd2 0x21cc02887d1116a 0x57420983e68913) (w 0x9b44c28489014e 0xe9c1d4860d0c0a 0x63c45a823d05ce 0x318445880510f3a)) (q (w 0x9d4334814910ea 0x2e8a209cd2510e6 0x183424486a707a6 0x22c465b818f05ce) (w 0x104c43a8c61043a 0x147c13a838d104a 0x214c299853110e6 0x15ec5f942e78712))) (q (q (w 0x104e4e28a610abe 0xf8e1f18747036d 0x13140fc81e50d75 0x10a45188c1a8913) (w 0xfdc24486c30b2e 0x1a0e24b826f09fa 0x17b2342c1f10be5 0x7dc0b1806580ca)) (q (w 0x196a355c11f06e2 0x5e42e546bb87fa 0x1afe0f683468b97 0x3392360c5f70871) (w 0x19a40cc819f02ea 0x5cc03585468d8f 0x334c3ce80ab0362 0x19a415085cb0d8e)))) (q (q (q (w 0xe243f7885300d7 0x7e424140ab90ce 0xc8c32f417385fa 0x172e2f887008363) (w 0x21ca363c301015d 0x1972368c61f0c3a 0x12742f646d3893a 0x1b8e0f487ee8daf)) (q (w 0x89418683130341 0x14c24082971592 0x127400044818496 0x10a624b84288dcf) (w 0x4ec13c82371015 0x7bc05183570782 0x174452e82e9038a 0xea42ee87d100f6))) (q (q (w 0x1834501835a8e03 0x145428f80710e02 0x38c07e85dd0cfe 0x22b228ac38910a6) (w 0x1a9c213866f13b2 0xf4306846b07ce 0x1e74092823d05d2 0x28c2ba853d0a2a)) (q (w 0x7142f581ef018a 0x27c03d83b9032e 0x147c33487d1107a 0xef41c382b100d6) (w 0xe24429838d104a 0x65c0718ce48147 0x28c0578511037e 0x209433483870562))))) (q (q (q (q (w 0x28e1c48853071a 0xb841a8831b06f9 0x5d40c7879d047a 0x1ac05183850376) (w 0xe2441288530cd2 0x151a051c3bd071a 0x22b467e879d051a 0x65c0e281ef121e)) (q (w 0x1ac150851f00a2 0xe8c45a80af00f6 0x349433483a5074e 0x1ec0f38196818b) (w 0x4b402888b50bba 0x349433482a10146 0x49603880c5818a 0x28c0c6806b00e1))) (q (q (w 0xb9c232853480e3 0x202c11e8059007a 0x1ac03d8a0f0f3a 0x3d41c688250cd2) (w 0x5e40ba8071025a 0x5d40624071824a 0x1e740ba87ee8147 0x7940fc80ae824b)) (q (w 0xa8603587ee831b 0x1772173c5d10cb9 0xe5c43383a700e2 0x117454440718fde) (w 0x18343ce85470102 0x273c28f86a70146 0x1a343f7866900d6 0x782051c071116a)))) (q (q (q (w 0x29743ce41e186ee 0x75c1ca83930a8e 0x273c28f86a70c1a 0x22d4346866900d6) (w 0x1c6051886700e2 0x1ab424e862305cd 0x1fba051c3950906 0x53c1e6407180e2)) (q (w 0x24c41ba86330be2 0x2b1c12080ab17fa 0x1c44298a470a3e 0x28ca0a7c32b046e) (w 0xdd431c41d787ee 0x1a9c3f7851f0156 0xcac03888530d26 0xa055c14f116a))) (q (q (w 0x1fbc353851f090e 0xe2443386930652 0xeca0a7c07110a6 0x16cc1c1802701b2) (w 0x166c2ff897f0cee 0xbfc0014027867a 0x14ac22b81f1043a 0x2cf428f80270eb2)) (q (w 0x1fbc4b982c30d4e 0x12c45638249048a 0xe24433814f116a 0x2ac405867f0bca) (w 0x22c403888530d26 0x2e2055c6d10a1a 0x1fbc4b180b986d2 0x20f406cc07110a6))))))) (q (q (q (q (q (q (w 0xcac4e640ab8156 0x22c42f18cb71112 0xece1978962829f 0x118c181c30305c9) (w 0x214c1d986590cc2 0xee622080ab00e2 0x2ac18180870fdd 0x1592213c44100e2)) (q (w 0x16cc2dc82ed07ba 0x8d4458879d019e 0x2224174821d047a 0x197424884630926) (w 0xee42ea83b3084e 0x113c055807110a6 0xee60da86c68767 0xa213c0f5135d))) (q (q (w 0x222227c3cd06ee 0x1c9401880c10322 0x8dc1ba863305d2 0x3041dc4089865e) (w 0x9a060c2e905c6 0x1d6412288b1196e 0x12c44b982c3158e 0x22d2013c80b0cfe)) (q (w 0xbb42958027073e 0x1f4433f8b290d4e 0x7c40f4883d05d6 0x1a4c3f780b90c16) (w 0xecc044807110a6 0x23fc22740278156 0x1c44298693004e 0xecc044880b065e)))) (q (q (q (w 0x1c442989630156 0x53c0448cb6804f 0x226013860d0baa 0x123c31186ad1169) (w 0x1b8c392414f8cb2 0x9bc5c887d106ee 0x9c306832f029e 0x64603888530d26)) (q (w 0xf7414280bd0811 0x1d4c04d80050452 0xfd41ee82a4800b 0x12144ec83d5081e) (w 0x114194865d0fa2 0x1e4431786ad116a 0x6a406a804b000a 0x2224458860f06b6))) (q (q (w 0x202c1228c0104de 0x1a4c197814f07ca 0x2240c883590c1a 0x19fc013838910ce) (w 0x160388853067a 0x21cc35684491169 0x10cc3c4850d0c5e 0xb943938723010e)) (q (w 0x141c1829f054e 0xf944058c01048a 0x22c40a786150c1e 0x1a4c30682c7065e) (w 0x9c1c4886706b2 0x214c3f7833d0cfe 0x266c405400580e2 0x214c19e82370097))))) (q (q (q (q (w 0x12a044c00500e2 0x1834060872506ea 0x1c4429833d004e 0x258c1978089000a) (w 0x1641e807110a6 0x98c1f2832b0529 0x12013c23706d6 0x7e4003400581b2)) (q (w 0x7e41e6404b8bda 0x2261c6886680e3 0x139205ec38b10a5 0x134206ac4e30a8a) (w 0xd4459d813f0afe 0x320c45840d9879a 0x214a09fc005104a 0xdd41c587ef0012))) (q (q (w 0x20940448005104a 0x1cba004c80b000a 0x19ec4c285c3043a 0x220a7c5d70b32) (w 0x25c0004009827e 0x125c2af8093073e 0x7942b080008127 0x1fbc12c8852812f)) (q (w 0xe5c05e413f8716 0x2ea20c8c005104a 0xd643568a010492 0x2e820f2c68d0cf2) (w 0x2bbc1898ca701a2 0x792152c435036e 0x10c4353867308ae 0x202c65b82270e3e)))) (q (q (q (w 0x4fc1b48375107a 0x22d434688b10c2e 0x1441280090322 0x1600288250112) (w 0x592004c55b0de5 0x13f4049408983d6 0x4fe0f780ae8127 0x64607781170e31)) (q (w 0x2714131899d1179 0x7961bc867b0cfa 0x16e21d9ca0f0ff1 0x20bc30b8c91058a) (w 0x231c2f183d90766 0xb6443842c5916a 0x185c41742c5858a 0x1fe416cc8c7141e))) (q (q (w 0x231c1bc8be68767 0xece1d987f901ea 0xee61318c450a71 0x140429489c31179) (w 0x9844a744098a06 0xc8c0778c088893 0xde4014829b1866 0x231c2eb85d500d2)) (q (w 0x5940bf80ae8053 0xa412e8b951812 0x231c2eb844903ca 0xa61bc80690baa) (w 0x224c45a83b30812 0x1ba429a41e5858a 0x65c619846d037e 0x3d41bc83510332)))))) (q (q (q (q (q (w 0x1ac40ad81b90d62 0xee422487f901ea 0xde42ea85d70282 0x14042818069118e) (w 0x267a0dcc2c51126 0x3d416c8aa503ba 0x77645a88c706f2 0x1fe20bfc17f0e29)) (q (w 0x140c0dc81dd83ba 0x5fa0dcc2c51126 0x7720bfc321023e 0xb1444981b90052) (w 0x17c424b842a8053 0x22607a808883bb 0xf4c0dc802903b9 0xb14449806903ca))) (q (q (w 0x13ac04487f88053 0x1a401484d3116a 0xa61bc82c51126 0x6b417a897f025d) (w 0x285462485c10d66 0xfbc2cc83d908e6 0x6b626287248113 0x185c294882f03e2)) (q (w 0x6e62f18c910976 0x18cc10e82d7105d 0xdd40dc80e506a2 0xa43ed801b10e2) (w 0x131430041b98ff2 0x24dc28f852903e2 0xafc2b241dd8976 0x20bc30b85b70ce2)))) (q (q (q (w 0x39c1a88633043a 0x1b740ee80e501d2 0x1f6c00d887106ea 0x6e60dc87f90052) (w 0x2ff403b820704b9 0x8dc17186330be2 0x183430b882f125e 0x4042b241dd90e2)) (q (w 0x1a4c19e835b0cee 0x304c33484ab10ba 0x18cc0728077001e 0x21c43fc83e107be) (w 0x79601487db0036 0x39460985290989 0x6c438837506a2 0x4a212ec0290fb6))) (q (q (w 0x38c1ca86090982 0x9cc0ba8c5b070e 0x874619834f130a 0x20bc1c5885d04ba) (w 0x21c43fc81dd03ca 0xf6444989c50036 0xa43ed88470372 0x197c47e84968253)) (q (w 0x21c419a814f0c46 0x53e01487db0036 0x53a0eec1dd0ff1 0x17c40ee89851212) (w 0x1f6c00d887106ea 0xf6444981290052 0x1114305414f8372 0x1fe419a8375079a))))) (q (q (q (q (w 0xa43ed801b10e2 0x13cc4638129029e 0x4a645a80290fb6 0x217411b838b105d) (w 0x53e43881290722 0x2fc4e88aa50989 0x96c2f683c90526 0x1a4c0a7835100ee)) (q (w 0x18c41c888c710ba 0xdac43887f9116a 0x6c45a41298252 0xa43ed8129029f) (w 0x19a403b81968053 0x1e342298c5c8253 0x4a41c2817502f2 0xe4c3058395063a))) (q (q (w 0x19a4438848300f6 0x6e630e81fe8253 0x125c0f585030b2d 0x7961148aea83bb) (w 0x6e2094c3bd0251 0x112c0a4878d0102 0x4a633481290882 0x16c40a283df0b8d)) (q (w 0x85c5be86a70cd6 0x88419f8a7c8293 0xd620dcc6cd0aca 0x6e410881ff848a) (w 0x52430a81b70b8e 0x91436441b9842e 0x1ec467d83590202 0x68439b85c88423)))) (q (q (q (w 0x68608481050346 0x2c42fb82f515e1 0x120c50086ad06b2 0x12e262804a84bb) (w 0x18ba05dc0bb0ae5 0x2ec2ba42738bee 0x1f1c1ba87be8177 0x1cdc0db42bf923a)) (q (w 0x23e04787e4858b 0x28a16cc4970cad 0x173a051c60d098a 0x1794346852705f6) (w 0x1f9408387e285f7 0xe141c587de870b 0xece1de84c50e4a 0x1026188837703ee))) (q (q (w 0x1f94227c12d00a1 0x140c54844098812 0x1a3405187e288a7 0x28e08489730fca) (w 0x166c1d8854b0985 0x115e2d984570ce2 0x1ef2189c31308e9 0x2492231c40913b2)) (q (w 0xc4c14244658e66 0x118c232851b0276 0x154427381090622 0xc4e20487bd1006) (w 0x5ca231c4890b25 0x4244b987e3156e 0xeca0b9c7e506ea 0x1f940848137038a)))))))) (q (q (q (q (q (q (q (w 0x159410e85b6826f 0x12cc07480e713e6 0x185c523813701ca 0xc441ba81730fbe) (w 0x1a343fa852709ce 0x200c2a5801b0fca 0x4de20487bd0fde 0x1fbc00d82270625)) (q (w 0x1f742f284090f7a 0x2f420b9c7f5026e 0x1b3422b834101ce 0x2df41c787390e76) (w 0x5cc3ef80a3148e 0x4dc3ee85e51702 0x19fc3f787f50036 0x4244b984e70622))) (q (q (w 0x15a2051c4090f7a 0x10fc24985930386 0x5ce24e8482826f 0xddc284890b0b21) (w 0x7c425e867f04b2 0xc4e18884c50d1a 0x1424401853d0b21 0x17321d9c4bd0f8a)) (q (w 0x3d41e681990376 0xc4c1d9445786ee 0xc44262800503e2 0x1f0415f87248627) (w 0xc4c1bf838b0006 0x14242c8853d1006 0xef425e800508ae 0xc4e18884c503e2)))) (q (q (q (w 0x125c2c9853d0edd 0xc440f884c50626 0x164424b85088627 0x126400043b38b26) (w 0x78c057446583ea 0x190c00841e383ea 0x64417f87948023 0x194c0ad8a1b0062)) (q (w 0xa4c14e825b06ca 0xdcc19a85ed00c6 0x18f400340638c7a 0x11b409b406380c6) (w 0x19040ad408d811a 0x1b9209bc3730732 0x1b9c2f641918732 0x12a14ec1f7098a))) (q (q (w 0xe7445688b501aa 0x11d60088373138e 0x18c424e808d0425 0x3540fb84c50bda) (w 0x2674456839d116a 0x441b9879d0462 0x286a046c0630512 0x3540fb85ed0dae)) (q (w 0xe7408f88b5115a 0x23401b8033026e 0xa3c008888908ea 0x642046c0630512) (w 0x17c404640d586e6 0xdcc3218952811b 0x46c31d8bec8323 0x18c1b98037026e))))) (q (q (q (q (w 0x3b43f74037811a 0xdc3ce8117026e 0x18a01bc08d0322 0x2361b28137069e) (w 0x23420085050095 0x17b424e859681db 0xa7426285690a2e 0x3b41cd81f7073a)) (q (w 0x22e457b888a826f 0x28546738c5e8323 0xf2c0b280e50322 0x19ec10e839d0d6a) (w 0x18ec14d85d50022 0x3f404683730736 0x4dc27580ed01aa 0xa6c2f88063006e))) (q (q (w 0x2341b9839b0c76 0x1b541b9808d133a 0xde02e8c388023 0x1fc4008890510d1) (w 0xa41d38a5e80bb 0x1f92031c12d00a2 0xd440c28d1719fa 0x440318cdf0106)) (q (w 0x18e1b9811f128a 0x172046c1f502c5 0x140c214405d80c6 0xe9467b406380d2) (w 0x3560968051075e 0x232076c36d1885 0xd9418280af178a 0xdb427f8c72811b)))) (q (q (q (w 0x17542ef858a826f 0x18e2f8806282c7 0xf2c090c49b0241 0x2c42f641918bda) (w 0x209c355881e8427 0x8c626c84ef0f82 0x13bc41585290ed5 0x20bc1d381848513)) (q (w 0x232147c81b0086 0xa3c412408d8a06 0x9a4137847a851f 0x116422a840e84d3) (w 0x31642eb892a8537 0x17542f683690e16 0xd3e5db8350853b 0xa3a1b2c5cd0799))) (q (q (w 0xdce14784c50666 0x2abc3bd862b08dd 0x12ec07c8af10c46 0x18543ef86af0d5a) (w 0x3944158aa50c1e 0x2c4412852906a2 0x206434c86790bda 0xa3c1ce882f0722)) (q (w 0x1f7a1a7c34f06e6 0xa3c2f6837383da 0x13ac118434f869e 0x209414784d309e6) (w 0x63426283648463 0xa3c1b2c3990736 0x75c2b384c68853 0x75e1fb812d0006)))))) (q (q (q (q (q (w 0x68a190cbc50641 0x2b9c5c086cd0e66 0x20ac10086ad1662 0x177c28f89c70ef6) (w 0x1fec0eb80030316 0x874412802d00ce 0x17b40588231069e 0x206434c84290cf2)) (q (w 0x1f041ce882f0722 0xa3c1cc839b0642 0x2e0410b85c688df 0x20ac2868ae70a4e) (w 0x11b43bd85350402 0x62c00185df138e 0x1f0434c83990ff6 0xe4440c88250a52))) (q (q (w 0xcc147839d105e 0x10aa019c231069e 0x33401985f1006a 0xf242f684290936) (w 0x11bc1cc839b0642 0x1fea236c28f0796 0x10a4236870b03ae 0xc843e0839d0722)) (q (w 0xa3c1cc839b0796 0x1e441398b7c83af 0x1ccc0d1809b0d9a 0x2b9c41585e51702) (w 0xc28f86ad1662 0x8c4412870b0ff6 0x19e42f680b1043a 0x20bc1c888190d32)))) (q (q (q (w 0x11b63e0828f073a 0x3f40238a2d19fd 0x271c58e80cd14a6 0x1fec0c580330006) (w 0xf2c2f68399069e 0xa3c1c887c10792 0x26a421240338462 0x17c45038599006a)) (q (w 0x24ac14e819100ce 0x75c236849b0066 0xe64118834f0642 0x10a433c85ed0736) (w 0xa3c1e5839d105e 0xcc58288268067 0xe7441783911032 0xa3c1998429051e))) (q (q (w 0xce14785ed06e6 0x87441282890ff5 0xcc40f8231069e 0x142c01f84cc806b) (w 0x209c01a801104c6 0x1a6401983671602 0xce14783911032 0x9d40a3812315e9)) (q (w 0x3f4118834f104a 0x2db2019c0350066 0xe7441740358bd2 0xa3c1b2828f0066) (w 0x2d6a019c28f06d2 0x183c41541238a5a 0x125c0e389568317 0xcc40b881f07e2))))) (q (q (q (q (w 0x103c00f822c838f 0x93c0e383d91606 0x188c24285c30b82 0x1c4c39b86590cc2) (w 0x4b404c87fb066a 0x166401988170cfe 0x8741ba80d8803f 0xb7c581895f104e)) (q (w 0x17c440f8aaf007e 0xcd436f86bd003e 0x205c09680990ff6 0xf94247401f8066) (w 0x183419a8439003e 0x48c0db812d0132 0x26200fc82f0ff6 0x174a06cc12d072e))) (q (q (w 0x2ca460084350162 0x26441780d91032 0x19fc00f8123025a 0x2aba00fc033102e) (w 0x19fc25d86290d06 0x209c2f28033102e 0x3660968099098a 0x2abc24b84fd0b2d)) (q (w 0x147c3ef81f102f6 0x4b404c84c501b2 0x36641385e517ca 0x49c577833f08b5) (w 0x49e2f28be50cfe 0x135c084815107b5 0x19fc21c812701b2 0x205c09181b70e6e)))) (q (q (q (w 0x93456341278066 0x171c0e7838f08f2 0x14a41f084a5016e 0xd3400d895f13d6) (w 0x7c34684330e7a 0x10e40938033102e 0x7c41e6401f8246 0x7c26283750fbe)) (q (w 0x6c09387fb125e 0x62c007812d0132 0x206c17f87de803f 0x178c4db8389043a) (w 0x209a05bc81f155e 0x206c04986770942 0x125c29785990712 0x205c19e857b0cfe))) (q (q (w 0x1f0430680b70066 0xddc31a4093803e 0xd7c25c40b783ee 0x49e33a833f0682) (w 0x5ee0198a4b102d 0x71e07a837918d1 0x9142e3810b04c9 0x1fec2f28be50492)) (q (w 0xd642ee80b1038e 0x20643ef817b01fa 0x7c3e0867f0126 0x6dc21c81270572) (w 0x205c417800f0246 0x1a7c4f340938066 0x11427440938126 0x904122824f0ff6))))))) (q (q (q (q (q (q (w 0x1b341ac8033102e 0x19d42528827103e 0x6dc21c83d907c2 0x48c4af89eb12ae) (w 0xcc40b867f001e 0x24e0498529105e 0x42e26281f70799 0xdec4978aaf12be)) (q (w 0x7c028881b0f82 0x9041ac41c78126 0x49c3e081c70802 0x10e4028881b036e) (w 0x205c33f800f0246 0x49e049801f0066 0x14a44f584a50371 0x19fc2f28be5001e))) (q (q (w 0x20e3c033102e 0x19fc24b85031216 0x315c25285ce83af 0x7dc0eb881f155e) (w 0x17945f281c7098a 0x14440d81270ff6 0x1a3400781230872 0x1f0401988170126)) (q (w 0xd0434e401f803e 0x7e0c5801e8127 0x20bc18980d91055 0x2640f88003072e) (w 0x14a4296851f0f82 0x205c3fd8c130fbe 0x115a06cc01f0066 0x206a093c1eb098a)))) (q (q (q (w 0x4b428f812700a2 0x304c29487df01b2 0x324c415418b803e 0x20bc2bd81dd103e) (w 0x14a43ef80d90316 0x36600f8c130a3e 0xe7c0c683750c69 0x1f7a0e3c0d90317)) (q (w 0x304c28f859103d6 0x157c0e3809909fe 0x2aba0ebc57b003e 0x147c49b87df03ba) (w 0x15ec00f80991826 0x71e0e381d7104e 0x11320ebc1f10fbd 0x3640eb84c5066a))) (q (q (w 0x364021881a81b3 0x7c47e81c7105e 0xcf419f825e803f 0x97206cc033102e) (w 0x15042e341c78d1a 0x2b1c2c482bd049e 0x183c06c81c71032 0x1f040748a470c2a)) (q (w 0x1bbc40f85f1077e 0x20bc3468311104e 0x19fc26286bd0a52 0x7c0728033102e) (w 0x71e06787df077a 0x16640ce84af0ced 0x182c19e8693088a 0x71c12c83cd1032))))) (q (q (q (q (w 0x1f7c1a8821d028e 0xcc40b867f125e 0xef413a801f01ca 0x20620cec82b06ea) (w 0x14a40f583891416 0x2aba0e3c0e50a3e 0x293c358853508a6 0x110441383a9192e)) (q (w 0x15c0ba8c2d0ae2 0x8ec41781c7030a 0xd4402881470466 0x6c13a80e50fbe) (w 0x67404c83791036 0xcfc3624057803e 0x1a84049867701d6 0x67625780250b4e))) (q (q (w 0xd74120824b0805 0x19bc34885c701a2 0x2abc0ce86a716fa 0x179400f802507be) (w 0xcc40b867f042e 0x1fec00d8051105e 0x5140dc41c780ae 0x1b7425a8671094a)) (q (w 0x19fc40d85e5038e 0xcc40b80570ff6 0x3440bd41c79056 0xcc40b801f0682) (w 0x167c5be80230b8e 0x7c25986a50b72 0x5ee2f285250a5a 0x51434f80930b9d)))) (q (q (q (w 0x20aa0ebc5990b62 0x15c3fd81c702f6 0x20ac29681d682f7 0x1fec2ef801f0966) (w 0xcc40b867f00ae 0x75e1a08cc0838f 0x7600e80230501 0x71c2d78a031335)) (q (w 0x205c02b87fb1056 0x34342e741c78066 0xd343d880a883bb 0x1ccc30783190e5a) (w 0x71c4cc8985016a 0x176c0ee84af07be 0x75c00e882b0b32 0x7c33f824b0bbe))) (q (q (w 0xcc40b80570ff6 0xbea054c17b077a 0xc2c247882f01b2 0x5ec1de81d704fa) (w 0xcc40b867f1486 0x9402b87fb0bca 0x2abc137860d003e 0x143c41341c78152)) (q (w 0xd543568a15105e 0x1a4413983f30cee 0x238c2e3878b0eaa 0x914054867f0d9a) (w 0x1fec01988170492 0x18d441740a980ae 0x1f7c346837703d2 0x2a407380930f82)))))) (q (q (q (q (q (w 0x5ec30785a7038e 0xcc40b867f1486 0x9402b87fb0bca 0x2abc1ec83df003e) (w 0x71e18584688153 0x7c25980a90835 0x2a602b87fb0bca 0x1f0407480e70b29)) (q (w 0x14b429487df024e 0x2a436e84b50a3e 0x17940bd801f1486 0x772054c0570ff6) (w 0x1f02074c671094a 0x8c63ef80e705fe 0x3a425a852d0b9e 0x15c3fd85e502f6))) (q (q (w 0x7c0548023043a 0x1a3c34881b6849b 0x96406c867684b3 0xf7c2d582310d9a) (w 0x8c110824d095e 0x7c33f80a9043a 0xcc40b80570ff6 0x7e415817b077a)) (q (w 0x185415c403389de 0x22a02bc2170d4e 0x23b44d1847d087e 0x2e7c034848317ea) (w 0x594016815f037e 0x13bc412402d83d2 0xbfc269802d103e 0x7c412402d86ee)))) (q (q (q (w 0x7a016c02d0117 0x3d401640a989d6 0x209400f84f30f82 0xb624b865c803f) (w 0x41427b8549035d 0x157c23285dc81b3 0x209c417817b8af6 0x1364054881f00a2)) (q (w 0x2094019801b0132 0x134c1c48819077a 0x17c432c40338116 0x8443a6408b925e) (w 0x26633f8afd07e2 0x2a628181f702c9 0x206a06cc1c901b1 0x7e3ef8033003e))) (q (q (w 0x4fa019c53d0b25 0x128c2e3413f83be 0x12d20d7c4b5094a 0x74c0ec42118a42) (w 0x107c03641cb8396 0x74e13786c280db 0x125c2dc898507a6 0x74e24b81d28463)) (q (w 0x522126c3d70c4d 0x5262948ae705da 0x159212cc32f003d 0x12d212ec0e70a5a) (w 0x13c4586425f81d2 0x97a139c0530bce 0x179c27883d91702 0xa262f7801e84bf))))) (q (q (q (q (w 0x168412387511739 0x45608a89830df2 0x19e4294847f00ad 0x293c01280ea851f) (w 0x78c00040eb92ae 0x10f42238534853b 0xbee1f68afc85bf 0x22b2185c6891799)) (q (w 0x562189c7d30036 0x223c45c83f7008a 0x1f5a190c5e90baa 0x541e843338036) (w 0x17821a7c017001a 0x136c09c4355892e 0x11ec45c435f8212 0xfdc45c43659472))) (q (q (w 0xd921b3c5e51472 0x29a1b2c5e50baa 0x19fc2ea868d146e 0x92c2f28321118e) (w 0x2ebc26f43218482 0x1af425443738212 0x92c120858a8737 0x10c65b43bf8baa)) (q (w 0x17941df88c704ea 0x1f5c0428cb68793 0x131424b83550b26 0x184c0e643558622) (w 0x255c1978025003e 0x293c30684590cc2 0xc44262867f148e 0x12241aa851f196e)))) (q (q (q (w 0xc4424b83c910da 0xc8451c83bf118e 0x9d42ea85e90bca 0x9920e6c24b048a) (w 0xc862a484f513e2 0x49e28f81270fe9 0x21da14ec4970539 0x285c293432f8cf6)) (q (w 0x19fc0ce435587be 0xefe13784c0833b 0xcba1e4c783003d 0x13f402043ef87de) (w 0x9bc24444018856 0x1443e34403892e 0x90431186d8881f 0x2961fb80a50982))) (q (q (w 0x107e14b8b7514ad 0x2bba214c5df11a5 0x1d543648265003a 0x26c5ec443d8e9a) (w 0x6b60d6801e8137 0x111e0fb843f86ee 0x115e3de81090fe1 0x8643ba85570175)) (q (w 0x12dc54386f90dee 0x8662758957163e 0x2002150c2a1003d 0x7a232c83300ba) (w 0xac400f42e185c2 0x11a61f085c68563 0x1b2208ec11d003d 0xdcc3a6835f0092))))))))) (q (q (q (q (q (q (q (q (w 0x285419f834107e6 0x27da1afc10913b2 0x1204555437381ce 0x171408483f087e7) (w 0x1b243a68cb306ae 0x92c6688225043e 0x1240d08aaa843f 0x87c14080b50e66)) (q (w 0x92c2ef842907e6 0x1ccc18c421f8cfe 0x91c2e180b504fa 0x177c1a685c70e5a) (w 0x1345c342258cf6 0x14a4541895e87e7 0x11b4484895e88db 0x11d61c582ac88df))) (q (q (w 0x2aac07e8adb030d 0xcb400f41879336 0x8de11b801e865b 0x7a195c32b003d) (w 0x8d400f423d847a 0x8e611c801e846b 0x7a23cc61f003d 0x237400f447b8c3a)) (q (w 0xba6174801e88fb 0x7a171c2e3003d 0x21c00f407f80fe 0xb96172801e810f) (w 0xb02240c8f7003d 0xb1c19d42c1858e 0xc9e193801e8677 0x7a15ac2b5003d)))) (q (q (q (w 0xb1c31040818102 0xade15b801e890f 0x7a18fc31f003d 0xabc00f43318662) (w 0x1e603c801e855f 0x7a03dc07b003d 0x252400f44899296 0x12a62e8801e8923)) (q (w 0x7a257ca95003d 0x207400f431d863a 0x13462fe801e896f 0x7a07fc0ff003d) (w 0xb1c52644d78e4a 0x137e5c6801e89b7 0x30b2272caa9003d 0xb1c62d44e7858e))) (q (q (w 0x13de474801e89d3 0x7a282cc6f003d 0x277c00f4437886e 0x143e319801e8a13) (w 0x7a28ac669003d 0x297400f43b5876a 0x5060a0801e8a37 0x7a290ca0f003d)) (q (w 0x16c00f452f98c2 0x5360a6801e80b7 0x6ca041c083003d 0xb1c0c241b3858e) (w 0xd1e1a3801e830b 0x7a163c2c711d9 0xbf400f443b8876 0x141e283801e85fb))))) (q (q (q (q (w 0x7a18dc31b003d 0x6400f41818302 0x14e64a8801e8033 0x7a060c0c1003d) (w 0x78400f4027804e 0x316062801e83c3 0x7a055c0ab003d 0x2e400f45478d7e)) (q (w 0xc0e181801e8173 0x7a2a8c6d1003d 0x1ac00f42e785ce 0x4a6094801e80d7) (w 0x1f9200fc037003d 0x2543f240378712 0xcce199886c812b 0xbe1728303005d))) (q (q (w 0x34181c5ad0f91 0xf841214557802a 0x158611b88108487 0x1f0a199c3331161) (w 0x159e419883d0036 0x1f9c1e88ae10ad9 0x6e412581d68ad3 0x255c0ce8a4e8adb)) (q (w 0x15c63498529154a 0x15fe19e838106b5 0x17941ec84ef0b9d 0x5c4254847c8b17) (w 0x9a2c8c52f031e 0x5c2ab45a18bae 0x1a343498a3c8aaf 0x14d403b819e8b57)))) (q (q (q (w 0xb94220844b056e 0x1a9c03d860d0902 0x1fe445a85290716 0xe642f6839110ba) (w 0xade014881480ef 0xe7426285ab00ed 0x16b603d85d285cb 0x16de3e5801b1111)) (q (w 0x93e12782470ff9 0x41a081c10307b5 0x21721edc48303f2 0x21c410f812915c2) (w 0x12fc62e45c18036 0x180445e85330a62 0x1704279889306be 0x6c43884c503e2))) (q (q (w 0xfd456e88c68b87 0x14c27986c90e9a 0x7fa2e4c029102a 0x4242e481ff867e) (w 0x170c029813b06e6 0x1a144e288470b82 0x21c42628b610ff2 0x205445a801b09e6)) (q (w 0x52445a45c18052 0x20542f284f90293 0x231c30b85c10052 0x26412581e48b93) (w 0x21c01740998bca 0x21c43fc82590252 0x12fc45a8c5d0036 0x224c04c826f07ee)))))) (q (q (q (q (q (w 0xd4c2e48029102a 0x1f445a402f917a 0x14fc46385e5005e 0x148c17685750c1a) (w 0x13e401488150d22 0x1da017c50d0b82 0x1fe412c80b90796 0x1a4445a801b10e2)) (q (w 0x17242e0802f108e 0x97c110824c805f 0x2e629484f90bca 0x10e43538693071d) (w 0x15e457385c70172 0x22d400d8b610a52 0x205401782b90e7e 0x170427c85c90052))) (q (q (w 0x14a410b88c6805f 0x22d20f2c8b50b82 0x1144353866d096a 0x13e4295857908aa) (w 0xbe0f2802f0b82 0x79619a836f0dc1 0x2e445c083730b9d 0xf6412f80530a5a)) (q (w 0x211c45a85c307fe 0x231c2f28685138a 0x20540a78871098a 0x31c20a7c7f90052) (w 0x85c02b88e30546 0x14a45c08ae70a4e 0x4a442e8693116a 0x185c0a4424d90e2)))) (q (q (q (w 0x5262f284f9049a 0x2ebc14282ef03b1 0x4d459985af0502 0x217445a800f0dba) (w 0x1a4417686170252 0x1fe42f284f90292 0x7240e781d110e2 0x1da09ac14f005e)) (q (w 0x19944e2871f04b2 0x7142f281350cc6 0xbc0a781d110e2 0x1cb2017c8c7056e) (w 0x12418c81a11756 0x1ccc14080b504fa 0x1262ef824b0cfe 0x334413d8151083d))) (q (q (w 0x92c33985c5067e 0xfc40848ca680ef 0xa0c178843d0136 0xcfc2e280771792) (w 0x266c1258cd10ce6 0x19fc2ef8429077a 0x2c424f407789f2 0xbc404d865f08c2)) (q (w 0x14c14b82711792 0x188c125827507fe 0x4d403b8048826b 0x1af41de84f90852) (w 0x1bca03bc259005e 0x11ec00b80030a2e 0xe5c0f680ff0876 0x4d602286bd0792))))) (q (q (q (q (w 0x8a43f1833d08b5 0xe7c05881350fea 0x4b410e83a10ba6 0x26a0a4c3970cfe) (w 0x1f8c6148b291802 0x174c33f80b10fd2 0x53e1cd8397077a 0x174c1cf834b0269)) (q (w 0x5240a786390742 0x4b435e825900ee 0x2f542e34077805e 0x87c0c587dc826b) (w 0x2dc3de839d0fc2 0x266c1ba87dc816f 0x7e43f0833d035a 0xe5c2e9839d0fc6))) (q (q (w 0x87c03b40b7816e 0x1f743f087bd0293 0x2dc1ba836906ee 0x52405b414f8ff2) (w 0x1b426641498ff2 0xa5406e848b017e 0x142410387950526 0x1fc430682e305d2)) (q (w 0x4c07286cb1826 0x14a419382370a1e 0xd4c096814f09d6 0x5243ee87f9016e) (w 0x1b630b87f48027 0x1fd40a4c5d7131d 0x13ac294801300da 0x4e0a787f9016e)))) (q (q (q (w 0x1fe4009839d0fc1 0x53c3a787f88027 0x120a009c0130f7a 0x4643f483cb0686) (w 0x1f8c3f88b0303c2 0xb6c3f084b10146 0x1f7410e82350f2a 0x1fd4009850f06a2)) (q (w 0xf8409a406d8032 0x6b4275846f068a 0xb8c3f182af0c82 0x1e541008235023a) (w 0x6412c806d01de 0x166430b860f0c2a 0x1a3433d87f50bae 0x1c3a036c60d0026))) (q (q (w 0x16d44f5838f02d6 0x1a341de81ad0a52 0x3ec06780c1001e 0xb8c174829f0062) (w 0x1ef427980e504b2 0x3ec0678224816f 0x8dc11e82430fba 0x1cf438180b7043a)) (q (w 0x39400784330762 0x4c2eb8599077a 0x2de3de84f30cf6 0x2f5431184c50059) (w 0x33c112868d0d5a 0x2e0458187950fd2 0x1f7410e823d046a 0x96405b850f06a2))))))) (q (q (q (q (q (q (w 0x166430b860f0c2a 0x4c1de867b0bae 0x1b43de84f30c1a 0x1894356402d8fea) (w 0xf8425585250886 0x17642d886a70a4e 0x1fd42eb8599068a 0xb4009868d0cf6)) (q (w 0x1b41c887e280db 0x87434587e880db 0x26142ec8393072a 0x87c3f187dd0fea) (w 0x1ef403687e10716 0xcfc33b40b7805a 0x103404c84ab01ae 0x26142ec85b10126))) (q (q (w 0x1fd433d85d70b32 0x1f840518a47016e 0x4c34687bd00da 0x7dc0d6406d805a) (w 0xb4009868d154a 0x131408340b780da 0x2a940fb838b0fc6 0x1b401680130d1a)) (q (w 0x1cfc15c402d816e 0x14b4292806d871e 0x15c3fa40b7948e 0x186c1ec80988183) (w 0x1d14060842f0dba 0x1a941c7873b0e7e 0x2dc27980a30d1a 0x87c25884290c4a)))) (q (q (q (w 0xddc3de83750fba 0x4c01683690fc2 0xcac08e4013877a 0xd4429c80ef0f2a) (w 0x1f72016c23706f2 0x183401640a38282 0x7740ce800e805b 0x16640a280930372)) (q (w 0x177c35286a10cf6 0x1fe41d387e0816f 0x1f743fa8043016e 0x1ef41c68807005a) (w 0xb600987e50036 0x1ef4021817b0ff1 0x4c3f288070036 0x13643f884eb09a6))) (q (q (w 0xb601684ef0fd2 0xdb406a808d1339 0x2de33d8186811b 0x1dbc3fc40c18bbe) (w 0x28a067c53d0abe 0x1f841c680cf0182 0x6c3de84ff011a 0x1fd2046c0130fca)) (q (w 0xb404687e90bb2 0x113c1d387f8811b 0x6c3de88070147 0x7ea060c0130fca) (w 0xad413a821b0752 0x3bc19f879501ae 0x1a8c1a886770126 0x26144c7840d043a))))) (q (q (q (q (w 0x14e43fa85d70b32 0xe243f184a10cf6 0x10243fc802d09b2 0x2343f880c10fc2) (w 0x1f941c6801b0f7a 0x55421140cf8026 0x147c2bd84970b2e 0x1ef4281802d0d4e)) (q (w 0x3ee00987e50036 0x1a8c4f381d70b8d 0xf7c07d86910d1e 0x10345be87e907a6) (w 0x19ec2cc85d90b62 0x1fd412585df005a 0x10406783790fba 0x1f8420487f909b2))) (q (q (w 0x1ef404687f10182 0x10600987e50036 0x263c1bc856d0fb9 0x12d401287f50bae) (w 0x2a9433686911826 0x13ac40380a30fc2 0x1ef433d80410a52 0xb400987e50036)) (q (w 0xb61b6848c8027 0x2daa020c32b0b95 0x4cc089408d8a7e 0xf0405981a500aa) (w 0x1b6c1a08aab0036 0xa0c4cd87b10dea 0x15612585df16ea 0x17742ad83c90fd9)))) (q (q (q (w 0x141c022857b0de6 0x10d412481d68167 0x6c087895701d6 0x6dc37884eb0cfe) (w 0x9f410282aa8183 0x33e187824905ee 0x189c1ab827915b9 0x2fc41e085790702)) (q (w 0x3041fa80cf0396 0x1c9c3c886970c5a 0x6dc219834d0e6e 0x28c3f080370a1a) (w 0x13ac1aa801b0f7a 0x201c0598529042e 0x10c3fc85e5071a 0xde3f287f50026))) (q (q (w 0xba4137803b07d1 0x125403f865b08e2 0x1fb42ee84790662 0x141c0598537006e) (w 0x1fe4022838d100e 0xde00987e50086 0xe6c3de825f0fd1 0xee29480130652)) (q (w 0x238c2bc81430171 0xc5c08ae7038a 0xd5429b85e50f7a 0x1fe294821709d6) (w 0x11bc2d78c7f0d59 0xdfc03f837717aa 0x291c147873f071e 0xec3fc868d0cf2)))))) (q (q (q (q (q (w 0xd542f283bd0026 0xdc294821709d6 0xee2f2852904a6 0xf643fc84dd0fd1) (w 0x4c3538b9b0d1a 0x1fe41cb87e280ff 0x1972051c68d0d26 0x96426280450e0e)) (q (w 0x1b7460087588167 0x13bc1ec87e10fc6 0x12743f485ed0906 0x188c32c865d04de) (w 0x185410b84c50d5a 0x2cc3fc86790146 0x94c12c807f0c1a 0x4c01b803b0bca))) (q (q (w 0x28e11382d680ff 0xf0c2f5838b0709 0xd6a059c3bd04b2 0x1f841bb868308ae) (w 0x319c2f983cd0fd2 0x89c30b86730cca 0x13142f280130e3e 0xce0198a008173)) (q (w 0xe5c24187f9093a 0xddc3f080030cfe 0x2cc05c81ad0be6 0x1a3403e40b3898a) (w 0x174c3f484f30ff2 0x7dc0fc84030f7a 0x1fc28f80b3038a 0x179401b80130076)))) (q (q (q (w 0x1bbc3fa40378fea 0xa54025821d0a52 0x98c385836f0fd2 0x1f7419a801307ca) (w 0xf942c4403b806e 0x4c34680370fba 0x13140b9865e8097 0x1fe33c8bfa80fb)) (q (w 0x1fc03e804b0fc5 0x1f7419a801307ca 0x12e01d87e1006e 0x122417480bf0905) (w 0xf943fa8617046e 0xdd430683350026 0x8fa03ec0370fba 0xaf417a807f8bee))) (q (q (w 0x1f43f18ac70586 0x4c279804b154a 0x12e01d87e10d1a 0x2a9403e85890fc5) (w 0x1a3401b87dd07ca 0x42c009803b0fc2 0xcd402587bd06f6 0x127201dc0370fba)) (q (w 0x1f8c34985d3154a 0x123c1cb865f0c1a 0xec3fc80450d7a 0xdc3ee83e5066a) (w 0x3bc1a8403b8026 0xcac00f82370f2a 0x4c1f285a5071a 0x1f9400d87bd06f2))))) (q (q (q (q (w 0x1fe401b87dd0076 0x4e01d87e50086 0xf6a00fc60d05c5 0x4c3f74037898a) (w 0xee1de891c8027 0xe2c294803710b9 0xf2c172404b84a6 0x96401787db0d6a)) (q (w 0x12e1b485e50096 0x231a03ec02f0fb5 0x6fc28d404b8096 0x14441c380e30562) (w 0xac417040b382ea 0x8f42de84a9015e 0x1454059878d0102 0xef400980f7076a))) (q (q (w 0x6c3ed838910ba 0x11ec2c840b3916a 0x13dc299853118ba 0x1f6c1de80f703d6) (w 0x2ca05cc0130036 0x15c445e40b3871a 0x15a44cd88b5062e 0x7a417f81ad046a)) (q (w 0xbc3ed83770032 0xd4c094885d067a 0x2fe0098029102a 0xa440a804b1169) (w 0x12c05f88468097 0x2fe0f880128097 0x24fa025c04b10e1 0x140c054815f098a)))) (q (q (q (w 0x1f40f8837701ea 0x23bc3358871154a 0x205402585e50c2e 0x2cc46388b50052) (w 0x11bc223404b8026 0x28c01787db06ee 0x179445a83d909de 0x20540258893118e)) (q (w 0x8a4074402f8052 0x1f6294846d096a 0xe2442e838d0171 0x13bc03e802f10e2) (w 0x1794025889307b2 0x22d40148815118e 0xbe0f580128053 0x12e2cb8c650001))) (q (q (w 0x5fa059c93f02bd 0x10cc393406580ca 0x2600480288173 0x192060c0f50025) (w 0x6c4054065873a 0x1ffa074c7bf019f 0x151a077c38b072e 0x183412c85d30a0a)) (q (w 0x96421b40f58d26 0x202c552860d01ea 0x1ffc009833d0d26 0x20041b487fd072e) (w 0x85c23440f581d2 0x3c25d820115ce 0x202c3c285290a4e 0x13e407280f901e2)))))))) (q (q (q (q (q (q (w 0x65a07bc0130d26 0x4c07b83c50b5a 0x20443df80e91002 0x3bc1cb87ff01ea) (w 0x2002074c0e91002 0x3be1b480cf819e 0x2f540b5870500ad 0x3d6346833d0706)) (q (w 0xa7c07a84830ffd 0x185c07f825905c6 0x14a45528ae70c1a 0x1a3433c80131016) (w 0xdf427c80d91022 0xa41a580ef0ffa 0x2dba074c7bf01d2 0x1dcc37f834d02d6))) (q (q (w 0x532077c33d0aa6 0x23c40040f58472 0x3de09f8012811f 0x155c59183d100c5) (w 0x18e00b800d002a 0x3ee2cd86110b65 0xf641ef83e10885 0x175c2ef88108217)) (q (w 0x21b402188b08227 0x4ce0ef80128253 0x210a09ac1ef0025 0x4fe42c88b9062a) (w 0x19720a6c55d1219 0x4a0a7c49d0672 0x4a4014415183d2 0x1aec057416b877a)))) (q (q (q (w 0x17940b541738952 0x210c65f84cc82d7 0xd9428080650482 0x177c5ff88b906ce) (w 0xddc2f4888f0cf2 0x5ac2f2886d0fae 0x28dc260417b8052 0x175434d88b90d1a)) (q (w 0x17a444786790bbe 0x5fe13a8cb70bca 0x61e18880a51171 0x5ee014817f02f5) (w 0x12c4ab81c1147d 0x140c09383770002 0x12e45c8497098a 0x4c342835f0325))) (q (q (w 0xa433c804b0fae 0x13644478403098a 0x131465b86831172 0x9d4447886d02f6) (w 0x17942ef85e902d6 0x49e29880128097 0x6242f9416b8b26 0x1314341417b898a)) (q (w 0xff418281588313 0x62e24d865a82b3 0x4a20c9c19f0025 0x18340a7419d8722) (w 0x1ab428f8623148e 0x12740fc890b0b26 0x53e3468679098a 0x2044263803f03c9))))) (q (q (q (q (w 0x132c07e89111342 0x4c0cd819f01ca 0x126c061888f0a16 0x3fa061c4f3025a) (w 0xc1c580130ac2 0x3f467d40ff90b2 0x18ac15484c903b2 0xf94447850b007e)) (q (w 0x1ab4311865b0be2 0xce4058812d1022 0x16d4552860d0252 0x1a3427986790a52) (w 0x6865d081b6833f 0x48c08e8613059a 0x18340728c3f001e 0xb345a081a08247))) (q (q (w 0xd1c0b386130c32 0x1aa402581230332 0x13cc57380130672 0x1a34552860d01fe) (w 0x3fe094812d0a52 0x1abc29e80c3033d 0x22e4346867901fe 0x6f426340c38252)) (q (w 0x66c078803f0a16 0x1ec28780270322 0xe2c4088013000e 0x210c0ce88590006) (w 0x4a445c812d0186 0x11042258534800f 0xe2c552860d00b6 0x18d42d5839110b2)))) (q (q (q (w 0x27c050817b06d2 0x1ab202dc33903da 0x8bc014409f8b46 0x17b2061c6790cfe) (w 0x4c268842700b6 0xa202dc8b10716 0x15ec01440ff8abe 0x14cc2c885568247)) (q (w 0x4b4009806b0a62 0x142bd802900a2 0x1a9c28f82a080a3 0xa434680510c1a) (w 0x15ac69280050af6 0xe341de86a9000a 0x14642a8847c80a3 0x1774198807b018a))) (q (q (w 0x4c1c4885300d6 0x24ca028c0510052 0x1484009406b8352 0x1461c68050818b) (w 0xa2022c0450051 0x3e40094191874e 0x6762498c3481f3 0x67e34c86790821)) (q (w 0x2b620d0c55b0051 0x14443341a585e6 0x10e02180508373 0x1122028c4f10551) (w 0x183405541bf87ca 0x12e0b1804a8157 0x8420b1c36b0771 0x140c14e41c18946)))))) (q (q (q (q (w 0x1961b680648397 0xd52046c4d50119 0x131423141d18a5a 0x77e2cc840c83b3) (w 0xa9a044c6870111 0x17a40d341e188ea 0x79635e8028834f 0xa20f4c6b70051)) (q (w 0x18fc01441eb8c6e 0x7c61ce802883df 0xa2102c3970051 0xeb40144211875e) (w 0x8be1cf8028844b 0xa211cc3a10051 0xea4014423f8756 0x9361fd80288487))) (q (q (w 0xa213cc4a70051 0x1ae4014427b8ac6 0xa0e35483ba8053 0x15aa142c6a9076d) (w 0x5d4009428f8d52 0x5be0b7801282eb 0x4a0b8c1710025 0x5e4009418f831e)) (q (w 0x21e043801282f3 0x4a078c0f10025 0x7b400941e783ce 0x3ce079801283db) (w 0x4a040c0810025 0x1ec0094195832a 0x76e0ed801280f7 0x4a149c5330025)))) (q (w 0x66c00941998332 0x4e0cb80128337 0x14420cbca0712a9 0x7bc057429d826a) (w 0x188c1f780448543 0x547 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9445732883617782431840),(1,990894183341555753),(2,2097236),(3,4462526297444185699394687634939929),(4,1153041909586640992),(6,128657491853445),(7,50033685340180),(8,106115154387097),(9,87971266199692),(10,128657491853459),(11,128657491853475),(12,106113140826156),(13,5704785945),(14,468396903785209861),(15,792727003912314924),(19,100616656175148),(20,140753462083710),(22,824246703007883400),(23,10805780576),(25,77379369959565391330984032),(26,328785315336847385),(27,106115422945376),(29,106115288473640),(31,13423403111),(32,9445795925763610640428),(33,1040449),(34,16040050790),(36,2251602503416454389421705592602649),(37,11140931625),(39,436889297707253777),(40,414377899861417989),(42,3800412120890313408553),(43,1837535724955205722),(45,869295343664922683),(46,100616656592982),(49,70730204146716775429972008),(50,7933005281335362920566),(53,405371247275474967),(54,3911115109378625585196),(55,900812294115631236),(56,9445602261634255036512),(57,3726467505962992566307),(59,58335319812791835864408089),(60,79724056453164),(61,9731940396),(62,31435797989180795943157801),(63,2576140875299475655453406841389081),(64,9463439404),(65,100616656551980),(66,1004350551364132889),(67,13758472236),(68,311992325771710000764004507721),(69,77380034168475377247715372),(70,436899197473169440),(71,105564391350336),(72,51683154108442),(73,4501537032622934777875),(74,864773047776182316),(75,77379222417164391754752096),(76,31133566484728744641896473),(77,2361403943108284235792),(78,130857454583910),(79,314473646569893875051294982193),(81,454910296507916329),(82,70125630542893539249668151),(83,130857454321766),(84,60755643707594021924831328),(85,140753393844268),(86,4056937535863762914958918949142660),(87,11678236816),(89,633890589229645853478307922057),(90,468396903785332753),(91,67103352950382863124455465),(92,164384102629452),(93,436900847076179985),(94,12482936877),(95,12953329760),(96,1253525),(97,12952985700),(98,11342651436),(100,3726656682439398301769),(103,105564390883353),(105,4501537032622733172755),(106,100615985504321),(107,1623493642814782324740),(108,572010482681241625),(116,833258300241616936),(117,10183017107687850835986),(118,972878135094853780),(119,166076240043206043639892055316676672208914),(120,1220755),(121,10268876933),(122,6899870506420291018796),(123,11678261344),(124,1220741),(125,481942341511651364),(127,122609975935072),(129,6612357715470571326941598606106643),(131,1153027620029792416),(133,20273120522527014985135755430856187922),(134,6612357715470571326941598606352403),(135,436897548205482015),(136,436897547534540832),(137,11275149415),(138,160630559239929295286596889360792488656900),(142,1062952328209129516),(144,905316444572622988),(145,17248010336),(146,842262201163087956),(147,14832853088),(148,12885942372),(149,963870386419851410),(151,4649079464410648657936),(153,10805829728),(154,10805715040),(155,968374535467466848),(159,7896044233142460776473),(160,110512261242924),(161,4685909893919766388768),(162,3837377684775725506565),(163,90719507546152),(164,55614572662919156430733397),(165,972895729294188692),(166,120960977199200),(167,106112603906144),(168,12953329817),(169,9445804936813304217769),(172,127556637810790),(174,130855172620390),(176,102265856204840),(177,100616656453734),(181,9445732885267049873504),(183,10671579283),(184,12550660251),(185,71335183583348916115783724),(186,12550627475),(187,783718705347706983),(188,14698373275),(189,12953509984),(190,905324141758152862),(191,572014883546406937),(192,119859318120492),(194,12886425645),(195,574464931436856558229283151927),(196,968384433756094560),(197,8781713156154645151889),(198,106114550341728),(199,14832328845),(200,12550856830),(201,120957017686156),(202,14832279693),(203,7416433391928910094502),(204,120957017735316),(205,120957017735308),(206,9445777913566004117600),(207,4685941401522220113956),(208,122610244370528),(209,217706389553168),(210,4095375366388906606596),(211,1744467986620241946654752729407504),(214,869295893890465836),(215,262471096869361559476845690884),(216,9445804950007913455774),(217,864783491727204389),(219,217710416576588),(220,1572948),(222,122608030015634),(223,828758550046113894),(224,436899197540278340),(227,71939646353514952621629476),(229,9445732875369163464800),(230,57728051781671),(232,55531243479117),(233,968384433957421152),(235,531454995149791251),(236,70125888882923499357519968),(237,10805829785),(238,2109620692289638961264785891672068),(239,486445941273698309),(240,1342130966160039970),(241,95668317397088),(242,17248559230),(243,10805780625),(244,16040845438),(245,16040943742),(246,12953329809),(247,16040452222),(248,12953510014),(250,88520954880096),(251,106113677860960),(252,106113677795424),(253,819750800968704103),(254,3579082729849251635217),(255,64874877362211),(258,12953542782),(259,100067035111527),(260,9445804950007443751057),(261,13422633063),(262,10872856660),(263,4501537034272000925731),(264,12282224766),(265,12953509905),(267,7181475932),(268,2555823798236161842001762878414868),(271,463901001209159705),(274,12282355838),(279,12953444478),(280,64987178881849890519646244),(282,11074297900),(283,11342749740),(284,12953313406),(286,11074052140),(287,12550660222),(289,12550791294),(294,131407411134566),(295,819747498070695971),(297,468429892758118441),(298,55531511586857),(300,12953460780),(302,250093812281182046009059090436),(303,3726656680789190975513),(304,96218610196582),(305,100616656707686),(306,224853215133712),(307,96218475946086),(308,968384433085505638),(309,100617059360870),(310,819750800968704162),(311,15638012006),(312,128106527785063),(313,3726625152843020312601),(315,38551344259603541972541437687999569988),(316,141300197212256),(317,122606217838688),(319,4095645584566042001416),(321,837769597927276671),(322,864793394714755199),(324,9445602261634724921388),(325,56631627194404),(326,15905841244),(327,141300130111585),(328,490932494578032665),(329,14832738400),(331,3800358068347996520473),(332,7084306388422406701101),(333,4021858630813608386568),(334,102815142985824),(336,131402243899518),(337,1076429586952806473),(338,1182081069105477220559045975732515403146182681),(343,96218744381484),(344,102816082649132),(345,15906611327),(346,102815814148140),(348,224307486343244),(349,122601385664534),(350,69825297080375),(351,101709120864280),(352,1053937981793255469),(353,69826370822199),(354,179777265418316),(355,92370050900013),(359,62870636617056572025176197),(361,828762947891437715),(362,224854423322668),(363,454910296507916324),(364,9445804952208547586144),(365,824251101054394471),(366,905332389907341457),(367,995384587889705057),(369,1062946280492531756),(371,9445804952206936621100),(372,1062946280089681964),(374,7248552027),(381,896272957474005033),(382,9445602263284059471916),(385,729666712316706881),(389,534855080571475257047529177126),(392,69825498636343),(393,117657945423937),(394,572004985391734809),(395,968384431072108646),(397,97318121750572),(398,106114751643692),(399,11879702572),(400,8295819996099162096197009821515817),(401,11879653534),(403,106114751733804),(405,11879653420),(406,106114751537196),(407,60480052568134),(408,11879456812),(409,12886147172),(411,1049460773397643367),(413,7084346957107299483693),(418,4501537032622934810643),(422,216061149134924),(423,128657491853511),(433,3984965149814424248325),(441,3247009793179455217672),(448,436899747295649815),(472,220459195646028),(473,77379443800614570726457440),(479,130856313757798),(484,1153052360249057324),(487,108312768168068),(490,360328107062009881),(491,257520848017082000808675057681),(497,32039855012065095822385156),(498,15637749862),(499,13691846853),(501,13691822212),(504,179226167279687),(505,3837125451857222901777),(506,179227241136199),(507,118210990497894),(508,14362935495),(510,16040452198),(512,574467049787523849988632010848),(514,21103644608691702721597055422102224912),(519,105563317854232),(521,129204831051872),(522,2251609940123301666887350513639463),(523,109962437927015),(525,486445941139406884),(532,60480052191273),(534,213862125879372),(536,481942341511651369),(537,222658218901580),(538,3911115109377417396240),(543,869282699281170476),(546,11745435750),(547,106113140523052),(550,1153027619291472032),(551,10268696641),(553,60755311598650549368684640),(558,12550676639),(562,7084238822330750910504),(563,65134747899657533583067453200170876932),(567,55614425079957168207863876),(569,463922444504834121),(571,16624242828372074685399044),(572,15906480172),(573,15906725932),(575,572024230804987995),(576,71335257271255916770066476),(577,12953542800),(579,130307833036845),(584,1044941227764547628),(587,14027399264),(588,114912455172192),(590,14026940512),(596,11879563308),(598,129208186880102),(599,995408229403279404),(600,572013781484757033),(603,65893984305373307787018284),(607,129207046316134),(610,17248559200),(615,972895725535322167),(619,1153027619828269100),(621,128654337433645),(623,56221544649710708374732844),(624,129205905178726),(626,1058442680462499884),(627,120409073803309),(628,8633945524039564083245),(630,999917328266346598),(637,122610379333728),(638,119311441666144),(639,119311441272928),(641,119310501748832),(643,129205166456876),(645,119310434631777),(647,106114214690860),(648,102815142985872),(659,67076987985997),(663,129205166882860),(666,121510666272865),(668,101165338501164),(669,9445602261633785397393),(673,2361390425161636970512),(678,26296165943668815970828292),(682,828762947690086502),(683,1053962173263577153),(684,122610245099616),(688,90716420538408),(690,3726688208735562776580),(691,105565331324982),(695,71937211045518453808709654),(699,3800277004653141557252),(702,122610379268192),(703,35666890761361408496427039),(704,1071984266005733478),(705,70125003020314914723389465),(706,141302076940384),(707,129208187142246),(709,30528513234075623891288068),(710,9445732885817342951520),(711,8191345279406278180960),(713,9445732885816805687392),(714,257522056869060610790890029060),(715,9445723876418527690848),(719,486447590608248900),(720,824251647588605996),(730,38387896309796549945917471),(731,109961363914817),(733,12214337590),(739,3911115109376611991556),(741,9445795925764081000544),(742,12953460894),(743,2109620689267213691231374051262468),(748,486445391383535689),(749,495452590638030889),(758,12953510032),(764,60147896844955885601366041),(765,14966317174),(787,3911115112128210075664),(810,102264782463000),(837,7416419875631530279070),(842,7950996749916597936591788721905699),(843,436899747295928337),(845,572010484829167641),(864,4095668131704525652012),(866,152284642295812),(869,414379000178352148),(870,218255339962372),(871,220454363217924),(873,9445804952204789031008),(878,50033685340228),(883,9445732883614561083488),(885,1071965574308085862),(886,166077403279976486038812077759233739866116),(887,3726679202636424093732),(893,3350807),(894,32644834507276465109377092),(898,3350811),(901,905329640255856742),(902,3318049),(911,468429893160771625),(916,3837107434709732958216),(921,499956736397221924),(923,3252551),(927,3350845),(929,864791195691499647),(932,67103352846843505759928384),(940,4095654622005155168302),(942,3837138964855463813125),(943,531478637602889783),(945,106114214813798),(956,900808995714924616),(962,756693807639068712),(963,47832447107097),(967,89070240825444),(974,89070240825428),(976,864780198695960640),(984,216057726263300),(996,729666712316706840),(1025,423386199433338905),(1055,92919001022508),(1071,269902364362161546676897349653),(1087,7416383839136856023180),(1109,106115154206864),(1128,64877830266918),(1144,486445391383207977),(1150,486442091976237076),(1155,109964048269357),(1157,122604070322294),(1165,9445804950007913652393),(1166,101715093749800),(1169,837758600931737658),(1175,97318120980524),(1187,864747757867892772),(1195,50583374045204),(1196,60755754297986471634763909),(1199,436897548071370772),(1208,819750800968704165),(1209,69822948237334),(1212,8523595827),(1215,499958389490360388),(1218,59380540940324),(1220,1053962173263970376),(1223,55614572667422756058103893),(1240,3136275277845557878804),(1242,3726679202636424093716),(1243,31435797948646748888268820),(1248,382836206641291283),(1249,414379550068875332),(1251,968375087236694163),(1258,1153051260939010159),(1260,47832447205401),(1267,553993337607725076),(1269,436897548071485460),(1273,106114214822036),(1279,31435797948640151952490501),(1280,8523792478),(1299,633895425966095133300089233584),(1308,13422633001),(1313,3837377677628765667349),(1314,38387305919409498479984711),(1315,8523710556),(1319,50583374045252),(1327,102265924034625),(1329,1053962173935091798),(1346,38387305910397901178519568),(1350,1153052361323290800),(1355,117657945448533),(1358,486445941139071012),(1359,3984965149813551734820),(1360,3984951630217771032612),(1362,67077457846357),(1365,56628540153878),(1368,7379535349597885603898),(1379,69822948237350),(1383,47832715681817),(1392,56628808704041),(1394,1053962173263904832),(1395,414379549934166035),(1399,3579064689608527872017),(1400,38387305919409498479771664),(1401,698235057715132394369278263314),(1406,463926291654434857),(1408,69827176439895),(1409,463926292661215268),(1410,69825498636347),(1412,1053962173263822902),(1417,6789140460047444910148),(1423,436899197540278292),(1425,1053962173263708200),(1427,4353854988144777797702),(1428,531457195313979417),(1431,572024230804987935),(1432,572022030372134943),(1433,2474746156930573076588095393259541),(1435,3505034512886631948292),(1438,572022027821768727),(1444,38387748600715076633305108),(1470,486445941138989091),(1472,31435797948646747076239365),(1480,13422501913),(1485,486445941139406916),(1488,982955825293259964260374749202),(1506,905319193217540233),(1509,436900846807425041),(1514,69826908004443),(1518,549471593823551514),(1531,8523792494),(1533,16040058998),(1534,1044941227764793508),(1536,531457195314110505),(1542,128657491853412),(1545,486439343197167636),(1546,1053962173263577112),(1555,7896071203610115440665),(1567,10872856676),(1570,101167352037535),(1575,999917328065290387),(1580,70125113998062017867710609),(1587,486444290798067748),(1590,60453080139246041629401236),(1593,7969961814929762885780),(1596,7121204404911619604625),(1601,56631627194409),(1603,10256777044239291965461),(1605,14832099436),(1607,70124486763723117422739619),(1609,486444290798067732),(1617,549494686386659373),(1618,3246811622151467221009),(1619,3579064689608527888401),(1625,6644228134),(1626,35666558697448435058401305),(1627,11275149396),(1634,33551602663468979917799451),(1640,531454995149824019),(1642,900812295524974729),(1653,7895963138111994339368),(1669,92919806705748),(1675,864784048261840960),(1681,968384431474786441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2286179 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54a154c47b05cd 0x67416e41538646 0x1002155c3230be2 0xc8c1558067033a) (w 0x19e2f88497015e 0xcf427e89d910d1 0x6d441988490002 0x5aa0cec211047e)) (q (w 0x4cc057416b826a 0x84611280ae836b 0xfb41fb8cb510d1 0x102a155c3f7184e) (w 0x3c43d041318262 0x126406642b781f2 0x20407a80af026a 0xc6c0c087a100c2))) (q (q (w 0x3d60b8817502f2 0x14740a687430341 0xa740cd414d824e 0x53425b80870526) (w 0x3d607a83870602 0xfe20a6c07b0199 0x934014815d01fe 0x17c079816482e3)) (q (w 0x3ce0ba852e80bf 0xe1a126c1750f41 0xa7615a818102f2 0xb86121819104d9) (w 0x5ca16cc26f05b1 0x64a0b9c133026a 0x13b2172c2b700f6 0x21a2177c53d01fa)))) (q (q (q (w 0x1594118874d0206 0x319c2928861069a 0x185c5238c8303a2 0x89c5c080fb0e3e) (w 0x40e27986790bca 0x1baa118c07b0335 0x2cdc35742f1808a 0x822179c6990706)) (q (w 0x25fc3ac420984de 0x7b405742f585ea 0xcf4558885485ff 0x3fc2dd841306b2) (w 0x9b400b80050a6a 0xa4102822f0a2e 0x79428f8241077a 0x1732180c26f008a))) (q (q (w 0xc0454683058472 0x15f2180c04503ca 0x197c01485170a6a 0x1141808305151a) (w 0xe2c42c430183ca 0x196415983008633 0x30463683508637 0x10aa0e5c1c30396)) (q (w 0x1732194c49704de 0x7dc1e683250396 0x134c26c87488397 0xd0e26281ca864b) (w 0xa21a3c55715c9 0x70c0d8434b8246 0x6c61f280290afa 0x5940ad84ff0255))))) (q (q (q (q (w 0x125c262891a8257 0x8bc05741c38be2 0x2fc1e643558472 0xd7e243823686af) (w 0xd420c6c18d0359 0x11ac1af81ad8182 0x291c02243658c0a 0x147c1b281fb06cf)) (q (w 0x22440241fb8c1a 0x210a1b2c811101a 0xd9421488370bb2 0x145238045082e) (w 0x188c26984ff0a06 0x10a4227804486cb 0x145c5848b2315ca 0x183428f83650002))) (q (q (w 0x1814323862308d6 0xa521b2c4470c92 0x7ec1b2835f86be 0x1814322846b03c6) (w 0x291c0f741fb8c96 0x183428f81fb06cb 0x1efc2ed804483f7 0xdee311801b0086)) (q (w 0xdec400842906cd 0x63400285670666 0x188c306851f06ca 0xd1a1b2c1fb0c8e) (w 0xc1c0c68383824e 0x11ac0fd836506be 0x63632586050c8a 0x7ee302846b0705)))) (q (q (q (w 0xc9452381490089 0x2b944368517000a 0x191c235860d0a3e 0x5260c681fb0c0a) (w 0x428b8a271311 0x3032183c4d309de 0x20c0938113131e 0xc1c28f8c1301ca)) (q (w 0x10c0f7804503c6 0x1914235860d000a 0x192432586050c8e 0x5ec0a4818d03f6) (w 0xe345724149831a 0x11ac3028149024e 0x526325864706ae 0xd9a0c6c1e3060d))) (q (q (w 0x2c8a0f1c60d0a3e 0x78c0938b090852 0x78e302862308d6 0x5240fd837906da) (w 0xdd41b481e283f7 0xd5a0a4c14903f6 0x13141ba81e3866a 0x1314328835683f7)) (q (w 0xce45238354860f 0x183428f83070cbe 0xf0c183c4c50292 0x7ec18d80a6864b) (w 0x1314192830706d2 0x13bc3e543078292 0xacc182431b9722 0x52424b826f0cbe)))))) (q (q (q (q (q (w 0xd841ab4325898a 0x193c26281710602 0x5c6192830707ca 0x24192c34f02b9) (w 0x11ac0b8817b0602 0xc1c1f284c50292 0x13140f141718566 0x72a0f1c34306ee)) (q (w 0x87c3e241cb86ee 0x4a180c5bb15c2 0x1ec26f81830692 0x11ec0938017002a) (w 0x5c41de846b0602 0x15da0c1c37706d2 0x204419e859906c6 0x60c3df87fd0ffe))) (q (q (w 0x8141aa822f0162 0xf0c1e282b30472 0x5c4306836906ee 0x131400281490386) (w 0xd542e680708307 0x60c2628a470472 0x5c4089851f0c1a 0xca2038c1490386)) (q (w 0xcec00580c707d6 0x29c17c84fb05c2 0x125c137865f0052 0xa607f80288017) (w 0x183428f86fd0009 0x60c1ec80048307 0x12741aa41838246 0x6e40fb80ff0002)))) (q (q (q (w 0x138c27787d1115a 0x48c0c184d31722 0x19240f7818c8307 0xa432286050c96) (w 0x48c26c831b1116 0x26220c6c46b1112 0x11ac30281c3824e 0x11ac0e1422f8306)) (q (w 0xe2c0b441c38306 0x1b3c04887030352 0x14f426180d10b8e 0x222c25082230696) (w 0xf7c01281230052 0x26140b88906804b 0x270c4ab860d004a 0x222c33e851f1112))) (q (q (w 0x634091822f0052 0x70c23d85f50306 0x1140d88804804b 0x9410585e31472) (w 0x5c443640258246 0x24606847b071a 0xd2a048c12308d6 0x22e404884730a7a)) (q (w 0x22c444781230052 0x49c6064091804a 0x11ac01280910c0a 0x9642818346804b) (w 0xd3c24b865f0842 0x5c00a800d079e 0x34415d8000801b 0x1a444ab85c7005e))))) (q (q (q (q (w 0x1a9c10b80ab07be 0x261411082290b62 0x183428f83470a06 0x2c8c038859908d6) (w 0x342ea826f0be2 0x48c2358487181a 0x92006c025092e 0xe3414c401580e2)) (q (w 0x9bc2f88015002f 0x3423d80250c1a 0x2461c6880080e3 0x2440a9823f0309) (w 0x2ae01284970246 0x48c235800b0309 0x2e13a847b004a 0x2c13a860d002d))) (q (q (w 0x197c182847b0156 0x125c091800d00e2 0xe34434400b804a 0x2c531847b002a) (w 0x48c014812708d6 0x36159800b8292 0x3432c85850cb5 0x5e1198c8e802b)) (q (w 0x11ac22f82cf05d1 0x1834174402580f2 0x69c4ff847680e3 0x40408281090502) (w 0x1504162407980a6 0x2ae1ea857307ea 0x4163a687b106b1 0x4141f888d10b89)))) (q (q (q (w 0x762ef824b003a 0xcca082c10507e1 0x941f341098182 0x1e3c11e8059007a) (w 0x4c0c9887f02ea 0x12a4057807b03ce 0x90c084829d047e 0x4a4199838910b2)) (q (w 0x9ac5e2403d877a 0x1661b682d3005a 0x1e3a01ec38d0079 0x66a084c23b0466) (w 0x2fc0788593037a 0x5260fc853a8253 0xf443680370631 0xf405f886c806f))) (q (q (w 0xf4436803709ae 0x13b428584ca806f 0x1b020b4c56115c2 0x22c447e895f08b2) (w 0x14f40b4835101ca 0xb0c15e8bd501fa 0x19e427c812d12e6 0xbfa0b4c3111172)) (q (w 0x21b40b8c39308ba 0x5a442c82fd007a 0xde01b803d10da 0x60e14481ed0bd9) (w 0xf443680371086 0xcb40f683cc806f 0x21b401b818d86aa 0x81418c4037807a))))))) (q (q (q (q (q (q (w 0xda0cdc03d10da 0x7b408340378716 0x21b401b88590906 0x17344ea4037807a) (w 0x13f40c480970852 0x13144364097892e 0x5a2083c037007a 0x21b408381e50716)) (q (w 0x4a0b4c037007a 0x120c3c7807b02ea 0x69e01e886d047a 0xf2c2208535000d) (w 0x139c0ba848309d2 0x1e458803d10da 0x223c052c26f0149 0x424408821f0522))) (q (q (w 0xc4452388b9000e 0x79445885290cfe 0x6a601e886d000f 0x6a424181ed034d) (w 0x21b40b48859006e 0x6a661f8107007a 0x6a60d48c3f06a1 0x10d4128862b05ed)) (q (w 0x223c07e81cf09da 0x36429e8139027a 0x794357802100a2 0x184c16588b90b8e) (w 0x304c3658459059a 0x257c00789e715ce 0x394458829d0a52 0x5a442c867f06a2)))) (q (q (q (w 0x41c27c803d10da 0x860d48201006e 0xb34309875d0b8d 0x3c5738c1308b2) (w 0x8d209cc52912be 0x41c0d48021000e 0xf4436816910b2 0xe4442c4007806e)) (q (w 0x21b411a80218716 0x41e0038843007a 0x5a601e802110d9 0x21b20bfc17f03c9) (w 0x6a601b803d03ca 0x2fdc0bb873300fd 0x22e44e383991402 0x6a433c869b148e))) (q (q (w 0x1e3c458852902fe 0x5a42878561047a 0x210c01b803d10da 0x41c10e84f9000e) (w 0x12c09c88b080ff 0x80411982151022 0x1fc07284f9187e 0x41c11a8c3e820f)) (q (w 0x1ec2f6407f80fe 0x96414682e9020f 0x6a445885290042 0x210c01e886d00fe) (w 0x21b401b84c5000e 0x10a40224007807a 0x13e415240218c46 0x9246688ba0806f))))) (q (q (q (q (w 0x19fc0db8037061a 0x16342ac8c0c806f 0x25c006847b08f2 0xda4421849709fa) (w 0x21b426283751022 0x124214407f807a 0x14c14d80aa812f 0x13e4408888f04e2)) (q (w 0x107405b826e8157 0x197432c84850156 0x14a4552860d0bee 0xf1c1ba88111162) (w 0x188c18888b90786 0x1a34357853d17ee 0x1c1b488430cfe 0x1da055c03d10da))) (q (q (w 0x204405581398336 0x1c1b4884306ea 0x1972055c03d10da 0x12740b4c593001a) (w 0x276445c80ff0042 0x8141aa8859067a 0xdd440883691086 0x21b41e283c3078e)) (q (w 0x5de0558007007a 0x223c24285f909c1 0x1fc120865d181a 0x2b1c00681270526) (w 0x216400183190962 0x2044096814f0906 0xf141e183c706ea 0x19fc5fb86230156)))) (q (q (q (w 0x21b400383691086 0x22c42798177007a 0x120c00686d280ff 0x4b403f813f0766) (w 0x2ac1e283c3078e 0x1abc29e8bf70c46 0x210c33f81770d1a 0xf4436800706d2)) (q (w 0x6243c388b880ff 0x210c40881cd1472 0xdd403f811306d2 0x2ae01e886d000e) (w 0x28e42ea867f030d 0xdd403f81131022 0x1c1b488430156 0x2ac09c803d10da))) (q (q (w 0xda41ba88431022 0x1e01e886d000e 0xddc0f983390799 0x1f5c03fc1e506aa) (w 0x2ae01e886d000e 0x46407181750631 0x30441f83510212 0x4442183111172)) (q (w 0x21b400387d706ee 0x10d2084c0ab007a 0x9f41248bd50b6a 0x2a9416686190c26) (w 0x25c429484eb0096 0xe4c42188b10162 0xe2c42c83910906 0x2044055868d0186)))))) (q (q (q (q (q (w 0x3041a8821d0212 0x21b400387d706ee 0x284037404b807a 0x464636815b0506) (w 0xc4425888b9062e 0x28642c881106a6 0x2164050805b1085 0x6411a81a70f1e)) (q (w 0x54406083510096 0x21b400387d706ee 0x78c08480ab007a 0x21b400387d706ee) (w 0x2cc0544007807a 0x335201ec1f70a06 0x4a40c9404b818e 0x3840de858e80b7))) (q (q (w 0x2a611c831c8143 0x12bc01282b505bd 0x4c0bc81750a6a 0x2ba009c07b0326) (w 0x960f381db0486 0x2ae0f2820906a9 0xc24059c23f015d 0x1a44349806c8187)) (q (w 0x2e6c353821707be 0x45c11a87a080db 0xdb4076853906a2 0x1594068835a818f) (w 0x324c2d882290ce6 0x19fc1ec85e518ce 0x12940a281dc81a3 0x1a9406840e18ce2)))) (q (q (q (w 0x1b7407084b50a5a 0x34627783d90bca 0x8744e186a518cd 0xdb409b835110d2) (w 0x13bc1ec80d11066 0x426060880110c2 0x3413d802105cd 0x31c2cb80011066)) (q (w 0x48c0848503092e 0xbc00380c10372 0x23c416c40c79002 0xa4c0068ae503d6) (w 0x140c24b8597024e 0xbc09182d710c2 0x6cc0dc80070c2e 0x2ca063c801018e))) (q (q (w 0xf2419240b38486 0x141c059826d0012 0x48c121829d0322 0xe244264009808a) (w 0x26140048aa10213 0x127419886608227 0x48c00480b304e2 0x13bc42f89b68253)) (q (w 0x4a408485e507b2 0x44e00381130c1a 0x9c424e83310cbd 0x4e609180090166) (w 0xe2409c80d11099 0x20c2068c0070042 0x20dc2ec83890012 0x162a004c00701a2))))) (q (q (q (q (w 0x13bc0d7869f0126 0x42433f86150c1e 0x3441c4883081a3 0x18342d785a90252) (w 0x8841a8836d0012 0x304089821d0452 0x5340574009800e 0x12a417381ef178a)) (q (w 0x165c000800d04f6 0x48c0048503092e 0x8b2004c0c7005e 0x8c2ce842d0e22) (w 0x324c2dc85b10b3e 0x582011c3d90bc6 0x1b74011860d0252 0x20141ec84ef03a2))) (q (q (w 0x34600480c7000e 0x3403181eb05cd 0x165c13d81a10526 0x18e09184970002) (w 0xbc00480d10a06 0x31c1c681b9018e 0xa7417280b28013 0x9ec0ce40c78006)) (q (w 0xf64430849705ce 0x7ac01488691386 0x49c149800d068e 0x1f1c27981230a3e) (w 0x21a4567856681a3 0x90c4248029044a 0x4cc09a80af03de 0x48c3e380d1018e)))) (q (q (q (w 0x31e00480070372 0x125c154827b0695 0x2a5c4e183d90b6e 0x155c0f580290626) (w 0x48c28f81270526 0x37c015830281a3 0x127411880cd0326 0x8fc05984a900f6)) (q (w 0x1952066c003053a 0x4cc09a80af0486 0x6e400d80d1019a 0x31e0048007018e) (w 0x125c13781c70cbd 0x23c402280a310c2 0x185c2f282270372 0xe3400380c70246))) (q (q (w 0x33c3df40a3818e 0x29a004c0090146 0x247422940a384de 0x31e13a802f0182) (w 0x6840b581b50b25 0x11ec23c81ef15ca 0x30448e8350819b 0x1b74296802281a3)) (q (w 0x8e1ec85e30dfa 0xd642b340df89e6 0x19d433380830406 0x12d404a859501ae) (w 0x1a9436e8ae700a2 0x1f1c27980df0c2a 0x178c13a823701a2 0x12e206bc1b907b2)))))))) (q (q (q (q (q (q (q (w 0x3406640df81ce 0x17c424b80410cbe 0x1c49780d710c2 0x2c4a020c1230012) (w 0x1192066c4ef07b2 0x75a06bc67d0cfe 0xf942b282770482 0x1b742ec85b10a5a)) (q (w 0x8ac1bc86fd1926 0xf642778c67043a 0x185c13a80d70bc6 0x31c43040d7800e) (w 0x6e4004804101ae 0x98c37540d79066 0xfe42f180890546 0x136425e800710c2))) (q (q (w 0x35c02e80c70113 0xa202ec1b90012 0x8ac12e40298186 0x319c64986fd0b62) (w 0x178c27986170dba 0xc8c51340c387b2 0x42c68133024e 0x3fc27e85f1092e)) (q (w 0x2b940f58656818f 0x35e0938293001a 0x4cc09a82a102a5 0x125c04280d70766) (w 0x218406388690be2 0x1f1c41981b90186 0x1c004804100ba 0x88c34885c6810b)))) (q (q (q (w 0x106c10b86a707c2 0x74430b8ae70dfa 0x48c04240c789e6 0x4cc13d83b2810b) (w 0x11403384868213 0x54c2e581eb03de 0x125c06b81090646 0x2443480890be2)) (q (w 0x6e4042805d0082 0x21606181b880cf 0x125c27e80d70b19 0x3fc04288610be2) (w 0x104004800700ce 0x106091805d0f8e 0xba42db860d0045 0x2cc09a807b0242))) (q (q (w 0x9d41c4832b0f8a 0x136402ec01b046e 0x19e06283130372 0x297a042c1f50dcd) (w 0x3fc27f80850052 0x2402080670246 0x18c18d4085800e 0x9d402e813509a6)) (q (w 0xe2409187c50052 0x19c04281b90036 0x260208009000e 0x114a014c38d0081) (w 0x22020c02f0182 0x12c09540098052 0xd5c01e82c718da 0x2fc060837706a2))))) (q (q (q (q (w 0x5a40d08c148053 0x8424e83c90552 0xd5418e835706ee 0xf613c80bf0472) (w 0xf415f80a906ad 0xf60048279077a 0x241a982790051 0xa41c587c48053)) (q (w 0xa601e8009040a 0xf61de81f10b75 0x16a014c0290012 0x8424e82e70016) (w 0x9e41de807b0b76 0x8e41aa800903f2 0x240f88009040a 0xf241548b228017))) (q (q (w 0x9e41aa81e9093a 0x12e00481a104f6 0x9c44ec84fd1019 0x5a400680450cc2) (w 0x127419e85930002 0xd543ff87fd03f2 0x2413c820503e2 0x2400582590096)) (q (w 0x32cc41b40018052 0xfe40ae8241006a 0x185c478871f0156 0x3fc0f482270bca) (w 0x2e11c85cd03e2 0x127402285cd02d1 0xd540fc800b11e2 0x2430b82790472)))) (q (q (q (w 0x2e0148001000e 0xa6102838b0ffd 0x6000800b0012 0x40a4800906ea) (w 0x6004835504f2 0x3c407c80c10f91 0x2cc14e83310026 0xd0436280ea8013)) (q (w 0x13ac087854d067e 0x92c0828afc8017 0xe2400487fe806b 0x23c000404b871a) (w 0xc3c1c0821880b7 0xefc02a8aab003a 0x19fc34b800b10aa 0xf6442684eb0042))) (q (q (w 0xe24004807d07c2 0xe3429484eb0bca 0xe2400488308017 0x6e4000800b071a) (w 0x16c000804b000e 0x248c16d80588017 0x14e40608351046a 0x11bc1ec8009109a)) (q (w 0xe241c6836d01aa 0x1f12025c4eb0bca 0xe341c4804b0012 0x16c0dc8001000e) (w 0x6440b0404b8016 0x2e005805b0096 0x10ac21182fb04dd 0x4ba025c15702aa)))))) (q (q (q (q (q (w 0x10a434b8aab0702 0x263c306865b04de 0x2bc25482eb0096 0xf4c1ec81db109a) (w 0x2cc418802100fa 0x85c1c4838d03ce 0x13ac2f28579090a 0x9ba010c1c50a52)) (q (w 0x196c0468b1f003a 0xf6430686270b6e 0x1f44c780b10662 0xdf41bd80b30cfe) (w 0x121401087c50ace 0x7441c482170af2 0x14a41c684eb0bca 0x71400381b90002))) (q (q (w 0x84200ec05b0016 0x1f12010c0d503ce 0x2c1c480210322 0x1ffa00ec01d00b6) (w 0x1efc4008389004a 0x4ea005c00b003a 0x762f2805300f2 0x16c010c01b0371)) (q (w 0x1141df400b8016 0x5040668860804b 0x15606287c68097 0xd7418583f50261) (w 0xd3443482030e9a 0x1b7452781af0b52 0x1bbc4da80510a16 0x74409683ff07b2)))) (q (q (q (w 0x6e429484f9042e 0x1c1457940518cfe 0x16643af84a30572 0x1a4c33f8869004a) (w 0x42a012c861067a 0x12844018a4f0a7e 0xcf42bf8051004a 0x19fc05988490d26)) (q (w 0xb8c419807b053e 0x85c306808305d2 0x1b40e88ae7012a 0x24bc11b852909f2) (w 0xaac04e40258372 0x20cc02288610cfe 0x17542d085d70bc6 0x1c00581b9004a))) (q (q (w 0x81c05640258002 0xba4171807b0102 0x2c012805480a3 0x13ac1bc898e804b) (w 0x15e202ac1b90a52 0x16605881c50c4e 0x85c3e280b30012 0x744011838905da)) (q (w 0x13ac294827500aa 0x74402c40558372 0x1a4434780b30012 0x3141c48aa50f8a) (w 0x1542f184eb0a52 0x1ec05940098372 0xe2406287c505d2 0x2430682370656))))) (q (q (q (q (w 0x940058001000e 0x62a004c0250042 0x8fc16080af0c0e 0x5d40538387050e) (w 0x3040c283511a2e 0x1a40df80450b02 0x178c4308275123a 0x14a44c785d50bae)) (q (w 0x9d448e861709d6 0x2c00380090372 0x6ec1c340218002 0xb7413084db015e) (w 0xf4c15582f10b0e 0x31c2f884b50bae 0x2a94061866d10c2 0x14a427c86170cfe))) (q (q (w 0x940c88832804b 0x840dc87c7030a 0x2c0048001000e 0x1fc004c009071a) (w 0x861de80d08017 0xcd422681ed06a9 0x202c29480c6804b 0x7942eb80250f7e)) (q (w 0x1c00580090002 0x20f202ac0071906 0x2aa02cc80b0022 0x32c1e6405b860a) (w 0xf9419a865f06aa 0xdd402a81e5008a 0xa600480290012 0x7202dc04500b5)))) (q (q (q (w 0x13e41f980370392 0xbb429587c5109a 0x89c12984310716 0x2c01e86170bca) (w 0x154004820500b6 0x2e00080070052 0x7602282590155 0x632014c5650b65)) (q (w 0x314405404583ca 0x11202dc7d100ab 0x2c00483bd057e 0x13ac0f2800480bb) (w 0x19e1ec807c80c7 0x18c00e87cb000a 0x81401e87c515c2 0x400481e500fe))) (q (q (w 0x2c003805d0bca 0x11401280e8803b 0xdd4074402583ca 0x4b40058024808b) (w 0x960008009003a 0x94004800b00ed 0x2401e801d0002 0x2631286028003)) (q (w 0x5b4128804f08cd 0x171c3818cd10202 0x241d8834d07c6 0x77c2d882230592) (w 0x1a3455285990516 0x14ac29186790716 0x1c30b8001148e 0xb0c5ea87588017))))))) (q (q (q (q (q (q (w 0x5b44e0401d9802 0x961d885c70e06 0xf615e82ef12e5 0x13e3df87630f91) (w 0x43468ca3000d 0x1f42031c1b900bb 0x111414140698182 0x38c241816f0516)) (q (w 0xc44456811918f2 0x1f44685801100b2 0x87413a8001000e 0xab2008c06913e6) (w 0x1c9c13e82d10492 0x64c219809f00ea 0x148c29580fb16fa 0xe2c4c28a470a3e))) (q (q (w 0x434686170cf2 0x2f2036c007044e 0x54403685bb0722 0xef465b87d11016) (w 0x174031801100d2 0x16ec06c800a8023 0x175c1c588530722 0x3c407c879d0ec6)) (q (w 0xef402e8001000e 0x662005c0630022 0x147c0ba848303da 0x342c1c58a4710a6) (w 0x185c000800b13e6 0x2e031805d000e 0x10c401b83910b75 0x14ac1c58853165e)))) (q (q (q (w 0x32dc4058a470a46 0x1a3400386170cf2 0x4400583bd0002 0xa12005c05d00c6) (w 0x2c020401182b2 0x874068403786f2 0x21842f183d90b72 0x400386170086)) (q (w 0xde13a80370372 0x147c017890b0b1d 0x1a3430b800b148e 0x10600380010cf2) (w 0x1e841fe82670add 0x45c5e284d90942 0x59443480fd0236 0xbc02f8c7301da))) (q (q (w 0x10202ec5030182 0x10600584970a06 0x6e202fc5e50121 0x6cc0208861153e) (w 0x103c01b805f071a 0xde00386170002 0x72a020c00b03f6 0x1040058037098a)) (q (w 0x17c64187be80bf 0x762031c0070082 0x1a3412a851f1216 0x17c3df80010cf2) (w 0x9bc24b80070082 0x18e005803700c6 0x18c3e58a9f0009 0x17c3df82270bca))))) (q (q (q (q (w 0x131400386170082 0x5f201bc00b006e 0x171c0498833074a 0x8ac292852d0012) (w 0x614164821d0446 0x185c2cc8985148e 0x40c06786790d1a 0x4003800b0036)) (q (w 0x17ec2c74009806e 0x2c00084970cf2 0x2422280f68083 0xdc00d8103019e) (w 0x10400580070002 0x400386171916 0x159c15585828083 0x242f88679025a))) (q (q (w 0x40038103019e 0x2c02084fd10d2 0x4202fc0370036 0x58c62281970832) (w 0x10402f836b04c6 0x6c08180cf0be2 0xdc00080070016 0x2182004c1b90012)) (q (w 0xdc003801b0186 0xca004c1b90012 0x185c05f8a470a3e 0x125c00484c5000e) (w 0x4600086790016 0x9200dc0c31009 0xa435789c10356 0x17945be8b810862)))) (q (q (q (w 0x1494296801b044e 0x16ec1c586790d1a 0x185c52383bd02f6 0x2c00481fb000e) (w 0xdc0088b910002 0x2c00484c5000a 0x20cc0a588688013 0x46691868a8017)) (q (w 0x1c1bc82370095 0x22a00dc5290012 0x24523860d17f6 0x218429480010cf2) (w 0x960008043051e 0x21a402b84cf05a9 0xdac4e188330382 0xffc1ec80cd0a16))) (q (q (w 0x200400d8237004a 0x1a3400380430012 0x6e29484eb0002 0x8600482370041) (w 0x962f183d908dd 0x2a92010c0210035 0x1a340048207003e 0x374008401f8002)) (q (w 0x2ff400f804f04c2 0x8dc1ba84910056 0x2412c87d30a1e 0x17c4000831106a6) (w 0x7e072850e8023 0xa6275800912be 0xa7c2e3867500e5 0xb8c58f89eb0482)))))) (q (q (q (q (q (w 0x143c11b80e517fa 0x2b9c01483e10b5e 0x291c0e8860d0c1e 0x400385f10022) (w 0x2412c852909d6 0x3c43b187788023 0x291c306805101f2 0x44287823706ea)) (q (w 0x964294800106a6 0x22ac3e440118012 0x124400b8c5900c2 0x9643e1823706ea) (w 0x12140fe40298be2 0x188c315865b15e2 0x18543578a45065e 0x1c552860d0c1e))) (q (q (w 0x13ac000868d0cf2 0x1c2c2dd40338a52 0x9642f880290066 0x131c44540298012) (w 0xfc357853d0a8a 0xa441b850b004e 0x1a3433c80090022 0x4021801b0042)) (q (w 0x4400f89b48023 0x2400d8529000e 0x171412785c68023 0xf845228bd50126) (w 0x11bc30786150d5e 0x1c2cc85d7154a 0x13ac000868d0cf2 0x51c0d6401f86a6)))) (q (q (q (w 0xec1ff801f062e 0xc44406801b0012 0x92010c0110002 0x194675402589d6) (w 0x9440280210ffa 0x433c80070076 0x2032010c0110036 0x2014188801f014a)) (q (w 0x1c0008679004a 0x18ac1098434803f 0x1abc2a48a45065e 0x2a94307861517aa) (w 0x43468679000e 0xa62fd8c4e804f 0x10941748649077d 0xd4401580390062))) (q (q (w 0x9bc12c81470f0a 0xfdc01483f704d2 0x9c3578545101a 0x94402801f0ffa) (w 0x6c0088021008a 0x1a3433c80070012 0x2402a80118002 0x664040824c8037)) (q (w 0x41c0c9401f8326 0x19e43158bf68043 0x171c1a68694804b 0x1b32007c957001e) (w 0x434000867903fe 0x136400086790e6e 0xe441e58002804f 0xb0c08080ee8057))))) (q (q (q (q (w 0xc545948973057a 0x2b1c2df82f48063 0xf643ff86dd080e 0x127440284830bc6) (w 0x14f40b48485092e 0x7445fb8a010c46 0x7ec2dd87bf09e6 0x964262844702f6)) (q (w 0x19e40038043017e 0xd42019c0090002 0xc201bc237012a 0x3dc00f40318cf2) (w 0x47417182b70562 0x8c07a88608073 0xc442480390c1a 0x24bc11b851f0a4a))) (q (q (w 0x13cc00381d10d1a 0x20040628567081e 0xcc00480010086 0xc42898bdc8047) (w 0x49c25b4031857a 0x21c01888490072 0x183417182e9053e 0x8dc2b380230d4e)) (q (w 0x1c0e8868d125e 0x2004062840f09e6 0x401980090086 0x24400803706d6) (w 0x8e00080430066 0xce4b98b3d05e5 0x2132010c0c10041 0x1d7a01bc7c504e6)))) (q (q (q (w 0x1d6425186dd0b4e 0x17b42dd80371802 0x125c24e831b04e2 0x188c00a865d090a) (w 0x85c12c84c517ee 0xc28f800d0d4e 0x2413a86790086 0x1c0118527017e)) (q (w 0x2fc21f80010d1a 0x14f40b4400d8012 0x12745fb8a010c46 0x2412c84c50906) (w 0x3400080bf0cf2 0x40412281a4801b 0x25cc56382c30062 0x212434c8b810012))) (q (q (w 0x8c2f281d10086 0x3420784f3000e 0x39c4d840158002 0x9bc0b940318b16) (w 0x2d2421a4037892e 0x83c59980b50946 0x1c2f28679048e 0xe6000869909e6)) (q (w 0x152c0d181151949 0x128c33b89790a9e 0x16bc01c85c70d9a 0xdc2cc83450b9e) (w 0x1a64004860d0c1e 0x3dc17580151092 0x7440e2803110c2 0x179427986791702))))))))) (q (q (q (q (q (q (w 0x10c0038023081e 0x28a01dc00d0002 0x68a01fc26b07fa 0x1b345a4813d009a) (w 0x16642d883450966 0xec5238b7d007e 0x3dc175803110c2 0x74434c8b81038a)) (q (w 0x103c27986791092 0x20cc00380230bca 0x340008043002a 0x2c9c05a8a848077) (w 0x161c434824107da 0x19e413784bf095a 0x134394813a807f 0x153c2a581a3022a))) (q (q (w 0x171c366867712f2 0xfc00780391486 0x21842d385af033e 0x2b9c12f83470b9e) (w 0xa4c09386a7042e 0x5401d80030a3e 0x10c424869903a2 0x179427986791702)) (q (w 0x3420780070046 0x1242b340038002 0xdc10e83a317ee 0xc443082b105c6) (w 0xc7c5c081d1038a 0x1c2f286790006 0x10c011840f09e6 0x2407b800d0002)))) (q (q (q (w 0xd1c0bc8510802b 0x4d400a847908f6 0x5600680030012 0x13cc02983730b15) (w 0xe3c01387388063 0x241e981d310d2 0xc4430800306fe 0x17942798b8103a2)) (q (w 0x10c0038023081e 0x173a013c00d0002 0x13cc5c080e101be 0x25c01340318bca) (w 0xc42d783d90012 0x3420784f303a2 0x1c00080230086 0x7e15b801e804f))) (q (q (w 0x63c254823d05d1 0x3cc29783a50f42 0x7c1498127068e 0x18340138833053a) (w 0x3400a80030012 0x7a013c0010086 0x9c523851f053a 0x340048003002a)) (q (w 0x772001c0010086 0x8a42d485af068a 0xb0c20a8bdc802b 0x9e0048001158e) (w 0x8d4037802d0f41 0x20cc1b6835100ba 0x1a3413a8043004e 0x1c30780010046))))) (q (q (q (q (w 0x64c03d8081001a 0x304004819902ce 0x57a016c003005e 0xdb428184970142) (w 0x2b84581883310c2 0x3040178199005a 0x10c424819f0006 0x8c2f28001001a)) (q (w 0x3314013402d800e 0xc600082c3057a 0xfc43480c910c1 0x149c0188833026e) (w 0x67c00180c10c1e 0x10c006868d002a 0x8c2f280010cf2 0x1bb40074037800e))) (q (q (w 0x16645818145068a 0xa4c0938ae5006e 0x179400a802d0a3e 0x8c2938003025a) (w 0x1c307868d0cf2 0x3400080431092 0x30042588030801f 0x3c26984d90016)) (q (w 0x19e401185271092 0x304003860f0d1a 0xc00680010086 0x173c06984b8801f) (w 0x8a42d485af01c2 0x8f44ac40158bca 0x1e840c7886107a6 0x3cc2978b03128e)))) (q (q (q (w 0xa4c0938ae50a0e 0xbc00a829d003e 0x1a3433c80230a4e 0xc0608009000e) (w 0x340008043001e 0xb60528000801f 0xb42cc81450069 0x136443088690016)) (q (w 0x30400784d309de 0x8c00180430bca 0x3400380010cf2 0x17fc05c81e08017) (w 0x20cc60082c317ba 0x1a3410e81ad06da 0x261412b400f8002 0x99415380b50066))) (q (q (w 0xae459e87270e42 0x166c2b280db0866 0x2a741f084b30956 0x3c0cf85b90b66) (w 0x2df434685270012 0x19e42f28a470a4a 0x602007c0070002 0x212200fc01f02f2)) (q (w 0x6640b3801f001e 0x2c523851f0182 0x3401180430012 0xe0008003005e) (w 0x64c0cc80810249 0x6e426280048017 0x83400540038006 0x2ec0ea400b853a)))))) (q (q (q (q (q (w 0xec438685410286 0x4021873b0e7a 0x72006c0030a52 0x16ec006838f0962) (w 0x185430780430012 0x1a3429485b5148e 0x433c800709d6 0x44001400f8006)) (q (w 0x1012007c00f0023 0x241c7819f0426 0x16bc2da800d0086 0x183c033800f00fa) (w 0x1a342f28a470c2a 0x1c27586790022 0x3600080030a52 0x2bc439f819f071d))) (q (q (w 0x2f5435783d700ae 0x1a340218009002a 0x179452386150c1e 0x1c27580010cf2) (w 0x3400880030a52 0x40218003011e 0x2f72006c01104ea 0x2f5403580270bfe)) (q (w 0xef418885ba801f 0x120a008c0030002 0xc12c80138026 0x3c4b940158012) (w 0x874429819f0586 0x1a41bb81ad002a 0x5442f28679001a 0x1c00180010d1a)))) (q (q (q (w 0x1cec23f83b0801f 0x291c10b838f0c2a 0xc33c8009000e 0x7200ac0010d1a) (w 0x291c10b80150c2a 0x1c00180010cf2 0xef400785ba803f 0x3e00687d10022)) (q (w 0x16a008c01b0005 0x3e004800d001e 0x15c13f83ed0641 0xb7c28f80470052) (w 0x1a400c802102b6 0x8745008bd517ee 0x47c444855509be 0x2c1403d88ad10fe))) (q (q (w 0x179412c83990bda 0xe4434688530cf2 0x1f4402c815106e2 0x340018001000e) (w 0x3e00783530012 0x214c12c80690025 0x20f40a8801115c2 0x2400680030fa2)) (q (w 0x4445784011801e 0x2fdc50085430c4a 0x222427a80251662 0x17b4058807b10fe) (w 0x34001885304b2 0x40078681077a 0x2400881510722 0x2a007c00d0fa2))))) (q (q (q (q (w 0x2e006800902e2 0x9142ff83dd0065 0x2b1c00e82f51112 0x214c19e82c3007a) (w 0x147c291852b0016 0xc444568679003e 0x3400385e50002 0x2da008c3bd0006)) (q (w 0x26c5e5850b0a7a 0x176c14b83ff0c56 0x1794008824b0132 0x13e41de8009000e) (w 0x406c8311115a 0x34007812d0006 0x6540388a468023 0x4e00480010a3e))) (q (q (w 0x2428787630419 0x3441e80111016 0x14f419b82948033 0x25cc15e824101fa) (w 0x4c0058853158e 0x64022850f046e 0x22b4008880b064e 0x24006883d0622)) (q (w 0x3c0018001025a 0x193403d84808017 0x17b4272821b055e 0x3c43ce825b002e) (w 0x34287823701f2 0xdbc0c18391064e 0xaa008c00b0012 0x14007812d0a3e)))) (q (q (w 0x1ec1744005801a 0x40cf85ed043a 0x321c57740138012 0x15c21a86fb194e) (w 0x185427c85b5042e 0x19e4001868d0d4e 0x4c5ea80070002 0x1a9c00a8b010c1a)) (q (w 0x241de8259000a 0x32dc346800b06a6 0xc00680111016 0x6e40008679001e) (w 0x1a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h26 h28 h30 h33 h56 h58 h60 h62 h64 h90 h94 h95 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2286179 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,(R u1 Z5 1),(R u1 Z5 1)⟩,Z811,Z1819,(R u37 Z2719 37)⟩,⟨⟨Z290,Z4094,Z290,Z290⟩,(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R u57 Z3010 57)⟩,⟨Z496,(R u95 (R u71 Z1169 71) 95),Z2258,Z3445⟩,⟨(R Z647 u69 69),(R u30 Z1452 30),Z2473,Z3810⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4006,(R u1 Z39 1),(R u1 Z39 1)⟩,Z868,Z1865,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u71 Z321 71),(R Z4120 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1028,(R u57 Z2067 57),(R u62 (R u30 Z3167 30) 62)⟩,⟨Z531,Z1213,Z2330,Z3505⟩,⟨Z705,(R u95 Z1589 95),(R u57 Z2503 57),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4043,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z917,(R u101 Z1892 101),Z2843⟩,⟨⟨(R u71 Z362 71),Z4148,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1072 u69 69),(R Z2191 u171 171),(R u120 Z3310 120)⟩,⟨Z574,(R u57 Z1251 57),Z2385,Z3613⟩,⟨(R u71 Z749 71),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R Z2615 u179 179),Z3941⟩⟩,⟨⟨⟨Z183,Z4067,Z183,Z183⟩,Z950,(R u101 Z1934 101),(R u120 Z2911 120)⟩,⟨(R u65 Z424 65),(R Z1123 u94 94),Z2230,Z3382⟩,⟨Z596,(R u95 Z1372 95),Z2415,Z3670⟩,⟨Z790,Z1732,Z2657,(R Z3963 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3989,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z821 1),(R Z1841 u164 164),(R u101 Z2742 101)⟩,⟨⟨(R Z295 u69 69),(R Z4105 u106 106),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1000,Z2026,(R u57 Z3014 57)⟩,⟨Z503,(R u95 (R u71 Z1175 71) 95),(R (R Z2273 u106 106) u124 124),Z3471⟩,⟨Z682,(R u62 (R u30 Z1504 30) 62),Z2477,Z3820⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4010,(R u65 Z62 65),(R u65 Z62 65)⟩,Z880,Z1869,Z2821⟩,⟨⟨(R u71 Z330 71),Z4130,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1047 u5 5),(R Z2086 u33 33),Z3211⟩,⟨Z544,Z1220,(R u62 Z2341 62),Z3525⟩,⟨(R u7 Z716 7),(R u95 Z1594 95),Z2548,Z3914⟩⟩,⟨⟨⟨Z155,Z4050,Z155,Z155⟩,Z922,(R u101 Z1899 101),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z368 71),Z4161,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u30 Z1081 30),(R Z2218 u105 105),Z3319⟩,⟨Z580,(R u90 Z1328 90),Z2392,Z3639⟩,⟨Z765,(R u95 Z1641 95),(R (R Z2641 u113 113) u123 123),Z3947⟩⟩,⟨⟨⟨Z187,Z4071,Z187,Z187⟩,Z958,(R u101 Z1938 101),(R u57 Z2922 57)⟩,⟨Z455,(R Z1128 u94 94),Z2234,Z3388⟩,⟨(R (R Z620 u5 5) u14 14),(R u90 Z1421 90),Z2434,Z3694⟩,⟨Z796,(R (R Z1762 u106 106) u114 114),(R u60 Z2667 60),(R Z3968 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3993 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z828 1),Z1846,Z2760⟩,⟨⟨(R u7 Z305 7),Z4109,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1014,(R u120 Z2049 120),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R Z514 u3 3),Z1193,(R u37 Z2287 37),Z3488⟩,⟨Z689,(R u95 Z1580 95),Z2484,Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4034,(R u65 Z66 65),(R u65 Z66 65)⟩,Z891,(R u37 Z1876 37),(R Z2830 u56 56)⟩,⟨⟨Z334,(R (R Z4134 u106 106) u114 114),Z334,Z334⟩,Z1051,Z2128,(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z548,(R u120 Z1224 120),Z2359,Z3551⟩,⟨(R u71 Z733 71),(R u95 Z1600 95),(R (R Z2562 u58 58) u178 178),(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z160,Z4055,Z160,Z160⟩,Z935,(R u37 Z1906 37),(R u120 Z2901 120)⟩,⟨(R u1 Z389 1),(R Z1099 u150 150),(R (R Z2222 u105 105) u123 123),Z3324⟩,⟨Z587,(R (R u90 (R Z1335 u89 89) 90) u94 94),Z2401,Z3647⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),(R Z2645 u123 123),(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z191,Z4078,Z191,Z191⟩,Z968,Z1957,(R u57 Z2926 57)⟩,⟨(R u90 Z472 90),(R u7 Z1139 7),Z2238,Z3415⟩,⟨Z628,Z1426,Z2444,Z3745⟩,⟨Z800,(R (R Z1787 u3 3) u33 33),(R u120 Z2692 120),(R Z3972 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4001,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z849 65),Z1853,(R u62 Z2773 62)⟩,⟨⟨(R u7 Z316 7),Z4116,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1020,Z2055,(R u57 Z3118 57)⟩,⟨Z523,(R Z1206 u56 56),(R u101 Z2311 101),Z3498⟩,⟨(R Z701 u94 94),(R u95 Z1584 95),(R u57 Z2490 57),Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4039,(R u65 Z70 65),(R u65 Z70 65)⟩,Z902,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z342 7),(R Z4141 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1058,(R (R Z2141 u58 58) u170 170),(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R Z570 u28 28) u140 140),(R u120 Z1228 120),(R (R Z2380 u106 106) u126 126),Z3601⟩,⟨(R u71 Z742 71),(R u95 Z1604 95),(R (R Z2567 u58 58) u178 178),Z3930⟩⟩,⟨⟨⟨Z178,(R Z4059 u114 114),Z178,Z178⟩,Z944,(R u37 Z1911 37),(R u120 Z2907 120)⟩,⟨(R u1 Z402 1),Z1109,(R u60 Z2226 60),Z3351⟩,⟨Z592,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2409,Z3663⟩,⟨(R Z782 u14 14),Z1726,Z2650,Z3955⟩⟩,⟨⟨⟨Z285,(R Z4086 u106 106),Z285,Z285⟩,Z976,(R u37 (R u7 Z1973 7) 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u90 Z483 90),(R u71 Z1161 71),(R u60 Z2242 60),Z3427⟩,⟨Z635,(R u90 Z1434 90),(R (R Z2461 u64 64) u176 176),Z3755⟩,⟨Z804,Z1813,(R u37 Z2706 37),(R Z3979 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3986,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z814 1),Z1828,(R Z2722 u181 181)⟩,⟨⟨Z291,Z4102,Z291,Z291⟩,(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),(R u57 Z3011 57)⟩,⟨Z497,(R u71 Z1171 71),Z2267,Z3446⟩,⟨(R Z651 u69 69),(R (R Z1473 u31 31) u157 157),Z2474,Z3813⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4007,(R u1 Z43 1),(R u1 Z43 1)⟩,Z871,Z1866,Z2806⟩,⟨⟨(R u71 Z322 71),(R Z4121 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1034,(R u57 Z2070 57),(R u62 (R u30 Z3168 30) 62)⟩,⟨Z535,(R u120 Z1215 120),(R u62 Z2332 62),Z3519⟩,⟨(R u7 Z707 7),(R u95 Z1590 95),(R u57 Z2506 57),Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4044 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z918,(R u101 Z1895 101),Z2858⟩,⟨⟨(R u71 Z364 71),Z4152,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1073 u69 69),(R Z2193 u171 171),(R (R Z3313 u124 124) u126 126)⟩,⟨Z576,(R u57 Z1253 57),Z2386,Z3632⟩,⟨(R u95 (R u71 Z751 71) 95),(R u95 Z1637 95),(R Z2616 u179 179),Z3943⟩⟩,⟨⟨⟨Z184,Z4068,Z184,Z184⟩,Z952,(R u101 Z1935 101),(R u57 Z2919 57)⟩,⟨(R (R Z436 u89 89) u105 105),(R Z1124 u94 94),(R u60 Z2231 60),Z3384⟩,⟨Z597,(R u95 Z1373 95),Z2418,Z3689⟩,⟨Z791,(R Z1734 u33 33),(R u60 Z2661 60),(R Z3964 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3990 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z823 1),(R Z1842 u164 164),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z296 u69 69),Z4106,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1004,Z2029,(R u57 Z3015 57)⟩,⟨Z505,Z1182,(R (R Z2275 u106 106) u124 124),Z3472⟩,⟨Z683,(R u62 (R u30 Z1509 30) 62),Z2480,Z3821⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4011 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,Z883,Z1870,Z2824⟩,⟨⟨(R u71 Z331 71),Z4131,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1048 u5 5),Z2122,(R (R Z3232 u64 64) u191 191)⟩,⟨Z545,(R u120 Z1221 120),(R u62 Z2343 62),Z3545⟩,⟨(R u7 Z720 7),(R u95 Z1595 95),Z2551,Z3916⟩⟩,⟨⟨⟨Z157,Z4052,Z157,Z157⟩,Z926,(R u101 Z1901 101),(R u120 Z2889 120)⟩,⟨(R u71 Z369 71),(R u30 Z1085 30),(R (R Z2219 u105 105) u123 123),Z3321⟩,⟨Z581,(R u122 (R u90 Z1329 90) 122),Z2394,Z3641⟩,⟨Z768,(R u95 Z1642 95),(R (R Z2642 u113 113) u123 123),Z3948⟩⟩,⟨⟨⟨Z188,Z4072,Z188,Z188⟩,Z961,(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨(R (R Z461 u14 14) u26 26),Z1129,(R u60 Z2235 60),Z3390⟩,⟨(R (R Z621 u5 5) u14 14),(R u90 Z1422 90),Z2435,Z3696⟩,⟨Z797,(R (R Z1763 u106 106) u114 114),(R u120 Z2679 120),(R Z3969 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z833 u145 145),Z1847,(R u62 Z2762 62)⟩,⟨⟨(R u7 Z306 7),Z4113,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1017,(R u120 Z2051 120),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R Z515 u3 3),Z1194,(R u37 Z2291 37),Z3491⟩,⟨Z693,(R u95 Z1581 95),Z2485,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4035,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u90 Z892 90),(R u37 Z1879 37),(R Z2831 u56 56)⟩,⟨⟨(R u7 Z339 7),(R Z4135 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1053,Z2135,(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z551,Z1225,Z2370,Z3559⟩,⟨(R u71 Z736 71),(R u95 Z1601 95),(R (R Z2563 u58 58) u178 178),Z3924⟩⟩,⟨⟨⟨Z161,(R Z4056 u106 106),Z161,Z161⟩,(R Z938 u3 3),(R u37 Z1907 37),(R u120 Z2902 120)⟩,⟨(R u1 Z395 1),Z1103,Z2223,Z3325⟩,⟨Z588,Z1341,Z2404,Z3649⟩,⟨Z778,Z1712,(R (R Z2646 u113 113) u123 123),Z3952⟩⟩,⟨⟨⟨Z192,Z4080,Z192,Z192⟩,Z969,Z1958,(R u57 Z2927 57)⟩,⟨Z477,(R u7 Z1145 7),(R u60 Z2239 60),Z3417⟩,⟨Z629,Z1428,(R (R Z2456 u64 64) u176 176),Z3752⟩,⟨Z801,(R (R Z1788 u3 3) u33 33),(R (R Z2697 u114 114) u124 124),(R Z3973 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4002,Z35,Z35⟩,(R (R Z859 u89 89) u113 113),Z1854,(R Z2776 u56 56)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4117,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1021,(R u120 Z2056 120),(R u57 Z3123 57)⟩,⟨Z525,Z1209,(R u101 Z2317 101),Z3500⟩,⟨(R Z702 u94 94),(R u95 Z1585 95),(R u57 Z2493 57),Z3896⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u90 Z904 90),(R u101 Z1889 101),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z343 7),Z4142,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1060,(R (R Z2143 u58 58) u170 170),(R u120 Z3298 120)⟩,⟨(R (R Z571 u28 28) u140 140),Z1229,(R (R Z2381 u106 106) u126 126),Z3602⟩,⟨(R u95 (R u71 Z745 71) 95),(R u95 Z1605 95),Z2594,Z3938⟩⟩,⟨⟨⟨Z179,Z4060,Z179,Z179⟩,Z945,(R u37 Z1913 37),(R u120 Z2908 120)⟩,⟨(R Z410 u137 137),Z1112,Z2227,Z3352⟩,⟨Z593,(R (R (R Z1364 u28 28) u31 31) u155 155),Z2411,Z3665⟩,⟨Z785,Z1727,Z2651,Z3959⟩⟩,⟨⟨⟨Z287,Z4088,Z287,Z287⟩,Z982,(R u37 (R u7 Z1974 7) 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z488 u106 106),(R u95 (R u71 Z1163 71) 95),(R u60 Z2243 60),Z3430⟩,⟨Z637,Z1437,Z2462,Z3756⟩,⟨Z805,Z1814,(R u37 Z2710 37),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3987,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u1 Z817 1),Z1831,(R u101 Z2729 101)⟩,⟨⟨Z292,Z4103,Z292,Z292⟩,(R (R Z996 u28 28) u148 148),Z2011,(R u57 Z3012 57)⟩,⟨Z499,(R u95 (R u71 Z1172 71) 95),(R (R Z2270 u106 106) u124 124),Z3449⟩,⟨Z679,(R u95 Z1487 95),Z2475,Z3814⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4008 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,Z876,Z1867,Z2817⟩,⟨⟨(R u71 Z327 71),Z4122,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1041,(R u57 Z2074 57),(R u62 (R u30 Z3178 30) 62)⟩,⟨Z540,(R u120 Z1217 120),(R u62 Z2335 62),Z3521⟩,⟨(R u7 Z710 7),(R u95 Z1591 95),(R Z2511 u33 33),Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4045,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z919,(R u101 Z1896 101),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z365 71),(R Z4153 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1075 u69 69),(R Z2194 u171 171),Z3317⟩,⟨Z578,(R u57 Z1254 57),Z2388,Z3633⟩,⟨Z758,(R u95 Z1638 95),(R Z2618 u179 179),Z3944⟩⟩,⟨⟨⟨Z185,Z4069,Z185,Z185⟩,Z954,(R u101 Z1936 101),(R u57 Z2920 57)⟩,⟨Z440,(R Z1126 u94 94),Z2232,Z3385⟩,⟨Z598,(R u95 Z1384 95),Z2421,Z3690⟩,⟨Z794,(R Z1735 u33 33),(R u60 Z2662 60),(R Z3965 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3991,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z825 1),(R Z1843 u164 164),Z2753⟩,⟨⟨(R Z298 u69 69),Z4107,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1008,(R Z2034 u56 56),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z509,Z1183,Z2276,Z3473⟩,⟨Z685,(R u62 (R u30 Z1515 30) 62),Z2482,Z3822⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4012,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z885 u26 26),(R u37 Z1873 37),(R Z2827 u56 56)⟩,⟨⟨(R u71 Z332 71),(R Z4132 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1049 u5 5),Z2124,(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z546,Z1222,(R u62 Z2346 62),Z3546⟩,⟨(R u7 Z723 7),(R u95 Z1597 95),Z2553,Z3919⟩⟩,⟨⟨⟨Z158,Z4053,Z158,Z158⟩,Z928,(R u101 (R Z1904 u69 69) 101),(R u120 Z2896 120)⟩,⟨Z386,(R u30 Z1091 30),(R (R Z2220 u105 105) u123 123),Z3322⟩,⟨Z582,(R u122 (R u90 Z1330 90) 122),Z2395,Z3644⟩,⟨Z775,(R Z1658 u94 94),(R Z2643 u113 113),Z3949⟩⟩,⟨⟨⟨Z189,(R Z4073 u114 114),Z189,Z189⟩,Z964,(R u101 Z1940 101),(R u57 Z2924 57)⟩,⟨Z467,(R u7 Z1132 7),Z2236,Z3412⟩,⟨(R (R Z623 u5 5) u14 14),(R u90 Z1423 90),Z2437,Z3701⟩,⟨Z798,Z1765,(R u120 Z2680 120),(R Z3970 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3998,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z840 65),Z1849,(R u62 Z2770 62)⟩,⟨⟨(R u7 Z314 7),(R Z4114 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1018,(R u120 Z2053 120),(R u57 Z3116 57)⟩,⟨(R Z519 u3 3),Z1199,(R Z2299 u173 173),Z3495⟩,⟨Z696,(R u95 Z1582 95),Z2486,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4037,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u90 Z895 90),(R u37 Z1880 37),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z340 7),(R Z4139 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1054,(R (R Z2138 u58 58) u170 170),(R u95 Z3247 95)⟩,⟨Z557,(R u120 Z1226 120),(R (R Z2376 u106 106) u126 126),Z3560⟩,⟨(R u95 (R u71 Z739 71) 95),(R u95 Z1602 95),(R (R Z2565 u58 58) u178 178),Z3926⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4057,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z940 u3 3),(R u37 Z1908 37),(R u120 Z2903 120)⟩,⟨(R u1 Z398 1),Z1106,Z2224,Z3327⟩,⟨Z589,Z1355,Z2406,Z3651⟩,⟨(R Z779 u14 14),Z1723,Z2647,Z3953⟩⟩,⟨⟨⟨Z247,Z4083,Z247,Z247⟩,Z970,(R u37 (R u7 Z1962 7) 37),(R u57 Z2928 57)⟩,⟨(R u90 Z478 90),(R u7 Z1148 7),(R u60 Z2240 60),Z3424⟩,⟨Z631,(R u90 Z1431 90),(R (R Z2458 u64 64) u176 176),Z3753⟩,⟨Z802,(R (R Z1791 u3 3) u33 33),Z2700,(R (R Z3974 u14 14) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4004,(R u1 Z37 1),(R u1 Z37 1)⟩,Z864,Z1861,(R u120 Z2783 120)⟩,⟨⟨(R u71 Z319 71),Z4118,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1022,(R u120 Z2057 120),(R u57 Z3124 57)⟩,⟨Z526,Z1210,(R (R Z2325 u105 105) u125 125),Z3501⟩,⟨(R Z703 u94 94),(R u95 Z1586 95),(R u57 Z2497 57),(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z87,(R Z4041 u106 106),Z87,Z87⟩,(R u90 Z907 90),(R u101 Z1890 101),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z344 7),Z4146,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1064,Z2170,(R u120 Z3299 120)⟩,⟨(R (R Z572 u28 28) u140 140),(R u57 Z1248 57),Z2382,Z3603⟩,⟨(R u71 Z746 71),Z1606,Z2606,(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z181,Z4064,Z181,Z181⟩,Z947,(R u101 Z1932 101),(R u120 Z2909 120)⟩,⟨(R u65 Z415 65),Z1114,Z2228,Z3353⟩,⟨Z594,(R (R Z1365 u28 28) u155 155),Z2412,Z3666⟩,⟨Z787,Z1728,(R u60 Z2655 60),(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z288,Z4090,Z288,Z288⟩,(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z493,(R u71 Z1165 71),Z2254,Z3441⟩,⟨Z641,(R Z1445 u124 124),Z2463,Z3757⟩,⟨Z808,Z1817,(R u37 Z2712 37),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3988,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z819 1),(R Z1839 u164 164),(R u101 Z2736 101)⟩,⟨⟨Z293,Z4104,Z293,Z293⟩,Z997,Z2022,(R u57 Z3013 57)⟩,⟨Z500,(R u71 Z1174 71),(R (R Z2272 u106 106) u124 124),Z3469⟩,⟨Z680,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2476,Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4009,(R u1 Z45 1),(R u1 Z45 1)⟩,Z877,Z1868,Z2819⟩,⟨⟨(R u71 Z328 71),Z4123,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1046 u5 5),(R u57 Z2076 57),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z541,Z1219,Z2340,Z3524⟩,⟨(R u7 Z714 7),(R u95 Z1592 95),Z2547,Z3910⟩⟩,⟨⟨⟨Z141,Z4049,Z141,Z141⟩,Z921,(R u101 Z1898 101),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z366 71),(R Z4157 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1076,(R (R Z2217 u105 105) u123 123),Z3318⟩,⟨Z579,(R Z1256 u26 26),Z2389,Z3635⟩,⟨Z764,(R u95 Z1639 95),(R Z2620 u179 179),Z3945⟩⟩,⟨⟨⟨Z186,(R Z4070 u106 106),Z186,Z186⟩,Z956,(R u101 Z1937 101),(R u57 Z2921 57)⟩,⟨Z444,(R Z1127 u94 94),(R u60 Z2233 60),Z3386⟩,⟨Z599,(R (R Z1391 u89 89) u123 123),Z2432,Z3691⟩,⟨Z795,(R (R Z1759 u106 106) u114 114),Z2663,(R Z3967 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z827 1),(R Z1844 u164 164),(R u62 Z2758 62)⟩,⟨⟨(R u7 Z304 7),(R Z4108 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1009,(R Z2035 u56 56),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z512,Z1187,(R u37 Z2278 37),Z3475⟩,⟨Z687,(R u30 (R (R Z1521 u14 14) u26 26) 30),Z2483,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4016,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z889 u26 26),(R u37 Z1875 37),(R Z2829 u56 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4133 u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1050,Z2126,(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z547,(R u120 Z1223 120),(R Z2351 u14 14),Z3550⟩,⟨(R (R Z728 u31 31) u143 143),(R u95 Z1598 95),Z2560,Z3920⟩⟩,⟨⟨⟨Z159,Z4054,Z159,Z159⟩,Z932,Z1905,(R u120 Z2898 120)⟩,⟨Z387,(R u30 Z1094 30),(R Z2221 u123 123),Z3323⟩,⟨Z583,(R u122 (R u90 Z1334 90) 122),Z2398,Z3645⟩,⟨Z776,(R u101 (R u65 Z1692 65) 101),(R (R Z2644 u113 113) u123 123),Z3950⟩⟩,⟨⟨⟨Z190,Z4074,Z190,Z190⟩,Z966,(R u101 Z1941 101),(R u57 Z2925 57)⟩,⟨(R u90 Z469 90),(R u7 Z1135 7),(R u60 Z2237 60),Z3413⟩,⟨Z626,Z1425,Z2439,Z3742⟩,⟨Z799,Z1773,Z2683,(R (R Z3971 u14 14) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4000,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z843 65),Z1852,(R u62 Z2771 62)⟩,⟨⟨(R u7 Z315 7),(R Z4115 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1019,(R u120 Z2054 120),(R u57 Z3117 57)⟩,⟨Z522,(R Z1205 u56 56),(R u101 Z2304 101),Z3496⟩,⟨(R Z699 u94 94),(R u95 Z1583 95),Z2487,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4038,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u90 Z901 90),(R u37 Z1885 37),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z341 7),Z4140,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1056,(R (R Z2140 u58 58) u170 170),(R u95 Z3257 95)⟩,⟨(R (R Z569 u28 28) u140 140),(R u120 Z1227 120),(R (R Z2378 u106 106) u126 126),Z3599⟩,⟨(R u71 Z740 71),(R u95 Z1603 95),(R (R Z2566 u58 58) u178 178),(R Z3928 u114 114)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4058,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z943 u3 3),(R u37 Z1910 37),(R u120 Z2906 120)⟩,⟨(R u1 Z401 1),Z1108,Z2225,Z3328⟩,⟨Z591,(R (R (R Z1362 u28 28) u31 31) u155 155),Z2408,Z3661⟩,⟨(R Z780 u14 14),Z1724,(R u60 Z2649 60),(R Z3954 u114 114)⟩⟩,⟨⟨⟨Z284,Z4084,Z284,Z284⟩,Z973,(R u37 (R u7 Z1971 7) 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u90 Z480 90),(R (R Z1151 u31 31) u151 151),Z2241,Z3425⟩,⟨Z632,(R u90 Z1432 90),(R (R Z2460 u64 64) u176 176),Z3754⟩,⟨Z803,Z1799,(R u37 Z2703 37),(R Z3975 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4005,(R u1 Z38 1),(R u1 Z38 1)⟩,Z865,Z1864,(R u120 Z2795 120)⟩,⟨⟨(R u71 Z320 71),Z4119,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1023,Z2059,(R u62 Z3166 62)⟩,⟨Z529,(R u120 Z1212 120),Z2329,Z3503⟩,⟨(R Z704 u94 94),(R u95 Z1588 95),(R u57 Z2499 57),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4042,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z913 u114 114),(R u101 Z1891 101),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z361 71),(R Z4147 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1067,Z2188,Z3300⟩,⟨Z573,(R u57 Z1250 57),Z2383,Z3604⟩,⟨(R u95 (R u71 Z748 71) 95),(R u30 Z1620 30),Z2613,Z3940⟩⟩,⟨⟨⟨Z182,Z4066,Z182,Z182⟩,Z948,(R u101 Z1933 101),(R u120 Z2910 120)⟩,⟨(R u65 Z418 65),Z1121,(R u60 Z2229 60),Z3359⟩,⟨Z595,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2414,Z3668⟩,⟨Z788,Z1729,(R u60 Z2656 60),(R Z3961 u14 14)⟩⟩,⟨⟨⟨Z289,(R Z4092 u114 114),Z289,Z289⟩,(R Z993 u148 148),(R u101 (R u71 Z1997 71) 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z494,(R u71 Z1167 71),Z2256,Z3443⟩,⟨Z644,Z1447,Z2468,Z3774⟩,⟨Z809,Z1818,(R u37 Z2716 37),Z3983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
