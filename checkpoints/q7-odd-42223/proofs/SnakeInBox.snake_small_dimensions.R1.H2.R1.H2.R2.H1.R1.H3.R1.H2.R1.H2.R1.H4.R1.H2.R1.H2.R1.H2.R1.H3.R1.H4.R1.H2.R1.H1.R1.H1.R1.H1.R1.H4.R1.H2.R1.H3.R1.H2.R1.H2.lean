import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s2287748 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13087506460) (lf 286725) (lf 286725)) (lf 106113677910169) (lf 140200551866543) (lf 1892455)) (node (node (lf 112711552966797) (lf 13423370312) (lf 112711552966797) (lf 112711552966797)) (lf 6715398561535624495238) (lf 8560226109437932765320) (lf 140203907735727)) (node (lf 30238247673875) (lf 7449485359) (lf 1522266157846519826) (lf 140754603065534)) (node (lf 981886983952621714) (lf 855785096552431766) (lf 15101305037) (lf 3162443))) (node (node (node (lf 2483200005) (lf 13892911144) (lf 2483200005) (lf 2483200005)) (lf 8265006124671624741008) (lf 106115691389089) (lf 1908841)) (node (node (lf 1433735) (lf 14362992726) (lf 1433735) (lf 1433735)) (lf 128104984289445) (lf 1925315) (lf 8892402629997261095088)) (node (lf 118209782145171) (lf 35737416605737) (lf 122609976533143) (lf 3285391)) (node (lf 8117288054694580748428) (lf 549473243359494170) (lf 123710025195735) (lf 3244383))) (node (node (node (lf 1122313) (lf 16107536428) (lf 1122313) (lf 1122313)) (lf 3020234789) (lf 1630403) (lf 1925227)) (node (node (lf 11879587985) (lf 16108011622) (lf 11879587985) (lf 11879587985)) (lf 129205167038635) (lf 13758931085) (lf 974935)) (node (lf 84122774184073) (lf 132503030833297) (lf 5973286937) (lf 3227925)) (node (lf 10805829783) (lf 1564735) (lf 436900847076180048) (lf 12214919222))) (node (node (node (lf 92919001391241) (lf 12482895930) (lf 92919001391241) (lf 92919001391241)) (lf 56627600613411) (lf 8486430125394151096454) (lf 132507057873069)) (node (lf 1220629) (lf 103915460059301) (lf 53331750395921) (lf 8188166236)) (node (lf 7969822190145161560200) (lf 409620) (lf 14967087323) (lf 3309867)) (node (lf 18143888220177) (lf 69823216672799) (lf 9445746397716005191840) (lf 102264782405656)))) (node (node (node (node (lf 1204357) (lf 117658213859356) (lf 1204357) (lf 1204357)) (lf 106113677893785) (lf 7084410014100092207262) (lf 61029808136231)) (node (node (lf 253969) (lf 15033983072) (lf 253969) (lf 253969)) (lf 26940786663461) (lf 647245) (lf 8855513644349823500462)) (node (lf 47832447000599) (lf 7449600047) (lf 1777813) (lf 141304358904033)) (node (lf 51129237069845) (lf 855785096552431766) (lf 1008927827197264028) (lf 3293515))) (node (node (node (lf 11074084997) (lf 16107503656) (lf 11074084997) (lf 11074084997)) (lf 6644080675) (lf 141300197728433) (lf 7047274569)) (node (node (lf 927837191354318982) (lf 15436734566) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118009301034123428) (lf 5436448837) (lf 1007735)) (node (lf 7896026205551422750854) (lf 11215908654132681342992) (lf 118761685827734) (lf 3178761)) (node (lf 8117414157133615890572) (lf 104466222637226) (lf 123710025162911) (lf 3211631))) (node (node (node (lf 22541666230281) (lf 13087719478) (lf 22541666230281) (lf 22541666230281)) (lf 2751766533) (lf 1459208065542299652) (lf 7449960547)) (node (lf 1204243) (lf 1053937981860438178) (lf 8707854109071898083468) (lf 8523800631)) (node (lf 119307817394327) (lf 132504104607889) (lf 123709622509769) (lf 3277079)) (node (lf 12819095707) (lf 69823350956091) (lf 123710025212113) (lf 13422878792))) (node (node (node (lf 6198790635083801870468) (lf 126456320278586) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 56628540137507) (lf 40136939708425) (lf 130307833036972)) (node (lf 1677893637) (lf 103915460010125) (lf 132505178579145) (lf 884828)) (node (lf 10404369013426501148690) (lf 1499191) (lf 1810525) (lf 3326257)) (node (lf 53328528777233) (lf 106115691405495) (lf 843875) (lf 10201194520)))) (node (node (node (node (lf 1335431) (lf 139648446742556) (lf 1335431) (lf 1335431)) (lf 123708011454621) (lf 35738356162593) (lf 4353927054535982366758)) (node (node (lf 647199) (lf 13422420040) (lf 647199) (lf 647199)) (lf 216195324652584968) (lf 1486246157188972620) (lf 141303419363537)) (node (lf 10256777044239291965458) (lf 16040452267) (lf 52232641470535) (lf 141304291786976)) (node (lf 88521223397525) (lf 101717107875993) (lf 69825498701911) (lf 3244369))) (node (node (node (lf 13221601413) (lf 105564659515436) (lf 13221601413) (lf 13221601413)) (lf 11476967587) (lf 141300197630113) (lf 860201)) (node (node (lf 5435957257) (lf 17047347326) (lf 5435957257) (lf 5435957257)) (lf 8560118009301034107016) (lf 6241755205) (lf 1007699)) (node (lf 18143619768329) (lf 106114751783081) (lf 6510288983) (lf 3162383)) (node (lf 4228128799) (lf 104466155389082) (lf 140202699579551) (lf 3342703))) (node (node (node (lf 9740061028098951421956) (lf 117659958689846) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 95119098552483) (lf 918844288368394372) (lf 16040943787)) (node (lf 5570207763) (lf 59926403964965) (lf 778319) (lf 1040507)) (node (lf 119307280490633) (lf 483379) (lf 15101272217) (lf 3326235)) (node (lf 14966841503) (lf 69823350956079) (lf 141302345490641) (lf 15033491552))) (node (node (node (lf 9887797121270329483268) (lf 109964048269376) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10847144912193109418018) (lf 3837319128084159954952) (lf 69826438291503)) (node (lf 10268876947) (lf 8707709976289488486564) (lf 123709085524113) (lf 572024230805094494)) (node (lf 102814874558611) (lf 34638307581975) (lf 6510321741) (lf 3326271)) (node (lf 53330676293657) (lf 106115691372719) (lf 6913024035) (lf 126454038577176)))) (node (node (node (node (lf 873787397950718084) (lf 105564391079976) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454609) (lf 4362469408) (lf 130857454854310)) (node (node (lf 1302673) (lf 126457259802696) (lf 1302673) (lf 1302673)) (lf 468400752277356552) (lf 1925325) (lf 141303419314353)) (node (lf 100615985504407) (lf 8781505959783715651750) (lf 4353854988144777773078) (lf 3187075)) (node (lf 103914386186389) (lf 101717040758936) (lf 69825364418591) (lf 3244381))) (node (node (node (lf 1122439) (lf 13892943916) (lf 1122439) (lf 1122439)) (lf 2751766563) (lf 9445602264933595480224) (lf 128108608430249)) (node (node (lf 10805715085) (lf 139652339056726) (lf 10805715085) (lf 10805715085)) (lf 10994736881380318601250) (lf 14832771277) (lf 679987)) (node (lf 396334361072549908) (lf 97318390276241) (lf 5973401625) (lf 3293455)) (node (lf 4228112407) (lf 106115557073053) (lf 1843297) (lf 10201653272))) (node (node (node (lf 92918464454789) (lf 139650191573046) (lf 92918464454789) (lf 92918464454789)) (lf 94569074278532) (lf 1468229558850879559) (lf 7315742765)) (node (lf 3025491222364862709779) (lf 486415151055273996) (lf 1827023) (lf 8523833451)) (node (lf 7969714099905612644488) (lf 3691405347) (lf 1794139) (lf 3227943)) (node (lf 53328528793629) (lf 69823216705591) (lf 123709622460577) (lf 85772107743256))) (node (node (node (lf 112711552868493) (lf 123158187999296) (lf 112711552868493) (lf 112711552868493)) (lf 127005338443943) (lf 128107668906183) (lf 140203907735787)) (node (lf 10268876933) (lf 1433647) (lf 8265082710607389065360) (lf 572022031244836926)) (node (lf 120409073901723) (lf 531454995955236886) (lf 12839366271999406604316) (lf 3227973)) (node (lf 87046201075363972919820304) (lf 140200686117023) (lf 59380608024644) (lf 94568469331996))))) (node (node (node (node (node (lf 286739) (lf 109961632350236) (lf 286739) (lf 286739)) (lf 123705863954585) (lf 140200551866527) (lf 61029942616135)) (node (node (lf 918820095555379332) (lf 1597519) (lf 918820095555379332) (lf 918820095555379332)) (lf 8486285992611741450374) (lf 8560262138234951729288) (lf 140203773485287)) (node (lf 47830433718291) (lf 7449468971) (lf 14832836805) (lf 140754602934462)) (node (lf 1286173) (lf 104465954168998) (lf 15101304989) (lf 3195211))) (node (node (node (lf 4630683653) (lf 117659019165736) (lf 4630683653) (lf 4630683653)) (lf 1335331) (lf 141300197744817) (lf 860263)) (node (node (lf 1433759) (lf 15033172047) (lf 1433759) (lf 1433759)) (lf 128105521160357) (lf 1925339) (lf 9445818464107209818288)) (node (lf 118209782210711) (lf 35737416605713) (lf 122060287959238) (lf 3293443)) (node (lf 8117414157133615939732) (lf 549471593488007194) (lf 140202833862875) (lf 3277151))) (node (node (node (lf 22541666164741) (lf 139649520484396) (lf 22541666164741) (lf 22541666164741)) (lf 3020234789) (lf 1613893) (lf 7449976939)) (node (node (lf 14027071633) (lf 139653412798566) (lf 14027071633) (lf 14027071633)) (lf 102816082649251) (lf 15906611405) (lf 974903)) (node (lf 101715094462613) (lf 106114751733905) (lf 15101272279) (lf 3326229)) (node (lf 12819112095) (lf 35738356244535) (lf 436900847076180000) (lf 12483354682))) (node (node (node (lf 110511187435657) (lf 13893058618) (lf 110511187435657) (lf 110511187435657)) (lf 30239724216359) (lf 8486466157489704943750) (lf 132507057627309)) (node (lf 1677893651) (lf 95119232770189) (lf 53331750363153) (lf 999532)) (node (lf 1269787) (lf 3355738132) (lf 14832853147) (lf 3178801)) (node (lf 35736342732825) (lf 96111964126363120197550110) (lf 9445746397716005126304) (lf 105563317338136)))) (node (node (node (node (lf 1335429) (lf 123155772080156) (lf 1335429) (lf 1335429)) (lf 123705863938201) (lf 9371810785588751483038) (lf 4353927054535982596166)) (node (node (lf 385041) (lf 15436636262) (lf 385041) (lf 385041)) (lf 22542605918217) (lf 745551) (lf 9372022478413690945710)) (node (lf 47832446984211) (lf 12819243183) (lf 14832672917) (lf 141304358904001)) (node (lf 51129505521685) (lf 104465886920854) (lf 1826911) (lf 3342667))) (node (node (node (lf 13221568645) (lf 139649252048936) (lf 13221568645) (lf 13221568645)) (lf 2886000675) (lf 106115288670369) (lf 7047274537)) (node (node (lf 1187857) (lf 1966159) (lf 1187857) (lf 1187857)) (lf 8560081976655523119240) (lf 6241787981) (lf 974947)) (node (lf 1253401) (lf 97318524526761) (lf 122060220711062) (lf 3211529)) (node (lf 1302559) (lf 104466222637210) (lf 140202833862815) (lf 3244399))) (node (node (node (lf 40133852274697) (lf 109963377180726) (lf 40133852274697) (lf 40133852274697)) (lf 3020201989) (lf 13758963909) (lf 7449960491)) (node (lf 1543675923) (lf 1053944579064422562) (lf 1695823) (lf 7986798679)) (node (lf 101715094462601) (lf 7084346957107568115856) (lf 123709622509721) (lf 3195163)) (node (lf 14966579355) (lf 35738356211759) (lf 123710025179345) (lf 1105999))) (node (node (node (lf 7379382255801213173892) (lf 16107651130) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 56628540203047) (lf 3837319128084159971396) (lf 131957301805228)) (node (lf 1946329093) (lf 130303739076749) (lf 132506252353741) (lf 2089087)) (node (lf 87421711769747) (lf 34638307680295) (lf 6510321755) (lf 3211583)) (node (lf 53330676293661) (lf 106115691405487) (lf 876643) (lf 13892780056)))) (node (node (node (node (lf 1335443) (lf 94569274638376) (lf 1335443) (lf 1335443)) (lf 106113677861009) (lf 4362584112) (lf 131407277777095)) (node (node (lf 647215) (lf 13893173320) (lf 647215) (lf 647215)) (lf 468400752277372964) (lf 1695949) (lf 141303419347177)) (node (lf 87421443301523) (lf 12819226791) (lf 52232641470487) (lf 141304291655872)) (node (lf 88521223397517) (lf 106115288604825) (lf 53332690001951) (lf 3342673))) (node (node (node (lf 11074183301) (lf 13087637548) (lf 11074183301) (lf 11074183301)) (lf 11476983971) (lf 7121298999747529801888) (lf 7047028777)) (node (node (lf 3288604689) (lf 123159664394326) (lf 3288604689) (lf 3288604689)) (lf 1400875) (lf 7315497029) (lf 1007667)) (node (lf 48930482233367) (lf 132503030849705) (lf 53332287348761) (lf 3211535)) (node (lf 6375612447) (lf 106115557187757) (lf 8265145767599913156766) (lf 3252619))) (node (node (node (lf 9740205143287027277828) (lf 123157516910646) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 95119098552453) (lf 1630279) (lf 130857723322538)) (node (lf 1812127763) (lf 26941055082509) (lf 909391) (lf 1007723)) (node (lf 119309428072601) (lf 417827) (lf 14564270233) (lf 3178785)) (node (lf 8191210140627843104918) (lf 69823350956063) (lf 123710025113761) (lf 15436144742))) (node (node (node (lf 86321394720901) (lf 12885549120) (lf 86321394720901) (lf 86321394720901)) (lf 100616656707747) (lf 114912455614661) (lf 13503516619794991923246)) (node (lf 10537312403) (lf 8707655931444491223180) (lf 132505178546321) (lf 572024230805094462)) (node (lf 120409073885339) (lf 279253416822489110) (lf 53332555702301) (lf 3350935)) (node (lf 53330676293649) (lf 106115691372703) (lf 7315677221) (lf 16107372568)))) (node (node (node (node (lf 1089541) (lf 13087604776) (lf 1089541) (lf 1089541)) (lf 7084274890716363292816) (lf 106115691421881) (lf 1071984270166769830)) (node (node (lf 1433745) (lf 16107765832) (lf 1433745) (lf 1433745)) (lf 128104447402149) (lf 1794255) (lf 132506789224625)) (node (lf 118208171548823) (lf 1450033) (lf 4353827965996922093590) (lf 3195139)) (node (lf 121506840682637) (lf 105565532782744) (lf 105784551419033653416149022) (lf 3277149))) (node (node (node (lf 1237127) (lf 117659287601196) (lf 1237127) (lf 1237127)) (lf 2751766563) (lf 9445602264933327044768) (lf 132506789159081)) (node (node (lf 10805715081) (lf 126458870415456) (lf 10805715081) (lf 10805715081)) (lf 102816082665643) (lf 15906513101) (lf 549504032302579762)) (node (lf 396330512580509704) (lf 132503030833321) (lf 6510288969) (lf 3326223)) (node (lf 6375596055) (lf 105565801365676) (lf 53332690051153) (lf 10470088732))) (node (node (node (lf 92919001325701) (lf 105565599039546) (lf 92919001325701) (lf 92919001325701)) (lf 94569275629700) (lf 1468229559387799623) (lf 893005)) (node (lf 10403094675) (lf 97318390292645) (lf 1958095) (lf 8523833435)) (node (lf 7969822190145161576596) (lf 3691405331) (lf 6376104027) (lf 3309863)) (node (lf 35736342749209) (lf 69823216705583) (lf 141302345441441) (lf 92369177608216))) (node (node (node (lf 95118293049477) (lf 126456722931776) (lf 95118293049477) (lf 95118293049477)) (lf 127005875314855) (lf 114912455598217) (lf 132507192090799)) (node (lf 10537312389) (lf 3288719403) (lf 8855446076609906966672) (lf 141304358756543)) (node (lf 120409073868947) (lf 531458844581478422) (lf 15101305051) (lf 3211591)) (node (lf 88521357631641) (lf 105015911309487) (lf 59380608024612) (lf 100066027552796))))) (node (node (node (node (node (lf 141839281831940) (lf 10469629980) (lf 141839281831940) (lf 141839281831940)) (lf 123708011454623) (lf 140200551833775) (lf 61029808365639)) (node (node (lf 918828891648401540) (lf 1695939) (lf 918828891648401540) (lf 918828891648401540)) (lf 8486322024707295297670) (lf 8560262142083443769480) (lf 140203773485231)) (node (lf 30238650343447) (lf 4228243495) (lf 1810649) (lf 1153061708313116862)) (node (lf 18143888236565) (lf 104465954168982) (lf 123709890863261) (lf 3244363))) (node (node (node (lf 4630814725) (lf 123156577386536) (lf 4630814725) (lf 4630814725)) (lf 2617548835) (lf 141300197744801) (lf 7047274569)) (node (node (lf 1695903) (lf 15034081376) (lf 1695903) (lf 1695903)) (lf 128105521160329) (lf 1053962173398220994) (lf 9445818464106941382832)) (node (lf 6715326495144419672198) (lf 35737416572945) (lf 999917878962077846) (lf 3326211)) (node (lf 8117414157133615939724) (lf 105016045559963) (lf 123710025195679) (lf 3318163))) (node (node (node (lf 40133852209157) (lf 102266795671606) (lf 40133852209157) (lf 40133852209157)) (lf 2751766533) (lf 5167980613) (lf 7315742819)) (node (node (lf 14027202705) (lf 17047617662) (lf 14027202705) (lf 14027202705)) (lf 129205167055019) (lf 14832738445) (lf 8523800679)) (node (lf 119307280507029) (lf 132504104607913) (lf 14564384969) (lf 3211543)) (node (lf 14966595743) (lf 35738356244527) (lf 436900846807679008) (lf 12886007872))) (node (node (node (lf 110512261177481) (lf 117660227125306) (lf 110512261177481) (lf 110512261177481)) (lf 56628003282983) (lf 1646665) (lf 131957302050988)) (node (lf 1946329107) (lf 130303739125925) (lf 12396576851988690042896) (lf 999516)) (node (lf 10404368998033204142098) (lf 3355738132) (lf 14967070875) (lf 3244337)) (node (lf 53328528777241) (lf 96114251527134608856825886) (lf 9445746397715736690848) (lf 13087473688)))) (node (node (node (node (lf 1597573) (lf 126454307012636) (lf 1597573) (lf 1597573)) (lf 106113677893777) (lf 9371810785588483047582) (lf 4353927054535982596134)) (node (node (lf 647185) (lf 1966275) (lf 647185) (lf 647185)) (lf 26940786663433) (lf 876623) (lf 141303419363565)) (node (lf 47832447049751) (lf 11745452199) (lf 120960776175764) (lf 141304358772929)) (node (lf 414348759850500116) (lf 106115288719529) (lf 53332690034775) (lf 3178833))) (node (node (node (lf 10000375941) (lf 100067101294636) (lf 10000375941) (lf 10000375941)) (lf 3615787041520735256611) (lf 141300197695665) (lf 57731273269289)) (node (node (lf 2214731785) (lf 1966287) (lf 2214731785) (lf 2214731785)) (lf 8560118005452542083208) (lf 7315529805) (lf 974899)) (node (lf 18143619768341) (lf 106114751783085) (lf 1777753) (lf 3227913)) (node (lf 2214846491) (lf 855787295844155546) (lf 140202699612375) (lf 3285391))) (node (node (node (lf 40134926016521) (lf 12214460470) (lf 40134926016521) (lf 40134926016521)) (lf 368677) (lf 13490495621) (lf 16040960235)) (node (lf 1812111379) (lf 1417261) (lf 663631) (lf 7986798647)) (node (lf 119307280507017) (lf 8855234388183685070992) (lf 119311441666201) (lf 3244315)) (node (lf 12819095703) (lf 35738356211743) (lf 141302345490649) (lf 1695879))) (node (node (node (lf 7379454313395251101828) (lf 139650460008506) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10846928735012546469922) (lf 3837319124235667931144) (lf 1957999)) (node (lf 10182728842672787832836) (lf 130304812884109) (lf 132505178579089) (lf 69827243663423)) (node (lf 102815008792731) (lf 34638307680279) (lf 53332555816989) (lf 3244351)) (node (lf 35736342700049) (lf 106115691405471) (lf 811043) (lf 117657945423896)))) (node (node (node (node (lf 1597587) (lf 100066832859176) (lf 1597587) (lf 1597587)) (lf 123705863905425) (lf 4362584096) (lf 131407143297191)) (node (node (lf 1216014783430770704) (lf 117661166649416) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 468396903785332744) (lf 1679555) (lf 132507057856721)) (node (lf 100615582834835) (lf 16040452263) (lf 47834326425623) (lf 141303352131776)) (node (lf 121506840682651) (lf 105565532897448) (lf 69825498701855) (lf 3227987))) (node (node (node (lf 13221798021) (lf 109962706092076) (lf 13221798021) (lf 13221798021)) (lf 93469629776035) (lf 9445602264933595545776) (lf 132506789404873)) (node (node (lf 5436088337) (lf 126458199326806) (lf 5436088337) (lf 5436088337)) (lf 10994736874783114616866) (lf 7315628109) (lf 811091)) (node (lf 18143619751945) (lf 132504104607919) (lf 5973401673) (lf 3244303)) (node (lf 2080595991) (lf 106115557187741) (lf 9371954918371161129118) (lf 3187075))) (node (node (node (lf 9740205152083120300036) (lf 126456051843126) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 94569275629730) (lf 56630687899719) (lf 1941613)) (node (lf 3422740499) (lf 59926672416805) (lf 1712335) (lf 1007707)) (node (lf 119309428007049) (lf 417811) (lf 123709622395033) (lf 3244321)) (node (lf 1318945) (lf 34638576148527) (lf 141302345490593) (lf 1966215))) (node (node (node (lf 95117487743109) (lf 13893107776) (lf 95117487743109) (lf 95117487743109)) (lf 127004935774371) (lf 119310502125765) (lf 13503584176538449985582)) (node (lf 86321931657349) (lf 8707709976289488486540) (lf 132506252353681) (lf 572024230804963390)) (node (lf 102815008776339) (lf 531458844581576742) (lf 6510321693) (lf 3178821)) (node (lf 87045020344130017658339344) (lf 140200686117047) (lf 7315726373) (lf 139648178307096)))) (node (node (node (node (lf 1409359877) (lf 109962437656616) (lf 1409359877) (lf 1409359877)) (lf 8264866511433774596240) (lf 106115691421873) (lf 127558852591782)) (node (node (lf 1695889) (lf 139651399532616) (lf 1695889) (lf 1695889)) (lf 97318121824393) (lf 1925327) (lf 9445818464107210014928)) (node (lf 118209782161559) (lf 35737416622125) (lf 4353854988144777674774) (lf 3227907)) (node (lf 121506572181645) (lf 1531963) (lf 105785658228184424664121374) (lf 3342685))) (node (node (node (lf 1368199) (lf 123156845821996) (lf 1368199) (lf 1368199)) (lf 3020202019) (lf 9445602263833815416992) (lf 131957033582792)) (node (node (lf 11879456905) (lf 16107962464) (lf 11879456905) (lf 11879456905)) (lf 129204361732267) (lf 14832738501) (lf 1040503)) (node (lf 396334361072549896) (lf 106114751766673) (lf 53332287234073) (lf 3178773)) (node (lf 6375858207) (lf 105565801365660) (lf 53332690051105) (lf 11275395112))) (node (node (node (lf 110511187370117) (lf 13087752250) (lf 110511187370117) (lf 110511187370117)) (lf 1368103) (lf 127008023060679) (lf 892973)) (node (lf 10403111059) (lf 97318390292621) (lf 1712209) (lf 8523833403)) (node (lf 7969822186296669536392) (lf 3422855189) (lf 6241869907) (lf 3326247)) (node (lf 53328528793625) (lf 69823216705567) (lf 9445746397716005191888) (lf 94568200896536))) (node (node (node (lf 112710479093893) (lf 16107700288) (lf 112710479093893) (lf 112710479093893)) (lf 127005875298467) (lf 8560262142083443769540) (lf 140203907735783)) (node (lf 702645114753925252) (lf 3288719399) (lf 6107619411) (lf 140203773386943)) (node (lf 981871590655615122) (lf 105015777091735) (lf 123709890977949) (lf 3227975)) (node (lf 106113677910173) (lf 105015911309471) (lf 57181181870116) (lf 102265050841116))))) (node (node (node (node (node (lf 1106053) (lf 13892812828) (lf 1106053) (lf 1106053)) (lf 88521223381137) (lf 140200551833759) (lf 61029808365607)) (node (node (lf 918828892453707908) (lf 14362894422) (lf 918828892453707908) (lf 918828892453707908)) (lf 1384489) (lf 8560262142083443753096) (lf 140203773452463)) (node (lf 47830836387863) (lf 7449468967) (lf 1777861) (lf 140203706269886)) (node (lf 51129505521691) (lf 101167352037526) (lf 14832738461) (lf 3260747))) (node (node (node (lf 10000343173) (lf 126455112319016) (lf 10000343173) (lf 10000343173)) (lf 2885984291) (lf 106115557171361) (lf 7047274537)) (node (node (lf 1695919) (lf 15435874383) (lf 1695919) (lf 1695919)) (lf 6789194545579406164104) (lf 1679437) (lf 9445818463007429755056)) (node (lf 7895918115861830975622) (lf 11215841098488869093392) (lf 122060287959190) (lf 3350935)) (node (lf 8117414155484147122316) (lf 105015911211163) (lf 140202833862871) (lf 3342687))) (node (node (node (lf 40134925950981) (lf 105565330604086) (lf 40134925950981) (lf 40134925950981)) (lf 335909) (lf 4899512325) (lf 7315742763)) (node (lf 7674638256168252833928) (lf 129205167022243) (lf 15906480269) (lf 8523800663)) (node (lf 88520954929289) (lf 132503030800529) (lf 14564384921) (lf 3227927)) (node (lf 10671579287) (lf 35738356244511) (lf 436899747296051232) (lf 1597575))) (node (node (node (lf 110512261243017) (lf 123157785346106) (lf 110512261243017) (lf 110512261243017)) (lf 56628540153895) (lf 44535120453701) (lf 1080994218401956012)) (node (lf 1946361877) (lf 103915460059277) (lf 123709085556937) (lf 8188166236)) (node (lf 10404369013426501156891) (lf 294932) (lf 122060556427418) (lf 3309873)) (node (lf 35736342732817) (lf 96114251522628260181950494) (lf 9445746396616225063072) (lf 109961363914776)))) (node (node (node (node (lf 1204359) (lf 16107405340) (lf 1204359) (lf 1204359)) (lf 123705863938193) (lf 1581121) (lf 4353900032388126785574)) (node (node (lf 385055) (lf 17047249022) (lf 385055) (lf 385055)) (lf 26940786647049) (lf 876635) (lf 141303419363561)) (node (lf 10256632915856673923090) (lf 12819226795) (lf 1761367) (lf 141303419248833)) (node (lf 414348759850500108) (lf 106115288719513) (lf 69825498701915) (lf 3211601))) (node (node (node (lf 11074117765) (lf 102266124582956) (lf 11074117765) (lf 11074117765)) (lf 11208532131) (lf 141300197695649) (lf 860233)) (node (node (lf 3288473609) (lf 17046683727) (lf 3288473609) (lf 3288473609)) (lf 8560118009301034123400) (lf 5436448781) (lf 1007715)) (node (lf 48929945346069) (lf 132503030849709) (lf 53332287348809) (lf 3178765)) (node (lf 2214846487) (lf 103366643761306) (lf 140202699612319) (lf 3309935))) (node (node (node (lf 40134926082057) (lf 13893025846) (lf 40134926082057) (lf 40134926082057)) (lf 303109) (lf 13758931077) (lf 15906726059)) (node (lf 3422724115) (lf 59926672416811) (lf 647239) (lf 7986667575)) (node (lf 119309428007063) (lf 450611) (lf 15101272265) (lf 3277083)) (node (lf 14966579351) (lf 69823350956087) (lf 123710025179297) (lf 14362402902))) (node (node (node (lf 1155085) (lf 13087801408) (lf 1155085) (lf 1155085)) (lf 10847144907794660253730) (lf 3837319128084159971336) (lf 69826438324327)) (node (lf 86321931657363) (lf 6936768500368374268044) (lf 132506252353737) (lf 69826438225983)) (node (lf 120407194837147) (lf 30239992635415) (lf 6241869853) (lf 3277119)) (node (lf 53328528744465) (lf 140200686117051) (lf 7181492323) (lf 123155503644696)))) (node (node (node (node (lf 1597603) (lf 102265856147496) (lf 1597603) (lf 1597603)) (lf 123708011454617) (lf 35738289045536) (lf 130857454854342)) (node (node (lf 1187975) (lf 123158724870216) (lf 1187975) (lf 1187975)) (lf 468400752277372936) (lf 1794253) (lf 141303419314385)) (node (lf 118207768879251) (lf 16040583343) (lf 4353854988144777773126) (lf 3162371)) (node (lf 86322065875085) (lf 105565532897432) (lf 69825364451415) (lf 3277139))) (node (node (node (lf 7231862348606289805445) (lf 11543371820) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1351717) (lf 9445602264933595545760) (lf 132506789404841)) (node (node (lf 5436219409) (lf 16107880534) (lf 5436219409) (lf 5436219409)) (lf 10994736881380318609451) (lf 14027432133) (lf 811059)) (node (lf 48930482233365) (lf 106114751766697) (lf 48934106505241) (lf 3260687)) (node (lf 6375596059) (lf 103916399599773) (lf 9371950412022486253726) (lf 3219847))) (node (node (node (lf 84122371432581) (lf 16107618358) (lf 84122371432581) (lf 84122371432581)) (lf 92370051022980) (lf 1468220762757857351) (lf 893035)) (node (lf 5570224147) (lf 216197523944275980) (lf 1695943) (lf 1007675)) (node (lf 6789122479188201341064) (lf 3959873587) (lf 1008925627905540248) (lf 3211559)) (node (lf 35736342749213) (lf 34638576148511) (lf 123709890896033) (lf 17046757502))) (node (node (node (lf 95118293082253) (lf 117660629778496) (lf 95118293082253) (lf 95118293082253)) (lf 100617059377319) (lf 128106595147973) (lf 132507192090855)) (node (lf 10537345173) (lf 8707709976289488437388) (lf 8855446076609906966728) (lf 572024230268092478)) (node (lf 120407194820755) (lf 531458844581576726) (lf 6241755165) (lf 3195205)) (node (lf 87046200935750735069642768) (lf 140200686117039) (lf 7315431461) (lf 92369446043676)))) (node (node (node (node (lf 2483101701) (lf 11274936360) (lf 2483101701) (lf 2483101701)) (lf 8265006124671624773776) (lf 141300197744829) (lf 130857387475110)) (node (node (lf 1302663) (lf 14362001487) (lf 1302663) (lf 1302663)) (lf 101716168335497) (lf 1794243) (lf 9445818464107210014896)) (node (lf 100615985488019) (lf 35737416622121) (lf 122610110881991) (lf 3252619)) (node (lf 6936696433977169445004) (lf 549473243359494186) (lf 105785658223678075989245982) (lf 3211615))) (node (node (node (lf 1630343) (lf 126455380754476) (lf 1630343) (lf 1630343)) (lf 303139) (lf 1614019) (lf 128108541313192)) (node (node (lf 14026940553) (lf 139653010145376) (lf 14026940553) (lf 14026940553)) (lf 102815948431523) (lf 15906480325) (lf 974951)) (node (lf 396334361072533512) (lf 132504104607917) (lf 6510288921) (lf 3195157)) (node (lf 10805829787) (lf 103916332482716) (lf 53332555800609) (lf 11543830572))) (node (node (node (lf 110512261111941) (lf 109963645616186) (lf 110512261111941) (lf 110512261111941)) (lf 30239321546787) (lf 7896134315035445444742) (lf 7315497005)) (node (lf 84672462880915) (lf 130304007577771) (lf 53331750395977) (lf 8255283293)) (node (lf 7969822190145161576584) (lf 409636) (lf 6241869851) (lf 3195179)) (node (lf 53330676293663) (lf 69823216672815) (lf 8302034753247350751392) (lf 100065759117336))) (node (node (node (lf 112711552835717) (lf 139650862661696) (lf 112711552835717) (lf 112711552835717)) (lf 127005875364007) (lf 7969930299079227113608) (lf 132507192058031)) (node (lf 1237015) (lf 4228259887) (lf 5839151123) (lf 140754603065566)) (node (lf 981886983952629915) (lf 105015642742935) (lf 14832853149) (lf 3342663)) (node (lf 123705863954589) (lf 140200551866551) (lf 59380607778852) (lf 105563585773596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fb2463c6231181 0x225a464c5310a7e 0x2252465c8b30a6a 0x232e46585310a76) (w 0x23362b6858d0b85 0x233e28c86b906ed 0x23460868593079a 0xaba250c4a10031)) (q (w 0x2a2469c63704f6 0xbd246ac20f03fe 0x1d8a46bc3b7074e 0x25419387310f6a) (w 0x236e36b86e291b3 0x1c9600287270e49 0x1b8a46ec31b0825 0x1ecc3c248df8caa))) (q (q (w 0x238600284910e3a 0xd82471c0ff06ed 0xd441af48e5869e 0x1c7638f871c91cf) (w 0xffc425471f800a 0x23a61a8834f10be 0x25438d87b70e65 0x90c2fd48eb800a)) (q (w 0x23be0f5841491db 0xb2a478c1f10829 0x8c617b82f50462 0xd7a479c35106c1) (w 0x18415748f5848e 0x99c1ba48f7868e 0x81410c80a891f3 0x23f6119828491f7)))) (q (q (q (w 0x31a47fc24d06bd 0x9041af490180ee 0x241611b835e9207 0x1cea483c5750b85) (w 0x1dfc393c0950e4e 0x242603b82f68e77 0x1954485c5690dd1 0x183435b8378921b)) (q (w 0x5b41d5490f8d9a 0x1cc43da87289223 0x2262489c09500aa 0x85405449158c56) (w 0x246611b82b0922f 0x159a48dc5391129 0x78c20c491d8392 0x24862c885c2923f))) (q (q (w 0x248e0e380dd0249 0xbda492c1630741 0x1edc3c1492780de 0x24a604a84910e66) (w 0x1a92495c1cb02f9 0x1f0c00c492d868a 0x188c2fe485d90ba 0x13bc242492f8bd2)) (q (w 0x1d7e3db875e9263 0x24ce2a980f102b9 0x24d641883451081 0x24d419b833b10f9) (w 0x1d2e3db874a926b 0x56249bc45d0c39 0xfbc1d54939842e 0xabc11782589277))))) (q (q (q (q (w 0xcc4054493d8562 0x250631d8840927f 0x250e26a84d70909 0x25161988277055d) (w 0x2a24a3c3f10701 0x252e18589498386 0x251a4a6c2730701 0xfb4054494784ee)) (q (w 0x25461a78374929f 0x110424149538d86 0x1c024aac019087e 0xd3c1b1495787ea) (w 0x256e13982a692b3 0xe1a4aec9350561 0x1b5c372495f84e6 0x258e32e86e292c3))) (q (q (w 0x117429449658da2 0x25a613d82ac92cf 0x208a4b5c4070709 0x1afc360882708ba) (w 0x25be18780a892db 0xe124b8c2770151 0x8bc158497387d2 0xfe40544975855e)) (q (w 0x15542f3497787ee 0x191c15c497989de 0xe0215cc2d705b2 0xe1216bc27707f6) (w 0x70c4b742d987fe 0x6fc4b7c3ab075e 0x25f62c886f492f7 0x5624a7c3eb129d)))) (q (q (q (w 0xafc1d7497f8416 0x260e12882a69303 0x2a24c2c5a70e05 0xea24c3c4010806) (w 0x1e0c248498987f6 0x26360b880de9317 0xeaa4c4c2bb1311 0x2a44c7c16d07fa)) (q (w 0x1acc37249919312 0x265632a82f49327 0x265e36483d906ed 0x266634083330d49) (w 0x1bd24cdc0771321 0xe7a4cec6ad0d66 0x1aa437b499f8dba 0x2c423546f78df2))) (q (q (w 0x15942da46f988da 0x19242fc49a18396 0xd441b246498c86 0x268e36886e286cb) (w 0x26961d585650e0d 0x269e231863908bd 0x17ea4d4c7b70e35 0x4744b349ab8bd2)) (q (w 0x1c643c08490935b 0xd2419a80a88e33 0x26be13d86188f03 0x113424149b18cfa) (w 0x9ec30e405d80ba 0x26d619980a89367 0x10524dbc3cf0825 0x85c2f349b983aa)))))) (q (q (q (q (q (w 0x168429149bb8e1e 0x1c5c3da873c937b 0x2a239ec00501da 0x1dba4dfc1c50182) (w 0xf9c4e0c7370f5a 0xe4c21d49c3812a 0x96a4e2c2130686 0xeaa12ac2550016)) (q (w 0x18b414a425b87d2 0x99c14949c784ce 0x1abc37149c98c4e 0x23e24e6c5fb1397) (w 0x4741c348f98d9a 0x245e1018916939f 0x17ea4e8c3511205 0x4ea4e9c6e70d5e))) (q (q (w 0xdd24eac04f0a82 0xbda1eac26307aa 0x97430749d78102 0x1244390878693b3) (w 0xe0a3c3c79b0e43 0x18ec353479b84e6 0x51e0a382a693b7 0xe124eec23706c5)) (q (w 0x278608e89df8722 0x4fa4f1c6bf1185 0xf041c149e5809e 0x27a608e838493cf) (w 0x14a24f5c0410531 0x78c20a49ed823a 0x1e163c2849093df 0xe1a4f8c6c310b1)))) (q (q (q (w 0x7ac20c49f38242 0x27de13d838293eb 0x2543c687b50e61 0x72c0c049f989ca) (w 0x27f6190841893f7 0x182a4ffc0e106c1 0x1ccc04a4a018bd2 0xcf419680a88e67)) (q (w 0x281622a860e9407 0x281e08486cf06ed 0x23aa504c24712b1 0xd7a505c1050202) (w 0x17c44704a0d869e 0x19c2414a0f8bde 0x1b9e35986e69423 0x1b82509c63b1189))) (q (q (w 0xf0c20a4a158dae 0x286636b8962942f 0xe1c1c283131291 0x286e271846e9293) (w 0xe2a50ec34f06f1 0x39c1b04a1f84ba 0x1e2e3c584909443 0x1b5c511c5750dc9)) (q (w 0x251e1c68946944b 0x1cb2513c67d0c2d 0x19c157472d8f66 0x28ae1e083749453) (w 0x123bcc7b30ef1 0x6a238bc7b50e2e 0x26444cd8a2d840e 0x28b603b8a2c945f))))) (q (q (q (q (w 0x145a518c6d10de9 0xaba519c4fd0b1a 0x28de1a38a3580ca 0x28e613c867f0c31) (w 0xbba51dc2bf0469 0xb2251ec251057e 0x162c2934a3f8ca2 0xd82521c0ff1483)) (q (w 0x1f0c0544a459326 0x291e36886e48f87 0x240a524ca0d10a5 0x264c1af4a4b9326) (w 0xeaa527c569149b 0x13543524a51876a 0x1840634a5389b6 0x295e44684a494ab))) (q (q (w 0x2a252cc11d02bd 0x24fa203c405080e 0x904506493f8686 0x245648a881c94b7) (w 0x297621f844108f9 0x24543198629104d 0x1b9e373835e922b 0x22a438283c111f1)) (q (w 0x136c26c884f1042 0x29861da87fa94bf 0x2a2531c3e9102d 0x278a532c3f307e2) (w 0x73405449e38d7a 0x130c32684a494cf 0xe0a534c6a50d4e 0x4644b84a6b84ee)))) (q (q (q (w 0x291a4b8c3850706 0x9745154a6d8ad2 0x29be08b85269457 0x2832538c3c10751) (w 0xd3c47a4a73846e 0x29de1c9843c94eb 0x29e633c86610d45 0x1a9253dc1d50871)) (q (w 0x10e253ec6350cfa 0x2a061d98a7f87de 0x29a2541ca6d1085 0x198c3514a5d94ba) (w 0x2406279890094d3 0x21b4542c59110c9 0x1b0c4284a8790ce 0x158c1d54a898d82))) (q (q (w 0x2a2e1a788f88ac7 0x24024f8c6bd13e1 0x146a546c33f041a 0x1eb439b4a8f86e2) (w 0x1eb64e080948e6f 0x1040ac49c187ca 0x2a4e34187009523 0x1d4e39887b50ea5)) (q (w 0x25254ac09503ea 0x19f434f47538ea6 0x25844224a978e16 0xed448887809533) (w 0x19543514a9b87de 0x16642cb8928953b 0x2a861f78704953f 0x29fe1da8a9b14fd))))))) (q (q (q (q (q (q (w 0x1f6a551c64d0e01 0x19e43804aa5848e 0x2aa616083a8954f 0x19c0b04aab876e) (w 0x2abe2b48960955b 0x14923e1c8630f85 0x1a043514ab1823a 0xec01e838a9567)) (q (w 0x2ade2b486e4956b 0x2ae626184c505e9 0x21a55dc1230709 0x29540b084c5005a) (w 0x1edc3d4408780c2 0x131624886730f06 0x1d323c1c58b0de9 0x1c760b280050e3a))) (q (q (w 0x37a480c0631201 0xafc1d44abd8226 0xd0419780a8957f 0x2b0619c80a8865f) (w 0x169c27785490bb9 0x2b1609083849587 0x17ea563c6d10dc1 0x3044a54ac98d6e)) (q (w 0x252e479886a8183 0x384492c9250345 0x2b2e1a886d711e6 0x2292566c6311051) (w 0x19541784acf8bbe 0x2b4e02c82a695a3 0x1256ac58b1461 0x4241bc471b8e36)))) (q (q (q (w 0x1eb63d683e295af 0xd541a982450e3d 0x144d4874495b3 0x1cde39b80949353) (w 0x284256dc70f1015 0x117430b4a1188ba 0x2b7e2d385e095bb 0x10ea570c5e90c19)) (q (w 0x2a02571c3f50e16 0x13545674ae58e1a 0xec4914acf89b2 0x268626c89a09247) (w 0x118251fc311147d 0x136c34544618882 0x117e220845e8d17 0x16ca231c44108c5))) (q (q (w 0x13642db45b389b2 0x114621f84508b6f 0xa122dac4d90b69 0xf41404285807a) (w 0x1a2626d86888503 0x23f2141c03d0505 0xec09248fd861a 0x4a601d8128824b)) (q (w 0x13da093c03b024d 0x135427d44f789aa 0x13e626a84f889f7 0x1a2035c03900d5) (w 0xe403640698072 0x26fe26c89be80db 0x28e2573c3ff0e0d 0x13442ce4a398c6e))))) (q (q (q (q (w 0x166e268859a8b3b 0x19ca2cfc4d10b3d 0x1334272467389a6 0x19d6269867489cb) (w 0x265a4a2c38d1289 0x11044d3499786ae 0x26ae31189aa934f 0x28da02ec55300b9)) (q (w 0xfa45284a378c76 0x25ee052897a94a3 0x13124cdc3b71335 0x1b3c46844c589a6) (w 0x294e5298a5c91a3 0x28ba4b8c39112e1 0x1c8c0024a2f876e 0x1c8e39a8094800b))) (q (q (w 0x252398c7310129 0x1e2424840958e72 0x1cd63cb85008923 0x1cc2280c7950a01) (w 0x1edc39f47318f6a 0x1cfe3db87768e73 0x262a38dc7b70e35 0x1ecc3be47778f6e)) (q (w 0x1d063d987408efb 0x1d623a3c7b30e8d 0x1ecc28047598f66 0x163d280048a03) (w 0x124204ac7a50129 0x1dcc3a144918f4a 0x1d463b987508e87 0x1da23aec7730eb9)))) (q (q (q (w 0x1dcc3b847698ee6 0x10fe21f80188ee3 0x6224ac4950031 0x127c00c44418882) (w 0x1dce4418018893f 0x623c4c8850031 0x20cc00c47959102 0x1e9640d80188f2f)) (q (w 0x623d9c88f0031 0x222c00c47b59002 0x200644380188f6f 0x6240dc86f0031) (w 0x1f9400c48339092 0x212644480188fcb 0x129200cc88d0031 0x342524015802a))) (q (q (w 0x5e00b84a4801b 0x115a252c7c70949 0x133c22c4457899e 0x116e267845a88b3) (w 0x11823c4c7cd0f11 0x135c22f446189ae 0x118e26b846288bf 0x11023e3c03d11f9)) (q (w 0x1f2c3b94441807e 0x12963e684a48ee7 0x1e52437c4d7134d 0x1efc3cb47958f92) (w 0x1e963de87a48f2f 0x1ed23d9c7d70f65 0x1f4c3db47b58f76 0x1eee3e788008f6f)))))) (q (q (q (q (q (w 0x20ca400c7c51035 0x1ee43f2481b8f82 0x20ce3e888488fcb 0x25ea00cc7d50031) (w 0xedc4c84849813e 0x220e3858a7e9103 0x20022b1c3b70ac5 0x21d415f82c1002a)) (q (w 0x221643a82c1001a 0x198400b800d04ad 0x1e12443c2f505de 0x20a444c71f0cb6) (w 0x1e2405440838062 0xdda3c4c2bb057e 0x91c3fb488b869e 0x55c2a38128911b))) (q (q (w 0x1b4c3c2488f82c2 0x1ba4371856f0aee 0x2a40b683ac91fb 0x5d406f497b929e) (w 0x17b435d41138226 0x1e2c39087350e4a 0x25ea39ac58f0b22 0xcb61d9832d067a)) (q (w 0xea24bdc059018d 0xd5438f498b87fe 0x5cc528499186a6 0x18c27980c6934f) (w 0x29761ff83b094a3 0x29fe29f853b0fcd 0x29fc3f78541112d 0x14d42a087ec94ff)))) (q (q (q (w 0x2ba448d87e695d3 0x1fd42a0889c9237 0x212c2a087de95d3 0x2bb629888a095d7) (w 0x22e2567c52d159e 0x1fba577c8bf0a62 0x232646488b30a72 0x2bc6419853f0fc9)) (q (w 0x2bce3f285390f75 0x2bd628680db0755 0x2bde449853b1149 0x1faa576caed1149) (w 0x5257cc8a50a7e 0x1c3c21c4afb9552 0x72c2934afd867e 0x10ca57fc17d0246))) (q (q (w 0xe12580c3370726 0xe3c2198a030232 0x2a2581c3e90766 0x44c0ab82d700c2) (w 0x8d2582c0f1022a 0x2c1e15f825104e6 0x1e9a584c77311d5 0x156c2cd80b30e4e)) (q (w 0x105420986e50366 0x24223d3c6d11462 0xa7c0ad4b0b876e 0xde407f829f82b2) (w 0x1c242f34b0d84ba 0x228c4754b0f89ea 0xedc03b82ee9623 0x71c06e81289627))))) (q (q (q (q (w 0x2c5e3188824962b 0xdd258cc6830c2d 0x2641a64b1b8d92 0x133c39d845a869b) (w 0x2c7612f8a0a8e77 0x1c0a58fc10910ed 0x98c58e4b218b16 0x5c00a87b4963b)) (q (w 0x5c00a885c9647 0x2c9e1908412964b 0x2ca600a80170f2d 0xad600287610569) (w 0x1ebc3394b2b8c96 0x2002596c64b012a 0x2cbe00b8015001a 0xa52594c00d1651))) (q (q (w 0x7bc09f4b318086 0x16544944b338092 0x345924b358b1e 0x2cde2f4860e964b) (w 0x2ce636682670c4e 0x2cee391877d08b1 0x1b744bec6c712f9 0x3400a881a967b)) (q (w 0x4ea59fc84f002e 0xf244be4b4181fe 0x1c643c64b438dba 0x189c2fd4b4589ca) (w 0xf4c3914b478bd2 0x9041b34b4987a2 0x2c8e0068b229697 0x4fa597c875165d)))) (q (q (q (w 0xf7437a4b4d8082 0x2d4627285c4969f 0x3400b80150f49 0x16545a74b539042) (w 0x13443784b4f8dba 0x1d4c0fc4b5589a6 0x6c40d986f496af 0x2d6e4d4811096b3)) (q (w 0x104a2cdc79f0b35 0x10525aec31f078a 0x17125afc1db078e 0xa525b0c4cd09a2) (w 0xf0450f4b63809e 0x2d960dc8138943f 0x8ec2fd4b6783ba 0x2dae4c8878496d3))) (q (q (w 0x2db61f083df0e65 0x295a5b7c1f10831 0x78409f4a57915a 0xf5c1bb41e18092) (w 0x2dc604084c887af 0xa5a5b9c1e50271 0x10525bac299044a 0x1ec01b4b7783b6)) (q (w 0x10c124829896f3 0x2df60f6872296f7 0xdda5bfc35706ed 0x24a258ec375163a) (w 0x17b45b44b81906e 0x133426885c096d3 0x2e16027846e9707 0x15e25c3c3f50709)))))))) (q (q (q (q (q (q (q (w 0x41409e47878f0e 0x7b420c4b8983ba 0x1d9c1944b8b864a 0x2b6e56d880e971b) (w 0x1af45c7c3c91461 0x1d9c1948b749723 0x2dd639980950e36 0x2e4e39982390e35)) (q (w 0x2e5618f83d10825 0x2e5e3c285ed0e3d 0x183a5ccc6790dfd 0xcfc4624b9b8d6a) (w 0xd5c08283d6973b 0xf561ab83d487af 0xe825cfc3010989 0xc0414941ad835a))) (q (q (w 0x6b420a4ba1860e 0xcf448441ad878e 0x2e8e45189289213 0x6a25d2c3c10e09) (w 0xee44054ba7810a 0x1d443c54ba9907a 0xe7c1d0864702ca 0x1d4632e88ec8c8f)) (q (w 0x23b636385910de1 0x2eae19f83b90871 0x2eb61e786c90de9 0x10f2342c6850e01) (w 0x169c2914baf8772 0xd042768a689763 0xd641ad871a94d3 0x2ed616382349767)))) (q (q (q (w 0x2ede27e84ff11c1 0x1e125dcc6b30de5 0x2e4a5ddc4570efa 0xf3c1bb4b93848a) (w 0xd1c4da4bbd869e 0xb2611982c8936b 0xd8a5dfc1710755 0xc341644bc1849e)) (q (w 0x2f0e27484c88593 0x2f1607081d502c1 0xf345e3c1df0829 0xea41da817c9793) (w 0x1b5c4224bcb8762 0x2f3e1a1843c979b 0x11543054bd1841a 0x2d1e1238b4697a7))) (q (q (w 0x14cc50386b90a31 0x1b6c3784bd58212 0x2f6635a860a97af 0x11ba5edc31b054d) (w 0x1b6c4944bdd8082 0x2f86223899097bf 0x10d25efc6d917bd 0x9f41c54be39406)) (q (w 0x16442c989c297cb 0x2fa6011873c97cf 0x148a5f5c6af0dc1 0x32c0874bed8b16) (w 0x2fc612e861097df 0xb2a5f9c1e5120d 0xbdc17782cb8c9e 0xd825fac25300f6))))) (q (q (q (q (w 0x24a256cc36715b2 0xd9a5fbc3d107a6 0xa4a5fcc23701c2 0x91c2ff4bfb848e) (w 0x2ffe32b878497fb 0x2f8a5f5cbeb0bf1 0x2f8e10681fd14ca 0x1c6c4c880e306c1)) (q (w 0x2642600c7330e46 0xd9c1af8c0381d2 0x301e0738366980b 0x24a2604c6af0bf1) (w 0x1062605c5930b1a 0x303e1928c0d83e6 0xf2c608c1f31251 0x304e20984191792))) (q (q (w 0x30561e081d50865 0xd7a60bc5bd0dc9 0x1e12144c3750512 0x1b8c25a8c198ad6) (w 0x1b543724c1b8dca 0x56a60fc56b183b 0x2382610c20901ee 0x2c540d14c238c86)) (q (w 0x309e60e8c12984b 0xa261a782890825 0x30a61e786c912a1 0x1ae428d4c2b84ce) (w 0x30be5d98732985b 0x23aa092c1cf0249 0x14720e7c26304be 0x38c38d4c3188aa)))) (q (q (q (w 0x89438f4c3381d2 0x197c1934c358f0a 0x1ba436986d51252 0x30de39887630dca) (w 0x30e636986590dc5 0x15c43c58c3b864e 0x1cc43b18c370ad6 0x1d8e1e583cd0e4e)) (q (w 0x1a7a61bc22506bd 0x2e6c28b4c3d8676 0x2c405685c4987f 0x1bfc0e887009883) (w 0x15c46094c438cfa 0x197c6134c458ad6 0x311437286e90da6 0x1c2437f4c279872))) (q (q (w 0x30243714c458b4e 0x311e1048a769813 0x2a2624c5450a45 0x1ac428c4c4b83fa) (w 0x313e19d89d6989b 0x2b72628c6770c31 0x8346254c538cee 0x315612683269897)) (q (w 0x315262bc23f0e3d 0x1adc2fe4c55848e 0xd8262dc35f18b3 0x264438d8c5d81ca) (w 0x23d262fc23f049e 0xbf43064c618d6e 0x39438f4c638602 0x2dc0de872298cb)))))) (q (q (q (q (q (w 0x319e17f85c70b86 0x5840ae81c11369 0x31a61c8827b055e 0x31ae0b081c102b9) (w 0x31b61c8811902bd 0xaaa637c3cf1461 0xe444b44c7184ba 0x31ce123836692d3)) (q (w 0x1122526c5751499 0x255a63ac7170eea 0x1acc3714c778cf2 0x197463dc35f18f3) (w 0x15dc5ff4c7d849a 0x1c7c63fc6e30ade 0x3ac35983531326 0x32061b3835f01ca))) (q (q (w 0x1acc4c9899118fd 0x30762b78c1c98ff 0x23f432d86570f0a 0x31fc1b080e50e3e) (w 0x2184640823f049e 0x15d40738a4498ff 0x93c07288889907 0x321e5228c85847e)) (q (w 0x14a2644c58b120d 0x24ca645c11d0a8e 0x4641c44c8d822a 0xcc453280a90713) (w 0x2e5a647c3930686 0x163c2e14b978bd6 0xd3c47f456d8ada 0x197412689cc9923)))) (q (q (q (w 0x1b4c32b86e29927 0xd540718362992b 0xc4c11a4c97848e 0x1abc3784313861e) (w 0x115436385910c16 0x201e4038b229933 0x2b02591c6d11445 0x9c0af4ac18616)) (q (w 0x11409f4c9b82b6 0x154c286404581d2 0x11e430f4c9d81ee 0x71c09344798c32) (w 0x89c17d88ea824f 0x327e0f98411073e 0xac2650c0650561 0x19343454ca380ce))) (q (q (w 0x136c26c86fe8d17 0x1ccc2ca86f4994b 0x1c025b6c6c916da 0x1e2a653c3f70d02) (w 0x32a639386570cb6 0x32ae1da8c4b0865 0x1b141e886710de5 0x2a40e3825a995b)) (q (w 0xe0c13b8cab0686 0x71e1f483b5070a 0x1c7a093c0dd024d 0x2e6c28d4cab847a) (w 0x32c612982b0995f 0xe0a659c33900b2 0xe1a65ac277080a 0x2f6a65bc03b007a))))) (q (q (q (q (w 0xee44164bdb846e 0xfdc6254cb98ff6 0x1c0265dc43d086a 0x30c27c4cbd87fe) (w 0x32fe34f86a50976 0xe0a660c6d10de1 0x2382661c387039a 0x306a662c445088e)) (q (w 0x17a45024cc7992a 0x5c40d34a058c4a 0x138c2e24cc9876e 0x138c0f985c69997) (w 0x333e090852a999b 0x312a668c2750c31 0x334e21a84370662 0x9dc66ac3fb0705))) (q (q (w 0x299455d80a899af 0x117e01f845e9577 0x2eee2c8858f1775 0x9ec49bc639126d) (w 0x2b4e1298ad299b3 0x146a66dc3e90705 0x6540be4bd997b2 0xb941d580c70992)) (q (w 0xd401482e105b6 0x17ea170c0750012 0x3b2312c5e90c4a 0x543d94cdd8042) (w 0x17f266fc8b1002e 0x5a223c447049e 0x2dca670c57b0b02 0x1cf2671c1090a66)))) (q (q (q (w 0xb041d74ce5803a 0x33a615d83a899cf 0x30be0248043185d 0x337a675c2330505) (w 0x1c8a66fc8b1001a 0x104c20c83c503e6 0x1ec0b887b2878b 0x33b61db81a90346)) (q (w 0x118a230c03f08c1 0xfc4374463807e 0x20e260808290df 0x2c92089c0f10225) (w 0x20e45944b2590c6 0x314e31a8c529653 0x2422424c0991091 0x1c2c65349098772))) (q (q (w 0x2b4e19c8ad2994f 0x313a677c3511441 0x15344d64c4f8cc6 0x252665b894899e3) (w 0x71a5fac00b17e9 0x13445dd41c7871a 0x2f663658bd89777 0x2c1259ac4d11669)) (q (w 0x14fc5b34b058722 0x2a7e2688a9e96cf 0x233a5eac6cf17a9 0x134460548cf8d9e) (w 0x2f8e1dc8be29817 0x31a25f3c4d117cd 0x2d846334c698c6e 0x1cd6268873498cf))))))) (q (q (q (q (q (q (w 0x199633284990cd5 0x19ae26b84db0c35 0x33ce01e803f0c35 0x55a582c00f1609) (w 0x159a67ac39300c2 0x19dc3294cf782e6 0x69a67cc2c10cc2 0x1b245de4cfb82e6)) (q (w 0x33f61db83aa977b 0x1a9c243831b13d5 0x2d1c2fe86550886 0x27ae31385e9048e) (w 0x116a51dc2511475 0x1d4c0fb4cff8212 0x1d4e1c7838483ef 0x340612282390e3d))) (q (q (w 0xe0c11a830f0815 0x300c6634d039986 0x24a2601c36706be 0x268c372865b0ad6) (w 0x1ba2682c6d1192a 0x1d42683c65b0ae2 0x1d2408847518c4e 0x2f45334d098e6e)) (q (w 0xe421e84370616 0x83403981a8817b 0x299e32783a88617 0xbba685c1730755) (w 0x291c42c4d0d8576 0xea4163881a9a1f 0x18ec27c4d11977e 0x2162689c6a30d3e)))) (q (q (q (w 0x220c54c4d1594da 0x15a43e0884f1a2a 0x10dc1a489769533 0x329c6874d15887a) (w 0x1f044278a991896 0xb141d44a998ad2 0x2543d74d0f87d6 0x7bc024813c9a2f)) (q (w 0x1bd418486f09a33 0x347603d82f69a37 0x32ec68a81fd0f01 0x28644224d1f8e16) (w 0x348e07088f29a43 0x268a692c24d06cd 0xf045184d278caa 0x5cc6888b3e9a53))) (q (q (w 0xd7c16886e29a23 0x20b2695c3510746 0x220c6904d2d92ca 0x213c4168d2d10b2) (w 0x348c4224d218f82 0xacc11b8ad09a47 0xcfc1d1835f0dc6 0x34844228351179a)) (q (w 0x2a6469181a302c6 0x198c3308b3e95a3 0x69446b81731a47 0x1f04427894f00ee) (w 0x2b44690833f1532 0xe6451e881a9a5b 0x6a407b80fb01e6 0x206c15f83ac9a5f))))) (q (q (q (q (w 0x65e03d80f3032e 0x1ec0cb8d110345 0x34b42198d2f0102 0x2a64690833f15a2) (w 0x64c69182f4832f 0x2a6615d83ad02e6 0x1e0454c8c7d1059 0x1f044278c4b03fa)) (q (w 0x12ec34f4a99832e 0x18846494ad18d4a 0x59462b874c9a23 0x5961a882b30746) (w 0x30e411e871f1835 0x19540b282f1105a 0x2d3c1af89a3046e 0x291c07480e30ad6))) (q (q (w 0x1f7c426835106c2 0x347c42c89f10dba 0x1e041088853108a 0x8243e0884f03fa) (w 0x2a640b2c183032e 0xbc41888d128747 0x2f341cc8c4f11be 0x7f43c0820d1896)) (q (w 0x844104884f0f82 0x2a640cb83a3085e 0x1aec280878491bf 0x38c50788ed1872) (w 0xd842b5857101d2 0x21644f88855148e 0x1a7c33686810cfe 0x1f7c4268bcd1a22)))) (q (q (q (w 0x236a280c84506a2 0x214c2808b4f8caa 0x312c46f882d108a 0x213c3e081fd0f02) (w 0x10bc54c82110412 0x21121d1c1970746 0xe8c54c823711ce 0x140625b850c8747)) (q (w 0xe8c210894f02c9 0x1f044278197041a 0x65e1f583ac82cb 0x215a1d1c3ef0751) (w 0x2b241b148df82ca 0x2b26057813e9533 0x26061db81731301 0x2c6a5e6c0eb1321))) (q (q (w 0x30cc3994b1b87b2 0x145a619cd190276 0x183c30886b50dde 0x1154367853511f2) (w 0x286a688c62d04ce 0x1aa43714a1b809a 0xbd433188869a27 0xc4c0e480a8910f)) (q (w 0xedc1288b13075e 0x194a589c2bf0022 0x1034189831705d6 0x261c1d781c91102) (w 0x20403b8017129e 0xafc0088981076e 0xc4e1a78a0685d7 0x347e15f83b7075d)))))) (q (q (q (q (q (w 0x221a690c6d112f9 0x444c0832f1626 0xea41d781c905d6 0x2152589c2bf076e) (w 0x160c2ef4d239412 0x34be4d588c09a5b 0x21f2698c5870991 0xc6c1968d338826)) (q (w 0xf04697865505ea 0xedc5898011057e 0x91c4144d2f85d6 0x34be5898d2f1a6b) (w 0x7246978ac11479 0xbac1db80111a3e 0x195411b85fa947b 0x2afa560c2f505de))) (q (q (w 0x20a251ec3b7147a 0x221c4144d2f865e 0x34de1db8981057e 0x34dc697816d1a3d) (w 0x9d451d4d2f8022 0xedc1758abe9477 0x34de1db8abe85d7 0xa2269cc63117f5)) (q (w 0xc6c69c4d3b8d86 0xafc12e822f05de 0x28ec1758d2f076e 0x161c0d44d39947a) (w 0xcbc1e08d329a7b 0xc6c1968d1f0392 0x347e15f8d370022 0x256407085690351)))) (q (q (q (w 0x253c42c820d13a6 0x215a699c3a307d2 0x34cc4c5887d1a76 0x34ce31883c1118a) (w 0x17ac69fc4b10989 0x2e845608bfd0ab6 0x1af44e98a310de6 0xf043008d330da2)) (q (w 0x8dc17a86550c62 0x221c69b8d39046a 0x28f451d8d2f1a3e 0x444c082bf05d6) (w 0x26a45f74235876e 0x260638b872885d7 0xdd24d4ca430de9 0xe0a51ec6b70d56))) (q (q (w 0x50e13e8be50286 0x9f61bd86ad06e5 0xdce197866305e9 0xdee6618cd70151) (w 0xed45e8894f19a5 0x2f464d188b09743 0x2c6a669cb4f10c5 0x15d44034b1b86ae)) (q (w 0x124c10b8209114a 0x22c268fc49b093a 0x34ce4d18d2f994a 0xa1c140866b0d26) (w 0xafc4548655014e 0x124c33488ad19a6 0x1acc1ba4d39893a 0x136c38383c10dc6))))) (q (q (q (q (w 0x19ac12e86c309b2 0x34e4410863717a2 0x213c45488ad0caa 0x13645738bd09a73) (w 0x195469c8d4189b6 0x4041bc4d3999a6 0x2a826a2c35b1a87 0x2f44550c4d909b6)) (q (w 0xc9a6a3c6550d26 0x105420982fd0166 0x1c143b483c106ea 0x1acc36a88b10f16) (w 0x111437189a3192a 0xa1c31d88930bf2 0x22b426584d909b6 0x1b3431085e9059a))) (q (q (w 0x22c463c8a5e9a93 0x351c43a8d491346 0x19543498d41109e 0x22b46698d390c02) (w 0x14340aa87ea94bf 0x38407182a90556 0x2b9c1b08cc50f8e 0x22c42b486b30daa)) (q (w 0x1b8c64a823f0886 0x27342fc89a30dd2 0x208426584d909b6 0x1e143bc8b470892) (w 0x325412784b10daa 0x27342fc86e90dc6 0x180432a84cb0c46 0xb7c2f482e519a6)))) (q (q (q (w 0x104a0aacd3914be 0x55433442e58782 0x19aa0aac49d0926 0x1bac206466b8c6e) (w 0x297e1e08706881b 0x348263cc65518f5 0x124c3344cd38782 0x9ec4274d39893a)) (q (w 0xc8c4944d419152 0x352619187629a8f 0x213c6a5c0cb06f1 0x8fc1278ae70e4a) (w 0xd7c1b08b250f16 0x1acc36b86d50ae2 0x229437186e9192a 0x136424984db0e12))) (q (q (w 0x2f44265849b093a 0x2f4612e88ad0caa 0x2f4435f86c31a81 0x148c4504bd19042) (w 0x35361fa87049a83 0x2f4632a8bd11a65 0x1b445928ae71161 0x136424984db0dae)) (q (w 0x1b8c6a7c49b093a 0x1c2c5504d518caa 0x32c538888a9543 0x9411f88e50e3e) (w 0x17e437484b10f0a 0x1b5c36a86d3164a 0x127424989ab0dc6 0x17a432a84cb0936))))))))) (q (q (q (q (q (q (q (q (w 0x19ac45486230d7e 0x29c64108d51109e 0x12c44038c650f09 0x23942fc86e9076e) (w 0x1b5c36a86d3164a 0x26ac371823f049e 0x132c24d849d0926 0x213c53886230bd2)) (q (w 0x2f4433588a91aa2 0x34e441081550caa 0x91c14a4155915a 0x29c65588aec8cd7) (w 0x22a2204c4090e0d 0x349c4588b47144e 0x55432a88ad09ae 0x2bb61338b1a82ab))) (q (q (w 0x22a426b84db0c2d 0x136426d8d4c97a3 0x1a4c6938d2e98cb 0x19a20aac8ad02aa) (w 0x1af46974693859a 0x13642968a709a5f 0x30542e14a7189ae 0x322a60ac59112fa)) (q (w 0x347c2194d3989ae 0x1b444be83c1182a 0x354e4e888629aa3 0x201c1dc83b51072) (w 0x22846a88a470aea 0x1a6438588b11a72 0xe3c24d849d0926 0x354a6a8ca71114a)))) (q (q (q (w 0x15d421b8807076a 0x348452383c11a3e 0xe3c24d849d0926 0x347e63288b1114a) (w 0x20e468f8d391141 0x136c6a886a3067e 0x347e0aa88ad09aa 0x31942f18a6d1161)) (q (w 0x136468f870f042e 0x22c268fc8ad09aa 0xcfc41c8c6512ca 0x136c38786a30e1e) (w 0x319645684d502aa 0x136429685391a81 0x90441c4d3989ae 0x350618d833f0532))) (q (q (w 0x30e42b5857116d5 0x2dae2658a4b1206 0x2dd468d85bd148d 0x1c2c45886bd16d6) (w 0x38c0748d410d46 0x275468c813d03ba 0x3fc449804f1a9e 0x136c291852b0a8a)) (q (w 0x135c26584d509b2 0x34e443a8155115a 0x347c3f58c65114a 0x35325bac62110ea) (w 0x350626c84db0e16 0x9045b580e906cd 0x23cc5b387ac9a9b 0x1eb2599c4cb1666))))) (q (q (q (q (w 0x19bc3bb4b678996 0x139431a878f1152 0x15ac2b8804f1126 0x41c2e185c5027a) (w 0x22b42658b6703ba 0x340414c478f8b22 0xf8c2e2876d016e 0x1e3c044804903de)) (q (w 0x306a3c7c5910c42 0x268c1af86431a02 0x2ccc071878f06a2 0x353c6908cc11a36) (w 0x1b046a088b10b22 0x31944528b751142 0xda468f87eb1a72 0x1e3e43a88ad0996))) (q (q (w 0x2cf407f852b1141 0x135c26c83d9132e 0x22c43858ca49667 0x286a599c84f1666) (w 0x73c619877f19fe 0x325c0748b890e4a 0x99c12f84cb009e 0x148a131ca0904c6)) (q (w 0x2cf626b84d90a8e 0x13fc5b3c4470e79 0x16441b885190d6a 0x1fac59e88a112fa) (w 0x28241238c8104c6 0x22a431a889315ee 0x1b0c265825f04ce 0x2c9455088b10da2)))) (q (q (q (w 0x126c24986211666 0x1e3c42785b9093a 0x3b212fc8ad10ea 0x1340658b6d0e72) (w 0x91c6408379008e 0x132c1a78a090cd6 0x1b0c31a88930da2 0x183a131c12b0c42)) (q (w 0x17a435d85158a2a 0xd3c1bc82631152 0x1884361897d07be 0x21d455088b10da2) (w 0x3fc2a3852484c7 0x135c26c834f06f2 0x136429545258d86 0x14944504af789ae))) (q (q (w 0x124c5998b2504c6 0x1e3c427849d0936 0x4ea131c8ad10ea 0x30bc5d982950042) (w 0x34641ef83e116da 0x1496265837904fa 0x149407f8af71141 0x98c3f585b915f2)) (q (w 0x2c9455088b10da2 0x127424d84931666 0x1e3c42786c3115a 0x1494084862110ea) (w 0x97c13187eb15f2 0x2c9455088b10da2 0x126c24e84931666 0x1b0c43a8621115a)))))) (q (q (q (q (q (w 0x97e2dc878f109e 0x20e4387865d1a65 0x229438786a3067e 0x22b426a84db04be) (w 0x222212fc87502aa 0xd7c35d823f01a2 0x331c64a86e31322 0x17a435f84cb088e)) (q (w 0x1b4452382638ad6 0x331c4c883608a4b 0x94c68e478f8996 0x1494223878e9543) (w 0x22c445286d10bd2 0x224c351870b0e1e 0x18dc31d83451152 0x136c43a825f1042))) (q (q (w 0x18840aa88ad09aa 0x1496133827c84bf 0xb9257bc1f30e4d 0x1a8c38282e58636) (w 0x135426c84db0e12 0x178a57cc155115a 0xc6c34c841903aa 0x22c234cc4d509b2)) (q (w 0x2cce35e8d2f0e12 0x156c5ac80b31251 0x10543218301096a 0x1bd437989a3148e) (w 0x2cf636883cf136e 0x2db62658af91162 0x222c11280cb1111 0x297c01084cb12a2)))) (q (q (q (w 0x353c458835f109e 0x291c4c986d50da6 0x136c52286e90dca 0x1aa43724b7589b2) (w 0x26441af4b7596ea 0x91c63084471713 0x132c31a8893198e 0x2642619c621114a)) (q (w 0xd9c4978c658046 0x22a4663824706be 0x22b445284cb1866 0x111c131878e9867) (w 0x18ec45488930bd2 0x2dd461988210c6e 0x98e31088ad114a 0x2efc07683c111e1))) (q (q (w 0xbdc03d87890192 0x1d04609831b05e2 0x213c11b8021076e 0xd7c1b08b250f0a) (w 0x1acc36b86d31a9e 0x15c42ba880704c6 0x127424988a50ad6 0x132c24d80a5013a)) (q (w 0x97c5ba81550f9a 0x1e3e32b878684c7 0x394619c23f11c1 0x12d426586570f0e) (w 0xd7c4c88bfe994b 0x329625a84cb194a 0x143422a85431141 0x9b422184490c1e))))) (q (q (q (q (w 0x1d6c3398b8b0bfa 0x1cf43d58b490eea 0xd544c88717000a 0x132c1af86b706a6) (w 0x1c5e0708af91162 0x1c5c1ae85f30d75 0x156c5188d1b0de2 0x3294247855d183a)) (q (w 0x2db42b485b90c42 0x22c44d184b50da2 0x132c5ff471795f2 0x1e2466788a08eeb) (w 0x183c03d889308aa 0x9b417882f70c76 0x91c1db86731042 0x156c4038d1b0de2))) (q (q (w 0x1d6c3ba848f183a 0x264411b80050f56 0x2c9435b835306aa 0x1c5c479836106ce) (w 0x27424e84d90926 0x1f3426b849b014a 0x15a434c862102aa 0x1b445b6884f115a)) (q (w 0x2be445889a3096a 0x13642a185228d33 0x7c1b3471789ae 0x1fac69c80e9027e) (w 0x345a3bac1d50416 0x1154022867303da 0x153c28b87eb1126 0x1dd42ef8acf0aa2)))) (q (q (q (w 0x1bc41e987171142 0x156c4038a311a36 0x124c247855d183a 0x126c24e84d509b2) (w 0x22b459985690996 0x3ac3c747758da2 0x1a643ba824f06ce 0x2be445889a3096a)) (q (w 0x2dd413185b91666 0x97e12f88ad0996 0x20e2131c0470531 0x303212fc25f18fa) (w 0x1cb439146998646 0x2dc494405380a6 0x15d407b88068eeb 0x127424980e1148a))) (q (q (w 0x68a3c4c8a50936 0x58c40386e50ad2 0x106469581d503d6 0x1c4c41c8ae710c6) (w 0x136c1a2833b10ea 0x126c24e84d90926 0x1e3e6a788a50636 0x2dac218801b174d)) (q (w 0x27424988390696 0x3402053c821014e 0xf1447381810192 0x7540ef88630346) (w 0x21d4389841915ce 0x15d440380a7067e 0x124c26d86e50ad2 0x126c052849d09b2))))))) (q (q (q (q (q (q (w 0x353c452831b0996 0x185c45440a59042 0x29e26b84db0d7e 0x2963c4878f0149) (w 0x14621a5c115070d 0x34042de8bef01a2 0xd7c37288a10e8e 0x20840ef8c8b078a)) (q (w 0xd4419d841906c2 0x1c4c57388630776 0x29c052842910ea 0x136c1b48d4f14e2) (w 0xc6c26b84cb09b2 0x297a052c8a50256 0x1c4c20984d909b6 0x1a7418d833f10ea))) (q (q (w 0x55426a84db0d42 0x309a053c8ad04be 0x20e4452831b0996 0x135c26c85228777) (w 0x3dc6128c20878b 0x291c2b48575100e 0x126c24e8493078a 0xd3c6888bd0878b)) (q (w 0x151c2a988a11126 0x22c445283c5109e 0x10c4216870b1042 0xeec43a83450852) (w 0x1a84052884f014e 0x554456825f0d3a 0x177a052c4db09aa 0x291c20c856903aa)))) (q (q (q (w 0xc6c053c4d509b2 0x1c242a888b110ea 0x1a7435080a50e1e 0x13540aa88ad04be) (w 0x115433940a589b6 0x228444986f10a2e 0x153c247855d0ab6 0x1ec42dc85790e2e)) (q (w 0x2d641ddc7270f3a 0x268c5c584b503c6 0x29c5238419172a 0x2943f5831b0996) (w 0x1b4438788751666 0x208434e87091162 0x136c12f86a10676 0xf160aa88ad09aa))) (q (q (w 0x250c23e802b00d1 0xf1429685411126 0x1a8426b809d0676 0x22b426a84db04be) (w 0x1a605287eb02aa 0x268c1e8865f0775 0x78c0f681db0826 0x34e40538a470832)) (q (w 0x22c436880691072 0x1c3c599870910ea 0x1a74350831b0996 0x13540aa88ad04be) (w 0x1a605287eb09b6 0x208204ec31b16dd 0x27443a83451a9a 0x2dbc43a409d9072))))) (q (q (q (q (w 0x22943f5831b067e 0x1a8403488a5013a 0x13540aa88ad04be 0x1a605287eb09b6) (w 0x8b204ec0ff0a39 0x2f341b340a58bda 0xe3c1048432814f 0x8b611288ea82ab)) (q (w 0x11c212fc4550a2d 0x1ac15343bb815a 0x38c074872480d7 0x10b61048b00878b) (w 0x104a218c927031d 0x3fc1c3448f8786 0x126e1e484148927 0x12762e184ab0b89))) (q (q (w 0x1c92265c20f0351 0x31415744d581c6 0xac22840c5817e 0xac013850c89af) (w 0x222226cc2530556 0x17b664a84db847e 0x1c5e07d844f0a19 0xbbc55c80330351)) (q (w 0x1a446a47258102 0x2a603480a88f13 0x22023c7c069129d 0x1a44b7479d80d2) (w 0x1fae03488fa8f9b 0x266a410c069122d 0x1a43c0483980d2 0x213e0348a2e8f03)))) (q (q (q (w 0xcba431c0691291 0x1a44b8432f80d2 0x2206034888290eb 0x25da441c0691535) (w 0x1a44c3489380d2 0x101e03484069143 0x2992060c0690181 0x1a458148a580d2)) (q (w 0x5e03480169153 0x280a196c0690659 0x1a458248ad80d2 0x23560348afa9163) (w 0x3200ac0690029 0x1a44da400d80d2 0x23ee0348c4a91d7 0x2f8a48bc06918d1))) (q (q (w 0x1a455d492780d2 0x71e03481c69287 0x8d24a4c069191d 0x1a4670423580d2) (w 0x25be0348d14929f 0x32ea4b8c0691625 0x1a4443497780d2 0x24fe034893e910f)) (q (w 0xdca05ec0690179 0x1a41bd437380d2 0x1a60348ba086f7 0x10524c3c6a91445) (w 0x156c2cf499b98ce 0x49429149b58b8e 0x9341238812824b 0x26161e089849407)))))) (q (q (q (q (q (w 0xe02517c67d0c31 0x300252fc25d0782 0xf0420a4a6585fe 0x2a6e0dc813c94e3) (w 0x2ae601d803d0701 0x16c455dc6810151 0x2b3e20387030e02 0xec57cc03f0a51)) (q (w 0x2c0e35688f495f7 0x2c4e35e8b059056 0x1432599c0170f29 0x3fc09e4b6b889a) (w 0x300c62b8cc696db 0x2dd61b080e901c6 0x1ab4581881f104a 0x18d434e4ba18d52))) (q (q (w 0x19f46224ba78cfa 0x20a25e8c461179b 0x208c35f8827179a 0x2e8458986c11606) (w 0x1c5e2c387169627 0x1eda5d0c0e70ff1 0x5400b8be3801a 0x1c2c33e895697ff)) (q (w 0x5400b843e981b 0x309e27285c0984b 0x22ec625cc831019 0x323e446835e98d3) (w 0x5400680171065 0x5400b87ba994b 0x11042914cbb801a 0x150c4a7800d002a)))) (q (q (q (w 0x1ab45ba494f8b02 0x1af445786a916eb 0x882670c6bd117e 0x68c0d381c10172) (w 0x344613b80a899ff 0x11aa68ac3ff0715 0x5cc6524d178962 0x347e317889a9a3b)) (q (w 0x22dc697c637145d 0x2c4c544827b1a67 0x17b269cc6c119c2 0x22f40f8856b16c2) (w 0x38c1af86e30dca 0x336453f836101d2 0x2c4c09586a90d5a 0x17b636188571a72))) (q (q (w 0xaac6a0c04108d9 0x2c4c31b89ae9a9b 0x17b667085ed0cfa 0x17b4429884d16e9) (w 0x2dd22f6c6c30d52 0x1aa42f688bb114e 0x19b465e45ed8d7e 0x8fc2b58888935f)) (q (w 0x1b8c3728c9501c6 0x18bc223836106be 0x21dc4238cd910e2 0x17b4439887910f6) (w 0x1ab435f86c10d86 0x17b658986ab0d52 0x9ec1fa838d0705 0x324a6a7cb1316eb))))) (q (q (q (q (w 0x32e44258d518c5e 0x18dc33e816515ba 0x320c6a787fb10ae 0x34e42f68ce11626) (w 0x2dd442941658d86 0x338458986c302ca 0x1b0445a41658bda 0xf466d4b758d7e)) (q (w 0x20fa0e3c38d038e 0xd1421a83b911fe 0xe3463488c10e16 0x1afc361885507ea) (w 0x2c4c35685ed02ca 0x944155416599c2 0x34b426c80bf0882 0x184c05487890672))) (q (q (w 0x260a2f6c5830d0e 0x2b4c6968441017e 0x101c1be87890672 0x48c2f68707080a) (w 0x148c13d85270242 0x150c57d85a70a86 0x17dc2298d4c86fb 0xd7c68989b3046e)) (q (w 0x231442186370676 0x9ec356862f1926 0x4ac49b889d15d2 0x1b0445c8b1304f6) (w 0x19f430d44058d7a 0x117c45b85ed8c6e 0x253e2bd894e926f 0x21be30f886f0c31)))) (q (q (q (w 0x260e3608d331625 0x2104073837d101d 0x18841becc9306c2 0x5943568619188a) (w 0x2c4c202827b1306 0x19f468f837c95a7 0x1ab44c18cd915a6 0x1014589827b02ca)) (q (w 0x2a245e6885686fb 0x27c40b286c3080b 0x1afc460437d86fa 0x15ec529498386fa) (w 0x18ec27788eb0bba 0x118409189830e12 0x150c2918afb0a4e 0x278c5ba85a71626))) (q (q (w 0x1afc361885502ca 0x16b4381416586fa 0x260e02c803686fb 0x2002569ca2d0f39) (w 0x190c5cf4b1381de 0x104c50f8290973f 0x311618d86a0943f 0x5740608033054d)) (q (w 0xe1a634c05b1936 0x1fca670c39104f6 0x18c0544d1382ca 0x327e0ef8c9e9a5b) (w 0x1c12699c05702c1 0x34e61e0866d0b16 0x353665b840710e9 0x24061a082071201)))))))) (q (q (q (q (q (q (q (w 0x234a6a6c3911a99 0x143d74d4f91d6 0x158e2b18cf6800b 0x2a26a9c0cd0e79) (w 0x1840544d55840e 0x355e0ad81610236 0x10226acc0150fc9 0xce41558b0b0c2a)) (q (w 0x1024290829e8813 0xa7e04c8061040e 0xa7c27c85870a01 0x16b437f429f81ee) (w 0x140631b8c3c8813 0x185637f851f0c2d 0x2a2031c06302c1 0x1c1a61ec2130402))) (q (q (w 0x14843834d5b8b5a 0x357e2d880a89abb 0x29f24a4c27b1291 0x9ec1c04d6189e6) (w 0x4746704d638722 0x1fd44f88b0519c3 0x1af436088b902ca 0x2c16103815893e3)) (q (w 0x356202bc0f500ae 0x1fea6acc00d002e 0x32e446f4d6591be 0x33464f48df8ff6) (w 0x32e611b88e6993f 0x359e033863912d2 0x358c581896d1915 0x93441e496d823a)))) (q (q (q (w 0x2cfc2d685229ad3 0x284458c8485096e 0x153422e80670c72 0x2c666af87029423) (w 0x4646a680611a9d 0x27c46b18ab9116e 0x1fb458188230722 0x24da6afc1650d82)) (q (w 0x357c1ff88651ace 0x9ec0b287ed13e2 0x24de3608b031046 0x357e23686f900a1) (w 0x1b8c66385f70e5a 0x322c229835f088e 0x25b440e853b0c5e 0x1f6c35586a90d5a))) (q (q (w 0x25b6581881f02ca 0x111c06682270e79 0xe841cf88ef06be 0x33c440e862f06c2) (w 0x25b41e083ff102e 0x27c435586a90d5a 0x1aae58181650fb6 0x1aac40c83f50ea5)) (q (w 0x5943ed8825023a 0x1aae49b8b0313e2 0x27c40b28d2f0fe5 0x21f23a9c6ab04f6) (w 0xe441c3496d9a9e 0x24dc3a98cf1823a 0x1a82355c6ab04f6 0x19545138619053e))))) (q (q (q (q (w 0x1b8c51c82370ff6 0x18dc19d835f130e 0x215c41685470cfa 0x1aa4356862f1926) (w 0x2c0c40a8a111096 0x27c454481650fbe 0xa7e36186ab10a6 0x24f430a80331aad)) (q (w 0x2fc33083f70562 0x102459f843b09f2 0x2a5c5688cbf0d4a 0x1c2c33e83450c6e) (w 0x284414f839310ae 0x2a243ef88150f82 0x27c436181650d56 0x152c293429f9606))) (q (q (w 0x1f6c411811d0b4e 0x2c0c4f886c102ca 0x2f3468944f9853e 0x33c44f8829f126e) (w 0x101427c827b126e 0xa7e36189f1053e 0xa7c35f8b03104d 0x3e44af87b6880b)) (q (w 0x1184033893302ba 0xe4408e85471916 0x1b0c42a840509f3 0xa7c5ba81650fe2) (w 0x1c2446041658d7e 0xd441e483a0853f 0xfec1c544058dba 0xc6c177461584fe)))) (q (q (q (w 0x1aae02389908d53 0x1c8a356c1151319 0x10641e981f31712 0x9041908b950826) (w 0x3bc07a87ba8ea7 0x261e65b879c926f 0x27c668d84c50de1 0x284613d86370c39)) (q (w 0x2c0e41d8b43105d 0x15c45a1c64313e1 0x16444768b758ad6 0x1b4452389a31713) (w 0xe2a65fc83b179b 0x1c01e87bb19a6 0x1ab411a884f0076 0x2543b04cd381ee))) (q (q (w 0x2d540d4806f0572 0xd4c0ea81df03e6 0x90448184190d66 0x29b46698cbf0642) (w 0x18045ca854701ee 0x54c4c3406f873a 0x3dc11a8a2d19da 0x7cc18289c282a7)) (q (w 0x27f4209829303be 0x54c42183210482 0x22bc44e86330a0a 0x1be1ce836900de) (w 0x291c4d18b891045 0x20ac2a381538da2 0x268a037c60100de 0x16f451842b996ea)))))) (q (q (q (q (q (w 0x33023b0c3c90936 0x15c43b08a871686 0x1b4452389a30ad6 0x91c47349878a8e) (w 0x20ac5c4c86d16eb 0x32fa4c3c601130e 0x151c1db860118fa 0x15c43558784997f)) (q (w 0x90448182990ad6 0x18cc5258c390642 0x22bc415889d1086 0x261c03783b7197e) (w 0x29e053835e80df 0x15ac2b886430989 0x268c40488ed0d57 0x2c8c2a386d1148e))) (q (q (w 0x1fda4c3c601172a 0x261e4c38a4b9646 0x333418f8a251385 0x15d44fa8415037a) (w 0x227440881eb120e 0x14b44c388af1056 0x2cea037c36900de 0x3541b04987899e)) (q (w 0x2f1a06acbef021e 0x1aac6604b3b87a6 0x16445ca8a471346 0x1be2a9806e8d57) (w 0x1345e3c2470531 0x2d640fb832517df 0x225c31988a30da2 0x32fe0c188bf172a)))) (q (q (q (w 0x20cc00d899111e9 0xc9441e8b49046a 0x32fc20c89fd082a 0x2094451812b0d5a) (w 0x7da65fc0f7117e 0x126c0d684130166 0x219c1a886dd0792 0x228c0958183197e)) (q (w 0x32fe45f8825172a 0x29a62ec35518b9 0x79c3914d139a02 0xc945a44d5783ae) (w 0x355c20c84151acf 0x202c62e8d131ad7 0x154c5ca8cbf1adb 0x1bc45f88a3104a))) (q (q (w 0x3660b380d880df 0x34020b3c0b317dd 0xd841af85190196 0x7d435986b10eaa) (w 0x22e54a808b1a36 0x22c0d78c4d16b1 0x18cc2c8887302ce 0x59e368887e8117)) (q (w 0xd7c12282390e79 0x7d635c84ff06c2 0x1d2439b86d11a35 0x59c4be4bef81aa) (w 0x7d428c8bef0372 0x164404585c509c6 0x151c2a9887710e2 0x21cc1b4812b0306))))) (q (q (q (q (w 0x21e443f88190a5a 0x7a4665408b80de 0x7a659187fe82cf 0x1bc43f88790116) (w 0xc6c4f3841280df 0x9ec0338639055e 0x2d9c44a408b8722 0x1adc1a9835512fa)) (q (w 0x8dc1af83670d66 0x347c209831b054e 0x330c0a68d4f0782 0x4ac1c38cb70706) (w 0x2d9e13d808b0722 0x25f2626c0211aa5 0x1cf265fc27b13ce 0x33845b34d538196))) (q (q (w 0x35be50888c496cf 0x7ac4f3c9e70829 0x35bc13d839116ce 0x1bc670808b08be) (w 0x117c50888bc96cf 0x1bc5b3808b0a8e 0x330c0a6896c8117 0xe4413d8387196e)) (q (w 0x1462037c08b00de 0x9ec65f86b10926 0x1bca045c8770b22 0x259458144938da2) (w 0x28464dc815692db 0xa0a18bc31710dd 0xa0e1c583a9061a 0xea2581c8e710b9)))) (q (q (q (w 0x34b2119c38b0466 0xc8c20c4b678072 0xd4c1aa8ce4997f 0x359a670c3670532) (w 0x31744fa84151a26 0x339644f880903d6 0x2034696c4551005 0x8ce11982829acf)) (q (w 0x77c0f982651385 0x2c9c12089fd0526 0xa0e315832113a2 0x7dc1e480b30825) (w 0xd4424d8b5d035a 0x2b40fb49d18dba 0x27f45ca83d30532 0x35be1908b270482))) (q (q (w 0x27f26b8c1fb033d 0x97a608cc391822 0x20d46b9c59103ea 0x15ac2b88c111076) (w 0x35d659d8b95148e 0xc8412082630ea5 0x98e6ba8899107e 0x91c1928c410531)) (q (w 0x1d4e660866f1252 0x15ac3a98cd3150d 0x2cec2b485710ec2 0x22d26baca47172a) (w 0x154c1318d750d56 0x4ac296806f0306 0x1aae64c889084c7 0x98c26988a7113e))))))) (q (q (q (q (q (q (w 0x1bc2a38553122a 0x104c184861084c7 0x1d2439b831f04ca 0x146c50d859301aa) (w 0x154c44e84550a2e 0x230c45c862b03ea 0x4ac2a38263115e 0x14b40c1806f06d2)) (q (w 0x306c3a380d484c7 0x23b422a866f0a3a 0x154c411881d0b22 0x207c59d86d10a8e) (w 0x4ac131882b104e 0x98e037852d06d2 0x15c42b587531019 0x2e5459d8b23148e))) (q (q (w 0x1aac4534c998b22 0x151c6728c9909a6 0x292c2968553122a 0x3174689899a8d57) (w 0x7ac4cdc57513ea 0x14b4355882b1022 0x7da131c06f04c6 0x1aae2098415064a)) (q (w 0x20f41db80f715a5 0x60c4e88d6f10ce 0x18ac3e888a30256 0x291c2b488251176) (w 0x1b446568d6d117e 0x22fc45d88a3104a 0x2a52131c06f04c6 0x170c2e08b59016a)))) (q (q (q (w 0x35cc4384c999a36 0x2c8c2a3855310ee 0x21fc40c887910f6 0x1bc296812b04c6) (w 0x33961868cea84c7 0x10526b6c3a90706 0x35d65188d738b7a 0xe025c7cb8f10d1)) (q (w 0x1ff2688cab91a22 0x7ec6aa4d779646 0x18410381569aab 0x1bc4337878a9af3) (w 0x20245ef87270ada 0x104a2b6c49d16c2 0x1b741d0849b193e 0x327e01083510792))) (q (q (w 0x1ac436e851910c9 0x217c61888649af7 0x2e3c6bd86f50792 0xd8464f835e9af7) (w 0x2a1c2688c9f86a2 0xf442b64d7b9af6 0x7ac0b38b3b082a 0x1dd22b6c8951012)) (q (w 0x19bc20c85c5093a 0x1bc465681eb07a6 0x13f42678d670dea 0x15b428c851d0d62) (w 0x3ac65583268adb 0x2541b0835f0ece 0x59c35c83d11692 0x106428c8b3b082a))))) (q (q (q (q (w 0x22d440681eb18ba 0x15b62b688a71132 0xe12655cd2913bd 0xf044ef4d298782) (w 0x32ac52385bd082a 0x7cc6654d6784c6 0x15c42b5866f1252 0x291c6608cad1676)) (q (w 0x225644f88950da2 0xd7c1b0874119b9 0x133c378866f1836 0x147435c86b109fe) (w 0x330244ac8950a32 0x22543688a470572 0x30ea15cc56d0306 0x134404a8b350ece))) (q (q (w 0x2ac43a47678b2a 0x105465683c10ece 0x291c25a85bd0832 0x164445a86d10dc6) (w 0x3fc01d811d0572 0x14b409585531ace 0x1d9e131828700de 0xb5c4ef83fd0151)) (q (w 0x22561c880f71af2 0x35e40ab81fb0151 0x183a61dc05b01ea 0x1ac435a86f514be) (w 0x18a422a8a5f8a2e 0x151c43b855310e2 0x21ec13183910a5a 0x21c2665c76700de)))) (q (q (q (w 0x47443b85531862 0x21ec2968ccb01fe 0x21da665c76700de 0x1d9c66585910a8e) (w 0x332e12e8a048ecf 0x7ec51883c11a21 0x359e077883299bb 0x23cc1cf82271899)) (q (w 0xf241a888e70742 0x22544338c4d8dba 0x35f63e8812b0306 0x35fe38d875704d9) (w 0x1adc1a98cad0c1e 0xd9c1af80eb0d66 0xff44a64d8198ba 0x1bbc5f883809b07))) (q (q (w 0x8945884bf18782 0x283c3078c631623 0x11bc23684a9004a 0x7540f381570082) (w 0x36045f884150826 0x317452f85970b32 0x18a422a8d7d1016 0xe441438369112e)) (q (w 0x154c459852d1146 0x9cc5ed84129b0b 0x202c4198bf11b02 0x3dc07c80f114be) (w 0xda444b862908aa 0x22cc2968391050e 0x22f20a8cd8502a2 0x25341fe80a9146e)))))) (q (q (q (q (q (w 0xe4416b87d104e6 0x359e07a8d6697b7 0x22ec2a3855302a1 0x23ac48282a682a3) (w 0x1ad430788bd04ba 0x18a422a851b0d72 0x22cc29687d1112e 0x47408c814d0aa6)) (q (w 0x98c1c8815101fe 0x1d9c43c806f1176 0x1d9e13b82a682a3 0x34426c2c0ef0f6d) (w 0x55c0ea81fb14e2 0x2312688c3911af2 0xce40544d8791d6 0x9441538d898656))) (q (q (w 0x1cf4112860e9b17 0x32c28d4d8d941e 0x946c68d8f89fe 0x11bc47388f30952) (w 0x2254020886d08da 0x22bc09581831a22 0xbaa44ac4550fae 0x145c28d80eb0b26)) (q (w 0x1adc35a85f106c2 0xf041c0825d0c1e 0x20440f58c5d082a 0xe441b4812b112a) (w 0xbae22a8a330c52 0x24143eb8d87054d 0x1ae435a860f04ba 0x3fc08c814d0a36)))) (q (q (q (w 0x227422a86290722 0x225629688c30aa6 0x1ecc0f58a711299 0x3dc07c80f11022) (w 0x154c44e889505d6 0x22e446183910a5a 0x22fc03782630a8e 0x19d2037c15110fe)) (q (w 0x11844f641518f52 0x2a45b38b0484c7 0x1c8a44ac3fd07f6 0x29043a94a71864a) (w 0x291c37184b50ad6 0x2e5431588370da2 0x7545484a419676 0x9044fe8a1f1523))) (q (q (w 0x1d4a50fca410642 0x1b8c2c884b50ad6 0x20dc41d86d1148e 0x290659d8b950c56) (w 0x9044fe8a910531 0x287c5204a918642 0x225250fc62b1522 0x98c119889595f2)) (q (w 0x29b46694af9876e 0x1bc50f8af9160b 0x114c59b4a1f8c02 0x22541c5852904ba) (w 0x3272131c60104c6 0x291c3dd8569089a 0x232c41d86ad046a 0x2a4450f853104c6))))) (q (q (q (q (w 0x323a131c06f0c56 0x97430786b71646 0x162c51883c10716 0x18ac29484530a4e) (w 0x16442988752912b 0x12d42b588951012 0x201436886e3148e 0x98c5ca8b3b1646)) (q (w 0x32ea131c62b00de 0x338448147538c9e 0x290244ac3210482 0x18ac0958895160a) (w 0x334c41d4a1f8306 0x291c44a85691483 0x4ac0c18a1f0a62 0x113401b48958c56))) (q (q (w 0x14c40fa8518943f 0x225459188090b22 0x4ac13180ff023a 0x1c6c607873284c7) (w 0x20141a98355048a 0x2cec591836106ce 0x98c07080f7172a 0x2be44b2881284c7)) (q (w 0x2dc2e248958c02 0x24a40f98419160b 0x32b46608b3b0cde 0x14c452385710ad6) (w 0x225259bc6d10b22 0x1bc59b8823023a 0x98c5258263103e 0x1fdc2ba8a44912b)))) (q (q (q (w 0x2254525c0e101ee 0x11cc4f5426384c6 0x1d84286886b08ee 0x14a42308a470ad2) (w 0x2cdc43244738c02 0x1b445238b550ec2 0x11dc08e847288ef 0x2b54293447380de)) (q (w 0x2cdc1e48823023a 0x1c4c239881f102e 0x35da239c26300de 0x11cc07080f711e6) (w 0x12cc63a426384c6 0x2be44b2883088e7 0x11542724477823a 0x2d640dc85c50a3a))) (q (w 0x1e343b783e30112 0x15c42b587190e42 0x23b468d8c990cde 0x21dc2c885311a42) (w 0xda409587ff08ee 0xe74439860100de 0x11de1318b230da2 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,201762665545732),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,131952268165252),(34,396356901530705925),(41,193140408490507962174721302532),(43,7969700589106730508421),(46,1044945627757355141),(49,65289410679057909309145233),(52,77378373740823015798841478),(53,4056937535863762914958918949142660),(54,900812294115631236),(55,76775054664260659010805878),(65,108312365498509),(67,300845505733192607123278528083850012336273),(69,314456467778512647889927874333080394858560),(74,1824000733125787664),(78,5571448186699267104838),(82,225203073663139875),(83,26642513949),(84,95668115996806),(94,77378373745326614822183049),(96,105015240040582),(98,8560230603689764896913),(106,1252030385236410391),(108,46857112471322310882193662088403124243),(137,102815008759955),(146,65289927250954462520598674),(147,117658147291287),(148,963870386419851410),(161,8523251546599267180693),(163,455615133428830169469295992983),(168,1765480330611736622),(169,64683730027413457964113960),(170,58337681405931214381228185),(178,119),(179,3579091737048036646929),(203,7121289991997915218074),(214,549474892626935839),(227,869297544702009501),(231,193135270371347694958948777988),(240,3246811620502199762961),(244,864776898885722176),(250,391858800065478680),(251,237708063293524588113074257936),(278,193132550214457578549212741636),(280,584378427639960483573290868876),(281,69520245237368733740368022),(282,102815948365981),(298,11544101029),(301,869298094726373530),(303,35667112131297494145056841),(305,345764107070231237259258777849860914421825),(318,34088551759894),(320,819750800968704162),(321,311992023318790572784168050729),(322,1035927981531652258),(324,531460494318821417),(335,1157565307403640934),(346,32038231518424479794610180),(348,2564877012770382037427062025617178969795395606),(356,128654404575399),(357,1067455377946534050),(363,6899911046515867852950),(364,1148520721666203798),(368,296760788041313190439944448717391366594693),(370,12819243073),(373,190082082741207481919100059154839222155550960531349569),(389,66498041368780108037496965),(393,47832917008409),(395,8523359637389176021158),(406,58337570675921678262050950),(407,1085464828586475654),(421,828762947891437715),(422,8855234388183685071007),(434,3959717908),(441,596749063320563530166000779398),(445,56524071293054690715107462),(446,1153061707037991102),(452,7010591510957521100953),(465,1148524020469555370),(477,31435318297265438351171601),(482,224852409786389),(490,531457195314110505),(491,531457195313979417),(514,69823350923290),(515,1148522920622030982),(516,1153061708313092311),(518,7084410011900531949695),(534,58337681405925716353327257),(536,4787114185115684898169019137499162),(543,887298196832829572),(544,109412279795844),(547,57181181911045),(552,112163609419908),(555,179226167279687),(556,179227241021511),(557,179227241136199),(559,14362935495),(560,15436677319),(561,15436792007),(569,4021714505177285935108),(571,2832499565119415462408998124578532523594539105),(572,1071983719471456422),(583,35738087776304),(584,1824016129241759820),(585,69826908110910),(586,923326993851793540),(589,69823350923296),(590,436900846807654432),(591,986377388634980484),(592,1058434982672908420),(594,128657491853447),(610,4095654622005155168302),(613,68010194767478374821666956),(618,1841990940970098692),(619,112163609419913),(620,574470677118281420653844545669),(621,32947139699609121335689220),(626,1513254010118275088),(635,1080987069898653896),(636,8486470648442934992998),(637,1080987069898653840),(640,77380144857966264374894761),(650,292185285143130405016711774231),(658,463904850170945558),(689,8191340761511590469789),(694,2564877012770970249594835602456793877517238294),(717,14462679751585358856222),(718,12913288357932669026334),(719,12913288357382577635358),(729,1008928926708973726),(730,1144037465621479582),(731,1144036915530088606),(758,9408924972108949561510),(778,1040434330542137494),(786,59380540710948),(803,166075907614470545595552214958998208872466),(804,61030076842052),(818,16108069036),(821,57177356419080),(825,1648378493627318318),(826,1648386740300103726),(834,1153061708111528111),(836,1080995317913796782),(837,1144045712898310318),(841,130307833036845),(844,53330676391953),(852,6936754987919821865009),(853,1947304460244021052212809321119768),(854,6899906528621112754323),(883,7248511012),(891,69826371108926),(892,3837319124235667931153),(907,118761014403205),(909,216056316706820),(910,27202085455049552476389380),(911,218255339962372),(912,1806001730732277836),(913,1783468336479453200),(914,507612242114560930430376452229),(915,1842015131635269648),(918,3252489),(920,1751943139087859728),(921,1765453937969971216),(922,21103969179243074370805425244981051396),(923,1805986334616305680),(924,3219733),(925,3763523139640452431888),(926,1254504710997364850692),(927,3219781),(928,3252501),(929,3350805),(931,3252503),(933,3219739),(936,56631425867817),(937,8744738593318530015318),(940,3252519),(942,3350823),(943,3219755),(944,4686004472810811433019),(945,240183944073206745197961347088),(947,55617340003333672759754888),(948,3350833),(952,3350847),(953,89070240825423),(954,262470492148165809931658051614),(955,1769972933713313868),(956,3252549),(958,3252551),(960,1085473624947933318),(961,1004372544080232510),(962,1783483732595425356),(963,32040076413534073967443996),(964,1013405584475791494),(965,1837526928123871308),(967,869299743993495686),(970,900808995714924616),(971,774708206148550700),(973,855785096552456355),(974,6899906537417474179206),(978,756693807639068712),(979,314472436832327435990535225390),(982,193137991266184148706750873616),(985,1144003375592931454),(986,729668911339962396),(987,1035916984536039526),(989,963859390498111574),(993,837765198806908986),(995,126456052408487),(998,6936818033366131671174),(1010,729666712316706840),(1013,1013416030708703366),(1024,864780198695960640),(1027,1053962173263609884),(1037,819744202422255670),(1040,1013405584475758726),(1049,1008895386771816544),(1052,6899906537417474154630),(1060,103366643687583),(1063,544750141319921844904694808710),(1070,837758600931737658),(1073,828762947555868816),(1079,1071983719269867686),(1082,7010586999660439797894),(1088,77077913200373681049804934),(1089,77077913200373682190655622),(1090,65893984305373307922112576),(1091,596752992329490790159773663372),(1092,32947139699609121134362628),(1093,64875347238934),(1094,92369446019100),(1095,455616946485482163241080733832),(1097,1148524020670529670),(1104,1148522920890466438),(1106,869299743725060230),(1108,58337570702943275355152518),(1110,869292046472691846),(1112,6899906535218652323987),(1123,16108011625),(1124,123159664853081),(1125,123159665246297),(1126,3579078226250094084125),(1127,3468384250457521315862),(1128,3579064714899979952159),(1129,72846303856306410151551112),(1130,65893984296366659362726035),(1131,584365431650461100515561529484),(1132,23575861470594267242283024),(1133,884795),(1134,11878801470),(1135,869294787264872476),(1136,32039854985043495507607556),(1137,680108419080183858),(1138,450580),(1139,483364),(1140,1148527868960636979),(1141,1085464828318040198),(1142,572024230268117079),(1143,53330676531229),(1144,53330676531225),(1145,483348),(1146,409641),(1147,72846340749786860318040209),(1148,463904850171019305),(1149,869290396399935622),(1150,217710550695965),(1151,409645),(1152,8892235962171398496401),(1153,3355811881),(1154,1351730),(1155,436900846807285789),(1156,8707732492637753811089),(1157,1810540),(1158,1941725),(1159,4058752127205888016406),(1160,855787295844065437),(1161,193140408490553001469529890820),(1162,126457260343401),(1163,4888632708066948946571703683711110),(1164,8560118009301033877541),(1165,117661167190105),(1166,999920078253711519),(1167,35737349365785),(1168,4685909894469522219040),(1169,100065961246871),(1170,4462595626620964525075888362446898),(1171,633883637574137179581516587142),(1172,32039854985043496313012240),(1173,1004422574141300882),(1174,77380144857964063808299177),(1175,6912770084),(1176,72846340934460285912662152),(1177,7416419864085382979720),(1178,97318120980524),(1179,7895936133009253769302),(1180,68010047216041584393093256),(1181,1148524020469555354),(1182,70124486732195721007661188),(1183,869292046204256390),(1184,1049449225640026156),(1185,64986884076261718455615622),(1186,8560158545546373832840),(1187,869295345141883030),(1188,69822587350213336656715910),(1189,16107651092),(1190,7010591510957722460310),(1191,1053966022762799319),(1192,64875347238950),(1193,4161200166),(1194,574469467638996418572978274436),(1195,1153061708312879287),(1196,3691282452),(1197,55617340003330373889319048),(1198,70124486700666123354374188),(1199,828762948092846230),(1200,753723),(1201,999469),(1202,1040429),(1203,1040450275608436886),(1204,70126220757662197494259848),(1205,1148519072331456662),(1206,7896044227644902613057),(1207,633902378027315074980767858822),(1208,1085470326144655517),(1209,869297544769233046),(1210,8560118009301034098824),(1211,633902376256405123706953900166),(1212,77380144799410671112683673),(1213,62870636635070970534658181),(1214,572024229395619902),(1215,68010047053911997807755400),(1216,145687572529156),(1217,59243600899285455870197893),(1218,1153061707440644159),(1219,3763460089245669244944),(1220,846779546565206189),(1221,1148521271623344298),(1222,842259452048605331),(1223,846779546565075101),(1224,26642636804),(1225,753715),(1226,6936768500368374071405),(1227,69822948237334),(1228,77380661380308926557708457),(1229,3579064702803741245469),(1230,69825297104947),(1231,571991241496346666),(1232,139653010940059),(1233,1040492),(1234,9408911454712460968123),(1235,986394433817075869),(1236,65289926931165901346029591),(1237,7248601124),(1238,8523368657784315240601),(1239,1153061704890245231),(1240,9408924972660920082601),(1241,1044962120432017577),(1242,7099155351487940967603626408411166),(1243,69823350890544),(1244,10805059646),(1245,72846082657525256311808153),(1246,1013430327178879174),(1247,1004400035360940166),(1248,311984466314865314643757482000),(1249,311984466277949306299178270736),(1250,9445602264932320223377),(1251,3800358072196287201288),(1252,463901001410486308),(1253,884835),(1254,7248609316),(1255,968375087236694169),(1256,314465787076142182837384347672),(1257,59380607975460),(1258,328785314464317460),(1259,71334187369106840803901597),(1260,6161744002556537618502),(1261,77380144848943669944123561),(1262,11073372180),(1263,855784545856987286),(1264,968378385771602073),(1265,17047535735),(1266,3246955742287815188500),(1267,828762947890716704),(1268,968378385838825625),(1270,972895730301067417),(1271,35738288889881),(1272,314473646569893875051563532364),(1273,968375087236694163),(1274,53330676416541),(1275,1040435979876753577),(1276,24483625881584896663863312),(1277,1004422576154566802),(1278,35737148137504),(1279,1220658),(1280,531485236149411910),(1281,11544100901),(1282,531481386717618214),(1283,391847256133091353),(1284,3691323412),(1285,193135270555792614949463916548),(1286,450596),(1287,31133492715770148257153028),(1288,55616233081580814252646462),(1289,1144042411947008126),(1290,7248511035),(1291,35738087776288),(1292,483373),(1293,31435650374687562276347921),(1294,64874877337622),(1295,7416329789343385321605),(1296,3355680793),(1297,8188076061),(1298,6510043165),(1299,1148550411701772486),(1300,70125113957525223174881433),(1301,860279345967980594),(1302,66497856833785376866992273),(1303,1148550411701772454),(1304,69826907979838),(1305,4353868500592994476102),(1306,70125113957525223174881425),(1307,8892235968219517862033),(1308,132506654728361),(1309,1040434329870999715),(1310,54429986775078),(1311,131403183644834),(1312,36558110782785256804271770679785472044),(1313,118761684983831),(1314,753684),(1315,1040476),(1316,123157516910628),(1317,756688860037783592),(1318,6509854749),(1319,1810468),(1320,72845197015620544632070284),(1321,5192893615759615162255549444726960),(1322,62870636635070971071570060),(1323,131957100593356),(1324,65289927187904618030112904),(1325,3691356201),(1326,1148520721598988442),(1327,250478231186890202044514501159534199496774),(1328,7121294495598011400220),(1329,7121303500597303394344),(1330,193137688518112311398983925764),(1331,1067482317055295675),(1332,9445818464105129156753),(1333,855785096552505513),(1334,1810559),(1335,999917878961709203),(1336,119686534126684703887269918),(1337,1351735),(1338,450601),(1339,77378373745322217379725465),(1340,77380661380310575825158317),(1341,9445602264933595480097),(1342,77380661380308376802107568),(1343,123158725328985),(1344,77380661164111403284799648),(1345,139652809195564),(1346,7896044202903877705786),(1347,9371954913421210411066),(1348,14362787959),(1349,56629010030633),(1350,72845197092188885391384712),(1351,292180448849484069200078495783),(1352,534836343918574350359037583401),(1353,1153061708111863998),(1354,193137990638882247014594314256),(1355,77077913394053208803385520),(1356,59380607516692),(1357,3246910701343672049672),(1358,9445818464105330507885),(1359,38387305910397901178519568),(1360,71333560125763489614766213),(1361,1153061708246114494),(1362,92369177583640),(1363,1153061708514549950),(1364,1058450378654703789),(1365,1058450378587480221),(1366,65289410679062857581273236),(1367,1810491),(1368,8191327264457341984921),(1369,77380661380311125580972207),(1370,12752183431),(1371,1810554),(1372,104465954168967),(1373,9408924976504311513222),(1374,716157013416116371),(1375,855787295844180131),(1376,56826007555017720392908898),(1377,77380661380305079072645321),(1378,968378385838825619),(1379,8523710556),(1380,3246847650948486168593),(1381,8117414157133615185979),(1382,16107503721),(1383,77380661380299579030896774),(1384,9445818464106941358256),(1385,4462595634782173150775706433781894),(1386,122604070289470),(1387,4353823444802960932889),(1388,26642554900),(1389,1157531217576067100),(1390,1071984270166909129),(1391,77380661308244735987212448),(1392,531485236149411878),(1393,77077913200372033326022816),(1394,77077322904563323418026144),(1395,1148548761762881719),(1396,1144024266716463193),(1397,900819991233503286),(1398,572013781484757033),(1399,1144037465016746073),(1400,8264871011734195830873),(1401,7895936130260004798553),(1402,66498889955054440322392211),(1403,123616244075262640916799518),(1404,313095671084330688789414492509173200371860),(1405,14497276039),(1406,72846082535913771379302560),(1407,65894427130811668216635538),(1408,58337681405925716353351833),(1409,837758600931737636),(1410,3579091737046426058769),(1411,842273747243442339),(1412,3286111874179291240596150509764612),(1413,71333523232275341860118673),(1414,4381418948600595886251992049705010),(1415,77077913344507014825640081),(1416,4543497449609602906232629869281284),(1417,58034416793731346417614912),(1418,117659959255191),(1419,123156577460320),(1420,77380661263192244219936902),(1421,69822948237350),(1422,2393517470617405200426043208499204),(1423,7896071189864206508055),(1424,140754602672223),(1425,8523620381),(1426,1053962173263855674),(1427,35738289020969),(1428,1053962173263740972),(1429,33549388792942766262992900),(1430,33551454981403058934890512),(1431,1053962173263904832),(1432,3837107435809445978117),(1433,70730204146716229030150216),(1434,38387305919409498479771664),(1435,38387748668289965523320897),(1436,56629546901545),(1437,69825498456095),(1438,572022029097115703),(1439,1053962173263822902),(1440,680091923922452488),(1441,2576168112700755123392741259296844),(1442,32039854998555396720361488),(1443,7248601129),(1444,14610393306415957008400),(1445,3020234772),(1446,617041529609068564),(1447,1941563),(1448,831925026319285443900576366608),(1449,1053962173263708200),(1450,69827176611919),(1451,237708063957665923211175624720),(1452,572024230804463647),(1453,25993897523213369436422148),(1454,35738087710761),(1455,35738087579673),(1456,53332220174368),(1457,3837251552646923583513),(1458,3246910701343672049684),(1459,905319193217540233),(1460,59380607557667),(1461,990910678767403141),(1462,680091924392255496),(1463,53330676416537),(1464,71334740861516989100040349),(1465,3579064683011458121748),(1466,483369),(1467,35738288906265),(1468,59243748473242993550229637),(1469,468400752277266437),(1470,119686534126683053747322905),(1471,531458844850053142),(1472,425883413369146834369548369936),(1473,53332488683599),(1474,31435318297265438485454873),(1475,1148524020201087126),(1476,139650460008489),(1477,35736879570961),(1478,14905257468874591666192),(1479,69520097388658628206772289),(1480,69825297129531),(1481,23575750767607977886236688),(1482,69823350825001),(1483,3652860693447008468996),(1484,1153061708514549982),(1485,4353900032387120152614),(1486,1144020420103872638),(1487,4095668132804037279793),(1488,774704900767686677),(1489,554629177676250378731163729936),(1490,1153061708313116735),(1491,77380661380311127124738249),(1492,8265010643660253265948),(1493,77380144655278988483362973),(1494,572024229194113079),(1495,77378373727307819138678941),(1496,1148541614534877382),(1497,216057726263300),(1498,1058448727910678691),(1499,32039744327098153717481476),(1500,572022031244574771),(1501,38387305919409498479984711),(1502,69823350890518),(1503,855787295844049043),(1504,3355607045),(1505,72846488485888830138253452),(1506,7969822186295729070101),(1507,57177826205704),(1508,53330676473887),(1509,65893578467996486855803026),(1510,572022030707990615),(1511,77378373745326615426236561),(1512,9408924968811555782855),(1513,35667370430758769427931209),(1514,3579091736497542848537),(1515,572022031244836955),(1516,33249297426088779860983830),(1517,4543757459637801234347542841573472),(1518,5054876298941544603718),(1519,38387933023129164310626320),(1520,218257957625907),(1521,70730646931626592939688038),(1522,1040435979809480854),(1523,240189082819596848264777154576),(1524,2545803819954022293522),(1525,59380607975492),(1526,118761685827679),(1527,2576158201925668189816335565512720),(1528,30575955955430932866762024067392913471),(1529,436900846807261209),(1530,465521676315952699018717667461),(1531,314468809833471633321965903888),(1532,1351829),(1533,57177826205734),(1534,59380607778857),(1535,1053968771273293926),(1536,23575750736078931868385284),(1537,549492486087933977),(1538,26642513945),(1539,2416156697),(1540,7248609348),(1541,32040113316027771239383056),(1542,1148550411634352311),(1543,53330676359185),(1544,1967616584338141079916105542475806),(1545,262472608100391528860559532080),(1546,32071438946931713826949519468323864663),(1547,67076719632417),(1548,14610298741271021862988),(1549,1783492529762345038),(1550,745501),(1551,794715),(1552,7969862735736215904406),(1553,274855635270704175494994214916),(1554,8634058123378244501636),(1555,831925026319303464896424378384),(1556,69823350890534),(1557,572013781887410217),(1558,4353827965996116631574),(1559,193135270740314107678650736649),(1560,35667112131297494144983062),(1561,32039854985043495708934148),(1562,262470492037476317948375351300),(1563,3355762723),(1564,876589),(1565,455614528965879823710009999493),(1566,869290396399902854),(1567,292185285143112391168226803750),(1568,436900846807162889),(1569,1153061708514517151),(1570,8892402629997261094961),(1571,77378373745322217379700889),(1572,122060220735686),(1573,1035913683048079385),(1574,571992890763608088),(1575,72845344643623477736407197),(1576,1085496718383702182),(1577,1085496718316462281),(1578,1369121227842822160),(1579,218255541288964),(1580,57179168464932),(1581,6979878948),(1582,237587),(1583,218279432200221),(1584,811049),(1585,4353900032388126613551),(1586,218257689042965),(1587,119687235224578136406892576),(1588,4381473423100591276289134458617989),(1589,7969822189595405746312),(1590,65288746528717261757423752),(1591,572022030170857527),(1592,8560081976655388672039),(1593,335892),(1594,2804229396312455528452),(1595,9445881516151193215159),(1596,1941540),(1597,884772),(1598,45),(1599,12482723869),(1600,5234786333),(1601,6509797401),(1602,32947139699609121335779349),(1603,32947139708622920411815965),(1604,1004356049123409949),(1605,118210789040281),(1606,7416419880578258722952),(1608,450605),(1609,852013),(1610,107),(1611,2751668243),(1612,172883715516336981418125915645114228899864),(1613,7969822190145161576581),(1614,990902432094724249),(1615,572010484225024059),(1616,70125113957525223174865041),(1617,70125113957525223174865049),(1618,1053965472738410592),(1619,140203907358895),(1620,4021795574919186333712),(1621,55314591935999413454815326),(1622,572024229798092847),(1623,292185285143085369019565654038),(1624,70124486732196270763475077),(1625,8560118007651766509701),(1626,1148519072331587753),(1627,12349530247),(1628,1351739),(1629,1053962173935091798),(1630,1153061708312830135),(1631,35737148063761),(1632,69826908110942),(1633,101167352037535),(1634,32039854985041848589107218),(1635,217711490375758),(1636,66497819940297229112336524),(1637,752166015869837385),(1638,3579082729848782200849),(1639,999917328065290387),(1640,1071984270166532259),(1641,4462660007664215990550001188069473),(1642,842274297670394022),(1643,842274297670394025),(1644,1040449724912951465),(1645,869297544769233062),(1646,250478231572340176225402378931755998429278),(1647,1144042962843959422),(1649,3579060193705750372372),(1650,126455314186407),(1651,1058449279075852442),(1652,855787295844196525),(1653,1035923583283822759),(1654,5152276789468475225108085965226110),(1655,3959660569),(1656,968374536541356185),(1657,130857454854279),(1658,58336906516562834594365585),(1659,999920078253678749),(1660,1085496718316232877),(1661,66499000599488434212601996),(1662,855786745148711066),(1663,4543804502870635766708869174321300),(1664,218255809880082),(1665,628931575259332240216985731235),(1666,4685909886770121785360),(1667,794701),(1668,212949262803023434589264822288),(1669,986392784616775837),(1670,56826413396900891879309452),(1671,1058452027922145455),(1673,218255809814546),(1674,1148520721598955670),(1675,31435502800738821360656454),(1676,3579064689608527888401),(1677,572024230804963375),(1678,70730425507637967457575008),(1679,16107765865),(1680,69825498636350),(1681,1035927976698781716),(1682,368660),(1683,1941631),(1684,101167351906367),(1685,67074169085978),(1686,7379400247656378327068),(1687,1148550411634155686),(1688,8707800064226497896588),(1689,65288783381669163501232261),(1690,16107503653),(1691,855786745148760221),(1692,1153061699789250623),(1693,35738289102889),(1694,7564011834922329342092),(1695,33551602663467881345884206),(1696,5054876298941074817092),(1697,4353679326865300594707),(1698,531454995149824019),(1699,2150158270771006113733280138633246),(1700,240183944073206745197961388072),(1701,4353679326865300561939),(1702,1148518521636069520),(1703,596756921190862108112477814918),(1704,598061),(1705,1254504710997499092996),(1706,783714856385847430),(1707,14610172622886114959389),(1708,1053962173263577112),(1709,1148548761561784510),(1710,9408911452514041708695),(1711,5354813653491273922465216791248900),(1712,77380661380308376332140689),(1713,8523251546599669833878),(1714,869298094389772316),(1715,8264871014483444801632),(1716,123156845821989),(1717,119688341966159518672166941),(1718,69520245237368733807599784),(1719,2576123540209031158523796356562968),(1720,56825380293652825009979532),(1721,436901396898914366),(1722,4686004472810811433022),(1724,55616823408919120069165201),(1725,2832507737213681215226483874811164564388323350),(1726,4543712888355261469635239681458241),(1727,16322195845417702990692356),(1728,21103888014941430973509070722483650589),(1729,56524071293054690513903766),(1730,69519212080070323577323622),(1732,797232253143072902),(1733,455614226734465457947457683590),(1734,10779734354277023182750899877481970377197917192196),(1735,4353827965996116385811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2287748,get4 s2287748 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2287748 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11dc38ccb7510b5 0x7a223bc2631032 0x98e131847701ee 0x5740ad80bb10c5) (w 0x2c8c4044477823a 0x1d4244ac5310edf 0x2e546b547518bd2 0x323e62e8d1293d7)) (q (w 0x2be443349eb93d6 0x20f44f5880b13a2 0x1804095811d1522 0x2a46412862b1146) (w 0x1f44523856915a5 0x35bc41e8ad3876e 0x228c09589eb1016 0x2742670c8250c56))) (q (q (w 0x16643554d1193d6 0xf2436e8cad0dea 0x2e8a689c12b1146 0x19bc1928a470aee) (w 0x1bcc20985970b32 0xf246898cad0dea 0x22cc67088670dba 0x20f2548c8251522)) (q (w 0x202c6b78d67046a 0x18ac451812b13d6 0x98c43c8a91104a 0x34444334a9180de) (w 0x228c41288791522 0x35c2131c12b04c6 0x31842fe4a9182da 0x213c50186311747)))) (q (q (q (w 0x14342948443007e 0x1bc08e8a470ad2 0x12d46088a4099c3 0x2cec5ca85690ad6) (w 0x338444f89a3148e 0x18cc50d8d049483 0x1174401853b1823 0x2cec5ca852908a6)) (q (w 0x20344028809023a 0x2906131806f1482 0x2c8c52082631799 0x2d54608885e9483) (w 0x26b452386d10ec2 0x114c5ca8b3b171e 0x474293858b0a52 0x217c4488c9e979b))) (q (q (w 0x2e3c4d68bcd0a76 0x1bc08e85270b16 0x14625c7ca4104c6 0x14c40fa8c0f17de) (w 0x2d543b08a8710ca 0x2e3c59d86d1148e 0x1d8652083690256 0xc944308c8f0e45)) (q (w 0x106459d8b950792 0x29043b081eb11de 0x213c63e88128ec3 0x1fdc2b48529007e) (w 0x327c40b8b23148e 0x4743b0881f00de 0x54e3b0826302a6 0x1d8645389eb1019))))) (q (q (q (q (w 0x291c0a183c11ae9 0x3e407887610f6a 0x54c1318b2301ee 0x50c52581528287) (w 0x110402b80a88287 0xf043d68be50356 0x18cc37a8d1b1436 0x149c438858b0a76)) (q (w 0x14a44d6861508a6 0x1f144398369023a 0x15e07b86ad073a 0x1b444188c3913e1) (w 0x15a42b5857119a6 0x21dc2c885311932 0x4ac0c186d100ae 0x15e43d887300de))) (q (q (w 0x7a20a9c1b90a31 0x98c40c871900ae 0x2c5c6b740578286 0x3dc4338ad3107a) (w 0x4ac4f5880b13a2 0x15c43c88251146 0x50e279848480af 0x57204ec09d14bd)) (q (w 0x1102131c11501de 0x11dc4f6895f01ea 0x255230ac391023a 0x18ec0a1471992ea) (w 0x1d8601c815c8287 0x18ec475805d0e31 0x3bc30a471980ce 0x110230ac39108ee)))) (q (q (q (w 0x27cc6b1895f18d2 0x9ec1c8811d13da 0x18a422a809c93a3 0x57c1038cdc813b) (w 0x14c404e887100ce 0x2002520c3910b22 0x3e42204a4b81f2 0x11840338a5f9266)) (q (w 0x47423b89ed12be 0x2a1e02b839100de 0xe440ad8d7910c5 0x94c581486381ee) (w 0x362c19582a7046e 0x2a413b8cd712da 0x3dc1c88161040e 0x25b64318119022a))) (q (q (w 0x19c0548cd71af5 0x3fc08c896d00c2 0xe440378cb710c6 0x22da4b6ca8700ae) (w 0x574635803b0e32 0x232c07b806704c6 0xe44037896d0a62 0x25b6543846300ae)) (q (w 0x171424e80ab13f1 0x3840b081d5043e 0x119435c84cf06c2 0x4642b685190a3a) (w 0xe441438cab01fe 0x164451883d107a6 0x3fc15c456d8ede 0x16442b680671956)))))) (q (q (q (q (q (w 0x2254143812b0ede 0x15c0378a8712da 0x15b6336886e8573 0x291c4f385bd1982) (w 0x32dc4e8839104f6 0x15c1c8806f0572 0x21c438c887c8573 0x290404e81150232)) (q (w 0x118c43b85910a62 0x15c1c8806f0c2a 0x22560f4887b0f8a 0x274443b85310115) (w 0x1bc15c87c5112a 0x219a045c0570722 0x35a215cc8f317b6 0x26e40af48959b16))) (q (q (w 0x10524dccbf112db 0x1ae43778361178a 0x26e407f851b17b2 0x26e604e84550c52) (w 0x182c307866f1869 0x11bc2548025141e 0x165c4dc804108da 0x18a422a809d1b02)) (q (w 0x20ca254cc5d06d2 0x24cc07080f90572 0xae6033839102ba 0x18a422a8d411371) (w 0x26e638c88bc9267 0x4642218933112e 0x22cc231850d022a 0xe4430a80f71afa)))) (q (q (q (w 0x291c2b488bb0fa2 0x12a464588b29267 0x22ec451889708c2 0x46423189b88953) (w 0x12a415c811d022a 0xa1c03789331016 0x21e43e880570722 0x98c63589b88573)) (q (w 0x3dc23188cb00ce 0x12a63e883910c2a 0x24ce07880f91065 0xe4408e847712be) (w 0x18ec19d89189373 0x197441e88bd1902 0x26e446580670dc6 0x1b4415c84a91016))) (q (q (w 0x228c02b839100de 0xc5c3cd42b98116 0x45408c88330152 0xe4402d8061070e) (w 0x20ca18bc27b0fa2 0x38407c8367112a 0x4644f381d502c2 0x21e41c88387022a)) (q (w 0x1f444e8831704f6 0x15c037808b0572 0x22e5ae8b9280af 0x81c39b82f90151) (w 0x3540ac874903f6 0x145c28d859301fe 0x4ac0c180f703ea 0x22fc45787d700de))))) (q (q (q (q (w 0x147206ac05706d2 0x1c8c2c981fb8372 0x106420a8c8f063e 0x286c06a881103d6) (w 0x14ec64588b908aa 0x18ac457889d08c2 0x15c43f88bf1186 0x3dc57c8b8881ab)) (q (w 0x22bc46182831086 0x4741b4882b117e 0xe2c15d8cea8573 0x1c8c1e3886d0762) (w 0x323c192831f0782 0x20440f58419082a 0x47429389a10572 0x22bc46182831086))) (q (q (w 0xa0e1b4882b117e 0xd9c1a9835517d1 0x91c49782b986be 0x15c461812b0306) (w 0x15cc2c98b50862f 0xc7c63387910e46 0x106420a8c8f181e 0xc5e18b881103d6)) (q (w 0x22fc45780d508ca 0xd7a06ac05710fe 0x146c06580231b1a 0x15a40fa8a451326) (w 0x4ac0c180f70a1a 0x28cc457862b00de 0x7d62218057117e 0x319c39185bb03f5)))) (q (q (q (w 0x106420a8c8f063e 0x137c0fa881103d6 0x115450d846d08de 0x21fc45f862b115e) (w 0x354020831700ae 0x230c1418aef1172 0x22fc41588af00de 0x1cf206ac05710fe)) (q (w 0x111c0fac35306aa 0x91c630835f06ce 0x60c095889d0c66 0x8c23941fb80ae) (w 0x17ec141c35306aa 0x31841af83670bfa 0x11943188317848e 0x14ec64441fb83f6))) (q (q (w 0x4744d6889d0a4e 0x15d463343c783d6 0x2bbc4cd446d991e 0xf1e45f81eb078e) (w 0x3541e381fb1021 0x15c415887f00de 0x7ee112873c81ab 0xd7c30783c78042)) (q (w 0x1ae435a84ff06c2 0x115417580ff0a36 0x2312175c12b0c52 0x19c1318c6b0e32) (w 0x2bbc23182eb113a 0x1f5c46186151172 0x3dc0c188bf0722 0x1f5c6a788c484c7))))))) (q (q (q (q (q (q (w 0x94468142eb8722 0xbac02d87b31476 0x45408c8c7d1086 0xe44131827b10c6) (w 0x15c43f806f01aa 0xf04665838284c7 0x118464588b9082a 0x230c0f58391113a)) (q (w 0x11dc4af8a5e85d7 0x12a61c8811d1916 0x284c242457380ce 0x584635821f0186) (w 0x256a2ddc0670722 0x3e41b387b3046e 0xc6c2dd80e101e2 0x19c2b984630832))) (q (q (w 0x22fc0f5839105d6 0x1bc06a82631022 0x279a037c05710fe 0x20440f5806f04f6) (w 0xe4443f88bf04c6 0x183202bc05701aa 0x186a037c6bb0dda 0x2c1206ac66d04ba)) (q (w 0x12d42ff42638166 0x15ce08b898c85d7 0x2e5a2ddc0f51625 0x114230ac4b50ab6) (w 0x29d440c46ed8062 0x77c57b4719908e 0x1e4607785728e93 0x323e8c26715c1)))) (q (q (q (w 0x339c00a486382e6 0xf3c144489582e2 0x232e0e4817c8513 0xd7c1b38c650bf9) (w 0x318437186571836 0x21343688631048e 0x38447249198512 0x291c6b98bac92b7)) (q (w 0x20544c6c6d1079e 0x28c248cc0571232 0x1c9a4cdc3771486 0x19cc26287b109c2) (w 0xea446583ae898b 0x1e4411a880089c3 0x15c48c87189197 0x24664d4888a8e33))) (q (q (w 0x30fa4d6c4430bfd 0x14be297862d08aa 0x214a4dcc0f11495 0x21e441280570512) (w 0x8f41af42898e32 0xcac68647199322 0x94c128881a93a3 0x27e612982aa93cf)) (q (w 0x9ba507c0b70b8d 0x188c5004a13844a 0x290602d815c9403 0x1ec129893505ed) (w 0x12bc16980709487 0x5a40c6818f01d6 0x1cdc398874f0e5e 0x171c63380b7014e))))) (q (q (q (q (w 0x1c8c62f80a680e3 0x32c1e340a78e66 0x30a45de88ef141a 0x6361e7834f06c2) (w 0x15ac4768b431345 0x291c2c88b370ae2 0x63e42688510da2 0x6362a3812b031a)) (q (w 0xedc40d803105ed 0x20b44b8833b13ce 0x15cc32a8c7d10ae 0x3dc422850d1346) (w 0x291c3fd8c9f0ad2 0xa244c6884d1646 0x63a0c6c057031a 0x63602b818d131a))) (q (q (w 0x147428b83711735 0x19220c7c62908aa 0xeec2e242d38c5e 0x18bc16984c51252) (w 0x185a1ddc8730886 0x19b443d887d0c6e 0x16446908cc1031e 0x154c43b887108be)) (q (w 0x24621e3c52d0a8e 0x2212257c8770da2 0x1c5c1d583a902e6 0x324c41888cb076e) (w 0x15ce59187ff0c5e 0x2de230bc8ff1061 0x19c4658253089a 0x15cc438861703d2)))) (q (q (q (w 0x12bc1e083d910b6 0xf1c4ad834f10ee 0x21c40c783ba83d3 0x1b442c88d1b11da) (w 0xeee2988d2107c2 0x34dc1db8bbf087d 0x14341dd844d0c2e 0x15a42b8856b10b6)) (q (w 0x348464c83c107b2 0x16442988b230ffe 0x4ac4ad83c703d2 0x1b441a787c510e6) (w 0x15c0c688470512 0xbf40598b10831b 0x104c20a8a0d0042 0x30a4085810d06c2))) (q (q (w 0xf3c2a388b31116 0x9d415541e9869e 0x181c37943bb84a2 0xd3c1e786bb1852) (w 0x1bcc12e856c878f 0x1e9a257c3cf1852 0x222c5188cad0a26 0x228c36883cf078e)) (q (w 0xf3c4cd84ae878f 0xf1c45d834f0da2 0x15c429828903d2 0x29c20c6c18d10f2) (w 0x8b20f4c419191e 0x10544a880b305fa 0x1a64399422d8826 0x22fa144c23d0e36)))))) (q (q (q (q (q (w 0x1340e743c791de 0x10445078732809b 0x73e3bb8c130796 0xb5616a865f1825) (w 0x8444580cb0459 0x31740388418845b 0x304a257c81103d6 0x15b65e48c391a8e)) (q (w 0x8b436a865b039d 0x283437286e9192a 0x73e1a783611792 0x3dc0ac80ff1115) (w 0x15ce20a881103aa 0x2272303c0c90f65 0x16c22a82ab0c76 0x97413787b30a36))) (q (q (w 0x23141bc82350b3e 0x344065886d04c6 0x1d8c3ab879f0192 0x1cf41e583c30636) (w 0x8b44218c130eee 0x325411b824f047e 0xd845e48a0d11fe 0x20ac1a788af0256)) (q (w 0xf1c2b946179022 0x2a403a8036878f 0x46c07c8253089a 0xaec53785270f66) (w 0xeac1d48abf1342 0x1f5c1e083c310da 0x227403383c700ce 0x14b4577853b1086)))) (q (q (q (w 0xd3c45781cf11fe 0x73e45f8a751056 0x5cc3d982c719bd 0x21b41d583a90f22) (w 0x113420a83c10786 0x16fc286889d0896 0x3dc2968aef0a76 0x15c42b588110c2e)) (q (w 0x29d40e785690aea 0xedc25741cf917e 0x1b541e582d51086 0x1ba4116886d0da6) (w 0x2f2450689610dca 0xb561a788af06c2 0x1ba464a8c1d1909 0xedc4088a45141a))) (q (q (w 0x19c1e383c310da 0x29d447f882b1086 0xb54296853b113a 0x73c1a788bf115e) (w 0x21b41db884285ab 0x8b41e583c30ada 0x22bc1b08bc9141a 0x15c42b58811069e)) (q (w 0x22fc0e782d50aea 0x63443f805710b2 0x63625882ea80af 0x73e36d858f0de9) (w 0xb56057801f1801 0x15638d872b00a9 0xbae3ce83411615 0x351a1e3cc410279))))) (q (q (q (q (w 0x19b435044af9872 0x15ce182860c8adb 0x1c9c59a8793184d 0x330c47582a68c2f) (w 0x1cae18882308d33 0xa62397c6570dc1 0x149a3a7c04f0c66 0x89458d47918242)) (q (w 0x5c467f80de8f27 0x1e9e0f687328f3f 0x582257c31d095d 0x2ae443a8061042a) (w 0x254606d83b09197 0x26aa498c63b1261 0x24c446049718caa 0x263603081609263))) (q (q (w 0x18ec4758ca10151 0x47c0b580de9337 0x266c13b82a8823f 0x1aaa0b5c63b11d6) (w 0x1aae5ca84150366 0x266e2be85851129 0x68a14bc04f052d 0x9ba4cdc1711336)) (q (w 0x62115c39f0456 0x68c0d4817100f6 0x279e0ed8b7c9343 0xcba0fbc1b303ed) (w 0x345994a0f82da 0x76c3d34a5f802a 0x1aae35586f483b7 0x1e223d3c2351341)))) (q (q (q (w 0x2ecc1bb478993a2 0x79e0f384189343 0x29be01d81230151 0xa9a538c35506c1) (w 0x13043764a8780c2 0x222e0b2888a8ddb 0x225255cc21319e9 0x1b2c5024895876e)) (q (w 0x50e0328142940b 0x25ba356c0f30d59 0x59450e496f8e16 0x2b4e0088d8a943b) (w 0x30ea3e8c6270fa1 0xedc4cd4aef800e 0x2bde11a8cec9337 0x1e9a1bdccb706f5))) (q (q (w 0x1b2c29747a7876e 0x1a6665b86988a5f 0x1312465c3911195 0x26417044c589a6) (w 0x24660b2891885c3 0x1c230bcb830c2d 0x1b343e8407185fe 0x2be636b8d2a8fa3)) (q (w 0xb8230ac4d10c29 0x92c14442e1892e 0x104c05981f68513 0x26741bb41f7882a) (w 0x2c6a0dac1b7036a 0x8ae1ab86dd0456 0x2c0e3648bb9140d 0xe2a582c1710f6d)))))))) (q (q (q (q (q (q (q (w 0x196c2fc4b0b84f6 0x19cc3ae87b09623 0x1bcc183864b0456 0x8ae1ab8b1b133e) (w 0x2252323c4b50c8d 0x2c5e2c38b138afe 0x3ec3f2479f8f3e 0x342c6ac4b3381e6)) (q (w 0x316259ac3b71556 0xd7a59bc35f0886 0x3e46994b438d72 0x2de607c801896a3) (w 0x2382026c0470099 0xd421f4b7d847a 0x79e19281e69713 0x9f25b5c0f916d5))) (q (q (w 0x3560848b0301aa 0x2c0e275866316e1 0x2dc62ad84fd0a2d 0x281a5c7c4fd0a31) (w 0x1bb42864b93985a 0x1b744d48996972b 0x2e6e07980189353 0x2ee607980fb1065)) (q (w 0x6a25e2c6630d4d 0x38c56c4bcd81f6 0x2e4a56ccc051a02 0x2b644f34b938212) (w 0x2f9612e827c97b7 0x2fa632f86590f15 0x2fa25f7c4b50f0d 0x156c5cf4bf18ad6)))) (q (q (q (w 0x2e7e4d18a47096a 0x1eda608c23706cd 0x309e41f8235112a 0x24825eac59117a9) (w 0x9a450545338a66 0x24861ba837704d6 0x27c2505c2471745 0x166e5aa87770b36)) (q (w 0x2e8e00780070fc9 0x268a614c63b0d49 0x1c6438f4c2d8bea 0x15b62b686f08e33) (w 0x2a8261ac2350f6d 0x30ee00c80071b12 0x30fe66480811129 0x31a0bcc179100d))) (q (q (w 0x1b445aa4c5980ca 0x317e5cb85fc96ab 0x292564cac90831 0x196c37440a5856e) (w 0x319632882c8856f 0x269657389a51255 0x24aa347c68f0e29 0x7c45b0492b8aca)) (q (w 0x32164758c5898d3 0x1c0c38085ab1575 0x227c4944abb8e12 0x2d960d88b649933) (w 0x1c1a650c1bd02a5 0xd045e24cab8cfa 0x15942d94bc589da 0xc443444cc98396))))) (q (q (q (q (w 0x1c2442b46518ca2 0xffc1c14ccb90a6 0x1c8c56c88d899a7 0x1f4c3ce883e99bb) (w 0x1c245614ce190d2 0x339e2d787029587 0x2e4a675c0650901 0x239442b4b938d9e)) (q (w 0xd3c1a8884499db 0x33fe472885299eb 0x276a55dc4071575 0xbf420949db89e6) (w 0x2c3e5878aba9a07 0x343602c8253006d 0x149a688c2e105d5 0x24440544d138b5a))) (q (q (w 0x69c05c81a29223 0x315e1278c569a57 0x34ce506824b1801 0x34ca69bc5431761) (w 0x1892699ca0d047a 0x3522312c65d049a 0x23826a0cb6f1156 0x1c626a3c6d50ae2)) (q (w 0x1b926b1c36101c6 0x301435987850ad6 0x26446b14d6986be 0x1e1436a8c1a9ac7) (w 0x161c2bf8ca49ad7 0x35c626186669adf 0x23922f6c27b0bd9 0x17c50f4d7381ce)))) (q (q (q (w 0x2b7e2a18ade943f 0x1d1c2ad87a10b3d 0x4bc08882630b8e 0xce45fa4111816e) (w 0x287a097c2210136 0x287e129874780f6 0x1e7a5fac57f19f5 0x5cc0d1479f876e)) (q (w 0x6a442480a899f7 0x1c22785871a1a 0xedc129807b13a2 0xc8c3b188f09aeb) (w 0x2df26bbc1f10832 0x35a407480e30ad6 0x6f45b2849d0b86 0x3a44794b7d83e2))) (q (q (w 0x2df439189c31ac6 0xc8c18e88f11872 0x270e29f81f10832 0x2e644a78ac317a1) (w 0x10524a7c5a71a6e 0x160c4074985930a 0x26140ea81e315be 0xc742094985929e)) (q (w 0x167428c4ac38796 0x14622cec6b10daa 0x1b8c5f484fd0ab6 0x1c9c3d1859d0dca) (w 0xf3446c459d8e6e 0x106420a80af0796 0xf346994737827a 0x1064191831d082a)))))) (q (q (q (q (q (w 0x133c268851c95bf 0x92c602459d8b3a 0x7b439b4b7d9ac6 0xf2c1e682251802) (w 0x3a41898379141a 0xd3c084853906c2 0x31f441b882d1076 0x1f324c2c9851512)) (q (w 0x34435d4a899a56 0x1d8c590826297a3 0x20dc4788b6f0782 0x352445e4b21907a) (w 0x22f26b1c4191156 0x228c56f4d698a7e 0x2b7c5b0876295bf 0x34ca56fc4190646))) (q (q (w 0x2b7c0f681f11146 0x279a56fcac3079a 0x1054699c8a316fa 0x2b7c6bdcac311e2) (w 0x112c2434adf9642 0x2a4652806509da 0x19e434085ad0b62 0x2bec1e087010e06)) (q (w 0x4cc4454d7d8c76 0x29fc6be8133882a 0x4ac56f852d0a7e 0x35046998d6295bf) (w 0x35a45908d7b0796 0x32fa56fc98515be 0x4242ce41ed83da 0x2d846bb459d9166)))) (q (q (q (w 0xf345bb4b2183e2 0x7b4590859c96ef 0x4ac4648b771586 0x7c439b41ed8d86) (w 0x20dc41d883d0212 0x7b609588c903da 0x16764c286eb15be 0x213441689c310a5)) (q (w 0x16764c286eb0b3a 0x232628f8cab08c1 0x21024c2c4b10bf1 0x15144644ac38e12) (w 0x98c2c585270a56 0x1cdc1e0876301fe 0x7c429f841911e2 0x20dc5618715107a))) (q (q (w 0x1c562ce840f1922 0x32443758ac303d9 0x332a0f6c59d0e2a 0x20b442686eb1386) (w 0x2a6a0f6c59d03da 0xee40cf41b18362 0x95612a8033005e 0x1b0422a86290c1d)) (q (w 0x85461e80568b3b 0x23260dd888a8e2b 0x104c17d82cf11b1 0x1b5c371839f035a) (w 0x2b0e29f87f0859f 0x20a256fc6230f6d 0x19744e643218642 0x1d82121c6310486))))) (q (q (q (q (w 0x18dc51347618076 0x7b614381ec9643 0x1af427a87830bc9 0x1b4c0de87749957) (w 0x2fcc2e38b61095a 0xbfc60e86e90dca 0x7c429f857516de 0x12b436989288eeb)) (q (w 0x2d842e386e90dca 0x7c429f85c3037a 0x26c631b89b097e7 0xeaa569c27315a5) (w 0x1e7a173c3b105ce 0x30e460d4cbf81e6 0x3ec07988009997 0x145c08689869a67))) (q (q (w 0x128c3344d418a32 0xc0c3794d63892e 0xea2181c3db073e 0x339468a42c7858e) (w 0x28dc20343db94ba 0x17cc5e84a378706 0x93c11f873d14bb 0x239c4798a250dc6)) (q (w 0x2f460b283510dae 0x331c3718a5d0e3d 0x23ec15d819694bb 0xcb417a4197876e) (w 0x15c43c24ce58582 0x30e46bbc6e91ad3 0xe840db86f49873 0x342c46a41b787ba)))) (q (q (q (w 0x35ee1f58ce887bb 0x104a6bec5910a39 0x1af451886f3173e 0x8d43ee4b9f8da2) (w 0x361e1e48b9e9b03 0x1c026c4c4f30d49 0x1cba328c3a90ca2 0xd043ce472f8da6)) (q (w 0x2cbc442866105ea 0xb345214d8b8f8a 0x2f6469c851c9487 0x30ba69cc1091726) (w 0x14943e883790612 0x18b414b452584ce 0x18b6473885a852f 0x257611b824d12b9))) (q (q (w 0x338a28fc51f08bd 0x7bc09e4c2f81ce 0x162c6184ce38096 0x26a61ec89a89b1b) (w 0x254a145c28b1425 0x112c6124a1384ba 0x33d41af4c25889a 0x32c1128b2a9b23)) (q (w 0x265c58d899f0de6 0x2c6e181802107b2 0x192c11380cd0569 0x844cf83a10de6) (w 0x331458840cd8606 0xad627f84fd176e 0x10ea325c6bb088e 0x22940af81190f02))))))) (q (q (q (q (q (q (w 0x84c3c7406d80da 0x11ba588c43d086a 0x1ccc26f871b008e 0x14a2023ca1b1252) (w 0x15944fd4117822e 0x26f42d6805693f7 0x12a24dec1650a46 0x321a254c0670a8e)) (q (w 0x1ba437286d3183a 0x2cae2ae86ba9437 0x1b8c25a87870be6 0xd440b28961192a) (w 0x132c3ce4c878dae 0x20c2265c3b71072 0x364e63d865d076e 0x68c03d81711001))) (q (q (w 0x2f1a6cac2350352 0x223c02080290d52 0x1ec1ca819f02da 0x2c4c44288011316) (w 0x160c02b85870afe 0x18c40b282871b2a 0x33a22ddc2350b76 0x82c6aa80570802)) (q (w 0x20c46c987c50b76 0x91c0b2862d18fa 0x362c58188788b77 0x26442218847198e) (w 0x21f41af8a0b14ea 0x31f441888730dbe 0x1aa612386311b26 0x21e42a18b1f04e1)))) (q (q (q (w 0x143414a813d05fa 0x1d5c027874f0ad6 0x1c6c63a8b970886 0x2da42fd89ab0bfe) (w 0x325c439818d0d52 0x1ec0d381730036 0x18c46c98c7d1062 0x13b4170418d848e)) (q (w 0x235c15d88850152 0x21f4197888705ee 0x5cc03d87c50caa 0x1434296818c84e3) (w 0x17fc35784430dc2 0x69c0df82710bf6 0x31f4418828700f6 0x75431882471b26))) (q (q (w 0x9c60b88a88831b 0x364c3e2818d1002 0x91c63e8831046a 0x274c0608994831b) (w 0x161c2bf8885075a 0x6342b4819b032a 0x91c6998d930f8a 0x18c463e8831046a)) (q (w 0xbd4507887c831b 0x274c03d8655033e 0x15fc3cf88851002 0x36542b485830b0e) (w 0x16ec3f18d33031a 0x18b44188d93046a 0x91c31887c518fa 0x66e0718a70831b))))) (q (q (q (q (w 0x11a2ddc6450d75 0x28f41bc83090216 0x164c35b85f10bde 0x14bc2ce8a330c22) (w 0x18cc360826708aa 0x1cec1338d08808f 0x171c05b82988a5f 0x34e2024c1ef0092)) (q (w 0x17c635f862908aa 0x29a2ffc0af0831 0x184607381e31592 0x18b66638c571805) (w 0x1aa60cd86458da2 0x315c602473b914e 0x1bc433987ab0f3f 0x325432d87870ab6))) (q (q (w 0x1cec36889a3148e 0x66c0b288a70c22 0x132a39dc3d107a6 0x264c40680e10ad2) (w 0xd7c640836710d2 0x215432e883f16ea 0x1f4c1238a0d18f6 0x323c3c24887914e)) (q (w 0x22ec2ba86e90cb6 0x307464a88a7110e 0x1b945f886e2932b 0x2efc6858be2941f) (w 0x8d41db83ff1556 0x2a2607987b6947b 0x2c0e1db81970349 0x278c45d80571585)))) (q (q (q (w 0x2c4e03d8bcc9587 0x34c2af81870c8d 0x6b420a86e30dca 0xd5c36183770742) (w 0x229c069c6d70786 0x356c3468702830f 0x19843318bff0b5a 0x15d465486e88c8f)) (q (w 0xf2c0558901101a 0x118442a80a9079a 0x344c291811d0236 0x156445387d30a8e) (w 0xf046ad86810b5a 0x35e46a6468d9182 0x353258fc391022a 0x2a1e1c88273150e))) (q (q (w 0x23ba5e6caef0f6d 0x2b5429547758eea 0x2f8e65588c095ab 0x24fa5f8c965107d) (w 0x300e21e843707e6 0x21a2654c3350869 0xfbc4614cab944a 0x33a636b86d110d2)) (q (w 0x233a4b1c83f12c6 0x41409c8b650366 0x342659188c28367 0x137434d8a7b0b89) (w 0x1a7c35187050b16 0x1a6e21c88fb0d02 0x1b8253dc029018d 0x2ffa689c6d50ad6)))))) (q (q (q (q (q (w 0x34ce17b86630cc2 0x1f4c5fa8a91065e 0x342a69cc3b701ee 0x1dc0408c271142) (w 0x20fc1db87d300f6 0x309c4828d38984f 0x21a41a78c91107e 0x2fd46994d5b830e)) (q (w 0xa2441f8c27076e 0xc6c11b80e101c6 0x2dbc1af83610796 0x229c6ad87f111e2) (w 0x61c4348bc9069e 0x317460e80708513 0x13a42c440718aea 0xbcc04184870a1a))) (q (q (w 0x19c05582ab0f8e 0x265441388d90c76 0x1fc418d85b9114e 0x2264296880d0eea) (w 0x27fc482883f0a76 0xda441f86470d1a 0xf043ba87f1069e 0x1c429888b50796)) (q (w 0x229c0c3880d03d6 0x1c44fe8d4880e3 0x20344fa81eb11de 0x230c5e488a70512) (w 0x5944538b3c80e3 0x16fc4c9407180e2 0x3382041c9fd1206 0x14ec44c890117a2)))) (q (q (q (w 0x13e44138083107e 0x1c442a853f0fe2 0x2032041c531116a 0x209c0418289932a) (w 0x215429f87f109f2 0x20e29888b500e2 0x3c4293892b07b5 0x16fe08e84f90a8e)) (q (w 0x1fc409f8b6505a9 0x7ac47782ff0b7e 0xd9c453880d13ea 0x23cc434836106a6) (w 0x7c53242d581c2 0x105420c81b9015e 0xd9c0f88139027e 0x8ca2dfc36106a6))) (q (q (w 0x4744f083db0332 0x23cc43483ff05aa 0x229c07085bf0fe2 0x7a45f381528333) (w 0x1edc5438827181e 0xc6c17f80f901e2 0x20344fa81eb11de 0x1fc40cc88b501ee)) (q (w 0xd9c35c82370b7e 0x229c070836111e6 0x20c038885502ca 0x22d45f3890682a7) (w 0xe746a684f90156 0x11b4413419990aa 0x7ac04180710332 0x32ac4fa88ef05fe))))) (q (q (q (q (w 0x4ac5e84199901a 0x309c69c42d590d2 0xf6e11b824d107e 0x15a44278c7d107d) (w 0xf6c1af87d31326 0x1c442a819905aa 0x34443db415382a6 0x2641b9866309da)) (q (w 0x32fc51e8235076e 0x1f4c41f8ce1184e 0x16e445389c3073a 0x1fc44618855081e) (w 0x144c30a86ba8333 0x98c057813d0222 0x270c4b086e319ba 0x21a41a88b5f0dae))) (q (q (w 0xf0417f880d0332 0x105420c80e701d2 0x1fc40f8819b0b7e 0x229c461808302a6) (w 0x23c2038c07102ca 0x59402b87f10e76 0x16e420786eb1586 0x303c045407180e2)) (q (w 0x21ec3858d088107 0x220c34d408b80e2 0x21a432a870b076a 0x258437488c319d2) (w 0x21ec3e98a470dca 0x2df4665411180e2 0xaec0c982f482a7 0x5520ccc8fb032e)))) (q (q (q (w 0x2fc216ac3b507d2 0x22940aac1550772 0x2b8c46187d300c2 0x21ec1c683450412) (w 0x55446143db80e2 0xd141c6820915c6 0x3612236c07110f6 0x22941bf8ab915de)) (q (w 0x25144ba82af08da 0xe341a287d307b6 0x2f321edc07110f6 0x162c08e8ccf12be) (w 0xfc44be86f5116a 0x5541c681650782 0x1b741ed863b08c2 0xb5457188691186))) (q (q (w 0x21ec1c683450412 0x119c324415580e2 0x233424e8d7d13e2 0x1eb40ec81b90b8a) (w 0x59c4be88ed1a36 0x22d451286d10b22 0xda40b288a709f2 0x14ec0aa880d00e2)) (q (w 0x35320aac8990c5e 0x9620b3c70b138a 0x31b20ecc2e9005e 0x76452880a90aa6) (w 0x25d44a28c3d0866 0xd14033863b0562 0x1f4c038887b071a 0x21ec0b388c302aa))))))))) (q (q (q (q (q (q (q (q (w 0x2cb4379415580e2 0x229c1cf8303036e 0x229405583c102ca 0x21a436e83510fa6) (w 0x5541fa88c307d2 0x276a0aac07110f6 0x26c31d86a50d16 0x312c3f841b789e6)) (q (w 0x286441f41d982aa 0x1f4c034892710d2 0x320c3f84259871a 0x18bc4e642d582aa) (w 0x21ec12c81d885d3 0xee441f41d980e2 0xb541af880d049a 0x10f41f4886906a2))) (q (q (w 0xe341a281d90876 0x18b20ecc07110f6 0x1aa446142598336 0x5543f881d90e16) (w 0x556038887b114e 0x198c330857f17fd 0x68a0ecca431626 0x5c407982d5962e)) (q (w 0x76611a81d90f6e 0x198c330817317fd 0x1f4c0ec8199032e 0x8aa0ecc87b068a) (w 0x764406430387b2 0xc0c434808b0766 0x230c36888ff107e 0x1c443d81650e16)))) (q (q (q (w 0x55442a834f050e 0x21a41d98b108117 0x23fc1c9883f144a 0xd143e98c830fe2) (w 0x22c1a7807110f6 0x258a0ecc15510aa 0x824623843b0772 0x1c443d83450726)) (q (w 0x22e0ec880d0116 0x331c64a8d470221 0x93c11f80e30e3e 0x1fc429f835f06c2) (w 0x229c0ec880d0116 0x22e0aa8855069e 0x2152088c8931631 0x320c3f8838f14ea))) (q (q (w 0x22c413807110f6 0xfbc21a880d02ab 0x2034684807110f6 0xe140738d2283b3) (w 0x10dc61e81c10fe2 0xfb419a808b104e 0x1c443d87d30f02 0x55640681d902aa)) (q (w 0x22c41382470dcd 0xecc41f865d0aea 0x1c443d880d02aa 0x24043c78baa82ab) (w 0x90c41341d98412 0xd243c743038116 0x764181883e87b7 0x1c443d81550fa6))))) (q (q (q (q (w 0x10e41f4839883b3 0xed41a4820d087a 0x10dc12d83988607 0x1e3c054816d11f6) (w 0x1f4c04581d90606 0x1c443d8155076a 0x18c46498ce088db 0x22c1cc808b104e)) (q (w 0x10d430ac155073a 0x1e3c1da846d066a 0x22c0aa81d90606 0x766038887b0fa6) (w 0xc0e21b83db0879 0x83447d878f1951 0x1852181c3b50606 0x5541818209041a))) (q (q (w 0xf6e3e9807110f6 0x554181808b0731 0x1c443d83e90fa6 0x162c2a3852688db) (w 0x348451880ff116a 0xfa442a846d1116 0x220446181650782 0x21ec3e9815507b6)) (q (w 0x2454649446d80e2 0x2eac41f808b03b2 0xf6c038887b08da 0x23d4413415582aa) (w 0x55443483510116 0x1e3c6bd891082ab 0xa454641d98772 0xbac3ce802984ae)))) (q (q (q (w 0xd3c2fd88550caa 0x209c12387d30d6e 0xa448443db846a 0x21a411a87d303b2) (w 0x203463e883f11ce 0x21ec12388a71902 0xa6045882700e2 0x15a40b981970345)) (q (w 0x198433186e117fe 0xd8c07080290caa 0x230c36887d307b6 0x31f441f83b90e16) (w 0x21a44538c81101a 0x21ec0aa863111ce 0x22c413824700e2 0x1fc42a388b48053))) (q (q (w 0x27c464b850d0b22 0x17ac662856901c2 0x1b8454c8443088a 0x2ff45b485fb1a26) (w 0x59438588c30da2 0x229c01488990c62 0x5540458827048e 0x2c12014c07110f6)) (q (w 0x55611a81a31626 0x1edc5ff807b19c9 0x1f4c58b85870afe 0x5521edc2350772) (w 0x6641ed8b131512 0x21a411a80290caa 0x203419f83b911ce 0x91c63e8c81107e)))))) (q (q (q (q (q (w 0x1c443d808b104e 0x30d2014c8a70fa6 0x30d2038c0fb01e6 0x1e3a045c0ef01ea) (w 0x3d621e8437067a 0x29621edc191032d 0x315c3c2446d8a9a 0x19c1c982b08bd7)) (q (w 0x30f40a489468c2b 0x5561db81548c5b 0x2302323c0611a99 0xfa41d440298052) (w 0x140c28581608c93 0x33636e80cc8a17 0x2c6a345cc3d1151 0x251c61e468d8dba))) (q (q (w 0x11b6033811d08da 0x1a6e55d820f161d 0x39c354cc8711cd 0xd443f888a706c2) (w 0x9c43db46e78052 0x8d41db81551542 0x22ec3e9858300e2 0x15bc52240718052)) (q (w 0xd4c12788e10e77 0x196c0cd836106ce 0x2034441c0e70cae 0x197441f833b00e2) (w 0x1fc445386e30caa 0x1c646086e710d2 0x8dc1db878902a9 0xd7c2c18c27107e)))) (q (q (q (w 0x384073880d11fe 0x1acc36888c306c2 0x22ec3f887d300e2 0x1c637388690052) (w 0x1c40aac887104d 0x1842038c0291176 0x27bc17f86b91942 0x59429c891f06c2)) (q (w 0x2e7c461461181ce 0xf0401488bb053e 0x291407088ca853f 0x1b9e03880291176) (w 0x15dc6408c950bd5 0x31742a886e7183a 0x22ec4538289104e 0xa2640680710052))) (q (q (w 0x286c11f857711c1 0x239450680eb01ca 0x229c373cc95183a 0x203414488550f13) (w 0x1e263c4880c8513 0x1b4414f855117c5 0xff446188210152 0x1e2442a83ff07f6)) (q (w 0x22ec3e982890782 0x6a2144c0710052 0x266c3db807b0b06 0x82c1db808b046a) (w 0xa2401488bb00e2 0x22ea045cc7d107e 0x24c2144c02902aa 0x61c42a84a908c6))))) (q (q (q (q (w 0x22c434828900ce 0x1c401488bb0aa2 0x8fc2f9864a8513 0x13e432b88b511ce) (w 0x61c31788550dc6 0xd440388165114e 0x226404588690dae 0xa445d81550512)) (q (w 0xa42a888ba8117 0x8ac461415580e2 0xf04452889310aa 0x1f4c14383930876) (w 0x22c43d821702ca 0x61e01488bb00e2 0xd1421d8ce90dc9 0xcfc540422b8726))) (q (q (w 0x240c4618869107e 0x15a44c98a4712c2 0x21ec10b88c10e1e 0xa445d80710116) (w 0xa2411588268513 0x1c3c03882170ad2 0x21ec01488bb1182 0x61c434422b8116)) (q (w 0xd1421d8ce90f1e 0x26ec27a87d30726 0x85c387822b02aa 0xa445d808b10f6) (w 0x282a0c3c8c100e2 0x24540aa850d0886 0x85c387822b12f2 0xa445d808b10f6)))) (q (q (q (w 0x61c41388c100e2 0x21541c7806c8513 0xa2407080f911ca 0x26ec4bc84f5030e) (w 0x1f4c460870f0456 0x1c4045887b042e 0xa60aa80291176 0x27e2036c0db13f5)) (q (w 0x40406c405980b2 0x1dac38f874b01c6 0x34543e083e50eda 0x44003800f0f66) (w 0x2843e1803b007a 0x25b2038c09f012e 0x22e01c803b0aa2 0x36600889ef1745))) (q (q (w 0x60c5238bef1345 0x1bd42cb897d0f96 0x1b4435e86f30cde 0x34543eb838b0782) (w 0x1ed45cf803b007a 0x20043e783c101b2 0x3c003838b07d2 0xf468a87d70022)) (q (w 0x27ac35540d98076 0x15c1c885b90f7a 0x1f2c36880d90256 0x200435e83c1070e) (w 0x3c003838b07d2 0xf468a87d70022 0xf0435e8ad50076 0x1f0c68a87d70716))))))) (q (q (q (q (q (q (w 0x25c01f803d0076 0x3663e080a1013e 0x6b45ae81e90f69 0x3840ac81d50416) (w 0x1c01d800f06c2 0xd4401c87cb0022 0x22a06dc5510dae 0x1ef41c883810782)) (q (w 0xf43e0803b01b6 0x3442dd408b81b2 0x303c0418b5d1252 0x6b41b081650f96) (w 0xb941c0408386a2 0x20c3de8391054e 0x1b9411b84b50ad6 0x22c41988e70dc6))) (q (q (w 0xe40088007001e 0x1f0401d80d90dae 0x16e46434083807a 0x22e06c8cef0f96) (w 0x20cc47883c11569 0x1c3e088e70116 0x3640088ba3001e 0x24943da40838106)) (q (w 0x291c07080e70ad2 0xe3c3eb8ba306c2 0xf04210841b07ea 0xec007838b196e) (w 0x1f0401e8011000e 0x20c3e283510dae 0x2bf43ea408381b2 0x1b9c3da408b8422)))) (q (q (q (w 0xd8407081590416 0x1c01d800f069e 0x20c01c87cb0022 0x14a457940d98a5a) (w 0x1c01d800f01b2 0x366296803f0022 0x20cc29885290f9d 0xec007852d01b2)) (q (w 0x36601f8011000e 0x2edc06dc0cb0a31 0x241c11f8c950e7a 0x840ac81d5093a) (w 0x162c1b0835f01c2 0x20cc01c87cb0076 0x4ac0088007001e 0x3641a78afb0f9e))) (q (q (w 0x1c1a0aac0830d86 0xf0415587030d1e 0xe5420c84150636 0xda401e82091002) (w 0x5540088007001e 0x3840ac81d50ec2 0xd7c11b80390076 0x10c20aac083069e)) (q (w 0x23f42c981690caa 0x1d344838a250aea 0x1ef44818c8f0f2e 0x23341c984270856) (w 0x5543da821f18ba 0x25c3e5835f046e 0x1c0078833013e 0xd3c57d87cf0022))))) (q (q (q (q (w 0x7543b0808301b2 0xe401d80e102b2 0x556041834f06c2 0x1ed407b820902b1) (w 0x5543eb80571646 0x20c36180390076 0x44003800f1066 0x4140ee813882ab)) (q (w 0x20c62b8958820b 0x13fc1bc83050e46 0x16f428c88cf0d72 0x6cc09d8139015a) (w 0x20c36187cb0212 0x1b5c1128a5c82d3 0x20c1a787cb11ce 0x6ce3858702830f))) (q (q (w 0x17e411286571111 0x112c3e4862f18be 0x342c1d482c1094a 0x1e5c0c387c3076e) (w 0x2e5c1bc83c10f6a 0x38c2b8856b11fe 0xd3c18980e701d2 0x1c007850d0886)) (q (w 0x27c04b87cb0022 0x38408485690142 0x36404186c302d2 0x3c4198afb0f9e) (w 0x440aa8ba3000e 0x5a622a80288143 0x13144c3846705a5 0x1ac427e88ed0c12)))) (q (q (q (w 0x14cc2e0851903de 0xc142c88d7d07c2 0xc4c084834f06f2 0x61e04186c301b2) (w 0x7a601f803d0c3d 0x7a410fc67d0fa9 0x2e8c05081870f66 0x1c007883302aa)) (q (w 0x3a45e041e98022 0x164c2c680710457 0x9a418983050a32 0x20c084834f06f2) (w 0x4f400e871e80e3 0xf940f7876d0272 0x170a144c7cb1382 0x13fc14481bd03ba))) (q (q (w 0x9a4617896100e2 0xc140c381e90052 0x20cc1a7831306f2 0x1b0c06c8007001e) (w 0x2e8c04181090142 0x2fca038c01102aa 0x1cca0c3c0830796 0x9f44d0841705fa)) (q (w 0x742c680b1030e 0x4e409e85c30b8e 0x42403881f111a2 0x1c00788330f96) (w 0x36400881551746 0x1c605080830d86 0x1c60388afb0f9d 0x33cc68c86390f79)))))) (q (q (q (q (q (w 0x182433687d3130e 0x1ae4358837911da 0x35f428c83df07c2 0x20c084859117aa) (w 0xf423c40a188ca 0x1c43e98155843e 0x26ac01285f8830f 0x9f60f783c683d3)) (q (w 0x2d940d8801d00a9 0x7400f895880ab 0x3a409d401f8106 0x9f402a8b09003e) (w 0x11940c3826704d2 0x3c41980a10f66 0xc1427f8011000e 0x1ae4503810906f2))) (q (q (w 0x15604186c301b2 0x1c1a0aac15500e1 0xa456f8bd90cda 0x1542c5851102aa) (w 0x42435c8a070782 0x3c41980a10f66 0x1b0c06c8011000e 0x3c56f40558106)) (q (w 0x5563008011000e 0x61e38186910e0d 0xa7e01f80390902 0xa7c22186df0bf1) (w 0x2c42e387d50c76 0xdac48986bb03de 0x119404187cb060a 0x2c63de85e90782)))) (q (q (q (w 0x2c2414481db0bfd 0xd6c1ab8bb30612 0x2c41bc890f06b2 0x1f2c0aa8525003e) (w 0x164c2c580a10f66 0x143c2ab80550a32 0x3645d1810900e2 0x3c41980830d86)) (q (w 0x1c1a00fc011000e 0xf0400f87d3043e 0x14642c580a10f66 0x1c4287855700aa) (w 0x1b0c06c8ba30212 0x1c00788330106 0x20c5d183130022 0x264c503401f8022))) (q (q (w 0x1b5c4e040b18106 0x264c1bc8305182e 0x42436187cb0162 0x16f40f785930106) (w 0x146400f813d03e2 0x155c050810900aa 0x20cc5d180710a1e 0x3c04186c301b2)) (q (w 0x2c2200fc011000e 0x4ec07480e3186e 0xde418281dd03de 0x2e8c04186c306ee) (w 0x44003800f1066 0x4d4472405581b2 0x445d1808300aa 0x15409688e480ab))))) (q (q (q (q (w 0x15604180111746 0x1ba436985710bd5 0x66c3e58d130dc6 0x1f2c36f82588143) (w 0x170c2c5852a8163 0x2c406c803f0076 0x3c419835f0142 0x2e8c00f87cf000e)) (q (w 0x20c1a780550022 0x11bc31b8168803f 0x138c05786210faa 0x1f2c18d87630556) (w 0xa1c041803d0072 0xde422a826e807b 0x3b400180cb1b1e 0x1ccc39187390eb2))) (q (q (w 0xf420c89f503e6 0x8b411b80210796 0x1f2c143836106be 0xd3c2a987c90256) (w 0x151c3e7880111a2 0x20c3618071003e 0x1c007883301b2 0x29d4041403d8022)) (q (w 0x222201ec03d0f7a 0x1ba437286d30f96 0x8460e8c5d0aea 0x20c1a7835f06c2) (w 0x1c0078833047e 0x20c1a7835f0022 0xe4c53a87bc80ab 0x1543da8209111e)))) (q (q (q (w 0x27c01c836101c2 0x44003800f06d2 0xf4041834f003e 0x85c50b8800803f) (w 0x1544070815903aa 0x3c67787b906c2 0xe400880070076 0xf6041834f003e)) (q (w 0x15601c803b12fd 0x7c2dc87cb0d51 0x1c007885d007a 0x6bc20a403d8022) (w 0x1ee42a8893880e3 0x38401c803b01ce 0xee2a880548073 0xc4c16083c11795))) (q (q (w 0x13043e784a5010a 0x27c04b850d15f6 0x68c0b981a90106 0x2e8c1da82110b06) (w 0x3c01c87b50076 0x21600880e1000e 0xc4c1e083b50115 0xf404285430f9e)) (q (w 0xe43da803b1746 0x384003800f0f8a 0x4400f834f06c2 0x23fc3df40398106) (w 0xe6041834f0072 0xee2a880f700a9 0x10e421b83370731 0x20c3e586e6807b)))))))) (q (q (q (q (q (q (w 0x44003800f0f6a 0xf2c4f38736800f 0x66c53a824d18ae 0xec5d183130212) (w 0xe400f87cb0022 0x3641a7835f000e 0x34dc3e740078106 0x1e00f803f000e)) (q (w 0x1f2c0038b3d0fad 0x1e01c80830d86 0xa2007c3ef0e01 0x1804230401191a6) (w 0xe6300863c803f 0xa201dc60108c5 0x1804463403f8cfa 0x20e30e802880ab))) (q (q (w 0xa2042c6190051 0x187c014408b8c36 0x27e3008284812f 0x1f1a050c6010d11) (w 0x18d401440b18c02 0x556300863e81b3 0xa20b4c6390051 0x184c01441dd8c6e)) (q (w 0x96613d8028843f 0xa213dc6770051 0x1a1c01442858d06 0xa7e33f80288513) (w 0xa2169c45d0051 0x9e4014427584ea 0x9fe13f802884f3 0xa2172c9670051)))) (q (q (q (w 0x26cc0144359944e 0xf1e53e802886d7 0xa220bca390051 0x310c014442b952e) (w 0x11764b480288863 0xa2230cc510051 0x245c014446398a6 0x11e656e802888cf)) (q (w 0xa2240ca3b0051 0x336401444a599f2 0x138e43780288983 0xa227ccc0d0051) (w 0x2a4c0144511974e 0x14ce30089e28a4b 0xa22c6cd4f0051 0x358401445018a02))) (q (q (w 0x184e4a480288b77 0x35b2119c6010465 0xeec01446198c02 0x186e4fb80288777) (w 0xa230eccd10051 0x354014461f9616 0x17b62f6802881ab 0xa231aca2f0051)) (q (w 0x26c401446379a5e 0x18f630086508c73 0x6da014cb210051 0xfdc38241b78c02) (w 0x49429446018d02 0xdaa092c4410a86 0x13cc675436b83ba 0x1a6c00c463f8c76))))) (q (q (q (q (w 0xd841a7881b0a12 0x1426003858301c2 0x3f2328cbb115e5 0x132a284c7b30a12) (w 0xf2459282eb17f2 0x20cc3c3855b1462 0x1ed42b4881b0c8a 0x2cf40cd80190f2e)) (q (w 0x325432d8655148e 0x12844d189651106 0x1af424a8773093e 0x194457844cb800e) (w 0x136a328c4410a5a 0x1ba41af822b0daa 0x32540cd89930dca 0x16fc284883289b7))) (q (q (w 0x1426095877301c2 0x1e1c222865b1811 0x1eec3ca86110c5e 0x11044198d370a9e) (w 0x10fc28687b30ee6 0x15a42658509192a 0x32543b98d69000e 0x1a8a2dfc19b0f3e)) (q (w 0x10c437f832f0b96 0x1e545b88455007e 0x34dc2a787090f76 0x1b8c41986550032) (w 0x1e5c2df86d50ad6 0x1ecc284850d18fa 0x15a421f84410996 0x3162218c00702ca)))) (q (q (q (w 0x20e4107833909e2 0x31cc59287a50f3a 0x125424f84a111e6 0x3f44b28797000e) (w 0x1e5409287b301c2 0x2bc457986510a1a 0x15a4218852d0a82 0x496003812b087e)) (q (w 0x496092877309b5 0x170a218c0e716e5 0x211a265c59516b2 0x113c69845099aca) (w 0xaec17080a88b2b 0x22b439282f711ae 0x130c03d816d032a 0x65600383b70972))) (q (q (w 0x258457c855f17d1 0x1a2a170c6d70dc6 0x299c4c582c9061a 0x16fe003838f19a6) (w 0xe34414824118f5 0x195442082c919b6 0x2c4a164c98b14ce 0x23ec52b80190986)) (q (w 0x320c40789a7177e 0x26242df87f314ce 0x1c43e82c9157e 0x1c3f58ae48b7f) (w 0x18442df88bc8c23 0x262c16482df1312 0xecc33242c990fa 0x1ba2164c87d0592)))))) (q (q (q (q (q (w 0x1c3445e85bf8aea 0x92c07287188c23 0x194650688e511fa 0x35c433384bb0bcd) (w 0x22f432682170aa2 0x18442df87f30e02 0x203c1d986551ae6 0xfbc1648857076a)) (q (w 0xe62308c87d10d6 0x241c4074667927e 0xb7c21c81d511f6 0x3c1888665000e) (w 0x21f41f7858b117a 0x199c21c42df8a5a 0x15442e78667886e 0xb2449d81cb05be))) (q (q (w 0xb7e003887d07de 0x24ac0c880f70ccd 0x12fc16f8af50a1a 0x15940e58a570986) (w 0xfbc164893b1546 0xfbc381800710fa 0x64643e83a310fa 0xb7e40786550b7d)) (q (w 0xc2c05482bb0cc9 0x6a22e7c00701f6 0x6416188fb12b6 0x295c26184c70b9e) (w 0xb7c5df8d0b02da 0x1c32788bd07de 0x2a600380a885bf 0x1e72263c0070f1d)))) (q (q (q (w 0x1c3e645cf800e 0x199e00389be8ccb 0xcba33bc0070f01 0x1c43a432f800e) (w 0x19fe00388808cfb 0x2282341c0071125 0x1c2034687800e 0x30600380c0880f)) (q (w 0x22a2344c0071149 0x1c24a468b800e 0xcb6003832c892b 0x2552250c0070941) (w 0x1c24f468f800e 0x10fe003843e893f 0x23aa348c0071159 0x1c47d469b800e))) (q (q (w 0x119e00384668d57 0x250a39bc007124d 0x1c4b74739800e 0x1d3600389768e97) (w 0x1a23b0c007127d 0x1c1b94069800e 0x1dae0038ace86e7 0x30f22c6c0070b19)) (q (w 0x1c4274781800e 0x184e00386128f13 0x5aa175c00705d5 0x1c642416b800e) (w 0x1e760038b108f1f 0x28da3dbc0071711 0x1c6aa47b9800e 0x1efe0038c248f7b))))) (q (w 0x9c20cbc007032d 0x1c6724271800e 0x1c5600387148f83 0x6623e1c0071605) (w 0x1c0884199800e 0xc0e00383028223 0xecc00703b1 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,201762665545732),(3,135),(6,128657491853445),(7,1153061708312879291),(8,72844569857856033065599078),(10,128657491853459),(11,128657491853475),(12,131952268165252),(15,13423403111),(20,1148550409419563110),(28,131957033336935),(29,14362927207),(30,633883637795520631412775714968),(31,140203907735654),(34,396356901530705925),(35,255044967790932804413021413417),(36,257520848017082000808675057681),(38,193140711054053807001964789769),(41,193140408490507962174721302532),(42,16106987623),(43,1144037463540572278),(44,70124191570778093304029317),(46,1044945627757355141),(49,65289410679057909309145233),(52,9445602263284059545757),(53,4056937535863762914958918949142660),(54,122608030015637),(55,2576158204948905274243567503949862),(56,35738288906263),(65,127556637737062),(66,130857454321766),(67,300845505733192607123278528083850012336273),(69,1071984267951915110),(74,1824000733125787664),(75,130855172620390),(78,3732416491514034475475223639154761),(79,819750800901554279),(80,1080995317913337959),(82,6044420522707795552963828151255075),(83,351306061715841040),(84,11678236816),(88,100067035111527),(94,77378373745326614822183049),(96,12819243169),(98,8560230603689764896913),(102,314472435577827226393774432277),(105,42885316042807),(106,574464024742419781414476505113),(108,132506789159014),(109,35666780062882019517046803),(122,633883637721729152617821765766),(130,3579064697305511960596),(136,9445881501854723326096),(137,102815008759955),(139,972895730300821651),(143,824246153520513171),(146,729663412841750553),(147,117658147291287),(148,963870386419851410),(151,304924906046613272717538963788694358786181),(153,400856105125077017),(161,8892303531561723437201),(163,455615133428830169469295992983),(168,1765480330611736622),(169,549492486088007705),(170,128106527785063),(178,119),(179,77077913200375331860848793),(180,128106594902118),(181,72845197051661987108651166),(188,70729687561298432180314140),(195,1148550411030503614),(198,105563652882473),(199,292184982579589072035701579831),(200,77380661375808074367328320),(202,547231461933678811951114969221),(203,7121285480700766822554),(204,584366036150313937223810293917),(205,204819),(214,549474892626935839),(216,396351403905458184),(217,1148550411030372542),(218,4686004453566807531547),(219,633902075795896193522416623719),(227,869297544702009501),(231,572022030372397118),(236,869297544030822544),(237,14462598670296438546457),(238,132506788896870),(240,3246811620502199762961),(243,35736879603729),(244,486445941273673733),(246,9408659227293394673689),(250,229698975769468932),(251,237713202408993703785947955224),(253,11788391926418074075545604),(271,131407277514854),(277,3355648005),(278,292177425723188213143291805717),(280,584378427639960483573290868876),(281,57430913249740347497693287),(282,102815948365981),(289,368681),(298,58336869645596534072623237),(300,100616656707686),(301,869298094726373530),(303,35667112131297494145056841),(305,436900846807425041),(312,66497856896837970941870227),(314,92919941062758),(316,96218610196582),(317,132507192090726),(318,3579091737044815364113),(319,100617059360870),(320,819750800968704162),(321,490931946432913429),(322,140203773485158),(324,140203772993638),(325,10847144907794593128457),(331,3800358068347996520473),(335,132507191599206),(346,2150192939137141111904482820898820),(347,753741),(348,37935567306776),(355,1058450378654703779),(356,77077876505045568314597440),(357,1067455377946534050),(359,23576451838470466994241552),(361,118210990497894),(362,465521978436664079041871118483),(363,6899911046515867852950),(364,1148520721666203798),(367,42374010730800355438169258920359714871),(368,224305607041069),(370,972895730502123622),(371,855786745148686477),(372,7248355364),(373,72846488337257945927811229),(385,9445818439364909662365),(389,66498041368780108037496965),(393,47832917008409),(395,6979911721),(400,1080956273908129837),(406,7121285482900595490973),(407,132503030833310),(421,828762947891437715),(422,8855234388183685071007),(428,1148550411701502054),(434,3959717908),(437,1085476374129746022),(441,72845344643623477803466892),(445,6899911046515465175184),(446,1153061707037991102),(452,7010591510957521100953),(465,1148524020469555370),(477,70124191570778093102628966),(482,224852409786389),(483,77380661380295731948421222),(490,531457195314110505),(491,531457195313979417),(493,58337570657900681810321542),(494,61662227409873643433599123),(514,69823350923290),(515,140200551833744),(516,1153061708313092311),(518,7084410011900531949695),(523,132502896582758),(533,77077913394053206253109350),(534,58337681405925716353327257),(536,436897544312922134),(543,108312768168068),(544,109412279795844),(547,57181181911045),(552,112163609419908),(555,179226167279687),(556,179227241021511),(557,179227241136199),(558,70124449807177977076711526),(559,14362935495),(560,1085496718383169638),(561,1085496717242605670),(563,596752387682082005914106265702),(566,532374972536421128722632089734),(569,4021714505177285935108),(571,7969961814929762885780),(572,1071984269093052518),(576,842268249416818790),(583,35738087776304),(584,1824016129241759820),(585,69826908110910),(586,112710814679172),(589,69823350923296),(590,436900846807654432),(591,120407396073604),(592,129203489095812),(594,1085496715363328102),(596,968384433085554841),(599,27203708975713964217704478),(608,968384433085554790),(610,274854729019146898384798203934),(611,106115691405456),(613,38387896309796549945917471),(618,1841990940970098692),(619,112163609419913),(620,574470677118281420653844545669),(621,6174654489),(624,8043627195683057139858),(625,1071974370401108070),(626,1513254010118275088),(635,1080987069898653896),(636,1148550409084133478),(637,1080987069898653840),(640,77380144857966260482547814),(644,846776789799190556),(645,8154348190872022229128),(648,77380661380311125581176934),(650,292185285143130405016711774231),(655,122610110759111),(658,1153061708111528038),(663,14290783158438320202267231978667524112),(665,17046626407),(689,8191340761511590469789),(694,4888645092303967447547556846813278),(697,35667370430758769427734575),(710,72844569857852184036704358),(714,8707800064223880511621),(717,21103969179243074555277377280701726750),(718,463924643527991334),(719,12913288357382577635358),(729,1008928926708973726),(730,1144037465621479582),(731,1144036915530088606),(733,77380661380291881979748454),(735,7248551965),(743,842273747243344016),(757,3911115110478942347282),(758,9408924953966001070182),(760,633902372935540777143270563865),(767,35736275525641),(768,9445881516150320799919),(771,1144003374653358099),(776,9408920471807252234298),(777,7121267468501817434214),(778,70125113998057619821199513),(779,21103644608691702721597055422102224912),(780,57430913249740898260287591),(781,855785096552456294),(782,1071984266005733478),(783,855784545856962662),(786,6912811053),(790,65591346981557735961862278),(794,1148550411701239910),(795,1148550407473381478),(796,1148550408412930150),(798,77380661375782235844075623),(799,8892235975917911220369),(802,572010484224696338),(803,1148518521636069513),(804,869298094726373546),(805,20273120522527921974657376582589890594),(808,486431644400853021),(818,846779545088639120),(819,122607426191521),(821,57177356419080),(825,1648378493627318318),(826,1648386740300103726),(827,132504104607902),(830,855784545856987280),(831,9408924951217490362525),(833,140200686117008),(834,1153061708111528111),(835,140200551866512),(836,106115691372688),(837,7121285486199130292377),(838,314472435467128747553007640597),(839,70125667436400930001584260),(840,106114751766686),(841,130307833036845),(844,72844569857852184573804680),(845,132503030800542),(852,52781793107996),(853,106114550341789),(854,842273746169569427),(883,5234941981),(886,13423386765),(891,69826371108926),(892,3837319124235667931153),(906,9371729704300569567350),(907,118761014403205),(908,218256078159876),(909,216056316706820),(910,27202085455049552476389380),(911,218255339962372),(912,1806001730732277836),(913,1783468336479453200),(914,507612242114560930430376452229),(915,1842015131635269648),(917,4848080273700389191806966281101452),(918,3252489),(919,876636),(920,1751943139087859728),(921,1765453937969971216),(922,21103969179243074370805425244981051396),(923,77378373727311667429384349),(924,7932969247590541803664),(925,6107144212),(926,1254504710997364850692),(927,3219781),(928,3252501),(929,3350805),(931,60754905770283127050240133),(932,15089873544343584096289),(933,9408924951217557668000),(934,77380661164111953577509021),(935,328789163828871193),(936,6912581673),(937,8744738593318530015318),(940,3252519),(942,3350823),(943,3219755),(944,106114751733918),(945,240183944073206745197961347088),(947,55617340003333672759754888),(948,3350833),(949,9445881516149850955920),(951,963856090687873110),(952,3350847),(953,89070240825423),(954,53330676260889),(955,1769972933713313868),(956,3252549),(958,3252551),(960,106114550341785),(961,1004372544080232510),(962,1783483732595425356),(963,32040076413534073967443996),(964,66497819985342022083092628),(965,1837526928123871308),(967,596749970494525567158262571148),(968,999917878961954963),(969,571989591960363043),(970,900808995714924616),(971,774708206148550700),(973,855785096552456355),(974,77378373745328265700442265),(975,26642423826),(978,756693807639068712),(979,72543666586538431497871508),(982,193137991266184148706750873616),(985,1144003375592931454),(986,729668911339962396),(987,108312969625746),(988,77077913236400830344929446),(989,963859390498111574),(990,95668317429913),(991,128657491828933),(992,584378730055891841214181515404),(993,66498041364285305107202188),(1000,60480052191273),(1010,729666712316706840),(1024,864780198695960640),(1027,1053962173263609884),(1049,1008895386771816544),(1060,103366643687583),(1070,837758600931737658),(1073,8633995063634928296069),(1089,59928618442777),(1090,65893984305373307922112576),(1092,32947139699609121134362628),(1093,4161200150),(1094,92369446019100),(1095,455616946485482163241080733832),(1098,8043699253277296402579),(1112,6899906535218652323987),(1124,52230963519519),(1127,3468384250457521315862),(1130,65893984296366659362726035),(1131,584365431650461100515561529484),(1132,23575861470594267242283024),(1133,884795),(1134,11878801470),(1135,869294787264872476),(1136,32039854985043495507607556),(1137,680108419080183858),(1138,450580),(1139,483364),(1140,1148527868960636979),(1142,572024230268117079),(1143,53330676531229),(1144,53330676531225),(1145,483348),(1146,409641),(1147,72846340749786860318040209),(1148,463904850171019305),(1151,409645),(1155,436900846807285789),(1156,8707732492637753811089),(1157,1810540),(1158,1941725),(1164,7969961783589587107895),(1165,117661167190105),(1166,999920078253711519),(1168,2393579372455331024838282736435204),(1169,100065961246871),(1172,32039854985043496313012240),(1174,77380144857964063808299177),(1175,6912770084),(1177,1008895387241717856),(1178,97318120980524),(1179,7895936133009253769302),(1181,1148524020469555354),(1182,70124486732195721007661188),(1184,1049449225640026156),(1186,8560158545546373832840),(1187,869295345141883030),(1189,16107651092),(1190,7010591510957722460310),(1191,1153061708514468055),(1192,855786744947318931),(1193,4161200166),(1195,1153061708312879287),(1196,3691282452),(1197,1220663),(1198,8560118005450527997989),(1199,828762948092846230),(1200,753723),(1202,1040429),(1205,1148519072331456662),(1208,15905644580),(1209,869297544769233046),(1210,8560118009301034098824),(1213,62870636635070970534658181),(1214,572024229395619902),(1216,145687572529156),(1217,59243600899285455870197893),(1218,486445940938088525),(1219,3763460089245669244944),(1220,846779546565206189),(1222,65288783422205408773832849),(1223,846779546565075101),(1224,26642636804),(1225,753715),(1227,69822948237334),(1228,77380661380308926557708457),(1230,69825297104947),(1231,571991241496346666),(1233,1040492),(1234,5172603765820789048857747753492626),(1236,7969961783589318647863),(1237,7248601124),(1238,108309143945252),(1239,1153061704890245231),(1242,7099155351487940967603626408411166),(1243,69823350890544),(1244,864780199165861952),(1246,8080646800015084748953),(1248,311984466314865314643757482000),(1250,9445602264932320223377),(1251,3800358072196287201288),(1252,463901001410486308),(1253,884835),(1254,7248609316),(1255,968375087236694169),(1256,56826413392396192471875724),(1257,59380607975460),(1258,328785314464317460),(1259,71334187369106840803901597),(1260,6161744002556537618502),(1261,77380144848939819975647377),(1262,11073372180),(1263,855784545856987286),(1264,968378385771602073),(1266,3246955742287815188500),(1267,14610172622886114959385),(1268,968378385838825625),(1270,972895730301067417),(1271,35738288889881),(1272,314473646569893875051563532364),(1273,968375087236694163),(1274,53330676416541),(1280,64878568857670),(1281,11544100901),(1282,56630687899686),(1283,391847256133091353),(1284,3691323412),(1285,6979878953),(1286,450596),(1287,1837535724686655533),(1288,55616233081580814252646462),(1289,11207688247),(1290,7248511035),(1294,3691298838),(1295,7416370333286044696709),(1296,3355680793),(1297,8188076061),(1298,6510043165),(1300,70125113957525223174881433),(1301,860279345967980594),(1302,66497856833785376866992273),(1304,69826907979838),(1305,4353868500592994476102),(1306,70125113957525223174881425),(1311,131403183644834),(1312,65288783422201560281809029),(1313,71333560112250490903896128),(1314,753684),(1315,1040476),(1316,123157516910628),(1317,7084279391566741782592),(1318,6509854749),(1319,1810468),(1320,72845197015620544632070284),(1321,5192893615759615162255549444726960),(1322,62870636635070971071570060),(1323,131957100593356),(1325,3691356201),(1327,1053962173263970376),(1328,7121294495598011400220),(1329,7121303500597303394344),(1332,9445818464105129156753),(1333,855785096552505513),(1334,1810559),(1335,968374536876777616),(1336,163859),(1337,1351735),(1338,450601),(1339,77378373745322217379725465),(1340,77380661380310575825158317),(1341,62870636617056572025176197),(1343,123158725328985),(1344,77380661164111403284799648),(1345,139652809195564),(1346,7896044202903877705786),(1347,77075773301490041740353689),(1349,56629010030633),(1351,292180448849484069200078495783),(1352,56826413320329801267052684),(1354,193137990638882247014594314256),(1357,3246910701343672049672),(1358,9445818464105330507885),(1359,38387305910397901178519568),(1360,71333560125763489614766213),(1362,92369177583640),(1363,1153061708514549950),(1364,1058450378654703789),(1365,1058450378587480221),(1366,65289410679062857581273236),(1367,1810491),(1368,8191327264457341984921),(1369,77380661380311125580972207),(1371,1810554),(1372,7121204404911619604625),(1374,716157013416116371),(1375,855787295844180131),(1376,56826007555017720392908898),(1378,968378385838825619),(1379,8523710556),(1380,3246919708542524096529),(1381,8117414157133615185979),(1382,16107503721),(1384,9445818464106941358256),(1385,55617339989819574940057736),(1387,4353823444802960932889),(1388,26642554905),(1389,1157531217576067100),(1392,531485236149411878),(1393,77077913200372033326022816),(1395,1148548761762881719),(1396,1144024266716463193),(1397,900819991233503286),(1398,572013781484757033),(1399,55617007930405251917725829),(1403,628940037776913478527738871934),(1404,3959791642),(1407,65894427130811668216635538),(1408,58337681405925716353351833),(1411,842273747243442339),(1414,4381418948600595886251992049705010),(1417,8117414164280642871429),(1418,117659959255191),(1419,995398333597196435),(1422,2393517470617405200426043208499204),(1423,77075773269958246540673171),(1425,8523620381),(1426,1053962173263855674),(1427,35738289020969),(1428,1053962173263740972),(1429,4501537032623471943730),(1431,1053962173263904832),(1432,3837107435809445978117),(1433,729669461498568728),(1434,61662227405362346151051288),(1435,13221298212),(1436,56629546901545),(1437,69825498456095),(1439,1053962173263822902),(1440,680091923922452488),(1441,679972),(1442,32039854998555396720361488),(1443,7248601129),(1444,14610393306415957008400),(1445,3020234772),(1446,617041529609068564),(1447,1941563),(1448,7969822190145161535621),(1449,1053962173263708200),(1450,8523792463),(1451,237708063957665923211175624720),(1452,572024230804463647),(1453,25993897523213369436422148),(1456,53332220174368),(1457,3837251552646923583513),(1458,396351403905458196),(1459,905319193217540233),(1461,990910678767444101),(1462,680091924392255496),(1463,53330676416537),(1464,4353850486194484994118),(1466,483369),(1467,35737819144217),(1468,1080952981279645842),(1469,468400752277266437),(1471,531458844850053142),(1472,425883413369146834369548369936),(1473,53332488683599),(1474,31435318297265438485454873),(1475,1148524020201087126),(1477,35736879570961),(1478,14905257468874591666192),(1479,4353854989794112364566),(1480,69825297129531),(1481,3247018808627530489881),(1482,990910678700294285),(1483,3652860693447008468996),(1484,1153061708514549982),(1485,1080952981548081284),(1486,1144020420103872638),(1487,69825834000446),(1488,774704900767686677),(1490,1153061708313116735),(1492,8265010643660253265948),(1493,77380144655278988483362973),(1494,572024229194113079),(1495,77378373727307819138678941),(1497,216057726263300),(1498,1058448727910678691),(1500,1008895387510153312),(1501,38387305919409498479984711),(1502,69823350890518),(1503,855787295844049043),(1505,72846488485888830138253452),(1506,9445818460806594273425),(1507,57177826205704),(1508,53330676473887),(1509,65893578467996486855803026),(1511,77378373745326615426236561),(1512,6510043160),(1513,35667370430758769427931209),(1514,4685909891718998056985),(1515,572022031244836955),(1517,2877984834765988306969),(1518,5054876298941544603718),(1519,38387933023129164310626320),(1520,218257957625907),(1522,91813382119446),(1524,1837528577391312941),(1525,59380607975492),(1526,118761685827679),(1530,8080520683829603762316),(1531,314468809833471633321965903888),(1532,1351829),(1533,57177826205734),(1536,23575750736078931868385284),(1537,633883637721715641268915404934),(1538,26642513945),(1539,2416156697),(1541,32040113316027771239383056),(1544,1351700),(1545,262472608100391528860559532080),(1546,32071438946931713826949519468323864663),(1548,14610298741271021862988),(1549,1783492529762345038),(1550,745501),(1551,794715),(1552,7969862735736215904406),(1553,274855635270704175494994214916),(1556,77380144857950869198864553),(1557,572013781887410217),(1558,8523685925),(1560,35667112131297494144983062),(1561,32039854985043495708934148),(1563,3355762723),(1564,14610307748470075277357),(1565,4868362669400840457771575483277458),(1567,66498963701488990584733843),(1568,436900846807162889),(1570,8892402629997261094961),(1571,77378373745322217379700889),(1572,122060220735686),(1574,571992890763608088),(1575,72845344643623477736407197),(1578,1369121227842822160),(1579,26642522130),(1581,6979878948),(1582,237587),(1584,811049),(1585,4353900032388126613551),(1586,131403183644839),(1587,119687235224578136406892576),(1588,436897547668693017),(1589,7969822189595405746312),(1590,65288746528717261757423752),(1591,572022030170857527),(1592,8560081976655388672039),(1593,335892),(1594,2804229396312455528452),(1595,9445881516151193215159),(1596,1941540),(1597,884772),(1598,45),(1599,12482723869),(1600,5234786333),(1601,6509797401),(1603,432388449140776988),(1604,1004356049123409949),(1605,118210789040281),(1606,7416419880578258722952),(1607,26642554909),(1608,450605),(1609,852013),(1610,107),(1611,2751668243),(1612,529870376669163829950157144080),(1613,7969822190145161576581),(1614,990902432094724249),(1615,572010484225024059),(1617,70125113957525223174865049),(1618,1053965472738410592),(1619,140203907358895),(1622,572024229798092847),(1623,292185285143085369019565654038),(1624,70124486732196270763475077),(1625,8560118007651766509701),(1626,1148519072331587753),(1628,1351739),(1629,1053962173935091798),(1630,1153061708312830135),(1631,67706930290411786862788755),(1632,69826908110942),(1633,101167352037535),(1634,32039854985041848589107218),(1635,217711490375758),(1636,123160269340827),(1638,3579082729848782200849),(1639,999917328065290387),(1641,1148520721666203814),(1642,842274297670394022),(1643,842274297670394025),(1645,869297544769233062),(1646,23575861470594266571153424),(1647,1144042962843959422),(1649,3579064707200713932817),(1651,1153061707037786271),(1654,16107618324),(1655,3959660569),(1656,968374536541356185),(1658,12483739699),(1659,999920078253678749),(1661,66499000599488434414002324),(1662,855786745148711066),(1663,123157516910612),(1664,218255809880082),(1665,35738289037351),(1666,4685909886770121785360),(1667,794701),(1669,986392784616775837),(1670,59243748495756043683463301),(1671,1058452027922145455),(1673,7248552027),(1674,1148520721598955670),(1675,31435502800738821360656454),(1677,572024230804963375),(1678,70730425507637967457575008),(1679,16107765865),(1682,368660),(1683,1941631),(1684,101167351906367),(1685,8117414155484147122321),(1686,7379400247656378327068),(1690,16107503653),(1693,35738289102889),(1694,7564011834922329342092),(1695,33551602663467881345884206),(1696,19608181976366408559500213862661472272),(1697,4353679326865300594707),(1698,531454995149824019),(1701,4353679326865300561939),(1702,1148518521636069520),(1704,598061),(1705,1254504710997499092996),(1707,14610172622886114959389),(1708,1053962173263577112),(1710,9408911452514041708695),(1711,5354813653491273922465216791248900),(1713,15906594988),(1715,8264871014483444801632),(1717,1783483733065187404),(1719,1053965472939352160),(1721,3691225113),(1722,61964348116748967380942981),(1723,14610307753418347462734),(1724,55616823408919120069165201),(1725,869298094726308013),(1726,38387748641263419956707350),(1727,16322195845417702990692356),(1728,6899816456628497383448),(1729,56524071293054690513903766),(1731,69825834000443),(1732,77380144857964063338397841),(1734,67401968339036117913903126),(1735,4353827965996116385811),(1736,12483739684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2287748 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6a07ac00701e9 0x1c31643db800e 0x11b6003846c8c5b 0xeaa003c0071805) (w 0x64438683a305be 0xfbc16488570c22 0x23120c8c87d10d6 0x9344d542c99a4e)) (q (w 0x18460708cec85bf 0x4c15f823509c1 0x6460c882c889c3 0x1a42164c34314a9) (w 0x1e7607a879d0402 0x19ac17f80af00a5 0xde454581b91392 0x14e133834f02ca))) (q (q (w 0x66400c80f30f4d 0x4244cb466b846a 0x1c6038822c8f8b 0x2bbc116c1190151) (w 0x1f261c8861a8f8f 0x1d823e5c3c11425 0x1f3621983ab02da 0xe4c21183890ec1)) (q (w 0x10f41a486888847 0x2b8a3e7c38f086e 0xfd40b347d3871e 0x1f56344843a82cf) (w 0x1f5e30d80610d11 0x1f3c21a83f10f01 0x1fc626383aa8fd7 0x441c380411681)))) (q (q (q (w 0x164054438784b2 0x12a400f8c8a80b3 0x20363c0815e8953 0x2a240dc06102bd) (w 0xb92410c68319ce 0x77404548278a8a 0x20fe01f86fe9073 0x45a427c54708ed)) (q (w 0x80433b411785a6 0x5b43e148558fd6 0xb76196869105ba 0x28a2434c03f0e01) (w 0x12e4243486f8726 0x82421d44bd897a 0xc2433a48758726 0x20f663e883c90f7))) (q (q (w 0x117a148c3050521 0xe442f6858d00ce 0x10d410986829103 0x84c4c6474b8e96) (w 0x1c1400f803e910f 0x9d431b48938a46 0x22861e78b9e9133 0x1b8a452c3c113dd)) (q (w 0x39c1b086b31106 0x229e40588a31107 0x69c5fa816f025d 0x193c6b78ca51626) (w 0x1ec07d8aa105de 0x32fc419412f907a 0x219a0b7c83d046a 0x22a60b7864f8d52))))) (q (q (q (q (w 0x60c4518c4f025e 0x229c41e88bd0676 0x193a097c40f0256 0x60c451812f076e) (w 0x22a2097c8a7107a 0x229c0c1812f04a6 0x103c41e88a30256 0xd7c0728c56825f)) (q (w 0x32543c2880b06c2 0x1b9437184b51146 0x219c4058c1d0dae 0x328a327c86706a2) (w 0x60c35448a78c76 0x193e43388a30c9e 0x2924454c11505b1 0x8dc12882531066))) (q (q (w 0x1fbc02b864f107a 0x22b60b2840f025e 0x20cc577807b13a1 0x8d46bc8687177e) (w 0x20ca45ac83d076e 0x9745df82a700b6 0x3fc44583790782 0x202c11a83b7116a)) (q (w 0xd3c47286e701c2 0x15c327883d1146 0x22b4207812f0fde 0x281445948b582ca) (w 0x334c4f487c904ba 0x225c45a885307fe 0xcec32788ad114e 0x4bc3f78057107a)))) (q (q (q (w 0x19d2456c165081e 0x32541e580cb000a 0x8fc4a983790c1a 0x17a450683610042) (w 0x161a781650c46 0x8fc1bc86e71aa5 0x228c50683610042 0x1cf245ac34f02ca)) (q (w 0x283411f80210dce 0x214c12e88b49177 0x4bc3f788ad0722 0x2a43de897a916b) (w 0xaac54889d10d2a 0x20cc02d807b1542 0x202c11a83b7177e 0x22d41b080e10dce))) (q (q (w 0x20f419d864f1146 0x22b41c88853069e 0xdda34ac12f0fde 0x594506836100e2) (w 0x1a541e08071869e 0x22b41c888531146 0x214c539812f0fde 0x4bc3f788ad0722)) (q (w 0xffc31e412f917a 0x34ac33281a28c7b 0x1b9e0b88b170d2b 0x20f41db82351066) (w 0x22d655781a8915b 0x23060c188a30d51 0xe7c12e82b30631 0x3472159c35706ea)))))) (q (q (q (q (q (w 0x6640cb86630cc2 0x33ea461c83d0772 0x198c3308ca51ade 0x231e41e82351772) (w 0x2a84419817105a9 0xcdc4618bb9118e 0x20f411a88790772 0x4bc4608867117a)) (q (w 0x21e44718ab885ab 0x23061a78165025e 0x214c463cd730fdd 0x232c49988c09197) (w 0xf041f484c710a6 0xb54405812f10f2 0xe340738cfe9183 0x230458084330fde))) (q (q (w 0x21e441e83b3066e 0x230616a880b025e 0x214c16a88c71015 0x232e1d98d7a918f) (w 0x1e0441e812f10f2 0x23040978879118e 0x195460882f6918f 0x4bc43c83371346)) (q (w 0x3744d248cd907a 0x1c2c5c3893b0142 0x1fbc07388cd117e 0x202c04d82130172) (w 0x10d430d8aa905aa 0xecc1c6833707d2 0x23360978879107a 0x234665a88490151)))) (q (q (q (w 0x872469c1c10709 0xe3446688d30cfa 0xb5446088c707d2 0x22fa10ec12f10f2) (w 0xafc1d182f11a4e 0xcdc1d9821d04a2 0x4be41e812f10f2 0x3944738c1d1865)) (q (w 0xd8432d865701d6 0x228c1a886d70dc6 0x4bc43382d51016 0x8766538110825f) (w 0xb564ed89710b75 0x251a2ddc7d70021 0x51e3c08277028e 0x1f5e19c832b0151))) (q (q (w 0x214a3a5c70b0e95 0x20941e083ff11f2 0x1f0468e48c1825e 0xf72463c83d033e) (w 0x1ec03b8833098e 0x31a1eec83d046a 0x1dc0a58ca50972 0x186468582070682)) (q (w 0x1e242e782331552 0x359c1db812f07fe 0x1a2a0a5c83d046a 0x20f40a580570412) (w 0xd0657688668297 0xecc17b89d707b9 0xb6c19643dd907a 0x9540ca88c685b7))))) (q (q (q (q (w 0xecc09781990352 0x20f401982db00f6 0xc0c1a088be8333 0xb344058ba90e9a) (w 0x22f419f812f104a 0xd3c1cc8a21107a 0x9563f78853025e 0x95443c8c2b0009)) (q (w 0x4bc412885304ce 0x25640118052800b 0x9561238627125e 0x4bc41284651146) (w 0x1642980050256 0x2ea416dc2471901 0x15c19f838f0fd6 0x209441e82cd1146))) (q (q (w 0x1432181c8bd025e 0x91c4978443149e 0x4bc4128553065b 0x196c1a98c748683) (w 0x325c5a3835f1416 0x1fbc0b7801b048e 0x5be09788250c4e 0x18660978b751049)) (q (w 0x219c0b788831015 0x1fbc23288a30c32 0x1d361238c0682df 0xecc21c88c31016) (w 0xcfc097882507d2 0x5bc327883d117a 0x1600283410fde 0x209400280e118e5)))) (q (q (q (w 0x11a459c4005825e 0x26bc1814341938e 0x13c23487ef0c16 0x214c47388670d7e) (w 0x189c2f485fd0682 0x20940028897048e 0x13b46524303825e 0x193e45e86790ed6)) (q (w 0x22fc378855b09b5 0x23842ac86d50c9e 0x22cc64587ef192e 0x1a9c336860b08aa) (w 0xa5418d82610d3e 0xd0442983030532 0x17f432a865b0cae 0x5541238b47088e))) (q (q (w 0x189c45e88a30d7e 0x225c2f4812f104a 0x1c8a002c005003e 0x78409f813b035e) (w 0x29fa0f0c0e7191e 0x209214cc01f1916 0x202a181c12f048e 0x239c640886705d6)) (q (w 0x195445e883d1146 0x5ba175c3031356 0x202c11a82570332 0x228c4738c8110ce) (w 0x26ac32a812f107a 0x350a0b7c30305d6 0x92411d871b1766 0x12cc02184488477))))))) (q (q (q (q (q (q (w 0x8ec49789ab052a 0x2ce422b877b0e7e 0x1fbc0b7885304ce 0x1194287862b0d7e) (w 0x202a021c12f104a 0x239c64088670296 0x228c59c8853048e 0x4bc41286bf117a)) (q (w 0x954429414b8086 0x4ac0a584531916 0x209445184650086 0xd044974043825e) (w 0x10c44b82470297 0x5be097882510a6 0x2240d884150651 0x22609e8b5b011e))) (q (q (w 0x2cc3b289e70651 0x23c18f81f88477 0x1d9404480b30476 0x39c0718d010eaa) (w 0x2d6a047c239048a 0x275409f81af0336 0x228c1228239011e 0xda4287883d059a)) (q (w 0x18ac14a82970532 0x5bc64587ef009e 0x20940218897003e 0x2cc5e3408f825e) (w 0x22fc3688b5916ae 0x1afc45e840f0e16 0x23c13281e10c56 0x322c3f7804f0532)))) (q (q (q (w 0x10c44b801f02de 0x228c0978825000a 0x7845ed887883c3 0x5bc64587ef1146) (w 0x23c1328043003e 0xe020f0c12f104a 0x22fc38586fb0736 0x2d6c2c581b11462)) (q (w 0x4fc07f80cb0a56 0x9840f08045027a 0x1fbc027808f04ba 0x5bc1b48c8b0532) (w 0x143c0218897003e 0x4bc41286bf117a 0xa3c5a14043800a 0x41c0d881bd0a32))) (q (q (w 0xc7c192853919ba 0x15dc2b78c22811f 0x74371860d0e7a 0x1adc1a983551326) (w 0xa341af83670d66 0x5be31586bf051e 0x3454669814f0659 0x974433885301c2)) (q (w 0xa544738a0d06ce 0x91c09788250c56 0x105404787ef02de 0x228c43c87130832) (w 0x209435f883d059a 0x10c4598005025e 0xf740cc8256811f 0x2d1c4058655046a))))) (q (q (q (q (w 0x228c47388671902 0x22f419f812f104a 0x4bc4128247107a 0x19e44608706829f) (w 0x15a46b78cc91326 0x22b403d8b13033e 0x20f411a83b71772 0x23c0ea8043117a)) (q (w 0x53c389861910ce 0x9945fd4005800a 0x202c6478d57063e 0x53c43c808f000a) (w 0x4bc412862b1146 0x19843318ca4800b 0x2092021c8bd107a 0x23e09780e118e6))) (q (q (w 0x31d20a7c3b30f39 0xd9c011835306aa 0x31ec32d8c5b06be 0x151c061822082df) (w 0xcbc38b85951186 0x2fd44248043194a 0x22b46b7807b1626 0x239c43384a5076e)) (q (w 0x20f445182db1016 0x91c0478005117a 0x155a0ccc12f104a 0x230c5e1818700ae) (w 0x235c38b844f0b2a 0x10c6528cc9065e 0x2c4c5fa81a71092 0xedc4568d6f00f6)))) (q (q (q (w 0x202c4738867094a 0x594123819905b6 0x209445e8005011e 0x16451883d025e) (w 0x12ba021c5130d75 0x291c2b585711676 0x2a843308cde80af 0x171a047c33b189e)) (q (w 0x33f2097c4df0ae2 0x32546bb418782e6 0x170c05b8c0a8333 0x22ac0a941a78b8e) (w 0x319c2b88c1882a7 0x134c30541e196c2 0x14d412f41f9899e 0x9562a08b848443))) (q (q (w 0x74a130c34510dd 0x74e0b685b10236 0x7e2132c53f18d1 0x2d52146c1650c46) (w 0x17a4146428f82ca 0x62e0c58360851b 0x7e628b86b503f1 0x22ba12ac63304a9)) (q (w 0x1c24449429796aa 0x222c1e088ab0b4e 0x149c07f811d109a 0xa5c14cc89f0b4e) (w 0x14b429d8535000a 0x133c12a87e908ca 0x2012175c165099a 0x15a42ba850d01ee)))))) (q (q (q (q (q (w 0x134426685470b82 0x145c35c88f48607 0x594181889f0653 0xa62196c4cf09a2) (w 0xcb400285510652 0x1344267828f115e 0xbac23581650886 0x133431982550fd2)) (q (w 0x218214cc465099e 0xd1433f842b169e 0xd62175c28d03ba 0x1fa4181832988be) (w 0x2014175887304ca 0x77445784650316 0x17041468299103e 0x2d840ea84d1099a))) (q (q (w 0x148468a418b8a76 0x227c12c85ed15ce 0xd3c28b8861109a 0x133c0b286b906a2) (w 0xbae146803f09a2 0x14ec14c881f0316 0x11aa0c5c8ab115e 0x110c29d84cf099a)) (q (w 0x5945aa862f0316 0xca4384894e8317 0x22ac0ee828f115e 0xa6440f8465051a) (w 0x20a0c5c18b000a 0xd1421c429985a6 0x5400687728607 0x329c3554329802e)))) (q (q (q (w 0x153c002432d8cfe 0x84610880048683 0x121eec70d0009 0x1c3c00244af8aa2) (w 0x144e2e6800489b7 0x12107c20f0009 0x160c002420b8416 0x154638480048a9f)) (q (w 0x12273c4e70009 0x1604002456f8b0a 0x13ae27580048b03 0x122c1c5a70009) (w 0x169400245858b46 0x16962d580048b47 0x122d3c5d10009 0x16a400245ab8baa))) (q (q (w 0x17262e480048b53 0x12277c4ef0009 0x174c00244f189e2 0x13d627a80048b9b) (w 0x122e8c5d90009 0x172c00245d38bae 0x15562aa80048b97 0x122a4c5490009)) (q (w 0x176c002454b8a96 0x150e2a180048bab 0x1210bc2170009 0x15f4002457b8af6) (w 0x16862d080048afb 0x12102c2050009 0x7fc00242038406 0x86610c800483ff))))) (q (q (q (q (w 0x1210ac2150009 0x177400245d78bce 0x176e2f080048bb3 0x122eec5e30009) (w 0x179400245df8bbe 0x16ce2dc85b2800b 0x13da2dac5b90b69 0x16e427d44f78b72)) (q (w 0x155e2dc855689f7 0x1c4a2c4c5b90b11 0x16e438845e18b72 0x178e2a98b6a8b73) (w 0x180204dc09b0e29 0xe3400345e58e16 0x11b61c7846c800f 0x45a109c2130591))) (q (q (w 0xe4c44341178a9a 0x98631d82608593 0x338a2f3c0990f1d 0x1b1c6be453d8a7a) (w 0x97e365825e8bfb 0x16ea300c38f10a9 0xe4c0a345bb8726 0x6d636481b4828f)) (q (w 0x14ba30cc6cb0441 0x14dc2f8452f899e 0x17c63678d408a6f 0x248204ec6c50139) (w 0x1b2434646278d9a 0x155410b85d68c57 0x19fe2c186fe8c9f 0x121424184b70019)))) (q (q (q (w 0x1b162c18c988d1b 0x7e2363c4ef0d4d 0x7e636584d1099e 0x1762364c5831731) (w 0x3122366c5db0186 0x18bc0fc46cf85a6 0x21342f6881e83f3 0x11bc08488af009e)) (q (w 0x18bc0fc851d16aa 0x1fa4448845f0d82 0x150c2578341113e 0x134426784cd0a5a) (w 0x16042ec41f99156 0x62c448470989d6 0x1c1436082968e1b 0x118c13d80c1113e))) (q (q (w 0x142bd832914a6 0x1c3406c84ef0bb2 0xa3445581f90e12 0x1b0436288ae83f3) (w 0x24c048808d0d7a 0xca6246848b0912 0x11f2362c21702b5 0x168416984630f7e)) (q (w 0x22ba387c4ef0682 0x1c4634d85a512ca 0x2d544578c790a21 0x13bc1468329048e) (w 0x20da288c18b1122 0xa5a388c33b0e22 0x144440f8711078e 0xa3444888ab09de)))))))) (q (q (q (q (q (q (q (w 0x7e60fc83290316 0xa3c45785511155 0xa3e5c181f983f2 0x15a42ba8c9d1009) (w 0x46c5b3429783f2 0xb4c17283150906 0xc5606c829908f2 0x21cc08484f91099)) (q (w 0x227c28e81f904ca 0x133c06c803f08f2 0x14fc5aa88af09a2 0x996455828d03f2) (w 0x9943f48297051d 0x32641468314851f 0x244046828f0a62 0x123424584890126))) (q (q (w 0x9943f4855303f2 0x1fa2132c8ab0e1a 0x227c0798109161a 0x9743b9884d06f2) (w 0xbac402847908ea 0xd6431a88990c72 0x22bc0ea8575007e 0x13346608b610b82)) (q (w 0x11340fc84d109a6 0xa340c5889101b2 0xa3e3188a0a8317 0x994221818b103e) (w 0x2d5401f88ae8317 0x224414680d908f2 0x62c2988c990a76 0x244244848b03f2)))) (q (q (q (w 0x22ac246808d0126 0x199c2ec408d82ca 0x13c410c80048123 0x62e10280a88127) (w 0x1a420fcca25101d 0x99621b843d07e6 0x1f3a146c077098d 0x28c1a642978c02)) (q (w 0xc5627585d685d7 0x1c8a194c08d1111 0x2343c2434d811a 0x11e6046873088eb) (w 0x1cca04ac08d0129 0x2343934489811a 0x1236046878a8917 0x1c82266c08d0eed))) (q (q (w 0x23424844cf811a 0x134604687868923 0x2d22269c08d1251 0x23458e44f9811a) (w 0x18060468b568a23 0x1d8a333c08d1381 0x234609470d811a 0x1c4e0468c008e23)) (q (w 0x320238ac08d1835 0x2346624721811a 0x1c9e0468cc68e47 0x355a398c08d1a09) (w 0x23464f4733811a 0x1d560468a948e7f 0x1d223b1c08d0f59 0x2345cb4749811a))))) (q (q (q (q (w 0x1dce0468bde8ed7 0x29a3bbc08d11b1 0x2340fb40a7811a 0x1e1604689e683ef) (w 0x1320edc08d03b5 0x2345fb404d811a 0x189e04686268f0f 0x2fa23c4c08d11c1)) (q (w 0x234167478b811a 0x1e3e0468b44859f 0x192a3cec08d190d 0x23461c464b811a) (w 0xad604682b48f5b 0x1942023c08d008d 0x2343224651811a 0xb8604682e08c8b))) (q (q (w 0x3372069c08d01a5 0x23450747cf811a 0x14e04680528fd3 0x1aa23f5c08d1105) (w 0x23445d46a9811a 0x1c604680708fdf 0xb6a11dc08d0475 0x2342f542db811a)) (q (w 0x15e04680568bd7 0x662402c08d1ad5 0x2b4300408d811a 0x16042bd8b3e815b) (w 0x104c2d28ba48333 0x18062a8831b065e 0x202e224877908e9 0xf641d0481f8ae2)))) (q (q (q (w 0x8641a484388743 0x312406c870e904b 0x15ec66f470f85a6 0x15942da48338b02) (w 0x1a560b98694906f 0xd8241ec7ab0ce5 0x17cc1aa86bb01a2 0x131a424c16518ae)) (q (w 0xecc07a84350432 0x213603282aa81eb 0x1b1a429c5830e05 0x2f7415346c78c76) (w 0x14d422a8a0504ba 0x105405982ce90ab 0x84421c448f891e 0x12433c3b510c3))) (q (q (w 0x13bc242486f89ea 0x21e61e7813290e7 0x220e10282190151 0x28c2443c32f0d45) (w 0x1cac17a48898d7a 0x13d401f86a285eb 0x1cae1e0868311f2 0x148a448c03f0a01)) (q (w 0x86400348978b06 0x164404e48998d12 0x2ac313489f8a6a 0xd1452948a38782) (w 0x18ec4cc48ab8c76 0x6de1a381b6915b 0x24c2f2818b0009 0x120c5c4ef0b06)))))) (q (q (q (q (q (w 0x1492457c2050b52 0x1a9433484f50d06 0x10ae215803f15a2 0x15a427a87830bb9) (w 0x149636886e51446 0x2a20c5c5490315 0x16944434669841e 0x2f4a459c6791732)) (q (w 0x13d420348bb8c52 0x8438f44078e02 0x66c17d82270f0a 0x104c20a88e711e6) (w 0x316a113c351073e 0x8c1b3439f849a 0x47c05448bd804a 0x3be08a80ef1af2))) (q (q (w 0x118208fc4cd02a1 0x121a0a8c1dd04b2 0x1fc245fc63b09de 0x23063b0834302da) (w 0x1ce2461c54f1021 0x1cf239cc68914d6 0x69a463c4551b1e 0x337a466c6e50da6)) (q (w 0x234e3e1857f0b0e 0x1c9466f48d790fe 0xe9c0b881730f66 0xfb434883b311ae) (w 0x131c03b83eb0d56 0x23121f5c23510fe 0x22721f6c7c10cc2 0x3943f747c180ce)))) (q (q (q (w 0x8dc39047ef91ca 0x1fbc42c83910562 0xcec31d812b00ce 0x1fac3fa47ef9086) (w 0x91c41582cd0fde 0x17e407287228fdf 0x1abc36986d506c2 0x236631786e30d66)) (q (w 0x236444e87ef1189 0x17aa3f7cc7b047e 0x196c32b8c1d18ba 0x1fbc470c72111b3) (w 0x31d23f7cc7d1086 0x1ba407284b10e46 0x1b4c36a83610bf2 0x238e37186b30d5e))) (q (q (w 0x20ce1a088330bad 0x13bc10585550bad 0x9261248b3091d7 0xbdc03d8bbf0f65) (w 0x6543d948fb846a 0x5cc66f823502e2 0xeb417188d2832b 0x103c1f581950766)) (q (w 0x131c5ce88fa85c7 0xb8e1d982e31212 0x654207819d11ad 0x158c146819e833b) (w 0x130c66f8561033a 0xecc0ca819705c6 0x337c1b988c4832b 0x1aac0c981730576))))) (q (q (q (q (w 0xecc57b8197037e 0x31c0544193832a 0x9c17b82bb0976 0x5b43d980330e4a) (w 0x8d404081a502e2 0x1f0c03b87f0804f 0xf6c0138cdf02e6 0xecc0ca82dd0326)) (q (w 0x1ecc03d83ec804f 0x9c24c84a3112a 0x336a013c3b3046a 0x20120c9c38d04b2) (w 0x195c1af8c5b17c2 0x2b409d419598f6 0x136c44c40ad8272 0x65c26d8434832f))) (q (q (w 0x1c20cbc38d068a 0x85c21d419d879e 0x296c3fc41bf89b6 0x34fc238428d8766) (w 0x11643be883c85c7 0x1bdc35886d90a2e 0xf6e2c8853112fa 0xb8a1f5c0b50b81)) (q (w 0x22c31083db1882 0x170412e866d08a6 0x1ac428b8609098a 0x4344ce8375060e) (w 0x1b6c37b86d9119e 0x1644361853112fa 0x144000826e85c7 0x1d6c2588471009a)))) (q (q (q (w 0x2542f887730e52 0x18842e082e308f2 0x114c304808b098a 0xdd428b825d060e) (w 0x1ac436d86d90cda 0x1bdc4ce810d0216 0x14c436188cf12fa 0x582026cbd50b22)) (q (w 0x23b2028c0670aa6 0x1ba085c6af0c0a 0x42c28b406f8a2a 0xde2085c5910d6a) (w 0xdb428c406f80de 0x190c33942e38d72 0xf6e1f585c286db 0xfae0d1802d0349))) (q (q (w 0x17142fe81090ea9 0x1dfc33784e508b2 0x11e424584d30f1a 0xcc43c043ed8b22) (w 0x4245c784d28663 0x1704321875509be 0x1b0c56385c307b6 0xf841e785910a62)) (q (w 0x10ca22cc04d07be 0x18240374471868a 0xf844c3810b0c06 0x1be2c882e307be) (w 0x1644084827d0a3a 0x6360c687fe8217 0x1f843ec8d811665 0x974229809684fb))))))) (q (q (q (q (q (q (w 0x42c50e851d08aa 0x3304336804d0212 0x42e36185310b22 0x1d54519849d07d9) (w 0xf841e7859100de 0x23fc3ee406f87be 0x1bc05581d983b2 0x1b0c2c88cc1069e)) (q (w 0xf643f083cf0fc6 0x2c8c08587d9009a 0x8340d4406f8a62 0x15a428681d90dda) (w 0x1bc23284590aae 0x1f8c3f087d9076a 0xf3c287895b0216 0x33041a7804d07b2))) (q (q (w 0x1be59186c30b22 0x170a085c39308e1 0x36a0ecc3db0eaa 0x12343a180ed01a2) (w 0xd844d180210c86 0xb7443540db86be 0x36a16ec80f1082 0x2c8c0ec85710ad6)) (q (w 0xd3c037812b1982 0x1341e783e107be 0x13636185310b22 0x236c4cf82d10199) (w 0x1ff41ec88e711e6 0xb24263406f869e 0xcdc1d98433095e 0xd840708c910ff2)))) (q (q (q (w 0x85c361806f069e 0x6743ff406f8726 0x13453a87f700de 0x36e2aa8aac80df) (w 0x1fe41d98adb0079 0x1ff41b481d511fe 0xf043ff834f132e 0x1f64084888b177a)) (q (w 0x203a0ecc04d00de 0x1fe419b82ab0c76 0x104025880311fe 0xd3c3fb81d9027a) (w 0x1c4c11b825d0ffe 0x14e45de80ad01d2 0x222c1f083df009a 0x1f640848a1d044a))) (q (q (w 0xc0a026ca7500de 0x1341af406f89b6 0x13bc2eb404d869e 0x1c7c39941d98682) (w 0xb8e0788b7885a3 0xe5417180550901 0x2a2181c15f02b2 0x6bc3bb41c38386)) (q (w 0x9d613a8298835f 0x3fc14c825d1439 0x188402a8d1f05ca 0x16214ccd1f0a8a) (w 0x5b400c82bb0fae 0xedc67e8bbf0752 0xb9617e877680b3 0x120412e8059101d))))) (q (q (q (q (w 0xf0c4358a1d0862 0x1fcc08483130782 0x210429685530682 0x347c56680550c42) (w 0x6202cc299116e 0x38411b87470dce 0xedc1a788e506be 0x21046b9880f07bf)) (q (w 0x4a40e683b087c3 0x295c18182c1162a 0x1d427d857b0ba6 0x113425e8037090e) (w 0x4a631080090bc6 0x254c08683cb0699 0x9e405480ab143a 0x44c3eb82ab04ba))) (q (q (w 0x8dc62b81290032 0x23941af80e101ca 0x1fcc03383df101e 0x103c1b4848107c2) (w 0x1543108841069e 0xa6445b8d1f159a 0x34c435405980b2 0x5b43eb405980b2)) (q (w 0x295c16082ef075a 0x6403d8d7517ea 0x43611a83b7177e 0x203c089c8d911c5) (w 0x93c69a83c1021a 0x1c40708237047e 0x34c43588e506be 0x166420834f00b2)))) (q (q (q (w 0x2a2094c4f10151 0x31f402c41cd842a 0x94c12880188533 0x19c1c8845d191a) (w 0x20a2181c62100aa 0x44a1d6c80f05b6 0x44e390824f047e 0x203c42083ad0606)) (q (w 0xeb663e829910ae 0xf7e4148acd1415 0x36c1c8829910ad 0x3dc64e844307be) (w 0x36e1d6854f0416 0x82c07b87a710d5 0x44c40786a90a9e 0x36c68f8c7d1082))) (q (q (w 0x80e10180a881b7 0x1fac3f94299842a 0x3843d343ad81b6 0x1acc2e78361041e) (w 0x7fc61d43e18dc6 0xfb61db87a7187e 0xfb61f680fb1735 0x195432d84750ab2)) (q (w 0x164240885707c2 0x325463e886b1082 0x1fcc0cd86a90f3e 0xeb4407854f01b6) (w 0x8d45a588408863 0x38407d80f30032 0x10c441483ad101e 0x4d4148878488b3)))))) (q (q (q (q (q (w 0x10645938b4b15b2 0x36c3f983210482 0x9fc66a41359052 0x215c0ff820f0152) (w 0x4d442080590f4e 0xeb4407854f08b2 0x103c06d84310736 0x21ac1d686a8826b)) (q (w 0x150c45b4135826a 0x31d407082210a1a 0x282c1b38443117a 0x9060b2819b048e) (w 0xd4c12083ed1051 0x1b942ae855b0d76 0x196c23a85590daa 0x325411a83e10caa))) (q (q (w 0x215c435819b0f3e 0x17a442080590d52 0x1fcc0b2805518fa 0xeb4407854f01b6) (w 0x150c44b4055826a 0x4d6473886a81b7 0xd7c45e89911009 0xf7c63d84b30cae)) (q (w 0x90614380551a6a 0x195c0ca88490e29 0x1b9431785710dc6 0xa4645e844884ff) (w 0x1fca190c84918b5 0xc842fa8303180a 0x1de42b888570522 0x1b94371884100b2)))) (q (q (q (w 0x9044148c7d0e4e 0xa4602a827f1136 0x15d4181c8d90dd1 0x3841ff810d101e) (w 0x23144358857046e 0x210402c835f06c2 0x31f435986d10dae 0x15412088290522)) (q (w 0x9644e788b680ab 0x1661c886bf0d82 0x138a086c25919e1 0x231436e86f30cda) (w 0x4343e483c107ea 0x16412c819310d6 0x51c03087d480b3 0x162086c391054e))) (q (q (w 0xe202cc6130b76 0x1eca120c1bf0aaa 0xa463dd8795113e 0xa42190c41f13bd) (w 0x1dbc45c439b81e2 0xf7e4b28834875b 0xeb450283e1913a 0x2954148807300ea)) (q (w 0xe405487d30d2e 0x97413b82730482 0x4640a682a70562 0x1643168321022a) (w 0xe4420f89e90852 0xfd42dc40738aa6 0x1cc31683910866 0xd0c6a685b88483))))) (q (q (q (q (w 0xd1445343218482 0xe6a190c3910642 0xb41cdc01f1916 0xdfc34b815714aa) (w 0x18415382b104e6 0xd14085874b0d12 0x1cc02c862d0722 0xe6a039c2410642)) (q (w 0xa740ab810b81f2 0x108c08c8d4d04e6 0xc8403987610686 0x12bc31680590722) (w 0x184344867c80e7 0xe4421182a70483 0xb24116815a8643 0x22da1a1c7810722))) (q (q (w 0xac4016897b0d2e 0x5043b080a90f76 0xe4408a8119023a 0x9dc1a1878104e6) (w 0x1eea1d6c0730642 0x326c030873901e2 0x9cc1c883ad02be 0xc8413b83430f02)) (q (w 0x136c17143ad80e6 0x1641a18273113e 0x9dc1c88073075a 0x3c43ca43ed8642) (w 0x57c64d806707da 0xd0c3c082730722 0xfb6039832104ee 0x12543ca863f14ad)))) (q (q (q (w 0xec21f84a1093e 0x9cc02c80f90a1e 0x1cc1a18115075a 0x9dc1f681190152) (w 0x14d465744238642 0xac4310842308aa 0x3fc08c81410ec2 0x9741c883ad07da)) (q (w 0x1cc19082770686 0x32ba1d6c0590d7e 0x14d422a86290d7e 0x326c07887b287db) (w 0xe441f680ff170e 0xd0c3c0827304ba 0x164039832104ee 0x1f040af4423875a))) (q (q (w 0xb8a214c391170e 0x4643b08273114e 0xeb421184290722 0xc8413b83430f02) (w 0x3e43ca42e380e6 0x108c214811505c6 0x9dc1a1878104e6 0xb8e1d680730642)) (q (w 0xd0e38589ed116d 0xe4408e881b0e71 0xb8c1a188b88847 0x1e04211803b075a) (w 0x164039832104ee 0x35341fa89c480e7 0xcc40a342e380e6 0xdfc0858ab8828f))))))))) (q (q (q (q (q (q (q (q (w 0x43421d82730d12 0x1641c888c5068a 0xc860a382e300e6 0x4541a28ab90fa9) (w 0xe4444f82911136 0x51c171807300b2 0x2a2148c50f0642 0xc8608c837f138a)) (q (w 0x42c148805b02ae 0x1641c8827704e6 0xa46039814705c6 0x4343b0841d0711) (w 0x1cc0a380070722 0x9dc0398320800f 0xa44003410d800e 0x19c2a9815e8523))) (q (q (w 0x4340a383910522 0x18414e87d48523 0x1c0a380730722 0x57c14884ae853b) (w 0x51c0868391053a 0x24dc29288088523 0x1a2429983c10a96 0x55c14883450876)) (q (w 0x9cc086829d02be 0xb8c0398147000e 0x229c085839100b2 0x43414e8157068a) (w 0xb8c0a3800704e6 0x22e2003c39100b2 0xb8c02c80070952 0x12a402c40078522)))) (q (q (q (w 0x3c407c87ba80e7 0xa4403988b68217 0x1e040ab4007800e 0x2032039c391128e) (w 0x94c1ef410d928e 0xe40b3889d028f 0xf7a148c00700b2 0xd2c148879504a2)) (q (w 0x2274003829b0722 0xa4602c803902ce 0xa7608a80f100e5 0xb8e10b84af02c1) (w 0x227c190c9651075 0x94c00f8c8b0722 0x210a198c059000e 0x94c19883438c4a))) (q (q (w 0x164003803902ce 0x1c1c8803305c6 0xe4444f43318522 0x175a1efc059075b) (w 0x136c34484f5010e 0xe441288039037e 0x85c00382a100b2 0x136c4378688810f)) (q (w 0x16dc00c8217037e 0x31b407b8087093e 0xf7c10b84af05c6 0x322c00382a10722) (w 0x1bac14e8059003e 0x1eec1288320810f 0x322c1488007010e 0xcc414e8059003e))))) (q (q (q (q (w 0xe40b38342810f 0xe602c800704a2 0xe43d981670031 0xa4414e8331010e) (w 0x11fc25c84fa8073 0x154c2f182e30592 0x21e01d80350066 0x1640038237125d)) (q (w 0xfd41c142918886 0xe4408642a18722 0x13c43448382821b 0xec2a9847f0722) (w 0x1252198c05908da 0xd0e34484fb0f36 0x21aa1efc5b91389 0xfa4003823706ca))) (q (q (w 0xd0c16480e107be 0xa4423f83310542 0xec0438553191a 0xa6c01c846d0c76) (w 0xe602c80070722 0x31b4347876112e9 0x1e041c8855300ba 0x12a401d829d128a)) (q (w 0x9741f6408780b2 0x25d415787950f76 0x43463680ff0ec2 0x12a44a287810722) (w 0x436043829d00b2 0x3fc0398b870735 0x1eec3ca839107da 0x97414e80590952)))) (q (q (q (w 0x4342578391055e 0xd1400c410d810e 0xe22086c29d021a 0x8bc4ba876107e6) (w 0xf82117c0070722 0xc8445c429187da 0x28438342918522 0x13dc24b84990b66)) (q (w 0x9741bf829102ce 0x1d8405482af12f6 0x1cc17180ff0232 0x434019802f04a6) (w 0x1641c884a9010e 0x8bc4a28781000e 0x20d2003c2410072 0x11ca017c33b18fa))) (q (q (w 0x26aa019c353019e 0x34941cf835f0506 0x16c6584039849a 0x9cc12882a880b3) (w 0xe441a80590f2a 0xbe3118391005e 0xe441c188e906bd 0x31d41aa835e8073)) (q (w 0x26ac49780230966 0x88c12888351a4a 0xe444e4059846e 0xa6c02c8795028e) (w 0x23ca017c02f046e 0xcc4d54039819a 0x93469288ff073e 0xdc28381608067)))))) (q (q (q (q (q (w 0x44c401807b0f7a 0x20d419d82a704ee 0x6c02d80f90066 0xce01786230722) (w 0xf2401cc03911cd 0x2a1c42f889d06a2 0x31f441a833b160e 0x16600388710d7e)) (q (w 0x1ce54383471a99 0xbc01980590f29 0xcac3b3402f9136 0x75469484148067) (w 0xb5c054405982ae 0x22c404d808782ea 0xe44375840510be 0x37c0b1800710e2))) (q (q (w 0x2842050c0f1022a 0x35341c280610782 0xe4407880a1113a 0xbc0038871022a) (w 0xe4402c402f8d7e 0x16603080f1022a 0x102a043c08701bd 0xe046bf81c905f2)) (q (w 0x22e4502825d044a 0xa1c07584a901be 0x324003839106d2 0x9dc07740a1822a) (w 0x2812066c391139e 0x33445c80f983f6 0x239c05080211022 0x3c4043886d11e6)))) (q (q (q (w 0x32408a80591a9a 0x16601783910256 0x28616b83fd0151 0x732066c3071afd) (w 0x16c153816104ee 0xe4434d80730f76 0x25ea086c4af00aa 0x144c2d38161005a)) (q (w 0x106418d8a23042a 0x7ac2a88054805b 0x19b43838cbd005a 0x1eec30683ff0722) (w 0xffc669879b04ba 0x1adc1a88d4d10ca 0x191c35f83910d66 0x12bc635810c805b))) (q (q (w 0x1c1a086c6470722 0x974306866d1912 0xc6c1e086af054e 0x14ec0f588ef1446) (w 0xd7c11b810d13ea 0x1afc1c8836101c2 0x164323802f0c46 0x164311802d0dd6)) (q (w 0x2902016c4a90dd6 0x2192086c7bb0216 0x18407088f30142 0x10540ea815f02b6) (w 0xe44086894d0782 0x4361c88cd68143 0x126c202818511e5 0x43403080a8828f))))) (q (q (q (q (w 0xb42086c39102c2 0x1acc1aa824b195a 0x434070836106ce 0x29a086c22303aa) (w 0x1054191831d07a6 0x2c1c41d810d0832 0x2a2053c14710ca 0x16c0b0809b19ae)) (q (w 0x46405387bb0216 0x51c43283910142 0x21a050c8b902ca 0x3c4458815d0176) (w 0x21941c880a1022a 0x22e2043c8b9028e 0x2861c882d91646 0x2bbc0548d830f75))) (q (q (w 0xb5c35680f71af2 0x28440440a78722 0x18410140a1814e 0x284257815d02b6) (w 0x12ba053c39105ae 0x18404d815f0142 0x42c4a683fd0152 0xb5c45c86bd014e)) (q (w 0x21da04dc39105b2 0x152050c007010e 0x202466980a10b1a 0x3dc0a2814104e6) (w 0x1c43b83910216 0xdaa050c09b0232 0x21dc033845f010e 0x21c23340a7800e)))) (q (q (q (w 0x21e0038877014e 0x38405088f310c9 0x1c43b8055010e 0x21c59184ae810f) (w 0x142c01b40879172 0x1eec03d82531626 0x31f441d83b7046a 0x26c3568149029a)) (q (w 0xe44257873f10ca 0x1c43b88b901ee 0x1d4a01bc0871012 0x94c55082ef17ea) (w 0x1eec3eb807b0e2e 0x1ab41db82350232 0x20ea04dc0f70136 0x3134432809b18fa))) (q (q (w 0x1c43b88b90256 0xde01b80871012 0x2c7a043c3910f8d 0xec12c409b926e) (w 0x35343dc863f0143 0x29e45b80370722 0x353404c8881116d 0x7d41af410b806e)) (q (w 0x4ac0168d25021b 0x51601b800710ee 0x22dc34d82b1046e 0x18404c83910036) (w 0x1841c8893c8293 0x353404c88b70d36 0x353441d8149006e 0x1eea0a4c10b006e))))))) (q (q (q (q (q (q (w 0x5245698cb300b2 0x353404c80610216 0x1c43b8391014e 0xda053c0370dd6) (w 0x944039409b8136 0x1ec686808680e7 0x1eec4048033126e 0xe4402c802d0c8e)) (q (w 0xdc375800710ee 0x1eea02cc03700e6 0x16414d82530696 0x18ec63e883b00e6) (w 0xe4405388b703ba 0x1a5c3804059806e 0x21c57780c706fe 0xa9c15880330f7a))) (q (q (w 0x2022019c33b0722 0x18343368033005a 0x188c2f486bf04ba 0xcec00888a7054e) (w 0xdc00388770722 0x191c45b80590062 0x1edc21f883b006e 0x3234228401180b2)) (q (w 0xef4118402d8012 0xb424c84bf00f2 0x353465a80610672 0x20ec00888a90136) (w 0x16401b80070722 0xc607880de8023 0xc2019c16b116d 0x184016849702fe)))) (q (q (q (w 0x22a404d8d4d12d6 0x16401b8391022a 0x1edc1c88032805b 0x353404c8059005a) (w 0x9340a24031806e 0x6c12c80110062 0x4602c802d087e 0x191c3db8699116d)) (q (w 0xdc1c880110696 0x32e434c401180b2 0x191c6698865116e 0xdc1c8801104e6) (w 0x20dc16c817e8023 0x37c66781c90aca 0x11dc2a5811d01de 0x151c0ae402d8722))) (q (q (w 0xc608e839100b6 0x9642a6801f0059 0x27cc562847704ee 0x257c00380311002) (w 0x3c4016c391023a 0x1c0168a4b0022 0x441c8811d12be 0xc64f08010805b)) (q (w 0x2a40e8801f1561 0x1844e7827704b2 0x4741c8815f00ce 0xb2019c0310022) (w 0xc40ea83c1082a 0x4600885470066 0xb6033855510e5 0x26b2019c75d0919))))) (q (q (q (q (w 0xc142094037846e 0x1ce32d84d280b3 0xfc06c845f012d 0xcec45340878c6a) (w 0xb631d802c8137 0xfcc34487611469 0x8441df40a7871a 0x14a206cc43b086a)) (q (w 0x13cc2f340df8a86 0x1a2420f81b681df 0x136c441843a8217 0x5162a2801e823b) (w 0x21a20a4c4af0d89 0x1544429415d8aa2 0x59e0b4827482bf 0x13420bfc3ff0465))) (q (q (w 0x325424641858b2e 0x1b941e285710ad6 0x6de1af823f06c2 0x6dc4178cef0d51) (w 0x72641783510dae 0x2104473823702d5 0x154c1b080e118d6 0x20bc1c8835100ce)) (q (w 0x1aa447086e282d7 0x73641786d704fe 0x1f740e6816b1069 0xa9a0b5c8130392) (w 0xdec1e0806111ba 0x5ac41882590f92 0x3320e4c8130722 0x281422a88bb1b1e)))) (q (q (q (w 0x8dc11f81c90bd2 0xda41b0835f0042 0x59440980110a6a 0x281406688ba8393) (w 0x1842c68840819b 0x33412c837b1986 0x1adc1a98355088e 0xe440b583690392)) (q (w 0x59440980110c5e 0x210431d805c8393 0x143c01d82730f2e 0x19c1c88c8d0022) (w 0x120c11b8b36839b 0x154c0e68941055a 0x143c1c886230076 0x72441a80670022))) (q (q (w 0x23dc42041cd9026 0x73412c816906f6 0xe440b581c9106a 0xd4c61b41c99026) (w 0x9b20e6c19b1afe 0x183c3ab81d1860e 0x114c127871b0c16 0x11f40cd816f06a6)) (q (w 0x188c2f4863b06c2 0x143407084c11082 0x2ca43df858109ce 0x14b4409816506d2) (w 0x20ec2a088350a7e 0x7d60e487dd0a72 0x49412e82371769 0x1fe4079860f02de)))))) (q (q (q (q (q (w 0x11f402f84530fd6 0x20c40b2850d117e 0x188c277863b0a5a 0x150441a870f0bd2) (w 0x7ee29c883b0a7e 0x74630581d10c1d 0x1dec3ab820388ae 0x93c11f819b0e36)) (q (w 0x150429c8165125e 0x110c111c5e90c46 0x14fc409870f03f6 0x150441a85391076) (w 0x1f740b583691082 0x1fe20fac1f50392 0x14fc2a781fb8fd6 0x168467b81fa845f))) (q (q (w 0x14e441d822f03ea 0x7243ee816b0a7e 0x9b41828d0283eb 0xc24180841283f7) (w 0x195427786a0845f 0x10644d186450636 0x19b411787850cea 0x1c6c3ab81fb0c1a)) (q (w 0x17a40b7824f047e 0x1eac64a84650c46 0x7ee0b2819b0f3e 0xf040578b6d0715) (w 0x1e1420c8415064e 0x7d40e487dd1062 0x15441e342318eca 0x2e7c27788430467)))) (q (q (q (w 0x90618d82ff11e2 0xf44128c15d1085 0x9042098b6f0782 0x1e7c0fd82590462) (w 0xda4420863b0336 0x7243ee88131062 0x1aec1a9808883f7 0x97c20c8045015e)) (q (w 0x19cc3c284f90bd2 0x15743788d1b1462 0x191432d85790ab6 0x44c36889a3148e) (w 0x1e643b28c950c5e 0x5940cd879f0f56 0x2261178674808b 0x90612e8ae104b1))) (q (q (w 0x17a43068c6300b1 0xfc6ae845e80b3 0x345411880590bda 0x204c42080890482) (w 0x1e7c3d58c950c5e 0x210c1ff81650336 0x7d40fd8835008a 0xda441881c90fba)) (q (w 0x2a6c20a404582d6 0x264418f823b0e26 0x1504027874f06a6 0x2e2c0b7835f117a) (w 0x20c431882471416 0xb6c39e404f808a 0xd9c45e835306aa 0x18c41238a0b06be))))) (q (q (q (q (w 0x1c4a022c04f008a 0x280c0b7404f9716 0x17a445d883513b6 0x20ec33b8d630c46) (w 0x16b42d788210cda 0x1c0c4348ca712ae 0x11438583f502ca 0x25842ae85ea82d7)) (q (w 0x195c35d80d111ce 0xd440b283610dc6 0x22ec41a41c98dae 0x20ba0fac1d91076) (w 0x21a42f4832d0392 0x7d20e4c4a70e16 0x21a442988830b02 0x1c40941f58e16))) (q (q (w 0x7d464187dd05b6 0x17a459481c90ff2 0x329c4ab866d0cf2 0x1c2c1fa816510d2) (w 0x1c2c63b41c9808a 0x21040b581c883eb 0x5ac4d1884282d7 0x8442a781d88393)) (q (w 0x1d3c3ee41fb89b6 0x136c43382970636 0x1b4413f8045076a 0x239c3fc816f105e) (w 0x204c3188a0305b6 0x8c60b588431082 0x15ac0f78b591701 0x13742e085c5096a)))) (q (q (q (w 0x19b432186710d42 0x195436888ed0b22 0x136c36342418a72 0x239c02f895c84eb) (w 0x71c3cd882f0f2e 0x1fe4120883b158a 0x59431d82751906 0x186c00387dd0caa)) (q (w 0x103c49a8841071a 0x335c06c4241808a 0xe3413f84db023a 0x24d41208835008a) (w 0x103c36881c90462 0x21040b58843008a 0x9640b480a68393 0xd440b28038814f))) (q (q (w 0xfa441783c11086 0xe60b581c9008a 0x336a022c4db1081 0x5ae32486ab061a) (w 0x10dc21a82050ced 0x18cc5b141c989b6 0x8c636b882e840b 0xa52120c35b1a95)) (q (w 0x11d200ec01d0042 0x239a141c6d30daa 0x167441d42918c56 0xaa42158396852b) (w 0x4ac0f6893503ba 0x894065873d1406 0x20b44a9888b04ba 0x154401082370072)))))))) (q (q (q (q (q (q (w 0xa761e088688537 0x231a14dc5510536 0x1b0c429883b0a6e 0x1f72150c039105a) (w 0x7ec475883103da 0xa9e2a8854f0072 0x89411488530529 0x280a114c0210542)) (q (w 0x14dc41d4295854e 0x3fc06580df0e7a 0xf044a9888b044a 0xa5441a801f0452) (w 0xe441685510536 0x3e2114c0210306 0x1b0c29b84551b1e 0x3e60108039105a))) (q (q (w 0x1b8c2f786430c19 0x4b40978283100a 0x90450e873d0e3e 0xd3c361835f0042) (w 0xcb4118429b8c52 0xe40f6883104fe 0x1d242e142a19026 0x17e432d86df091a)) (q (w 0x17a4153c6bb0daa 0xf0434d88751062 0x3254221811b0b16 0x143429485231116) (w 0x1cf42a380cb01a2 0x9ac40982a10fba 0x20ec11f829b04ce 0x60c00f862901f2)))) (q (q (q (w 0xd7c114802101c2 0xe441686c3069e 0x18dc50140f9906a 0x97414e89528537) (w 0xd3c1af80f90536 0x1cf207cc039105a 0xd8401081830542 0xa6e01c882d069e)) (q (w 0x315c36a83290119 0x90464a823f04fe 0xd3c36183610042 0x117a046c039105a) (w 0x77438283590b06 0x20ea14ec551007e 0xa7400f8a0501be 0x254c50e83c101fe))) (q (q (w 0x23401c882d08ca 0x161c07c408d9406 0x14ec2d683611652 0x1c0433c88530e06) (w 0x119401c882d069e 0x17dc485850c81bf 0x148c2c582a70886 0x34436987dd0a8e)) (q (w 0x14ec14d80e10542 0x1544472827f1062 0xd3c0b280df0e16 0x91c3178039105a) (w 0x17a4232801f047e 0x239414d822881a3 0x115429a851b09fe 0x20b40b280d11076))))) (q (q (q (q (w 0x18dc11f82470072 0x102459440d19406 0x15445cc803f0e12 0x15ec59440df8b06) (w 0x7c06f88408453 0x14b423285830a46 0xa6e29a883b0a76 0x20b2022c0451061)) (q (w 0x112150c03912b6 0x210c3688919079e 0x14b401c882d0536 0xab629a883b0a76) (w 0x25a168c29b1505 0xa044098a030296 0x56416283930a42 0x2c0158bcb111e))) (q (q (w 0x2ca4228866d0012 0x16842d484b70de2 0x85c2ed85d70b16 0x20bc1e083cf1062) (w 0xa8428689a91232 0x1b0c14d88430da2 0x14b42328039105a 0x20ec2a087dd0a76)) (q (w 0x25e16882ad0a6a 0x85c4218c6f1061 0x17642eb858b0b06 0x56601c882d0d86) (w 0x210c3688bad0089 0xe4416858b0b06 0x82c08987f8808b 0x1160ac80450bbe)))) (q (q (q (w 0x9fa0acc03f0e0d 0x2102140c8430da2 0x7c44583c102b2 0x1194293852301fe) (w 0xa9a0acc039105a 0x1abc3588071060a 0x325413f808d1062 0x162c420870b18b6)) (q (w 0xd3c361828102b2 0x20b42a380970c5e 0x3e442141598072 0x44c1b0819d0ff2) (w 0xe4416834f1062 0x2a416488128503 0x20b42d88ca714ea 0x6843fc42a78072))) (q (q (w 0x16d459182010396 0x72e14082a71086 0x19dc351821f0d4d 0x149c291811b003e) (w 0x56442082810396 0x12fc25b82a1008a 0x18bc2a384430dda 0x72e24b8465012e)) (q (w 0x151c0e582a10a19 0x26a4162882e8397 0xf0419a867b0632 0x210c1408b2904ba) (w 0x168450e888b0152 0x3fc08d85830b4e 0x11ac22985290a46 0x1b0c02284dd09ea)))))) (q (q (q (q (w 0x14342218039105a 0x25c31781cb0542 0x204a022c4650a8e 0x20b40b0839314ea) (w 0x2c8c421411b8072 0x8243c087f9194e 0x1140ac82810236 0x143422184510056)) (q (w 0x151c23281cb0542 0xae42080970c5e 0x268c64a85f30c95 0x11611f862f0da2) (w 0x115407289811abd 0x154407c80290ff2 0x4ac257850d0886 0x29d4409846508be))) (q (q (w 0x8fc472802101c2 0x18bc1af80451086 0xac41d834f012e 0xa601c882d0d86) (w 0x842df80e50651 0xf041e580d08237 0xcb406588311116 0x20bc08d87f90e7a)) (q (w 0x9fc64a86d70daa 0x210c046825d0052 0xd7c010823f008a 0x20b4361834f11ca) (w 0xac41d812b0072 0x42461840299082 0x1aec2ae86e48057 0xa2c3ac834c808b)))) (q (q (q (w 0x1b8432d848c811b 0x1b5c13f40d18e5e 0x5661f7882e8237 0x55c0e5c0ff1115) (w 0x806142870682af 0x20b210fc63102dd 0x1ca145c03914e6 0x79c3748c95183a)) (q (w 0x79e004818080e7 0x20b2150c4ef0009 0x292153c03901a6 0xd343af871b18ae) (w 0x28744a981b90912 0x154436440a5869e 0xab631781128373 0x106432d83cb1199))) (q (w 0x7ac29885bf11de 0xec01687dc858b 0x1544409886903da 0xf341e5884300e6) (w 0x20b442083c1079e 0x2d18072 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,9445732883617782431840),(3,106115154387097),(6,128657491853445),(7,1153061708312879291),(8,100616656592982),(10,128657491853459),(11,128657491853475),(12,131952268165252),(14,468396903785209861),(15,13423403111),(19,9371815286988483043454),(20,990886486289752108),(21,292184982579589072035701514265),(22,8892235975916099149920),(23,7379521881134630494280),(24,855784545856987222),(25,162185079373900),(27,108312969183336),(28,12282331180),(29,14362927207),(30,633883637795520631412775714968),(31,140203907735654),(33,36876591371252581406228503),(34,549504032302653490),(35,31133418919791601765507113),(36,257520848017082000808675057681),(38,702631366697082908),(39,19646741853858783801057284),(40,7416419872882147139732),(41,257522660667793041016351817732),(42,1966145),(43,572010483352477741),(44,4353927054535982325807),(46,1044945627757355141),(49,65289410679057909309145233),(52,9445602263284059545757),(53,4056937535863762914958918949142660),(54,122608030015637),(55,72844901930781154299084896),(56,4362584119),(57,3394493668829855727645),(65,127556637737062),(66,130857454321766),(67,1148550410493280358),(68,1648386740300103745),(69,1071984267951915110),(70,30829305676288553679716361),(71,42207877466684242042550380889711353982),(72,633891799004123791236437123168),(73,77379443782593027605930080),(74,222654191878160),(75,94563973275692),(77,72845197051656489550512281),(78,455617247499204227614418591817),(79,819750800901554279),(80,963879733946556583),(82,2150079035656061487385504899006468),(83,7416460417374965014630),(84,11678236816),(86,1947329218741984937039550105174036),(88,100067035111527),(94,77378373745326614822183049),(96,12819243169),(98,8560230603689764896913),(102,19608202268679229777363823904782696452),(104,224308560101466),(105,4362559543),(106,574464024742419781414476505113),(108,633883637795511625313234026592),(109,140202162569312),(111,631422265786137529933586235436),(119,8892235959972576501900),(122,77378373740823016268734560),(124,42540468476319836343984364521332768789),(130,3579064697305511960596),(133,5152328787182103580114116079329383),(134,162144981358911492),(136,9445881501854723326096),(137,851997),(139,968384431072108646),(141,6510157883),(142,72844901930778955745706080),(143,4649079464413601824814),(146,729663412841750553),(147,117658147291287),(148,941362834717261920),(151,436897547534540832),(153,400856105125077017),(154,16107651108),(161,8892303531561723437201),(162,119311441649767),(163,69823350923293),(164,7121271958906030162016),(165,463910897484898340),(167,9445602263284059578521),(168,1085496715094859878),(169,1080930987288141849),(170,128106527785063),(171,55616491349508645068455991),(172,9408708777334857482284),(174,1148550408882143328),(175,1148550410560585824),(178,119),(179,968384432145981542),(180,128106594902118),(181,58337607614451870141259933),(183,6979911716),(188,70729687561298432180314140),(191,77075957818478071586668647),(194,314468810054909132747471159324),(195,986392784549552285),(197,77380661380299580239257696),(198,105557411569692),(199,292184982579589072035701579831),(200,131957300658234),(201,869297544702009446),(202,468427692661350436),(203,8892199941622461702240),(204,1053963821054165046),(205,204819),(206,8523358263),(211,2150175606163239298660135277543456),(214,549474892626935839),(215,14811038588914364720537616),(216,396351403905458184),(217,1148550411030372542),(218,571991241227755547),(219,67076719263769),(220,1148550411902967904),(223,72844901930778955745534048),(225,105015038714000),(227,869297544702009501),(228,8892199942722308997216),(229,10133946423),(230,1992455547536340623364),(231,572022030372397118),(232,5963320608758734235036160794886178),(233,631414406808953235628243525785),(236,9445818454209255964768),(237,1765446791144415257),(238,132506788896870),(240,119687567288489461315674144),(243,981886983952621701),(244,486445941273673733),(246,9408659227293394673689),(250,1148550411902787767),(251,29017724844893168734535704),(252,131951865110587),(253,1085478024068178016),(255,88521357631584),(256,1148547112495464550),(257,443777057987330707907093976387748037460002),(258,328785315336847385),(261,88521223381088),(263,88521223315552),(264,106113677893728),(265,7674714822310257369228),(266,88520954880096),(267,106113677860960),(268,106113677795424),(270,9445881516149851037840),(271,4832174116),(272,4353895523839958990921),(273,3800430136938023157785),(275,549474892828336153),(276,8634071634175448580140),(277,3355648005),(278,824254399589310608),(279,7449616431),(280,102266125115436),(281,77077913267935373115048032),(282,102815948365981),(285,14610042008051426533401),(288,531454995149791251),(289,368681),(292,468396903785242629),(296,72844791169217829391826988),(298,360328107062009881),(300,100616656707686),(301,869298094726373530),(303,3800452665933491224649),(304,8892235973167320187033),(305,436900846807425041),(306,77378373745326616365867168),(312,66497856896837970941870227),(314,72846488400313838470504544),(316,96218610196582),(317,132507192090726),(318,5608481266640972120088),(319,8188076105),(320,5192893612132062823042779571748908),(321,26576117836),(322,140203773485158),(324,140203772993638),(325,11544076332),(326,58337644507924615806656540),(327,557097),(328,4685738737340166537237),(330,631422265232541544691582468133),(331,9445818439364976763033),(332,95668317397088),(333,1148512468952752172),(334,77077913231900528312369248),(335,132507191599206),(336,77380144785897673207316576),(339,94562362548268),(342,598045),(345,4827683956083218978377419389886519),(346,262474724015764295886441824260),(347,753741),(348,37935567306776),(354,3579082729298489434141),(355,1058450378654703779),(356,7969862727489610219665),(357,1067455377946534050),(359,2398355985198087471120),(360,4340933359064602626253332043628573),(361,118210990497894),(362,633902378027351097179710300196),(365,335901),(366,72543666613562221439320092),(367,7248601133),(368,27380899885),(369,7121271958905895845984),(370,1807979099599990407184),(371,855786745148686477),(372,7248355364),(373,1080961228892078239),(378,591806674035692040015498813580),(385,6174318621),(389,66498041368780108037496965),(393,47832917008409),(394,77380144776890474221011040),(395,6979911721),(404,4021867639109488623620),(406,1148550409084166301),(407,132503030833310),(416,14564270176),(422,217706389553168),(437,1085476374129746022),(438,1648378493828644910),(441,72845344643623477803466892),(446,1153061707037991102),(451,4888516331729359854560098967035924),(464,4686022466316049727514),(465,1148524020469555370),(470,453137137139603599034868752457),(477,70124191570778093102628966),(482,224852409786389),(490,531457195314110505),(491,531457195313979417),(493,436900847076179985),(494,141304358510688),(501,8117414157133615939717),(514,69823350923290),(515,77380661380312225159766112),(516,1153061708313092311),(518,7084410011900531949695),(523,132502896582758),(534,58337681405925716353327257),(543,108312768168068),(544,109412279795844),(547,57181181911045),(552,112163609419908),(555,179226167279687),(557,179227241136199),(559,14362935495),(560,1085496718383169638),(561,1085496717242605670),(570,217710416576588),(576,842268249416818790),(580,215507366297616),(581,224853215133712),(582,224307486343244),(583,2398355985198423097384),(584,222658218901580),(585,69826908110910),(586,112710814679172),(589,69823350923296),(594,1085496715363328102),(599,14563876960),(608,968384433085554790),(611,106115691405456),(613,38387896309796549945917471),(614,216061149134924),(615,220459195646028),(616,3911142140323983622172),(617,3911115109377417396240),(618,1841990940970098692),(619,112163609419913),(620,574470677118281420653844545669),(621,141303418986592),(624,981888085410554019),(627,114912724066400),(629,132505178579040),(631,132505178546272),(632,114912455172192),(634,132505178087520),(636,1783495275789672464),(640,77380144857966260482547814),(644,846776789799190556),(648,292172589650920822259486687236),(655,122610110759111),(663,1744463027303781914697658664108048),(670,436889297707253777),(673,14564384864),(676,119311441666144),(679,14832345184),(680,141304358903904),(694,4888645092303967447547556846813278),(695,121509793472608),(697,35667370430758769427734575),(701,14832853088),(702,121510732996704),(704,14832738400),(705,140202699579488),(706,140202699612256),(708,995415378107793505),(714,8707800064223880511621),(717,21103969179243074555277377280701726750),(718,463924643527991334),(719,12913288357382577635358),(720,122610245099616),(721,122610244640864),(722,140202699120736),(724,122609976205408),(725,141302210764896),(731,1144036915530088606),(732,141304291786849),(735,7248551965),(740,122610379268192),(741,122610110832736),(742,122609573568608),(743,842273747243344016),(744,119311038685280),(746,141301808111712),(747,9445723876418527690848),(748,9445732885817342951520),(749,9445732885817342558304),(750,9445732885816805687392),(751,8191345279406278180960),(752,141304291393633),(754,1148550411030372527),(757,477431043625099282),(767,35736275525641),(768,77077913403030167595253825),(771,1144003374653358099),(776,16107618453),(778,70125113998057619821199513),(779,21103644608691702721597055422102224912),(780,463922444504809545),(781,855785096552456294),(782,1071984266005733478),(783,855784545856962662),(787,31132127499067310207008772),(795,1148550407473381478),(796,1148550408412930150),(798,77380661375781136265306215),(805,2474746157535146725422042704134178),(807,77379369959587935748825184),(808,59377319256093),(818,846779545088639120),(819,38083524784860919274651664),(820,783714856452989024),(821,39881627066965892874516031786752123012),(825,1648378493627318318),(827,132504104607902),(830,855784545856987280),(831,1153061708313059424),(833,140200686117008),(834,1153061708111528111),(835,140200551866512),(836,106115691372688),(837,7121285486199130292377),(838,579426064126848921316006887557),(839,70125667436400930001584260),(840,106114751766686),(841,130307833036845),(842,8117553784117240504468),(844,72844569857852184573804680),(845,132503030800542),(852,6442934300),(853,106114550341789),(854,842273746169569427),(867,77380144848939819975647328),(868,9445881516151193395296),(870,9445732885817342435424),(871,122060220735590),(886,13423386765),(892,3837319124235667931153),(900,9445818455309774594144),(902,29318849486141356111101968),(903,1085485721185992800),(904,32040113293503725050454064),(905,1697253593662961614852),(906,217711490449505),(907,118761014403205),(908,218256078159876),(909,216056316706820),(910,27202085455049552476389380),(911,218255339962372),(912,294941),(913,3911115107729693491218),(915,26576109665),(917,348491517758051711296257923849546426105897),(918,3252489),(919,876636),(920,572010482077253648),(922,21103969179243074370805425244981051396),(923,77378373727311667429384349),(924,7932969247590541762704),(925,6107144212),(926,1254504710997364850692),(928,3252501),(929,3350805),(932,1842025578270933025),(934,2751701017),(935,328789163828871193),(936,6912581673),(940,3252519),(942,3350823),(944,106114751733918),(945,19345137664825822487494672),(948,3350833),(949,445905846233350148),(952,3350847),(954,53330676260889),(955,1807988108998335512592),(958,3252551),(961,1004372544080232510),(962,1783461189653897241),(963,38387305887873854989656080),(964,3911115109376611991556),(965,224307687669805),(967,3911115112128210075664),(968,999917878961954963),(969,571989591960363043),(970,900808995714924616),(971,774708206148550700),(974,52780517859356),(975,26642423826),(978,756693807639068712),(979,72543666586538431497871508),(982,1783484832576913453),(985,1144003375592931454),(986,729668911339962396),(987,108312969625746),(990,95668317429913),(991,128657491828933),(994,572004985391734809),(997,12819161143),(998,477902286077406527008382648477),(999,1807988108997664382992),(1000,60480052191273),(1003,97318390276254),(1010,729666712316706840),(1012,224308560142381),(1015,17046683677),(1024,864780198695960640),(1026,217710416633932),(1027,1053962173263609884),(1029,3911115109379162546180),(1037,65288783422205408773849233),(1039,32040113307022220983836676),(1042,77380144655278989489872992),(1043,118210990096486),(1049,633902075537673315431165706336),(1052,8892402609102311964774),(1055,1153061708514443366),(1060,218261246287909),(1062,70125113921492577663877265),(1063,968375087236587668),(1065,1153061706769350752),(1066,3732399173048902691068310027108425),(1070,837758600931737658),(1072,77378373754336014173970528),(1073,8633995063634928296069),(1076,1153061708514181222),(1079,77380144785897670455730272),(1084,572006085306015769),(1085,1648386740300103743),(1089,106114550341728),(1090,65893984305373307922112576),(1091,77380144857966262831390878),(1092,8523595838),(1093,4161200150),(1094,92369446019100),(1096,77380661380311123232104550),(1097,633902378027445694765205094590),(1104,69825834000439),(1105,57731557906280920406761476),(1106,105007722766361),(1107,72845197051658138817953945),(1109,5192893612434958468839279185895593),(1110,77380661380295731948413097),(1111,77379222417164391754752096),(1113,633902378027508755604878762080),(1114,6936696433976766726203),(1117,4353927053985891147849),(1118,565253),(1119,72845750530552538885849184),(1120,7121289991998049427613),(1121,1144035809843478556),(1124,52230963519519),(1125,106115422871725),(1127,3468384250457521315862),(1128,631406246448976874285229678736),(1130,65893984296366659362726035),(1133,884795),(1135,869294787264872476),(1136,892957),(1137,486445936642596868),(1138,450580),(1139,483364),(1141,77380144776882224662519904),(1142,572024230268117079),(1143,53330676531229),(1145,483348),(1146,409641),(1148,463904850171019305),(1151,409645),(1155,436900846807285789),(1158,1941725),(1165,117661167190105),(1166,999920078253711519),(1169,100065961246871),(1174,77380144857964063808299177),(1175,6912770084),(1178,97318120980524),(1189,16107651092),(1192,855786744947318931),(1193,4161200166),(1196,3691282452),(1198,8560118005450527997989),(1199,828762948092846230),(1200,753723),(1202,1040429),(1209,869297544769233046),(1210,8560118009301034098824),(1217,59243600899285455870197893),(1218,486445940938088525),(1220,846779546565206189),(1223,846779546565075101),(1224,26642636804),(1225,753715),(1227,69822948237334),(1228,77380661380308926557708457),(1231,571991241496346666),(1233,1040492),(1237,7248601124),(1242,7099155351487940967603626408411166),(1243,69823350890544),(1244,864780199165861952),(1246,8080646800015084748953),(1253,884835),(1254,7248609316),(1256,56826413392396192471875724),(1257,59380607975460),(1260,6161744002556537618502),(1262,11073372180),(1266,3246955742287815188500),(1272,314473646569893875051563532364),(1274,53330676416541),(1280,64878568857670),(1281,11544100901),(1282,56630687899686),(1283,391847256133091353),(1284,3691323412),(1286,450596),(1290,7248511035),(1294,3691298838),(1295,7416370333286044696709),(1296,3355680793),(1297,8188076061),(1301,860279345967980594),(1302,66497856833785376866992273),(1304,69826907979838),(1305,4353868500592994476102),(1311,131403183644834),(1313,71333560112250490903896128),(1314,753684),(1315,1040476),(1318,6509854749),(1320,72845197015620544632070284),(1323,131957100593356),(1327,1053962173263970376),(1328,7121294495598011400220),(1329,7121303500597303394344),(1332,9445818464105129156753),(1333,855785096552505513),(1334,1810559),(1335,968374536876777616),(1336,163859),(1338,450601),(1339,77378373745322217379725465),(1340,77380661380310575825158317),(1341,62870636617056572025176197),(1344,77380661164111403284799648),(1346,7896044202903877705786),(1351,292180448849484069200078495783),(1358,9445818464105330507885),(1359,38387305910397901178519568),(1362,92369177583640),(1363,1153061708514549950),(1364,1058450378654703789),(1365,1058450378587480221),(1369,77380661380311125580972207),(1371,1810554),(1374,716157013416116371),(1375,855787295844180131),(1376,56826007555017720392908898),(1379,8523710556),(1380,3246919708542524096529),(1381,8117414157133615185979),(1384,9445818464106941358256),(1385,55617339989819574940057736),(1387,4353823444802960932889),(1396,1144024266716463193),(1397,900819991233503286),(1403,628940037776913478527738871934),(1404,3959791642),(1407,65894427130811668216635538),(1411,842273747243442339),(1417,8117414164280642871429),(1419,995398333597196435),(1425,8523620381),(1426,1053962173263855674),(1428,1053962173263740972),(1429,4501537032623471943730),(1431,1053962173263904832),(1434,61662227405362346151051288),(1439,1053962173263822902),(1443,7248601129),(1446,617041529609068564),(1448,7969822190145161535621),(1449,1053962173263708200),(1452,572024230804463647),(1453,25993897523213369436422148),(1458,396351403905458196),(1459,905319193217540233),(1464,4353850486194484994118),(1466,483369),(1467,35737819144217),(1469,468400752277266437),(1471,531458844850053142),(1477,35736879570961),(1478,14905257468874591666192),(1480,69825297129531),(1481,3247018808627530489881),(1482,990910678700294285),(1487,69825834000446),(1488,774704900767686677),(1493,77380144655278988483362973),(1494,572024229194113079),(1495,77378373727307819138678941),(1501,38387305919409498479984711),(1503,855787295844049043),(1505,72846488485888830138253452),(1506,9445818460806594273425),(1507,57177826205704),(1508,53330676473887),(1511,77378373745326615426236561),(1512,6510043160),(1515,572022031244836955),(1522,91813382119446),(1525,59380607975492),(1526,118761685827679),(1530,8080520683829603762316),(1532,1351829),(1546,32071438946931713826949519468323864663),(1550,745501),(1551,794715),(1552,7969862735736215904406),(1556,77380144857950869198864553),(1558,8523685925),(1567,66498963701488990584733843),(1570,8892402629997261094961),(1571,77378373745322217379700889),(1572,122060220735686),(1574,571992890763608088),(1575,72845344643623477736407197),(1578,1369121227842822160),(1579,26642522130),(1581,6979878948),(1582,237587),(1584,811049),(1585,4353900032388126613551),(1586,131403183644839),(1592,8560081976655388672039),(1593,335892),(1597,884772),(1598,45),(1599,12482723869),(1601,6509797401),(1606,7416419880578258722952),(1608,450605),(1609,852013),(1610,107),(1611,2751668243),(1619,140203907358895),(1622,572024229798092847),(1629,1053962173935091798),(1632,69826908110942),(1638,3579082729848782200849),(1643,842274297670394025),(1645,869297544769233062),(1654,16107618324),(1655,3959660569),(1658,12483739699),(1667,794701),(1669,986392784616775837),(1670,59243748495756043683463301),(1671,1058452027922145455),(1673,7248552027),(1674,1148520721598955670),(1675,31435502800738821360656454),(1677,572024230804963375),(1679,16107765865),(1682,368660),(1686,7379400247656378327068),(1690,16107503653),(1693,35738289102889),(1694,7564011834922329342092),(1698,531454995149824019),(1704,598061),(1708,1053962173263577112),(1711,5354813653491273922465216791248900),(1721,3691225113),(1727,16322195845417702990692356),(1731,69825834000443),(1732,77380144857964063338397841),(1734,67401968339036117913903126),(1736,12483739684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2287748 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254a039c0730eed 0x2cc0eb807305fa 0xb141688413082a 0xab441a8039105a) (w 0x28c442142c59076 0x7642ef85510b16 0x15a4361841503aa 0x21042ba84ef0682)) (q (w 0x44a168c039105a 0x210c2a888690c46 0x15d416883c1079e 0xe44168841058a) (w 0xb163fc82ad106a 0x20b41e083cf04a1 0xa640ec42518072 0xb5e27785511332))) (q (q (w 0x6e438482290bb1 0x291a114c5510b06 0x8a442183cf05a2 0x20b43fc884109de) (w 0x20d429682c50072 0x18743cb42d1812e 0x45c01f881300ba 0x1884311863105a6)) (q (w 0x1f7459188430226 0x25c41a82d10eea 0x17616287f91082 0x8a62a284ef0451) (w 0x106425680b70f1d 0x15d40f585c70dd2 0xb1442084650452 0x1fe402e8c95183a)))) (q (q (q (w 0x27d4666807285a3 0xf341e5815f0aea 0x7c29140738782 0x23bc2a180df0b06) (w 0x2104168883500e6 0x20b402e82c50ff2 0x75c269405d8072 0x105465685770166)) (q (w 0x1b444db8a47173e 0x325402e8843079e 0xe441687f9183a 0xbf405981ae80bb) (w 0x254c4458413082a 0xe4416807394ea 0xf3453a877681bf 0xe441680df0796))) (q (q (w 0xa2c638824082bf 0x7844728a0d18ae 0x20d431d82d700ce 0xc6c3618c950052) (w 0x7b43ee88410822 0x210c0af83251026 0xe441680df079e 0x15a42e3854e835f)) (q (w 0x10440af80b7035e 0x20d20afc0df00ba 0x153c3ee88eb0052 0x1c4442081db0aa2) (w 0x1ba436a865b099a 0x210c1e5805d0dca 0x106464a80df079e 0x6be01c882d02be))))) (q (q (q (q (w 0x9440ec86230501 0xf3c421840f0aa2 0x57c20c81d501be 0x6bc2b48039105a) (w 0x15ac38841d79082 0x57c0d781d70ae2 0x57e01c882d192a 0x6be2eb86fb0bbd)) (q (w 0x210206fc3c101bd 0x57c14d88350452 0x21042a888ea83af 0x75c41d85390fba) (w 0xa6c41a805d0a9e 0x1ef40e941d782be 0x97415583330d36 0x18ec033873d0482))) (q (q (w 0x8411b8a03047e 0x20b436188e5141a 0x20ec06f81830072 0x75c29f87dd0a62) (w 0x1740af829b106a 0x17642082a7105e 0x17442183cf00e5 0x11d202ec039105a)) (q (w 0x291c42485f31656 0x268c32b865b06be 0xd3c36180738da2 0x57e01c882d01bf) (w 0xe4c3c484df10a9 0x204c1128a33126a 0x1b0c0238a0508aa 0x1744188039105a)))) (q (q (q (w 0x16b44494047846e 0x129c41d85890a8e 0x3943ee85eb008e 0xcb41f787f901ce) (w 0x1b9441786d30daa 0xd7c472802112c2 0xd3c41a80970c52 0x21043858039105a)) (q (w 0x174418815f1086 0x1ad415a40478ad2 0x8fc37f858b0c32 0x174418870b0c52) (w 0x190436486791076 0x11c2c0857b1652 0x20d41af88e50042 0x1c2c01c882d069e))) (q (q (w 0x20c40af88431082 0x2e843ee402180ba 0x1c2c010802901f2 0x210c02e88311082) (w 0x20d404b88e502be 0x21a2010c039105a 0x20c438586d702b2 0x844208ab700ba)) (q (w 0x1fe2010c15f1086 0x1f741b080e701f2 0x210438580210052 0x1744188835012e) (w 0x210c01c882d069e 0x8c438a402182be 0x1fe462b832d052a 0x18543ee80e701c6)))))) (q (q (q (q (q (w 0x325450189350c76 0x57c421805d1062 0xd7c11b83610042 0x210401c882d069e) (w 0x24d431d869e8043 0x175c2d281288053 0x1a0a01cc8830bb6 0x15242c188530126)) (q (w 0x5b468780a8808f 0x84407d81a30616 0xfa43e6405d8a9e 0xe82049c38d02d6) (w 0x19a204bc3510dba 0x92c1af40f983fe 0x1eb437187190d66 0x566182826c8253))) (q (q (w 0x8820afc3090ae5 0x13fc04a851b0376 0xc1c0e88d7f0eb6 0x5ae35f84550c16) (w 0x6ee0ef81f30911 0x148a0e9c58f17ad 0x41c26941d78a86 0x115412f851d09fa)) (q (w 0x11bc05a813c83bf 0x3cc3d940b58096 0x7b66778c7e83c3 0x8861ed8d1b0c2d) (w 0x22ca114cbc50041 0xecc01042318cc2 0x19e4203823084a3 0x9b619f80208463)))) (q (q (q (w 0xa0668d83db0911 0xf8a023c3dd008d 0x36a145c48d0ee2 0x15442ec4295803e) (w 0x2a3c2ce429b89de 0x14d436186af0d62 0xf7421d42a788aa 0xb161c982b5842e)) (q (w 0x1102168c5a50009 0xb5e00b800d002a 0xcf4063842705e9 0xbd6277864e85b3) (w 0xc0619f83b30871 0x2802185c8cb0d55 0x51c626430d8d7e 0xc8647089a2863b))) (q (q (w 0x1b4465683d1173d 0x1af40fb86f48647 0x1c5c2e88594864b 0x30fc04087e50352) (w 0xedc59a82350d2a 0xf041e487e104fa 0xc8c19087d9064a 0x1b944d185690caa)) (q (w 0xc864b280210da2 0x15c3f487490831 0x330202bc3230da2 0x7cc2de87870c86) (w 0x15c435e84130832 0x10442de86f483e7 0x30c2e743258d7a 0x20424a81a90b2a))))) (q (q (q (q (w 0x8d46858b35187e 0x1f7c3f0827d076e 0x10541e083cf0792 0x15c01081f3064a) (w 0x268c3ec85690caa 0xc845118c1f0dca 0x160c41f40578da2 0x29a401040c38aa2)) (q (w 0x1c0433688ba83e7 0x1dda190c3f50bd2 0xf0c24742fb85f6 0x42c053432586ae) (w 0x42e2d085da814f 0x2132193c6890869 0xb5631d82d5046e 0xa5202bc0570fc5))) (q (q (w 0x90439e418b8316 0x17e433d8a9c852b 0x2e32195c4430f7e 0x26d42e2432d812a) (w 0x91c00e80528663 0x1f640848808803b 0x14c1dc886080a7 0x1c142c185a50d22)) (q (w 0x160c293433987ba 0x8e414a433f8a86 0x4ac47988e7048a 0x211c00888188473) (w 0xa561778020848b 0xbbe2ba83030e41 0x76133801d1411 0x5ba181c74301d9)))) (q (q (q (w 0x47c18643438c46 0x212413584570daa 0x1cc40282410efa 0xd3c298865b0e7a) (w 0xd0c64a824f047e 0x47e0b2853b0a7e 0x1ba42fc8d13103d 0x188c2f48c95023e)) (q (w 0x47e29d8343049e 0x254a1a1c1bd1191 0x821a3c3070612 0xfbc21a42bb8576) (w 0x24d418584328697 0xc2e1da840f0042 0x1c1acc05510f9 0xd961dc842c86b7))) (q (q (w 0xd941bdcc910041 0x308407f888b0782 0xd6c42b805510fa 0x1c648885686b7) (w 0x5221b2c05510fa 0x53403086830b72 0x10b462383c102ae 0xd9401089350772)) (q (w 0x1c42b820906b6 0x18420a6c05510fa 0x53402a887d000e 0x5341c98358829b) (w 0x15c464a85ea829b 0x5340db87f282af 0x1b5c1c68857069e 0xf7421c41b786b2))))))) (q (q (q (q (q (q (w 0xc4c04b83c1118a 0x209c3ce892e86b7 0x150c286844308a2 0x58c491835b116e) (w 0x6a40d18b130102 0xee40db854f0422 0x5343f98183066e 0x6de1ac838d10ae)) (q (w 0xb8411e824b09a9 0x84125c35f11e6 0xd3c0a687f3036e 0xd64435838d10ae) (w 0xd641c68cec836f 0x620dbc1b701c2 0x34f2170c2351486 0x4a203ec0fb00fa))) (q (q (w 0x8f407183c50f16 0xd3c1af8c1f06c2 0xfac03e88628253 0x4a42a7821100ba) (w 0xed42078a430042 0xb8458b866a80bb 0x103c1da839d0322 0x1f447f802080fb)) (q (w 0x64402e834f1182 0x215c20783b5073a 0x5343f98359071a 0x66c0ab405d836e) (w 0x21ac4738961183e 0x15443e805d0616 0x21aa03ec14d0fe6 0x54c42b86d711a2)))) (q (q (q (w 0x844106805d0252 0x5343f9805510fa 0xfdc02e83b50616 0x55e02a887d0d56) (w 0x21ac36b815300f9 0x1aac10883f702ae 0x5343f9805510fa 0xd8407088b480fb)) (q (w 0xfd43418cf500ee 0x8449a83b90866 0xe74207807d00ba 0x54e1a8824a80fb) (w 0x1f603e814d0fe6 0x197c57c855f09a1 0x1b5c46d86e50cb2 0xc2c094885682af))) (q (q (w 0xed41f7809307ba 0x1fcc03e886b00d2 0x1f61ac805d029a 0x252a062c25d0189) (w 0x1a22094cced038e 0xee421981a900ee 0x6de2078021126a 0x215c0d18163012d)) (q (w 0x55c01081b70772 0x153c462805d0306 0x38403e85b90422 0xdec42b41c78252) (w 0x21ac1da80930f4e 0x84409480e1038e 0x24e03e85b90a9e 0x55c0108935175d))))) (q (q (q (q (w 0x21ac20781830422 0x4a602e809300d2 0x25c0da87930e39 0xd8407180e907b2) (w 0x1cdc0db415786a2 0x55c0a988570042 0x307c52380e10ad2 0xd44094835f06c2)) (q (w 0x60c049806910d6 0x1fcc03e88c500ba 0x149a02ec359029a 0x1740fc40698a86) (w 0xd5c1b0407d90d6 0x62404b409390d6 0x10ec34188c512c2 0x21ac05e83bf066e))) (q (q (w 0xb8c0a484af0592 0x39c3f982170726 0x24c070805d101e 0x265c462409786b2) (w 0x52407f809707ba 0x38407387f30726 0xd6402e880f0126 0x39c4a5409390d6)) (q (w 0x1c3f9805d101e 0x1f4049885706b2 0x203c0738cec80fb 0xf7431e809380ba) (w 0x841d98c83118a 0x17440780e71a4a 0x25e03e805510fa 0x196c32b873b0bd5)))) (q (q (q (w 0x1cc4d1872106aa 0x17440780e7012e 0x1afc03940978d7e 0x21f40038857069e) (w 0x2f604b87f300aa 0x197417789350569 0x203c05e88c507de 0x21f41c9807d00ba)) (q (w 0x4a604b87f300aa 0xbbc05e83dd1189 0x15443e805d101e 0xe4c03e8021029e) (w 0x25c3f9805510fa 0x4a402e880f0ca2 0x15443e800710ae 0x257204bc0970fe6))) (q (q (w 0x21f41c98d1f00ce 0x238a05ec62100aa 0x2f411f8c950652 0xd7c47280eb18ba) (w 0x1c42b8c1d069e 0x174407805510fa 0x21f40c9809280bb 0x1fcc03e809700aa)) (q (w 0xedc010405d80ba 0x24e1dc802080fb 0x8204bc33d0041 0x94c01040bd8676) (w 0x52633180208253 0xefa0a6c6610041 0xbdc010414f859a 0x55e178802082a7)))))) (q (q (q (q (q (w 0x8203cc0790041 0x204010407f80fe 0x62617980208103 0x820c9c3370041) (w 0x1ec01041b5857e 0x6de176802080f7 0x820e3c2c10041 0x1d401041f9857a)) (q (w 0x1de03b802080eb 0x8211ec5cf0041 0x28b4010424b9312 0xad6555802084a7) (w 0x8215ecaa90041 0xcbc01042bf94f2 0xb261668a3e8583 0x82170ca810041))) (q (q (w 0x2c1c01042ed8d16 0xbc6348802085df 0x82179c8d50041 0x2eac01042f7910a) (w 0xcbe62780208617 0x8219bcabf0041 0x2b04010433b95ee 0xd6e26c8020867b)) (q (w 0x8211ac2350041 0xb34632436586e6 0xdee4e8802086e7 0x821bfcd0d0041) (w 0x2b4c01042e785ce 0xe2646580208703 0x821cdcb130041 0x1404010403d807a)))) (q (q (q (w 0xe862528020873f 0x821d9c4810041 0x99401043b78776 0xee63eb802084cb) (w 0x820c3c1870041 0x23c01043bb89c2 0xbae16682ea811f 0x821dec8910041)) (q (w 0x287c01043bf8c02 0x3d607a80208787 0x821e3c8870041 0x26c0104027804e) (w 0x36616680d88137 0x82118c2310041 0xc0401042cd85b2 0x8619c802085b3))) (q (q (w 0x5400681250fc9 0xb3c0388844824b 0x104c20a8cf50166 0x1c0411883c10d0e) (w 0xefc0a686a309ea 0xa9c32542cf8cf2 0x17a43118165069e 0xa9e40188090ff6)) (q (w 0x14ba092c0170249 0x105409e81b11716 0x18340ed8469039a 0x150445d8059061a) (w 0x1eac39e816f0112 0x33c4c881130e36 0xd9c1af88bd06a6 0x32542f48a0d125e))))) (q (q (q (q (w 0x183202cc1650c46 0x3152044c87b02b2 0x104c20a8c630166 0x1eac3ab8089019f) (w 0xd544c8871b0eca 0x93c2f4862302ca 0x33a089c247047e 0x33e0b286230bd2)) (q (w 0x1ba437184b10505 0x6c631185e90bf2 0x211c42282510a11 0x76e02e8828839b) (w 0x5fa060c0c10d45 0x6ba093c3ab024e 0x2a20bfc54f01f2 0x1c0c09286810b5e))) (q (q (w 0x6220d7caa70e02 0x626160814d038e 0x2d4a180c01110a1 0xf040c343398292) (w 0x1c9c6838282830f 0x33d4530850887a3 0xf421ecc40f069e 0x1b8a1efc19b0f3e)) (q (w 0xd8411186b30bee 0x22e4387805911ca 0x21fc0958ae90a72 0xf86639853f09b6) (w 0x1f411a8271087d 0x11343ce886d0676 0x153c63e80590a1a 0xf8407080e71022)))) (q (q (q (w 0x1c3c29684db10fe 0x22e40958ae90a7e 0xc6c19542718a72 0x143420c80f90b42) (w 0x153c43f81d90bb2 0x384073881103f6 0x188c13884ef0a5a 0x14e445c870f0bd2)) (q (w 0xcae0958ae90a7e 0x21fc1b38c950225 0x23941b0881103f6 0xe3441543e18fde) (w 0x349442c824701ea 0xf8e472836703da 0x14e445c83e10e1d 0xcac0958ae90a7e))) (q (q (w 0x39c461850c8657 0x33c43f43e181c2 0x1d943ab82750112 0x53405e81090f62) (w 0x20ac1e2871f0e36 0x9340cd813f027a 0x1904123823f049e 0x10422187bf125e)) (q (w 0x188c2f4848508fa 0x13bc19581650076 0x28721e2c8b90682 0x195462243eb8212) (w 0x18c412389cd0526 0xfac42c82591056 0x13bc13d846104ba 0x121c1f08b4c8527)))))))) (q (q (q (q (q (q (q (w 0xcac1e282930f7e 0xa4e45c834109de 0x2f424280a10555 0x91c12680411056) (w 0x21641b3813f046e 0x21b2050c32b11ca 0x1aa420a8c7d030e 0x39c40881fb10fe)) (q (w 0xa4c1a084ef0142 0x18ec18b882a8143 0xe5a0c3c4650c42 0xda435282a909b6) (w 0x183c0e8866d04ba 0x1dec3ab84570c16 0x934415871b017a 0x8dc123823f049e))) (q (q (w 0x188c2f4819b02de 0x61c050850f0e1e 0x594095846509de 0x20441da81968143) (w 0x23cc1f1885910da 0x6a20c3c4db11ca 0x1dda0fdc2110126 0x279409f8b650096)) (q (w 0x2041b2413f85fe 0x7fc07c81250576 0x1f419d82b51a16 0x20442a786a910da) (w 0x4ac09f80e101ce 0x106420a8c930782 0x28444e862f0656 0xa4e07383e2827f)))) (q (q (q (w 0xc2c43683c11595 0x153c1088093004e 0x354413682931022 0x227409f887f09b6) (w 0x230a050c3df0142 0xe341c3413f83c6 0x33bc4084293868a 0x22744368d510126)) (q (w 0xe3421d80a707d2 0x136c05081d5032e 0x33bc43640a7868a 0x354404982511022) (w 0x4b40c3430b913a 0x59405083c106ee 0x29c42c834f068a 0x1a943268832814f))) (q (q (w 0xc2c27786c70c76 0x136c1a280a700de 0x782037c0a103aa 0xcec11a807d0736) (w 0x2044354886d18fa 0x21fc053c1e3027e 0x1be05081d500de 0x2042053c1d5014d)) (q (w 0x1974073886d004e 0x91c4e6836711ce 0x20ac31880a710fe 0x21b2037c0a100de) (w 0xf440138c5711ce 0x7c443f819b18fa 0x28403781e51022 0x286128834a80df))))) (q (q (q (q (w 0x1d8a053c99311e9 0x4fe0e7858f1a36 0x132c26687350501 0x11d44c881650a7e) (w 0x2941348672830f 0x25438d87630f5e 0x74c184828107b6 0x132c0c381cf0b1e)) (q (w 0xe12052c1650a7e 0x16144034187871a 0x78626d82f483a7 0xbc20f1c0bd0d8d) (w 0x45c34741e58b4a 0x45e0b4806702ce 0x220c38181e505c1 0x20fa0b3c3ef07ba))) (q (q (w 0x19cc378416983a6 0x1e1c04a855b0f5e 0x1af41918a4707a6 0xf2411340958da2) (w 0x156c37841d38dba 0x74e0e9831c83cb 0x1d6462b826f0481 0x19cc0f2832883e3)) (q (w 0x1b4419189a3148e 0xffc0ae41e582ca 0x32541ef81e51022 0x315c3d5824f047e) (w 0xaa41c887d90336 0x8dc40781dd017a 0xf420f2c7f704b2 0x8fc407815d03e2)))) (q (q (q (w 0x1c440883c10796 0x239412381651142 0x361c40841f18ffe 0x203c0f286390ffa) (w 0x91c3fb81f10ff6 0xc7c3e741e58ffe 0x41c3fb8bc71716 0x145c28c836b08d2)) (q (w 0x15042a1880908be 0x110c39e855b0a1a 0x119413f84470e46 0x32540b2816f18b6) (w 0xd4c35c86b70d66 0x38450687fb06aa 0x264c2b4880f06ce 0x23b40c241f186be))) (q (q (w 0x214404866d0de2 0x18e412c84c11022 0x18c431787f71006 0x1b8c25a81f10c42) (w 0x1acc4c987fb101e 0x79464a835f141a 0x61663e87ff02ca 0x2dc426884ab1a2d)) (q (w 0xee403c815283cb 0x5ec0ba80a905e6 0x5d61d483ab0576 0x200c69685350a35) (w 0x1e14564417b8d7e 0x17dc123822303e3 0x33c27c83230dc6 0x44c1aa8c570eca)))))) (q (q (q (q (q (w 0xd9c1b08c950d66 0x89e0c287ff11ca 0x43c018802d02f5 0xf4c22982270fb2) (w 0x1d5c06781d10782 0x44c3b287150e8a 0x93c62b871b101e 0xd4c1aa888d048e)) (q (w 0x32543fd86b30d72 0x1afc472836106ce 0x1ffc0c285e90c46 0x2022087c0e10063) (w 0x110c30c850d0a86 0x1aec1ae892f02de 0x1b942b4855b0aba 0x17a431186bf0daa))) (q (q (w 0xa9a113c031030a 0x22442981e306d2 0x33c2a8823f0782 0x1ea440880590fee) (w 0x291c053875d0ed2 0x203c268848d099a 0x188c35f86550cb6 0x1ffc64a81850bd2)) (q (w 0x1342053c10f044e 0x29c2fc86e90962 0x6142f48623044e 0x2022053cc95021e) (w 0x1434232854702f6 0x110c40586b10196 0x7a42fc86e318ae 0x6142f486230bf6)))) (q (q (q (w 0x5ba0bdcc950062 0x1b7c13f82279092 0x614311856902f6 0x1f646838c1f07a2) (w 0x2dc386417b87be 0x1d24388811f0b8e 0x8fc067815f0112 0x291c4c9835f048e)) (q (w 0x13343b487a902f6 0x307c6838759091a 0xc464a80a707a2 0x188c35f87ff021e) (w 0x1974018c1850bd2 0xc416f81848113 0x28c440840318112 0x22601883c107de))) (q (q (w 0x6ca053c5430f21 0x572067c03107ea 0x220c0ec88030642 0x201c2c083f50e16) (w 0x1b0401881f50b0a 0x329c06785831012 0x28ac04340cf8062 0x1b0c3a8815d0186)) (q (w 0x5a2043c0cf0ff6 0x1cac47c8149029a 0x1fec018870b0782 0xde2087c087019e) (w 0x99c33682390042 0x21c087815d0fa2 0x1fec361803106ae 0x85c1cc4021819e))))) (q (q (q (q (w 0xfbc14681c90872 0x33c3fd80310e16 0x843fe4087850e 0xfc3824021810e) (w 0x19dc3a886830b4a 0x1c2c010826d0692 0xd0415040218062 0xc340c588091a5a)) (q (w 0x1c14441866d007e 0x21e018870b0bca 0x13bc45688ab0071 0xa72087c70b0682) (w 0x14e428e810f1a5a 0x16142c1880900a6 0xb143ec80870b16 0xd1406787fb0d86))) (q (q (w 0x21e01880210fee 0x43e25783931035 0x3fc087833f00a5 0x1ff4441835706ee) (w 0xf041f783f70d06 0x1b0c01087f7010e 0x8601880cf0ff6 0x14ac2a2801f0c6d)) (q (w 0x111c31340878a4e 0x200c31788390bd2 0xdd412e85450a3e 0x18ec6c440cf8d86) (w 0x2b442308806821f 0x57e018834503ba 0x14a42a380cf0fb1 0x1bf4087815f003e)))) (q (q (q (w 0xdd412e80870b5a 0x2ac3fd83570d86 0xfbc34183f50ffa 0xc41a2870b0782) (w 0x3c08d87fc810f 0x46c01040cf8062 0xdc41158626821f 0x1ff468a87fb06de)) (q (w 0x2a412e80ab021e 0x33c33686810c1a 0x7c29485470fb2 0x3fc2d880211006) (w 0x188c35f80310e16 0x19405440cf8bd2 0x1efc2748999090e 0x2b420b4c63b0a8a))) (q (q (w 0x5a4067803f03ba 0xd142d685b1100e 0x1c2c07f8087154e 0x51401f40cf8062) (w 0x33c38285270a56 0xc438580ff010e 0x33e0d98030810f 0xfd43fe8b7f0ff5)) (q (w 0x51601883c107de 0x8a403c82a302a5 0x31f412880a10292 0x874403810f0ffa) (w 0x51455380cf0b5a 0xc41a2870b0d7e 0x1b0c0a240a1810e 0x57c12c88690ff6))))))) (q (q (q (q (q (q (w 0xc4385803f0812 0x26408840cf810e 0xdf440381690146 0x2840a28803154e) (w 0x1c2c04380cf0d7e 0x2ec16c40878062 0x239c2a2847f0ffa 0x110c35381550ea2)) (q (w 0x22345a3892f0caa 0x13b41a480870fee 0x2a9c1be8807043a 0x1c04336830d08a6) (w 0x286018870b10d2 0x3fc413811b1005 0x1b0c1ab814511f2 0xfbc1fa87fd0ff6))) (q (q (w 0x21c3fb80a10782 0x3a043c0210062 0xf42050c0310e16 0x239c36b86e31092) (w 0x284067c7fd0177 0x38c38f40a18042 0xf940f7876d0272 0xb5405481ab0cce)) (q (w 0x1f640298a070456 0x9a43fb834504c2 0x103c1a787d104d6 0x14c4018870b0dd6) (w 0xc3469686810042 0x1b042f4860d04ba 0x188c33680871012 0x942029c0a1007e)))) (q (q (q (w 0xe3c1c6812718fa 0xfbc02987fb19b6 0x183412e8031073a 0x21c40486c10bd2) (w 0x28401f86230cda 0x1ca010c021019e 0x2044029c6bd06a2 0x259412840878042)) (q (w 0x1ff401088110062 0xd1c39840a1810e 0xd0c36883c10de6 0x8440886bd0112) (w 0x131c05583e90ff6 0x33e04387fd0062 0x136c2a1821910dd 0x162c0268809019e))) (q (q (w 0xfa426380890ff6 0x21c3fe86bd0062 0x61a026c0211022 0xd7c3da83d901ba) (w 0xeac01882370252 0x31f4050804d066e 0x2a2044c0870ffa 0x1ed403a807f02f2)) (q (w 0x9b4044815302ea 0xcdc1d580310712 0x31f402683a9038e 0x1b8c32a80870ffa) (w 0x8440880a10da2 0x136c44182d880ff 0x1fdc446821e8113 0x2044368807f04fe))))) (q (q (q (q (w 0xe2402680890042 0xc404387fd18fa 0xfc3524021901e 0x188c31881db09ea) (w 0x2dd463f40318c42 0x188c01f81da809b 0x21e03788c480ff 0x84401040a18fea)) (q (w 0x18c415c8c5a819f 0x2843f7812b048e 0x43e073802081bb 0x1be3fa806f03b5) (w 0x3744158859000e 0x56c030822c8223 0x1aa2030c29902c2 0x153c01041278fde))) (q (q (w 0x57e2a7833a828b 0x1fbc63e80210416 0x49e070812710da 0x8410580f70675) (w 0x15a443687ef1a4a 0x49c1b08a4506a2 0x1eca037c0dd00de 0x3dc43683c305de)) (q (w 0x1fbc0108bd118fa 0xe440378067191a 0x20ac42c80870fea 0x140c1bf412781ba) (w 0x81c03b825316a2 0x1ab403e823d0f66 0x46c63e886d05de 0x20ac093889d0722)))) (q (q (q (w 0x3dc037885901ba 0x69a0b0c0870fea 0x15d4369812f05fe 0x288c0f589f511de) (w 0x49c44e81610042 0x21c3fa80110a62 0x21fc06e882b10b2 0x23a037c06f0222)) (q (w 0x2efc3d9807b17ea 0x1f411a82370782 0x21b4506807103b6 0x1fbc01082870236) (w 0x8d4303408780de 0x93c11f886d0e7a 0xd3c506836101a6 0xf0c03787ef0042))) (q (q (w 0x4ac07b8087113a 0x21e63e87ef0042 0x18bc4368c93004d 0x824028889d0236) (w 0x3dc043887f0726 0x56a013c7ef0042 0x1bc47280e10396 0xe4c1a2843b0782)) (q (w 0x840af886c80a3 0x3843f78c9101a6 0x1be43f806f11ca 0x9c257802700a2) (w 0x82c3f7802080a3 0xa1c0ed802700a2 0x76c26d806e80a3 0xa1c3f780210416)))))) (q (q (q (q (q (w 0x20aa013c051004e 0x9e050802701ba 0x82028c0930041 0x15d4286806f81ee) (w 0x29d442540878ad2 0x16c220408f903a 0x24e105802080b7 0x1a32050c5e906d5)) (q (w 0x118c1698117137a 0x34e2a680670c76 0x2d4a06ec4ef0465 0x19dc0df40f78af6) (w 0x45e094837a8223 0xb2093c18d1031 0x540928b530882 0xb42006c017001a))) (q (q (w 0x2aca097c0a91106 0x33bc40b415b866a 0x58610b8a7682bf 0x24627580910629) (w 0x2d20b4c4ef0d49 0x18bc066816b0206 0x2472066c455140a 0x55414f41038b46)) (q (w 0x194a0b5c6a70d46 0x160400b417583f2 0xc441648166802f 0xf2007c3dd001e) (w 0xe8a0b3c2bb1106 0x39c692400f801e 0x5e612883b50042 0xb0c01c857b002d)))) (q (q (q (w 0x5e41d1800f058e 0x4ac1f788531236 0x3e29f83dd0a5a 0x2094277815b025d) (w 0x15a450a88b70caa 0x3c43283dd0a5a 0x4ac48d853f0a72 0xe465388b6802f)) (q (w 0x14e4296801707ba 0x5e095891b0a7e 0x13c40bf8cef0041 0x14b400b868307ee) (w 0x246c29f800f10ca 0xafa00bc5390256 0x53c45b84ef04da 0x153c2c080171976))) (q (q (w 0x246c29f83dd0af6 0x4be0958539001e 0x53c45b814902b5 0x32ec27385d70422) (w 0xfdc0078685002e 0x4ac48d812f0072 0x14b429c853f07ba 0x161414d88b6801f)) (q (w 0x246c29f852d001e 0x3e097812b0a72 0x19fa00bc53f008e 0xa243824039850a) (w 0x1b342ed86831106 0x160452f404787ba 0x7c01c80470af6 0x3c2c1801701b6))))) (q (q (q (q (w 0x150429f852d07ba 0x5e16d881c801f 0x840be88a50761 0x125c00981b5046a) (w 0x18840b7403992ca 0x1af4378866d0d42 0x11e4b281490da2 0x77437185f70445)) (q (w 0x91c40e856d048e 0xb040a484eb008e 0x162c4b288791136 0x9c36886bd0b52) (w 0x14fc095891b0b06 0x5ac1c68738808f 0x1b8c47286551096 0x220c10c802101ce))) (q (q (w 0x22bc2eb86770422 0x1b4444d84eb09b6 0x246c00780270b02 0x4be095852d0a7e) (w 0x75c05380390881 0x21e4677884b10be 0x25940a484c9089e 0x177c0e0821b0172)) (q (w 0x1604013889b09d6 0x14b402385270a7e 0x21c4010812b1236 0x30c44d4039825e) (w 0x14fc01c80db003e 0x217a01cc12b1236 0x75c22082350936 0x259443c884b014e)))) (q (q (q (w 0x177c2a8827103aa 0x1c5c44d84eb0e12 0x246c29f85810072 0x21c4023852d0256) (w 0x2bfc1d84039825e 0x217c15a81c712a2 0x1bd44798c7d0782 0x16840138a5f0da2)) (q (w 0x14fc296858b0b06 0x4ac0b2891b0072 0x54400b404781c2 0x15dc3c440179136) (w 0x291411f819b192a 0x297c2ac812f8e42 0x6c07d8021002e 0x29c0eb8795003e))) (q (q (w 0xe429f80e1008e 0x4ba00bc12b1236 0x1014438404781ce 0x30c01388ff03f6) (w 0x5cc42f83511136 0x58c00f80470042 0x15642d0856703ae 0x1bb4095891b0a7e)) (q (w 0x143401c84510036 0x622023c52d002e 0x217c44d807d131e 0xd4376896500a6) (w 0x14b400b850d08a2 0xd601c804714be 0x246c29f81b91135 0x307409740a78256))))))))) (q (q (q (q (q (q (q (q (w 0x9c01a802101ce 0x6c0238a5f014e 0x14b400b850d08a2 0x8d442f40178072) (w 0x38407e88f318fa 0xe429684510a1a 0x5c00580130256 0x8041e081328017)) (q (w 0x7c491856714be 0x160c06d806910e2 0xe448d853f001e 0x3e095800b15d6) (w 0x4ac00580df15d5 0x29b4005c00f004e 0x3c0538026801f 0x2c01c857b14be))) (q (q (w 0xa44479400b8a7e 0x15fc010400f869e 0x6e36888ec802f 0x8201ac1a90041) (w 0xb2c0a940399a16 0x582023c257052a 0x9a034c34509b6 0x17fc09e40a78b06)) (q (w 0x3a43cf87130f0a 0x8fc5bb836101c6 0x222c1e5834f06be 0xcbc2a881ae81b7) (w 0xd3403e80ab06b2 0x1e7c17f83c110ca 0x208c20c84150d52 0x8dc06d8109025a)))) (q (q (q (w 0xd840718b7706be 0x4ac207818314ea 0x2cac26840db869e 0x1b94371865b0be6) (w 0x8fc19440fd992a 0x217c11e884a825f 0x154406e803101b6 0x1fc1ac83bf0186)) (q (w 0x12c42fc862f0c46 0x9c09786e909a2 0x3f435786d10daa 0x103c1af822b048e) (w 0x31f40cd81830d52 0x2d4a018c165192a 0xb3c1df86a309d6 0x1544089803f077a))) (q (q (w 0xd3c64a8c7d0dd6 0x91c32a840f06b2 0x13e203fc6b30dc6 0x9c191888903e2) (w 0xca42ac855b00fe 0x66c127835d0f3e 0x1b8c4c98353192a 0x3345ad407f8d66)) (q (w 0x188c057816f027a 0x1eac3c2836d0832 0x3a40cd879f0e26 0x13c0b2832306ce) (w 0xc8c44486f107a6 0x5941b380e90dc6 0x8c41d08cf4809f 0xefc35184eb024a))))) (q (q (q (q (w 0x9c02c8551007e 0x13442ac855b009e 0x196c03f836701ce 0x264c37183590caa) (w 0x1acc35b8353069e 0x325463e812b081e 0xd84018810e809f 0x18342cd4031809e)) (q (w 0x1bc41e98d7f0ab6 0xc8c43c86f3148e 0x154433680270da2 0x2f431d81e30d42) (w 0x93c123824d0a72 0x150400584ef047e 0x195c32d86550062 0x5942fa819b0be6))) (q (q (w 0xa0c1a78044809f 0x1c3c3cf85eb0446 0x17dc0cd804f1046 0x59432d86570be6) (w 0xc429c85410016 0x1e7c0d84045848e 0x1b8c359836101c6 0x1661178672809f)) (q (w 0xf041ff813310a1 0x9c061815d10ca 0x14e437186d10dae 0xf7c02a804f0062) (w 0xc6c06e8026809f 0x1642ad84190de2 0xa0c23a81370c46 0xd7c0b789930f56)))) (q (q (q (w 0x196c0cd879f06ce 0x13c1ac80450cae 0xc42a0800b081e 0x9a018c16507be) (w 0x71c32940458aa2 0x1560868366809f 0x6ea02cc07d0041 0x54a03ec37505fa)) (q (w 0x2641dc80750252 0x132401b815280ff 0x3943c4403780f2 0x16a4293409981d6) (w 0x161401340af8246 0x33607c80208187 0x34d2005c5410015 0x1d41bf40db80ba))) (q (q (w 0x3961a2827481bb 0xb72074c54113c9 0xe4403040eb84da 0x3e629f810480c3) (w 0x1bc2082c6cb1175 0x14d404e410d8d7a 0x43e2f481e8813b 0xa02039c6bd00e5)) (q (w 0x1c2c01341138996 0x4ce1ff8026825f 0x9a09bc6fd004d 0x19e4013403f807e) (w 0x56e3408026827b 0x9a0aec3f5004d 0x16c4013416187de 0x5ae2d6802682c7)))))) (q (q (q (q (q (w 0x9a0bcc3f7004d 0x100c013417b87f2 0x616200802682ff 0x9a0c3c285004d) (w 0x1694013418987ba 0x66e38280268317 0x9a0d3c701004d 0x1bfc01341a98e06)) (q (w 0x9e38380268357 0x17820d7c6eb0b6d 0x1bac2dc41b18dd6 0x5c60b880208367) (w 0x820b6c16d0041 0x161c010417382e6 0x20604080208373 0x82079c0f30041))) (q (q (w 0x82401041bb876a 0x72610380208383 0x820e5c20d0041 0x1ec01040fb81f6) (w 0x1de03b802080f7 0x820f1c1fd0041 0x15bc01041e98afa 0x7c6107802083df)) (q (w 0x820fac1ff0041 0x68401041a38346 0x6960d280208343 0x5f2010c19f0041) (w 0x60c0a7417d8306 0x11401f869c829f 0x67e0f886648307 0x7e61a08d5110e1)))) (q (q (q (w 0xfa0fdc10510ed 0x3042eb41fd82aa 0x69c18780a909ea 0x70a060c13d0ca6) (w 0x1b340d485db02b6 0x17a408241c38356 0x806336803f03ff 0x172c35181fd0d4d)) (q (w 0x56c0d341fd8682 0x21c40ff8876840f 0xd042a1866d007e 0x15ec06181c30356) (w 0x150c0fd88708387 0x2cbc2f487090682 0x6ac336813d007e 0x5341e341c38386))) (q (q (w 0x7fe34d8c2883f7 0x2a40f884f1018d 0x200402f807b022e 0x5c40b983b90776) (w 0x30a02fc05902da 0x7a42b38103081a 0x7bc0cf81a48207 0xc3c08182f70102)) (q (w 0x16402f83ab075e 0x40e0b981a280bf 0xeba08bc1b51001 0x1640da83bb02e6) (w 0x1bc0a2850c833f 0x7be09981a683d3 0xd2104c2db0319 0x1dc0d2420b80ee))))) (q (q (q (q (w 0x83601f8838834b 0x257c0a0869910f9 0x26e4139839117f2 0x83e1c6861a8283) (w 0x5600a81771579 0x2cba0bbc15d0351 0x9641544125824a 0x136c496421183ba)) (q (w 0x2a210dc63b09de 0x84a0bcc17b02f2 0x5e40a784f5036e 0x75a034c06902c2) (w 0x82440c41d7814e 0x15840d781368427 0x6be48680050d46 0xd210ec1710345))) (q (q (w 0x51c63f421f8dda 0x87e10f81e8828f 0x23fc4cf80b305f5 0xf2424d8413035a) (w 0x111a059c3510dba 0x111c0b741ad8d6e 0x2e5401a405580aa 0x88e0a28543019e)) (q (w 0xea2114c1710755 0x62421d422d8576 0x4bc0d3422f82ba 0x29ec0a94231807e) (w 0x1d603a84c30972 0x6aa119c03110ed 0xc3401f41ab807e 0x75c0cd84530cda)))) (q (q (q (w 0x1dda11ac045014e 0x8e629d841904c6 0x69a118c1790461 0x132c11041a782ba) (w 0x196c4c280d08443 0x16642cb8a9f0916 0x31f41d0885a847b 0x544422425380a6)) (q (w 0xa3c0598817033a 0x51c037850d0886 0x195413d8965009e 0x51e52385691346) (w 0x94c01880570a8e 0x27c46c38a8484af 0x51c1d084af183e 0x1b440b2864112ca))) (q (q (w 0x15c52389a3096a 0x51e129803104ae 0x104a129c0770151 0x95e69d895305ca) (w 0x5b602c816d0755 0x1dc03785690069 0x4cc1fd80a9148e 0x8b2130c05907fa)) (q (w 0x5fc0b6422d830a 0x98e1b9838282db 0x2a2133c219179d 0xbc419342698396) (w 0x99613281e30396 0xfc35284f50461 0x9c63618ad684d7 0x2b60568b590271))))))) (q (q (q (q (q (q (w 0x2060dc80810069 0x4e633687d1007d 0x9ce21c85cd0d45 0x9d62ee890d0d45) (w 0x175a09cc13909ea 0x30c0bb41af835e 0x12bc037821e84f7 0xe34219421f828a)) (q (w 0x5ec17842818326 0x8b40544283886e 0xa260e581e3050b 0x72c0f183890151) (w 0xa3e09982bc851b 0x774135c18904d5 0x4644b94291868a 0xe3c14b8111029e))) (q (q (w 0xe3453588828223 0x62c0bb411982ba 0x4641178761052b 0x220a08cc38d0312) (w 0xfa4128828119ae 0x6141034297871a 0xd214dc0a9040f 0x94e0b6822d04a6)) (q (w 0x68214ec16d0151 0x62c061805903ce 0x176c10f86ed08a2 0x24c02281d9062a) (w 0x12bc0f4806f028a 0x31f40f3c3590343 0xa8e17488708543 0x7ec1e38149165d)))) (q (q (q (w 0x176405480c302b6 0x13bc1a081f503e2 0xa9e0a2804503b2 0x176c27a818b0535) (w 0x6aa14dc0450bae 0x177426e825508aa 0xa6c2a181fd0466 0x7c414241ab808a)) (q (w 0xc6c02c81ab03ea 0x1954473874f10b6 0x51415388710546 0x21f415087e3048e) (w 0xc463080548357 0x6ac02ac631048e 0xc43ed41ab8486 0x6ae15081ab1032))) (q (q (w 0x4f40c585c903f5 0x7f60a4812483eb 0x9560fd81f30249 0xec214dc1490991) (w 0x98e0f7813304c6 0x29c2150c577056d 0x307464a87890132 0xa84390823f049e)) (q (w 0x1720d5c1ab0133 0x96410642a1808a 0x3741bd829c8547 0x32440080fb00f6) (w 0x110c22286d50f12 0x1cbc11b823f049e 0x1644e98beb0dc2 0x37646d885b033e))))) (q (q (q (q (w 0x4a4114c2291001 0xd214ec19f00b2 0x1dc0f8880101f6 0x5b41d580a902e2) (w 0x1640a2824b0266 0x3f4473424b833e 0x59442d83510dae 0x11405381c281fb)) (q (w 0x66c6c688388387 0x9c408483c104ba 0xad60b2834f140e 0xad4423824b01f9) (w 0x70c43b845f0402 0x11415388710016 0x6ac0f387e310fa 0xfc0b488708387))) (q (q (w 0x11431086230c5e 0x5a604c81c2808b 0x5a20e1c25d0481 0x1a720f3c8471922) (w 0x15ec4868b2f027a 0xccc34980910b02 0x1140a884ef0306 0x26ac438887d0c42)) (q (w 0x9340fc8d51139a 0x5a432e81e70356 0xa12022c1ab0542 0x21ba048c05902da) (w 0x7743524169842a 0xbc151416d807e 0x7c401a418388be 0x7c602c821e83cf)))) (q (q (q (w 0x6ac02e80990341 0x1dc0f341a198fa 0x1f8413e80590122 0x31f404c86a9028a) (w 0x11602280310342 0x135a0d0c38f04c9 0x175c17184b708f6 0x12bc037838f03d2)) (q (w 0xbc20d5c145019e 0x5f20f3c22f052a 0x25cc131827b022a 0x10dc088814f05d6) (w 0x85c1c7815d0876 0x30c6ac41118312 0x13d40f981fb04ea 0x5a405381ae822b))) (q (q (w 0x6240bd817909ea 0x160418a4169842e 0x7d40a680c082fb 0x5f40c580c316a6) (w 0x3da060c0450312 0x3040cd85db027a 0x76c136816902fa 0x29d43ed8217095e)) (q (w 0x5e2060c0450312 0x62421c817b022a 0x31f406040f784da 0x5745ba88448183) (w 0xe3c6c8411582c2 0xbc421c843b04a2 0x5a610b81890316 0x66642b813d0331)))))) (q (q (q (q (q (w 0x5a40cd85db02ee 0x85c0c48247095e 0x1fca08ac045022a 0x14421c416984da) (w 0xb6402641af819e 0x5740b481af0fe6 0x69a026c0450312 0x134441816982b6)) (q (w 0x62408a87df0fe6 0x79a026c0c1008a 0x20543ed838f042e 0x304022804d0312) (w 0x6aa08ac243009b 0x62408a88150222 0x30602680c1008a 0x176c27780a71235))) (q (q (w 0x1f6a088c52d0bae 0x13602680c10486 0x219429c8109119d 0x1442060c58b014e) (w 0xf5c1ea832d16f6 0x18c4060811586ae 0x21aa060c6c30782 0x1b0c0608139022a)) (q (w 0xf043188189081e 0x2ac0bd82f102c2 0x2cfa060c1790432 0x30c09b81f303f6) (w 0x6642ee411589ea 0x215c27a811504ea 0x5e417882190182 0x306022818902f6)))) (q (q (q (w 0x6bc12380e712b1 0x4e61cc843a81cf 0x6240c582f101cd 0x7ec0a48b3e81cf) (w 0x39c42b815b078e 0xbc409c88830b9a 0x4ac0c4818b0186 0x1140c480c10352)) (q (w 0xbc43a681ae8183 0x3040c4815d0316 0x4d2073c045009a 0x39c0bb40db81b6) (w 0x13402281890182 0x7cc0fd8b528183 0x6240bc813709ea 0xce2073c0c30316))) (q (q (w 0x17340ad83c703f6 0x30c0c581891106 0x4d416c81ec826b 0x9b40c480e7035e) (w 0x208a073c04503b6 0x1a9c0aa8a070a92 0x1413a890d007e 0x86427a83570bba)) (q (w 0x5740bc8817102a 0x1140c483c102c2 0x56c044815e826b 0x39c09a819b035e) (w 0x62406081db04da 0x22da026c04d008a 0x132044c857140e 0x188c13540c18486))))) (q (q (q (q (w 0x62c33b89cd0c42 0x66c4d5803e81cf 0x57412681db01ce 0x19740608c91102a) (w 0x1360228189009a 0x3da060c15b0435 0x8643ef805d1922 0xe4c0ae813702f2)) (q (w 0x1b401a40e78836 0x1b60a28077034a 0x103c0368c910a11 0x5740bc821902c2) (w 0x2882036c0450836 0x584073806d19ea 0x1b6022815d009a 0x197402e82df0521))) (q (q (w 0x134036826700a2 0x39e02281790312 0x7cc0fd80691ab1 0x5e40c484f50d46) (w 0x11402e817b0ec2 0x7ec1898cba80d3 0x17427a811503e6 0x5ec0ae83c100d2)) (q (w 0x13409b80c3014e 0x39c02281790312 0x1b413380e7029e 0x5e402681610312) (w 0x1740264069808a 0x1428285dc80db 0x8640c4806d09ea 0x16034804502f2)))) (q (q (q (w 0x62412881670751 0x1b60c980f480d3 0xa44053c65d05bd 0x1a61c9806901cf) (w 0x62403480a700d9 0x75c48d40698522 0x44448680e5003e 0x1b61c982910312)) (q (w 0x1e465d820114bd 0xf1c35382a5059a 0x175c0a1890d03ea 0xa4401d83450312) (w 0x1e627a80c30316 0x1a940db82a5018d 0x8043f340a7878e 0xd04072c1ed0fda))) (q (q (w 0x2a427a8079014e 0x1141c983450312 0x63c15940798316 0x7b43f687df0fce) (w 0x162c03c815b0182 0x62401e81af18fe 0xa4435f83450726 0x24342ee403d808a)) (q (w 0x66c07286c709de 0x6240d78393007a 0x1b411a8045068a 0x6bc0348c7f0dae) (w 0xf60228189068a 0x5246ac8d73167d 0x9cc061814d00db 0x220c213815b0336)))))))) (q (q (q (q (q (q (w 0xd140c481af007a 0x1407380450726 0xf6022804d00ba 0x66c06181fb00d9) (w 0x3640c483450d46 0x56c067819b0b9a 0x4740df843b0146 0x1741a28069007a)) (q (w 0x1402680450312 0x1602680450232 0x31a01ec193035d 0x242022c0a916ce) (w 0xb6c02a404d8392 0x12342ba830280d3 0x307c1aa89930046 0x196c47a836718b6))) (q (q (w 0x18c41238c7b0cae 0x1a603482128047 0xaf4026808116a5 0x1b602c806f0266) (w 0x1b4c26980ab0121 0xf2c1e685710ad6 0x1e603886e90dc6 0x154c02680630121)) (q (w 0x3334269406380de 0x1b7c1e583cd0cb6 0x1c403c86d50da6 0x18c40e827f0a76) (w 0xe546488325102e 0xe40364063902a 0x205c63e813300b2 0x1f6c04c80630176)))) (q (q (q (w 0x18e109800500d2 0x18c0028c83024d 0x2062031c0630062 0x13412940698062) (w 0x13e0c3804e809b 0x13201cc1330071 0x216a036c05900de 0x4f432940798176)) (q (w 0x5c59782f7029a 0x28e02e806d0372 0x21c053c9750f6d 0x19c31d88a7191a) (w 0x28c03c40c18aa6 0x2a2051c0990fc6 0x5fc0c28375018a 0x17042c580270782))) (q (q (w 0x77401f86a109ba 0x1ec058806a8187 0x1ae0a9815700ee 0x5c404888a30755) (w 0x30c03581291002 0x211c1cb834f0456 0x67c09581650a7e 0x1fc24a40b180b2)) (q (w 0xeac0488b2f02e2 0x2c4099828f0072 0x1640cf80dd0caa 0xa6a058c4651906) (w 0x2a45978077017e 0x17e40b1816b0886 0xf0443b876b004e 0x9e44a982711a8a))))) (q (q (q (q (w 0x59415882a904ba 0xe8401f81dd069e 0x5ac0158876804f 0x4940b985670b16) (w 0x9c0358149029a 0x320c02c89cd046e 0x211c1a7822b08ca 0x9e095853f02ca)) (q (w 0x9a015c6df04fd 0x15ac2b88569072e 0x9e09580b10056 0x2cbc0a484ed006d) (w 0x9c14780390122 0x16405885690056 0x19404840279906 0xa3c01c8124806f))) (q (q (w 0x25744058397094e 0x344c5f589d3004a 0xdc02e863b00b2 0x27a012c72f10e2) (w 0xd3c15780c3045a 0x1960b28847072e 0x1efc03b81b91785 0xa3c01c8091165e)) (q (w 0x24d4012865500ca 0x17431d8059033e 0x2f0a012c871006e 0x2cbc3df80770292) (w 0x16414780390122 0xd3c4ae835e80cb 0x15a40328847072e 0x21c431d8037004a)))) (q (q (q (w 0x24d402e853f004e 0xa72012cc830256 0xe5c15882af0f96 0x9e01b8065108e) (w 0x9c0dc80170249 0x188c31783a110e2 0x320c03c80250c42 0x24d402e80a30256)) (q (w 0x1f2012c063000a 0x4142cf40278822 0xbfc43d823904de 0x3b403880270482) (w 0x1c445e489cb049e 0x31ec472823f069e 0x11d43ac8741099a 0x12443d784cf0f46))) (q (q (w 0x13201bc6c31a26 0xbfc1f3404d80b2 0x16f42c98419082a 0x3b406583010a32) (w 0x12343a08771006e 0x236c29d828708ea 0x31ec12785711a26 0x1b8c35983610d62)) (q (w 0x21c2a38c9502ca 0x1ba44e585f90886 0x1ec4c140378b7e 0x32422187e50122) (w 0x8dc12787890bf2 0x8fc64a8d071396 0x67c13e8d1318f6 0xdc2df88db0fc2)))))) (q (q (q (w 0x95c1e584d2806f 0x242032cc1f1792 0x1ae02c815300ee 0xe4400884550421) (w 0x1cb46af806b108a 0x1941e880bd050e 0xd7c22382370bee 0x258437289930d5e)) (q (w 0x196c32b865500ba 0xdc015853b199a 0xbfc0de877680cb 0x27d44778907199a) (w 0x1f629d857503d6 0x1aa032c28700ca 0x46c0ca87e1046e 0x19432d807d0caa))) (q (q (w 0x17405e8287006e 0x1b4c40585f8806f 0x93c2b8856b0d5e 0x19663d86e90dc6) (w 0x9bc05b811f0b8d 0x9041e5870d004e 0x1cf403887110eb2 0x291460f83d1099a)) (w 0x264c1af823f049e 0x196c32b828702ca 0x2780ca 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1032288),(3,106115154387097),(5,13422501913),(6,596757829139700009276807847976),(7,69822948237356),(8,100616656592982),(10,8633995048241497014419),(11,14832853020),(12,131952268165252),(13,69826371133527),(14,3837386677679315820568),(15,13423403111),(16,6936696432327499284508),(17,6509895704),(18,105561572507692),(19,3427984743865149311603495519092760),(20,633898146676459621266194169900),(21,59929894035529),(22,8892235975916099149920),(23,7379521881134630494280),(24,532505),(25,162185079373900),(26,8117414157133011845148),(27,418461818279136050366885756952),(28,8080520683831348412444),(29,14362927207),(30,77378373754325563443871772),(31,132507191197798),(33,36876591371252581406228503),(34,515043811359191457726523973772),(35,3813553572380284487839487563431980),(36,257520848017082000808675057681),(38,66497819850220287285362716),(39,8707921651516134178860),(40,106115556016156),(41,1040443),(42,4362412060),(43,105563317854232),(44,103916398542876),(45,7342565338744137859209),(46,1966249),(47,4077239755833068784226820845568028),(48,65288746551240207293907040),(49,12886278270),(50,59380608016456),(52,105564390883353),(53,71333523232270391506731036),(54,8117409649683616595996),(55,10268876828),(57,1040434),(58,547231461749161824470487310380),(59,79724055724060),(60,105565599309888),(61,77524495597596),(63,8707709972439318437932),(64,7564011834921724510236),(65,127556637737062),(66,130857454321766),(68,8855401025760561348633),(69,1071984267951915110),(70,30829305676288553679716361),(71,109963377967176),(72,842252303611559964),(73,88520954478620),(74,38387305941917050518102032),(75,106114751537196),(76,29),(77,72845197051654290191622188),(78,55617339782617703566205001),(80,1085476374129746019),(82,1416263395515990553143316945655287030508306436),(83,574463724614227013619386826888),(84,11678236816),(86,172883715516334503723625408615818176151572),(87,972895729294237792),(89,69823350923304),(90,31435318265738588806365201),(93,794683),(94,132503030800428),(96,4888558421993185298372170158448733),(102,95668316930076),(103,106113677393948),(104,224308560101466),(105,72845713637062192443629670),(106,574464024742419781414476505113),(109,1966266),(111,1040439),(116,328785314934104084),(117,8117436684470956949532),(119,8892235959972576501900),(121,10000424988),(122,77378373740823016268103724),(124,436879402505281556),(125,10000310300),(126,864793389479493660),(129,66499000599488434413928476),(130,495452590436966473),(133,77379370009135779463561312),(134,69827176546398),(135,59380608065541),(137,970583378696047932070993559640),(139,58035339193981577246277676),(141,6510157883),(146,1053962173263904920),(147,105564391079964),(151,141303418986622),(159,21103969179240354066210741961038741520),(160,7084373975955278045248),(162,14831845404),(163,1085496715698495590),(164,132507057627180),(165,463910897484898340),(166,132507057872940),(168,1085496715094859878),(169,8707709976288884260908),(171,8707709976289287110700),(172,10846969271807239315490),(173,132507191599230),(174,106115691372670),(176,106115691405438),(178,119),(180,9445818439364641153150),(181,122610245099646),(182,77380144722825286043811942),(183,6979911716),(184,102814740275228),(185,120409073868828),(186,1071986469458272300),(188,106115691053182),(190,9445818452010501144672),(193,596751783846424556296855339080),(198,105557411569692),(200,131957300658234),(201,106114751733804),(203,8892199941622461702240),(205,1153052361390276734),(206,8523358263),(207,102815276302364),(208,77378373745326064595730460),(209,8117414157133414563868),(212,140752388079742),(214,57179504009221),(215,77378373754329411734568988),(216,141300130111585),(217,141303351337057),(218,102815814148140),(220,14832738332),(221,106115557187612),(224,106113677860892),(225,752166012648071187),(227,129205167022124),(229,106113677795356),(230,6714903105095889944604),(231,572022030372397118),(232,5963320608758734235036160794886178),(233,8523358267),(236,9445818454209255964768),(237,1966120),(238,132506788896870),(239,160630891546948053393114602613965475487760),(240,8892321545959897243744),(241,106113677910044),(242,19608263130766042024916703137822720028),(244,972885281919991836),(246,12482486297),(247,1153052359041409150),(248,60453190783675085569228828),(251,29017724844893168734535704),(253,77380144857965713075453996),(254,72846525442434518561783852),(255,77380144857950869198807198),(257,443777057987330707907093976387748037460002),(258,328785315336847385),(259,1153054008308785278),(260,12885426217),(261,66497856775233633371127836),(262,8892222449174096887910),(263,869299193969451110),(267,106113677860960),(270,66497856896837420582068252),(271,7379544394184964964380),(272,21103969179243074370800930443997315144),(273,64987142371213894069518364),(275,1787996129591099464),(276,475426405998835754361472679964),(277,3355648005),(280,1085473622733078630),(281,117660629778457),(285,14610042008051426533401),(286,2576168109073719360588377139560464),(288,531454995149791251),(290,7084238822330750910504),(292,468396903785242629),(298,42540184515157140817214318021784510508),(300,100616656707686),(301,869298094726373530),(303,3800452665933491224649),(304,57733107793128813471563804),(306,77378373745326616364810268),(308,869290396399943708),(310,132504104607788),(312,391843407506751513),(318,5608481266640972120088),(320,58337681405931213911490604),(321,633883637721715637969776263212),(324,58337607614439221931376668),(325,2150158270166100473065945606504478),(326,869297543224590364),(327,8670816494190054064172),(329,596745436358619193754777755668),(331,7121285486198861332524),(332,95668317397088),(335,132507191599206),(342,598045),(346,348489191548117768183586251275385755328537),(349,102816082649132),(350,1058450378654703660),(363,128657491853511),(365,335901),(371,855786743873511468),(374,7121285486198257819692),(390,7382818886),(393,47832917008409),(398,69823350923288),(408,866596112242148767599620784158),(414,56826007541490426420412460),(416,14564270176),(428,1966272),(429,574470677118281418454619693100),(437,1085476374129746022),(448,55617339971801877559967788),(463,77380144857966260213563436),(470,453137137139603599034868752457),(473,842266049990410284),(475,70124191552760394246045740),(483,77380144857966262831267884),(488,3244129),(492,106115086311452),(493,436900847076179985),(518,7084410011900531949695),(523,132502896582758),(543,108312768168068),(544,109412279795844),(547,57181181911045),(557,179227241136199),(559,14362935495),(570,217710416576588),(585,69826908110910),(586,112710814679172),(599,14563876960),(611,106115691405456),(613,38387896309796549945917471),(614,216061149134924),(617,3911115109377417396240),(621,141303418986592),(631,132505178546272),(634,132505178087520),(644,846776789799190556),(670,436889297707253777),(673,14564384864),(701,14832853088),(704,14832738400),(720,122610245099616),(725,141302210764896),(735,7248551965),(742,122609573568608),(746,141301808111712),(749,9445732885817342558304),(750,9445732885816805687392),(751,8191345279406278180960),(757,477431043625099282),(782,1071984266005733478),(783,855784545856962662),(787,31132127499067310207008772),(830,855784545856987280),(836,106115691372688),(871,122060220735590),(892,3837319124235667931153),(903,1085485721185992800),(909,216056316706820),(912,294941),(919,876636),(926,1254504710997364850692),(935,328789163828871193),(942,3350823),(958,3252551),(961,1004372544080232510),(978,756693807639068712),(991,128657491828933),(994,572004985391734809),(1024,864780198695960640),(1029,3911115109379162546180),(1060,218261246287909),(1063,968375087236587668),(1070,837758600931737658),(1093,4161200150),(1119,72845750530552538885849184),(1133,884795),(1135,869294787264872476),(1138,450580),(1139,483364),(1145,483348),(1158,1941725),(1175,6912770084),(1196,3691282452),(1200,753723),(1224,26642636804),(1225,753715),(1233,1040492),(1254,7248609316),(1260,6161744002556537618502),(1262,11073372180),(1272,314473646569893875051563532364),(1282,56630687899686),(1284,3691323412),(1286,450596),(1294,3691298838),(1304,69826907979838),(1315,1040476),(1318,6509854749),(1320,72845197015620544632070284),(1323,131957100593356),(1329,7121303500597303394344),(1335,968374536876777616),(1362,92369177583640),(1379,8523710556),(1426,1053962173263855674),(1449,1053962173263708200),(1469,468400752277266437),(1480,69825297129531),(1481,3247018808627530489881),(1487,69825834000446),(1494,572024229194113079),(1501,38387305919409498479984711),(1522,91813382119446),(1526,118761685827679),(1546,32071438946931713826949519468323864663),(1558,8523685925),(1572,122060220735686),(1579,26642522130),(1598,45),(1599,12482723869),(1601,6509797401),(1606,7416419880578258722952),(1611,2751668243),(1632,69826908110942),(1643,842274297670394025),(1658,12483739699),(1677,572024230804963375),(1708,1053962173263577112),(1721,3691225113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2287748 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x211442f83910135 0x8dc013806b00e3 0x2f44b0899306be 0xf42013c0650caa) (w 0x19401386df044e 0x9e02e80370132 0x212436b806b0fc1 0x19540b7823707a2)) (q (w 0xdc03280270132 0xaaa013c05d017a 0x90412e820d00b6 0x1cf401f861d0192) (w 0x8dc127823f11ca 0xde0b280bd141a 0xd7c11b804d00e1 0x1ba437185690d66))) (q (q (w 0xde037803711b6 0x60a026c06d1089 0x1341c880c1109e 0xd7c47389930ad2) (w 0x2f401b85f5141a 0x1bc31786230c42 0x17d41af403780ba 0xdc2ba85bf1326)) (q (w 0x315c0e182a8806f 0x5944728a0d046e 0x2f41b4839707a2 0x964042404d80ba) (w 0xfc310804d0fbe 0x9c01b805d0c46 0xc40128063000a 0x15a42e34025804a)))) (q (q (q (w 0x9663e8024804f 0x9a201bc0310fbd 0x81c21c81a9038a 0xfe09781610376) (w 0x10d421e81cb02f1 0x16e1ec835e809b 0x9a202ec1cb0461 0x1440d0406383c6)) (q (w 0x4b4013803480cb 0x11ba013c53f01c2 0x1dec198845b0262 0x40462b871b0f42) (w 0x232035c23f0212 0x2874445853d060a 0x256407c806b0276 0x1ae29f834f0456))) (q (q (w 0x1b602681c10505 0x1b402681930fb5 0x4bc0ed407180a2 0x2944047407180e2) (w 0x5e440b80770236 0x4bc136843902c2 0xe3c0ed81c100a2 0x1463e80250726)) (q (w 0x384479827c80fb 0x2360288288810f 0xea40b981c71ab1 0xfc0ed408f8756) (w 0x1f6c0c980bb0fc2 0x140128c7d00fa 0x584046843280fb 0x1f4038409f80a2))))) (q (q (q (q (w 0x1c604c8c7d004a 0x91c318814b0039 0xe3c123805a803b 0x295a02dc071004a) (w 0xb6c02d407d802e 0x9f401a405b80e2 0x1dc0e5849500ea 0x2440478171012e)) (q (w 0x239c3f0819f04b6 0xe6404c815d00a2 0x31f4012805b154a 0x1f202dc071050e) (w 0x3ac00e8081009e 0x10cc284806f0322 0x103c435816105da 0x144036812f0382))) (q (q (w 0x13200ec24711ce 0x136028812f04da 0x91c526801d0fe6 0x94002807100b6) (w 0x3ec040401d98fa 0x1374013806a809f 0x189c42f816d0c5e 0x1dc445822b01de)) (q (w 0x205c4228cf50156 0xf040b0815d02f2 0x9b409780510872 0x217c15a8864804f) (w 0x1740ff816b0076 0x142401f8399164a 0x66c028812b081e 0x1a8c0a481fb0842)))) (q (q (q (w 0x2a40ad826d025e 0x205a01fc1cb03c6 0x137401f838d03de 0x56c0cd858b0b8a) (w 0x78c0e584210152 0x4bc05d802703aa 0x21aa013c53f03b6 0xfe04b826d0122)) (q (w 0x5c452b804f0031 0x67c12d8039051e 0x14421c812f10d6 0x21aa00cc03f02ba) (w 0x10bc0548169011a 0x239c00c81e30396 0x9c14382470732 0x7463e80250256))) (q (q (w 0x1340ed4019800a 0x21ac01f809e804f 0x9c12388e7009a 0x6663e80250032) (w 0x7400c8c830009 0x18a00cc9a3000b 0x5140ec401d99ae 0x12012c4db019e)) (q (w 0x7b4028402781be 0x219201cc197052e 0x17742a184f5098e 0x28c4189858b0bb6) (w 0xf4067800f0782 0x136c63e8d73028a 0x732007c0050d7a 0x1463e80530132)))))) (q (q (q (q (q (w 0x31f40078039007f 0x82c263400f881e 0x14406787e104fa 0x2640298145007a) (w 0x136c007800518fa 0x1bbc5c9400f83b6 0x1e0c2ed40398a3a 0x12bc36886e50ad2)) (q (w 0x85c21d83c102ca 0xe4c63e8005017a 0x3e0ed800f09b6 0x19b435181fb03f9) (w 0x162c2e685a1021a 0x142a180af0a46 0x7b407e403d98fa 0x13600280570062))) (q (q (w 0x19b4027c2bb0631 0x281408280cd04ba 0x8cc01888710132 0x142f4805718fa) (w 0xe9c19e405b809a 0x9544868567074a 0x162c27a80b9078e 0x124c37a80a90cda)) (q (w 0x16c1e083fd07f6 0x2f4368803d009a 0x188c00f85e918fa 0x29ba01ec0050d7a) (w 0x5340fd84f502ea 0x168408681250cda 0x2bc29485230b16 0x1463e854302fa)))) (q (q (q (w 0x12c11e81de80bb 0x196c35184dd08de 0x19bc0f28ac70caa 0x281408283070cda) (w 0xc4438809908aa 0x7c01e805d0466 0x2f436885e90c46 0x15c00586bd18fa)) (q (w 0xfec027403d800a 0x264066829f0097 0x2f4027cc7d009a 0x3c01e825918fa) (w 0x15ec085405d83b6 0x18e2a1817d024a 0x18c035c45f06d5 0x76c01e815100ba))) (q (q (w 0x2ac11e403d801e 0x1bd405486710cde 0xff41fd82330926 0x148c026805b0782) (w 0x7c36885d50b56 0x1435e85e900ae 0x204092405b8c46 0x16405682bd01c2)) (q (w 0xf0402680310132 0x162c2d08a311a36 0x150c294852301fe 0x2c00f86d118fa) (w 0x16c00286bd00ae 0x13f4083828a80b7 0x1af4518825f0a3a 0x2644021405d88aa))))) (q (q (q (q (w 0x165c11e8475016a 0x794563865b00ba 0x111c22a86710cde 0xc44388099020a) (w 0x16c026839d0466 0x1af436885e90c46 0xda400280570016 0x2004079821c8087)) (q (w 0xecc0a2805906b6 0xc4027804d0132 0x1402b80bd0a86 0x1ac12c8c7d03ba) (w 0x76c05e803d0086 0x211a01ec00f18fa 0x42401c404381be 0x21dc4238455020a))) (q (q (w 0x2e00586bd10e2 0xd3c138825d0105 0x1402b81dd108e 0xdc1e780d48073) (w 0x1402b82330072 0x1201cc1dd08be 0x2fb45d640438086 0x150c3688043006e)) (q (w 0x21200fc005003e 0x149c33680ff17ca 0x2eb41e7858b0926 0x1af43688043006e) (w 0x7c0ee8543000a 0x17a4018800a803f 0x7c01c800500ae 0x2e00781db007a)))) (q (q (q (w 0x312423e85a10f7d 0x9dc025401f8682 0x19b42c585df019a 0x1b4463e84930dea) (w 0x110201cc0050d7a 0xe2c1ad8121033e 0x7c229860f04ba 0x16401c83c1057a)) (q (w 0x2640a2805310b6 0x1435e8c7d017a 0x17a431d834109de 0x15c018870f0c46) (w 0xcc0ac401f800a 0x183437882250b2e 0x196c350866d0926 0x24bc2fc86550cae))) (q (q (w 0x188c01d847d0886 0x1435e86d10bd2 0xee61687208067 0xe41ad83c10451) (w 0xecc04c814500b2 0x21dc0198259009a 0xd042778c7d017a 0x2c00f83690c76)) (q (w 0x15c01881db001e 0x202a00fc005001e 0x17e4087855b0962 0x19bc35086550dc2) (w 0x2eb41e784930cda 0x17a435e86d1006e 0x1c3c02180050c46 0x13bc2328c7d017a))))))) (q (q (q (q (q (q (w 0x26402f40338c76 0x211c3e2885b18fa 0x15a01bc877000a 0x7c01980370062) (w 0x3c0ed80570016 0xab40f4400b800a 0x19bc11e86f90886 0x1b4422a809d0c16)) (q (w 0x14d431784af0d7a 0xa7c045401f800a 0xbe413b801f03ba 0x12bc438814100c2) (w 0x143c22f80a10722 0x1bbc0fb401f8022 0x2645028105060e 0x4ac002802f013a))) (q (q (w 0x7c1b583910022 0x3c0ed845f0142 0x4600580110a1e 0x26c64680a7117d) (w 0xe44008863b00ce 0x12bc63e81db017a 0x24c10f40118016 0xbe04981f0803f)) (q (w 0x1cc00f805919e9 0x2c0028c7d0132 0x276415540338022 0x17a4311892f046e) (w 0x2e441738c7e806f 0x11403b858b0aca 0xa6420680a90bbe 0xb5c2bd8417002a)))) (q (q (q (w 0xedc21f80f1028e 0x112c2268043006e 0xb445f84530886 0xcc277863b00ce) (w 0x1af400584af0022 0x31f400280bd001e 0x298c0d7400b83b6 0x14005809900a6)) (q (w 0x76c26d8c7d04da 0x14c07a8816801f 0x3c63e80050732 0x76c63e826d09b6) (w 0x2c3ed80690016 0x31f4028801e801f 0x2c40c80990023 0xbc40b4015801e))) (q (q (w 0x3c63e81d30132 0x560058005002a 0x76c00a80990049 0x2d4a00fc00b1032) (w 0x1641308559057a 0x205440b85eb0896 0x24c32b865b06aa 0x67418e816f03d2)) (q (w 0x31f404c89a300e6 0x541a08465000a 0x7c005800f0256 0xb60598004804b) (w 0x32017c03b0009 0x1efa006c57b0b02 0x7a404980590206 0xb440b802f00de))))) (q (q (q (q (w 0x34007834118fa 0x2c0128623028e 0x5400f8005081e 0x5c421f400b83b6) (w 0xd428681a300f6 0x264411d400d833e 0x814074844705fa 0x91c35b8c7d0e9e)) (q (w 0x3e12383630c62 0x3843f982230111 0x10cc50484db0782 0xe6401f83d9087a) (w 0x3ac0678051081e 0x51412388e718fa 0x56005828705b6 0x2040d1817314ad))) (q (q (w 0x136c44d800f01c2 0x2c1f482bd035e 0x33c63e8051028a 0xd403b8688803f) (w 0x3c26d80e1035e 0x2c00f885f10d6 0x31f407580cf00a2 0xfa40d7400f828a)) (q (w 0x3c3f987e109b6 0x239c63e80eb002a 0x2c16d8145048e 0x3c232816e801f) (w 0x3e0058631048e 0x36a00ac2db0015 0x1bc006801103c2 0x3c10b8145095e)))) (q (q (q (w 0x3663e801500a2 0x15400682090015 0x3562005c00b0132 0x3562006c1b9002e) (w 0x3404081a302e6 0x1f841f482bd051a 0x1463e805100a6 0x237a006cc7d010e)) (q (w 0x11a007c02718fa 0x5c0c080090026 0xfcc03b80350042 0x9b421983f10d12) (w 0x1c176806f0366 0x1403281c1071e 0x3c63e80510016 0x292003c00f001a))) (q (q (w 0x31f4563872f0cb6 0x1400580530da2 0xfa400e82808013 0xa02006c38d00a2) (w 0x73c2e183c103aa 0x2c63e80050b1e 0x1094070820a8023 0x6cc10782930d12)) (q (w 0x31f4028838d04ca 0x4e002800b0a7e 0x162c2c886cf1045 0x5640e800b000a) (w 0x1af432b802b13e2 0x15c42b580050da2 0x4c4d1801d8016 0x14003800f0ad2)))))) (q (q (q (q (q (w 0x6e400b8b24803f 0x31f4006801302a2 0x1400a82208027 0x6b411540158016) (w 0x1ec0da87a4802f 0x2772010c15302ae 0x324071802106aa 0x5431780170012)) (q (w 0x196c1368013102e 0x1b8439781db0caa 0x1442078053003e 0x14fc35e800f18fa) (w 0x1400580070da2 0xac11384748027 0x15ac00286d10cae 0x1b8c00ac00b0ae2))) (q (q (w 0x5e00286230da2 0x17a400084470405 0x48c1c0885c8003 0x54c295804100f6) (w 0x35c11b84530276 0x38c35d836303a2 0x244c880c90006 0x1df4089858b0002)) (q (w 0x11d426688650eba 0x340088c1501a2 0x14c29f8051071a 0x1af431181db04da) (w 0x19543978c7d0bd2 0xda400b86e10cb6 0x2c00386d1081e 0x8dc0104003800a)))) (q (q (q (w 0x264406480e306c6 0x44c2c880010012 0x11d4266875d0efa 0x9b429f805101a2) (w 0x19543978c7d03b6 0x103c00b86e10cb6 0x188c02988170da2 0x1400580070d7a)) (q (w 0x163c1ed813e8003 0x5c26580030002 0xda4207801300a6 0x2c29f86bd001e) (w 0x600286d1000e 0x18c412380151399 0x2dec17e82488007 0x2432d813f09a6))) (q (q (w 0x1b8439784cb0092 0x91c64b88e70006 0xda420780010c62 0x2c29f86bd001e) (w 0x600286d1000e 0xe00080310085 0x283442580d310a1 0x31f41cf866d0036)) (q (w 0x1e002800b0362 0x17d40038a0d1029 0x1e0ed86550c5e 0x1c004c015148d) (w 0x4002800300ae 0xc40c640038032 0xc01180010006 0x2eec66040038016))))) (q (q (q (w 0x21c4014866d061a 0x1435e800b18fa 0x1e32d86570caa 0x188c004c0090009) (w 0x2002001c0190006 0x187c537812100fe 0x1641d984930782 0x31f400d887700f2)) (q (w 0x2c09380050d7a 0xe7c336829f0002 0x2c09380050362 0x45a006cc7d0002) (w 0x8dc0a9815700f6 0x3241aa80e306c6 0x19540058005014a 0x3e63e80590002))) (q (q (w 0x3c02b83ad0489 0x1e40038015088e 0x1b440d8836900a6 0x63432d8657000a) (w 0x31f40058127017a 0xd6400686230bd2 0x1e00186550002 0x291c055867d0039)) (q (w 0x145cf83c1012a 0xc4011865b0cae 0x15c00486230016 0xc00280070062) (w 0x4c80190002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h26 h28 h30 h33 h50 h56 h58 h60 h62 h64 h106 h122 h126 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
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
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2287748 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3967,(R u1 Z6 1),(R u1 Z6 1)⟩,Z790,Z1594,Z2594⟩,⟨⟨Z293,Z4080,Z293,Z293⟩,Z964,Z1867,Z2841⟩,⟨Z496,(R u7 Z1139 7),(R (R Z2086 u33 33) u42 42),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z651 u69 69),(R Z1388 u89 89),(R u106 Z2366 106),Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3989,(R u1 Z43 1),(R u1 Z43 1)⟩,Z809,Z1638,Z2647⟩,⟨⟨(R u71 Z328 71),Z4117,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1009,(R u101 Z1899 101),Z2908⟩,⟨Z535,Z1193,Z2214,Z3324⟩,⟨Z700,(R (R Z1470 u30 30) u157 157),Z2409,Z3753⟩⟩,⟨⟨⟨Z141,(R Z4013 u56 56),Z141,Z141⟩,(R u26 Z875 26),(R u101 (R u65 Z1698 65) 101),Z2700⟩,⟨⟨(R u71 Z368 71),(R Z4158 u56 56),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1058,(R u101 Z1938 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z574,Z1224,(R u60 Z2243 60),Z3415⟩,⟨(R u71 Z736 71),Z1553,(R (R Z2456 u64 64) u176 176),Z3906⟩⟩,⟨⟨⟨Z184,Z4054,Z184,Z184⟩,Z921,Z1814,Z2783⟩,⟨Z440,Z1107,Z2026,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z598,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u101 Z2304 101),Z3524⟩,⟨Z769,Z1572,Z2484,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3972,(R u65 Z21 65),(R u65 Z21 65)⟩,Z796,Z1600,Z2613⟩,⟨⟨(R u7 Z304 7),Z4090,(R u7 Z304 7),(R u7 Z304 7)⟩,Z971,(R u37 Z1873 37),Z2855⟩,⟨Z503,(R u7 Z1149 7),(R u122 (R u106 Z2159 106) 122),Z3298⟩,⟨Z659,(R Z1392 u123 123),(R Z2379 u126 126),Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3995 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z821 1),Z1647,(R u60 Z2655 60)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4123,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1018,(R u37 Z1906 37),(R u57 Z2919 57)⟩,⟨Z545,(R Z1206 u56 56),(R (R Z2220 u105 105) u123 123),Z3351⟩,⟨Z704,(R (R Z1495 u89 89) u125 125),Z2415,Z3820⟩⟩,⟨⟨⟨Z158,Z4037,Z158,Z158⟩,(R u50 Z880 50),(R (R Z1734 u33 33) u42 42),(R u37 Z2712 37)⟩,⟨Z387,(R Z1072 u69 69),Z1957,(R u57 Z3012 57)⟩,⟨Z579,Z1228,Z2254,Z3427⟩,⟨(R u71 Z745 71),Z1557,Z2463,Z3916⟩⟩,⟨⟨⟨Z188,Z4060,Z188,Z188⟩,Z932,Z1822,(R (R Z2804 u114 114) u126 126)⟩,⟨(R u26 Z454 26),Z1119,Z2049,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R Z625 u5 5),Z1341,Z2329,Z3551⟩,⟨Z773,Z1580,(R u57 (R u50 Z2490 50) 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3979,(R u65 Z26 65),(R u65 Z26 65)⟩,Z800,Z1614,(R Z2619 u179 179)⟩,⟨⟨(R u7 Z315 7),Z4103,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z991 u28 28) u148 148),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2893⟩,⟨(R Z519 u3 3),(R u71 Z1171 71),Z2181,(R (R Z3311 u124 124) u126 126)⟩,⟨Z679,Z1428,Z2388,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4002,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z843 65),Z1652,(R u60 (R u50 Z2662 50) 60)⟩,⟨⟨(R u7 Z341 7),Z4131,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1022,(R u37 Z1910 37),(R u57 Z2924 57)⟩,⟨Z551,Z1213,(R u60 Z2229 60),Z3382⟩,⟨(R u7 Z713 7),(R (R Z1499 u89 89) u125 125),Z2427,Z3825⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4042,(R Z162 u3 3),(R Z162 u3 3)⟩,Z891,(R Z1761 u114 114),(R u101 Z2742 101)⟩,⟨(R u1 Z396 1),Z1083,(R u37 (R u7 Z1973 7) 37),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z587,(R u57 (R u26 Z1242 26) 57),(R u106 Z2262 106),Z3449⟩,⟨(R u71 Z751 71),Z1562,Z2469,Z3926⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4067,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z943 u3 3),(R Z1844 u164 164),Z2824⟩,⟨(R u106 Z470 106),Z1124,Z2055,(R (R Z3232 u64 64) u191 191)⟩,⟨Z631,Z1358,(R u62 Z2343 62),Z3612⟩,⟨Z777,Z1584,(R u57 Z2503 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3984,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z804,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z320 71),Z4109,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1892 101),Z2903⟩,⟨Z525,Z1177,(R Z2193 u171 171),Z3318⟩,⟨Z684,(R (R Z1444 u90 90) u124 124),Z2401,Z3745⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4007,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u26 Z866 26),Z1656,Z2683⟩,⟨⟨(R u71 Z362 71),Z4146,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1049 u5 5),(R u101 Z1933 101),(R u57 Z2928 57)⟩,⟨(R (R Z569 u28 28) u140 140),Z1220,(R u60 Z2233 60),Z3388⟩,⟨(R u7 Z722 7),Z1540,Z2435,Z3896⟩⟩,⟨⟨⟨Z179,Z4049,Z179,Z179⟩,(R (R Z915 u90 90) u114 114),(R (R Z1788 u3 3) u33 33),(R u62 Z2762 62)⟩,⟨(R Z410 u137 137),(R (R Z1102 u30 30) u150 150),(R u101 (R u71 Z1999 71) 101),(R u57 Z3116 57)⟩,⟨Z594,(R u57 Z1250 57),Z2276,Z3501⟩,⟨Z762,Z1566,Z2479,Z3939⟩⟩,⟨⟨⟨Z289,Z4072,Z289,Z289⟩,Z950,Z1852,Z2834⟩,⟨(R u106 Z481 106),Z1129,Z2059,(R (R Z3236 u64 64) u191 191)⟩,⟨Z641,(R (R Z1365 u28 28) u155 155),(R Z2351 u42 42),Z3635⟩,⟨Z782,Z1589,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3968,(R u1 Z15 1),(R u1 Z15 1)⟩,Z791,Z1595,Z2600⟩,⟨⟨(R Z295 u69 69),Z4083,(R Z295 u69 69),(R Z295 u69 69)⟩,Z966,Z1868,Z2843⟩,⟨Z497,(R u7 Z1145 7),(R u106 Z2154 106),(R (R Z3260 u123 123) u125 125)⟩,⟨Z652,(R (R Z1389 u89 89) u123 123),(R u106 Z2368 106),Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3991,(R u1 Z44 1),(R u1 Z44 1)⟩,Z811,Z1641,(R u60 (R u50 Z2649 50) 60)⟩,⟨⟨(R u71 Z330 71),Z4118,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1011,(R u101 Z1901 101),Z2909⟩,⟨Z538,Z1196,(R (R Z2217 u105 105) u123 123),Z3325⟩,⟨Z701,(R (R Z1472 u30 30) u157 157),Z2411,Z3754⟩⟩,⟨⟨⟨Z155,Z4016,Z155,Z155⟩,(R u50 Z877 50),Z1712,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z369 71),Z4161,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1060,(R u101 Z1939 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z575,Z1225,(R u106 Z2250 106),Z3420⟩,⟨(R u71 Z739 71),Z1554,(R (R Z2458 u64 64) u176 176),Z3908⟩⟩,⟨⟨⟨Z185,Z4055,Z185,Z185⟩,Z922,Z1817,Z2795⟩,⟨(R u26 Z443 26),Z1108,Z2029,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z599,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3545⟩,⟨Z770,Z1574,Z2485,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3973,(R u65 Z22 65),(R u65 Z22 65)⟩,Z797,Z1603,(R Z2615 u179 179)⟩,⟨⟨(R u7 Z305 7),Z4094,(R u7 Z305 7),(R u7 Z305 7)⟩,Z973,(R u37 Z1879 37),Z2858⟩,⟨Z509,(R u71 Z1163 71),(R u106 Z2161 106),Z3299⟩,⟨Z665,(R (R Z1393 u89 89) u123 123),Z2382,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3998,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z823 1),Z1649,(R u60 Z2656 60)⟩,⟨⟨Z334,(R Z4124 u56 56),Z334,Z334⟩,Z1019,(R u37 Z1907 37),(R u57 Z2920 57)⟩,⟨Z546,Z1209,(R (R Z2222 u105 105) u123 123),Z3352⟩,⟨Z705,(R (R Z1496 u89 89) u125 125),Z2418,Z3821⟩⟩,⟨⟨⟨Z159,Z4038,Z159,Z159⟩,(R u26 Z881 26),(R u106 Z1749 106),(R u37 Z2716 37)⟩,⟨(R u1 Z389 1),(R Z1075 u69 69),Z1958,(R u57 Z3013 57)⟩,⟨Z580,Z1229,Z2256,Z3443⟩,⟨(R u71 Z746 71),Z1558,Z2466,Z3919⟩⟩,⟨⟨⟨Z189,(R Z4061 u56 56),Z189,Z189⟩,Z935,(R Z1839 u164 164),(R (R Z2805 u114 114) u126 126)⟩,⟨(R u26 Z457 26),Z1121,Z2051,Z3211⟩,⟨Z626,Z1352,(R u62 Z2332 62),Z3608⟩,⟨Z774,Z1581,(R u57 (R u50 Z2493 50) 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3980,(R u65 Z31 65),(R u65 Z31 65)⟩,Z801,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2626⟩,⟨⟨(R u7 Z316 7),Z4104,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1889 101),Z2896⟩,⟨Z520,(R u71 Z1172 71),Z2183,(R (R Z3313 u124 124) u126 126)⟩,⟨Z680,Z1437,Z2389,Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4004,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z849 65),Z1653,(R u60 Z2667 60)⟩,⟨⟨(R u7 Z342 7),Z4140,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1023,(R u37 Z1911 37),(R u57 Z2925 57)⟩,⟨Z553,Z1215,Z2230,Z3384⟩,⟨(R u7 Z714 7),Z1528,Z2430,Z3854⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4043,(R Z163 u3 3),(R Z163 u3 3)⟩,Z902,Z1765,(R (R Z2748 u113 113) u125 125)⟩,⟨(R u1 Z398 1),Z1088,(R u37 (R u7 Z1974 7) 37),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z591,(R u57 (R u26 Z1244 26) 57),(R u106 Z2264 106),Z3469⟩,⟨Z754,Z1563,Z2470,Z3930⟩⟩,⟨⟨⟨Z284,Z4068,Z284,Z284⟩,Z945,Z1845,(R Z2829 u56 56)⟩,⟨(R u106 Z473 106),Z1125,Z2056,(R (R Z3233 u64 64) u191 191)⟩,⟨Z635,(R (R Z1362 u28 28) u155 155),Z2344,Z3613⟩,⟨Z778,Z1585,(R u50 Z2548 50),(R Z3956 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3986,Z35,Z35⟩,Z805,Z1633,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z321 71),(R Z4110 u56 56),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1000,(R u101 Z1895 101),Z2904⟩,⟨Z526,Z1182,(R Z2194 u171 171),Z3319⟩,⟨Z693,(R (R Z1446 u90 90) u124 124),Z2404,Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4009,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u50 Z868 50),Z1657,Z2692⟩,⟨⟨(R u71 Z365 71),Z4148,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1051,(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R (R Z570 u28 28) u140 140),Z1221,(R u60 Z2240 60),Z3390⟩,⟨(R u7 Z723 7),(R (R Z1548 u90 90) u126 126),Z2437,Z3898⟩⟩,⟨⟨⟨Z181,Z4050,Z181,Z181⟩,(R (R Z916 u90 90) u114 114),(R (R Z1791 u3 3) u33 33),(R u62 (R u50 Z2770 50) 62)⟩,⟨(R u65 Z418 65),Z1103,(R u101 (R u71 Z2000 71) 101),(R u57 Z3117 57)⟩,⟨Z595,(R u57 Z1251 57),(R u37 Z2278 37),Z3505⟩,⟨Z764,Z1568,Z2480,Z3940⟩⟩,⟨⟨⟨Z290,Z4074,Z290,Z290⟩,Z952,Z1857,Z2836⟩,⟨(R u106 Z484 106),(R u7 Z1132 7),Z2061,Z3247⟩,⟨Z644,(R (R Z1366 u28 28) u155 155),(R u106 Z2356 106),Z3644⟩,⟨Z785,Z1590,(R (R (R u50 Z2563 50) u58 58) u178 178),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3969,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z794,Z1597,Z2606⟩,⟨⟨(R Z296 u69 69),Z4084,(R Z296 u69 69),(R Z296 u69 69)⟩,Z969,Z1869,Z2847⟩,⟨Z499,(R u7 Z1146 7),(R u122 (R u106 Z2155 106) 122),(R Z3262 u123 123)⟩,⟨Z653,(R (R Z1390 u89 89) u123 123),Z2370,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3992,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z814 1),Z1642,(R u50 Z2650 50)⟩,⟨⟨(R u71 Z331 71),Z4119,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1016,(R u101 (R Z1904 u69 69) 101),Z2910⟩,⟨Z540,Z1199,(R Z2218 u105 105),Z3327⟩,⟨Z702,Z1476,Z2412,Z3756⟩⟩,⟨⟨⟨Z156,Z4034,Z156,Z156⟩,(R u26 Z878 26),(R u50 Z1724 50),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z370 71),(R Z4164 u56 56),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1064,(R u101 Z1940 101),(R u57 Z3010 57)⟩,⟨Z576,Z1226,(R u106 Z2251 106),Z3424⟩,⟨(R u71 Z740 71),Z1555,(R (R Z2460 u64 64) u176 176),Z3910⟩⟩,⟨⟨⟨Z186,Z4057,Z186,Z186⟩,Z924,Z1818,(R (R Z2801 u114 114) u126 126)⟩,⟨(R u26 Z446 26),Z1109,(R Z2034 u56 56),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R Z621 u5 5),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u101 Z2317 101),Z3547⟩,⟨Z771,Z1577,Z2486,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3975,(R u65 Z23 65),(R u65 Z23 65)⟩,Z798,Z1604,(R Z2616 u179 179)⟩,⟨⟨(R u7 Z306 7),(R Z4096 u56 56),(R u7 Z306 7),(R u7 Z306 7)⟩,Z976,(R u37 Z1880 37),Z2887⟩,⟨Z512,(R u71 Z1167 71),(R u106 (R Z2165 u105 105) 106),Z3300⟩,⟨(R (R Z675 u30 30) u142 142),Z1425,Z2383,Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4000,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z833 u145 145),Z1650,Z2657⟩,⟨⟨(R u7 Z339 7),(R Z4125 u56 56),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1020,(R u37 Z1908 37),(R u57 Z2922 57)⟩,⟨Z547,Z1210,Z2223,Z3353⟩,⟨(R u7 Z707 7),(R Z1497 u125 125),Z2420,Z3823⟩⟩,⟨⟨⟨Z160,Z4039,Z160,Z160⟩,(R u50 (R u26 Z882 26) 50),(R u106 Z1753 106),(R u101 Z2729 101)⟩,⟨(R u1 Z392 1),Z1076,(R u37 (R u7 Z1962 7) 37),(R u57 Z3014 57)⟩,⟨Z581,Z1231,Z2258,Z3445⟩,⟨(R u71 Z748 71),Z1559,Z2467,Z3920⟩⟩,⟨⟨⟨Z190,Z4064,Z190,Z190⟩,(R Z938 u3 3),(R Z1842 u164 164),Z2806⟩,⟨(R Z462 u42 42),Z1122,Z2053,Z3226⟩,⟨Z628,Z1353,Z2333,Z3609⟩,⟨Z775,Z1582,(R u57 (R u50 Z2497 50) 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3982,(R u65 Z32 65),(R u65 Z32 65)⟩,Z802,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2639⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4106,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1890 101),Z2897⟩,⟨Z522,(R u71 Z1174 71),Z2185,(R (R Z3316 u124 124) u126 126)⟩,⟨Z682,(R (R Z1442 u90 90) u124 124),Z2392,Z3701⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4005,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z859 u89 89) u113 113),Z1654,Z2679⟩,⟨⟨(R u7 Z343 7),Z4142,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1046 u5 5),(R u37 Z1913 37),(R u57 Z2926 57)⟩,⟨Z557,Z1217,(R u60 Z2231 60),Z3385⟩,⟨(R u7 Z716 7),Z1529,Z2432,Z3866⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4045,(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R Z912 u90 90) u114 114),Z1773,Z2753⟩,⟨(R u1 Z401 1),Z1089,(R u101 (R u71 Z1988 71) 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z592,(R u57 (R u26 Z1245 26) 57),Z2267,Z3471⟩,⟨Z758,Z1564,Z2471,(R Z3932 u56 56)⟩⟩,⟨⟨⟨Z285,Z4069,Z285,Z285⟩,Z947,Z1846,(R Z2830 u56 56)⟩,⟨Z477,Z1126,Z2057,(R (R Z3234 u64 64) u191 191)⟩,⟨Z637,(R (R Z1363 u28 28) u155 155),(R u62 Z2345 62),Z3632⟩,⟨Z779,Z1586,(R u50 Z2554 50),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3987,(R u1 Z37 1),(R u1 Z37 1)⟩,Z806,Z1634,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z322 71),Z4113,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1002,(R u101 Z1896 101),Z2906⟩,⟨Z529,Z1184,(R Z2195 u171 171),Z3321⟩,⟨Z696,Z1447,Z2406,Z3749⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4010,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u26 Z869 26),Z1658,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R u71 Z366 71),(R Z4149 u56 56),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1053,(R u101 Z1936 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R Z571 u28 28) u140 140),Z1222,Z2241,Z3412⟩,⟨(R u7 Z725 7),(R (R Z1549 u90 90) u126 126),Z2439,Z3900⟩⟩,⟨⟨⟨Z182,Z4052,Z182,Z182⟩,Z917,Z1799,(R u62 (R u50 Z2771 50) 62)⟩,⟨(R u65 Z424 65),Z1105,Z2011,(R u57 Z3118 57)⟩,⟨Z596,(R u26 Z1296 26),(R u37 Z2281 37),Z3506⟩,⟨Z765,Z1569,Z2482,Z3941⟩⟩,⟨⟨⟨Z291,(R Z4075 u56 56),Z291,Z291⟩,Z958,Z1865,Z2837⟩,⟨(R Z487 u90 90),(R u7 Z1135 7),(R u57 Z2076 57),Z3257⟩,⟨(R Z647 u69 69),Z1373,Z2359,Z3645⟩,⟨Z787,Z1591,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3970,(R u65 Z19 65),(R u65 Z19 65)⟩,Z795,Z1598,Z2607⟩,⟨⟨(R Z298 u69 69),Z4088,(R Z298 u69 69),(R Z298 u69 69)⟩,Z970,Z1870,Z2850⟩,⟨Z500,(R u7 Z1148 7),(R u122 (R u106 Z2157 106) 122),(R (R Z3263 u123 123) u125 125)⟩,⟨Z656,(R (R Z1391 u89 89) u123 123),(R u106 Z2373 106),Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3994,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z817 1),Z1644,(R u50 Z2651 50)⟩,⟨⟨(R u71 Z332 71),Z4122,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1017,Z1905,Z2911⟩,⟨Z541,(R Z1205 u56 56),(R (R Z2219 u105 105) u123 123),Z3328⟩,⟨Z703,Z1487,Z2414,Z3757⟩⟩,⟨⟨⟨Z157,Z4035,Z157,Z157⟩,(R u50 (R u26 Z879 26) 50),(R u50 Z1728 50),(R u37 Z2710 37)⟩,⟨Z386,Z1067,(R u101 Z1941 101),(R u57 Z3011 57)⟩,⟨Z577,Z1227,(R u106 Z2253 106),Z3425⟩,⟨(R u71 Z742 71),Z1556,(R (R Z2461 u64 64) u176 176),Z3914⟩⟩,⟨⟨⟨Z187,Z4058,Z187,Z187⟩,Z926,Z1819,(R Z2803 u126 126)⟩,⟨(R u26 Z452 26),Z1110,Z2048,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R Z623 u5 5),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R Z2325 u105 105) u125 125),Z3550⟩,⟨Z772,Z1579,Z2487,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3976 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,Z799,Z1606,(R Z2618 u179 179)⟩,⟨⟨(R u7 Z314 7),Z4102,(R u7 Z314 7),(R u7 Z314 7)⟩,Z982,(R u37 Z1885 37),Z2890⟩,⟨(R Z514 u3 3),(R u71 Z1169 71),Z2170,Z3310⟩,⟨(R (R Z676 u30 30) u142 142),Z1426,Z2385,Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4001,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z840 65),Z1651,(R u60 (R u50 Z2661 50) 60)⟩,⟨⟨(R u7 Z340 7),Z4130,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1021,(R u37 Z1909 37),(R u57 Z2923 57)⟩,⟨Z550,Z1212,Z2228,Z3372⟩,⟨(R u7 Z710 7),(R (R Z1498 u89 89) u125 125),Z2424,Z3824⟩⟩,⟨⟨⟨Z161,Z4040,Z161,Z161⟩,(R u50 (R u26 Z884 26) 50),(R u106 Z1756 106),(R u101 Z2736 101)⟩,⟨(R u1 Z395 1),Z1080,(R u37 (R u7 Z1971 7) 37),(R u57 Z3015 57)⟩,⟨Z582,(R u57 (R u26 Z1239 26) 57),(R u106 Z2260 106),Z3446⟩,⟨(R u71 Z749 71),Z1560,Z2468,Z3924⟩⟩,⟨⟨⟨Z247,Z4066,Z247,Z247⟩,(R Z940 u3 3),(R Z1843 u164 164),Z2817⟩,⟨Z467,Z1123,Z2054,Z3231⟩,⟨Z629,Z1355,(R u62 Z2339 62),Z3610⟩,⟨Z776,Z1583,(R u57 Z2499 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3983,(R u65 Z33 65),(R u65 Z33 65)⟩,Z803,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z319 71),Z4107,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1891 101),Z2902⟩,⟨Z523,(R u71 Z1175 71),(R Z2191 u171 171),Z3317⟩,⟨Z683,(R (R Z1443 u90 90) u124 124),Z2394,Z3703⟩⟩,⟨⟨⟨Z87,Z4006,Z87,Z87⟩,Z864,Z1655,Z2680⟩,⟨⟨(R u7 Z344 7),(R Z4143 u56 56),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1047 u5 5),(R u101 Z1932 101),(R u57 Z2927 57)⟩,⟨Z559,Z1219,Z2232,Z3386⟩,⟨(R u7 Z720 7),Z1534,Z2434,Z3868⟩⟩,⟨⟨⟨Z178,(R Z4046 u56 56),Z178,Z178⟩,(R (R Z914 u90 90) u114 114),(R (R Z1787 u3 3) u33 33),(R u62 (R u50 Z2758 50) 62)⟩,⟨(R u1 Z402 1),(R (R Z1097 u30 30) u150 150),(R u101 (R u71 Z1997 71) 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z593,(R u57 Z1248 57),(R Z2274 u124 124),Z3500⟩,⟨Z761,Z1565,Z2476,Z3938⟩⟩,⟨⟨⟨Z287,Z4071,Z287,Z287⟩,Z948,Z1847,Z2833⟩,⟨(R u106 Z479 106),Z1128,Z2058,(R (R Z3235 u64 64) u191 191)⟩,⟨Z638,(R (R Z1364 u28 28) u155 155),(R u62 Z2349 62),Z3633⟩,⟨Z780,Z1588,(R u50 Z2560 50),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3988,(R u1 Z38 1),(R u1 Z38 1)⟩,Z808,Z1636,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z327 71),Z4116,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1004,(R u101 Z1898 101),Z2907⟩,⟨Z531,Z1187,Z2201,Z3322⟩,⟨Z699,(R (R Z1469 u30 30) u157 157),Z2408,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4012,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u50 (R u26 Z873 26) 50),(R u101 (R u65 Z1692 65) 101),(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u71 Z367 71),Z4152,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1054,(R u101 Z1937 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z572 u28 28) u140 140),Z1223,(R u60 Z2242 60),Z3413⟩,⟨(R u71 Z733 71),(R (R Z1551 u90 90) u126 126),Z2448,Z3902⟩⟩,⟨⟨⟨Z183,Z4053,Z183,Z183⟩,Z919,Z1813,(R u62 Z2773 62)⟩,⟨(R (R Z436 u89 89) u105 105),Z1106,Z2022,(R u62 Z3166 62)⟩,⟨Z597,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u37 Z2285 37),Z3519⟩,⟨Z768,Z1571,Z2483,Z3943⟩⟩,⟨⟨⟨Z292,Z4078,Z292,Z292⟩,Z961,Z1866,Z2839⟩,⟨Z493,(R u7 Z1137 7),(R u57 Z2080 57),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z649 u69 69),Z1384,(R u106 Z2362 106),Z3651⟩,⟨Z788,Z1592,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3965⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
