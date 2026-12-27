import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2436032 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1098999269653364932) (lf 1867876) (lf 141839281831940)) (node (lf 828750302635278472) (lf 9445746397715736690848) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 468400752277356552) (lf 130307833233612) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 125908377215173) (lf 9445881521099734106302) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 40134926016521) (lf 123709622493385) (lf 40134926016521) (lf 40134926016521)) (node (lf 6375858207) (lf 486445941139210276) (lf 6375858207) (lf 6375858207)) (node (lf 3288670225) (lf 1153051262549885104) (lf 3288670225) (lf 3288670225)) (node (lf 40136939708425) (lf 3211535) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 5436219409) (lf 6241820749) (lf 5436219409) (lf 5436219409)) (node (lf 15100813465) (lf 1908841) (lf 15100813465) (lf 15100813465)) (node (lf 3422871575) (lf 2023603) (lf 3422871575) (lf 3422871575)) (node (lf 14027432077) (lf 3211591) (lf 14027432077) (lf 14027432077))) (node (node (lf 5838675991) (lf 140202833862871) (lf 5838675991) (lf 5838675991)) (node (lf 11342749829) (lf 128108474212521) (lf 11342749829) (lf 11342749829)) (node (lf 12819308721) (lf 17114816747) (lf 12819308721) (lf 12819308721)) (node (lf 5704933395) (lf 3219847) (lf 5704933395) (lf 5704933395)))) (node (node (node (lf 1409359877) (lf 51682885648454) (lf 125357748158536) (lf 1409359877)) (node (lf 10671579283) (lf 7181475939) (lf 10671579283) (lf 10671579283)) (node (lf 892965) (lf 16040943847) (lf 892965) (lf 892965)) (node (lf 125908377182341) (lf 17249067233) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 112159850864772) (lf 1008925627905540248) (lf 112159850864772) (lf 112159850864772)) (node (lf 14966595743) (lf 61029942616135) (lf 14966595743) (lf 14966595743)) (node (lf 1450153) (lf 811091) (lf 1450153) (lf 1450153)) (node (lf 119310502125705) (lf 3178773) (lf 119310502125705) (lf 119310502125705))) (node (node (lf 1204243) (lf 15101305045) (lf 1204243) (lf 1204243)) (node (lf 123705863905425) (lf 7047274569) (lf 123705863905425) (lf 123705863905425)) (node (lf 4161060886) (lf 1859763) (lf 4161060886) (lf 4161060886)) (node (lf 14832738445) (lf 3195211) (lf 14832738445) (lf 14832738445))) (node (node (lf 118207768879251) (lf 140202699579551) (lf 118207768879251) (lf 118207768879251)) (node (lf 1368103) (lf 7449960547) (lf 1368103) (lf 1368103)) (node (lf 140750240546976) (lf 1007709) (lf 140750240546976) (lf 140750240546976)) (node (lf 14698586323) (lf 116558433779736) (lf 14698586323) (lf 14698586323)))) (node (node (node (lf 4630814725) (lf 9076798002144061571270) (lf 4630814725) (lf 4630814725)) (node (lf 10738679948) (lf 15504023779) (lf 10738679948) (lf 10738679948)) (node (lf 7449485359) (lf 140203773485287) (lf 7449485359) (lf 7449485359)) (node (lf 56630687899719) (lf 3195139) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 11678236816) (lf 16846135515) (lf 11678236816) (lf 11678236816)) (node (lf 14966841503) (lf 468430992672604198) (lf 14966841503) (lf 14966841503)) (node (lf 1466531) (lf 2023669) (lf 1466531) (lf 1466531)) (node (lf 1794253) (lf 3178785) (lf 1794253) (lf 1794253))) (node (node (lf 14161240211) (lf 53332690034775) (lf 14161240211) (lf 14161240211)) (node (lf 2751766563) (lf 7047258153) (lf 2751766563) (lf 2751766563)) (node (lf 12416524441) (lf 2007269) (lf 12416524441) (lf 12416524441)) (node (lf 1513254010118275088) (lf 3211601) (lf 1513254010118275088) (lf 1513254010118275088))) (node (node (lf 1253401) (lf 53332622934048) (lf 1253401) (lf 1253401)) (node (lf 6912532515) (lf 1941613) (lf 6912532515) (lf 6912532515)) (node (lf 1613893) (lf 69827243663423) (lf 1613893) (lf 1613893)) (node (lf 1744981) (lf 1376296) (lf 1744981) (lf 1744981)))) (node (node (node (lf 13221798021) (lf 123709622509781) (lf 13221798021) (lf 13221798021)) (node (lf 6375612447) (lf 15504007331) (lf 6375612447) (lf 6375612447)) (node (lf 12819243183) (lf 1153052362330144976) (lf 12819243183) (lf 12819243183)) (node (lf 127008023060679) (lf 3285391) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 3288473609) (lf 6510321755) (lf 3288473609) (lf 3288473609)) (node (lf 1319071) (lf 8781695141208057757862) (lf 1319071) (lf 1319071)) (node (lf 16376070322) (lf 2007219) (lf 16376070322) (lf 16376070322)) (node (lf 6241755205) (lf 3277119) (lf 6241755205) (lf 6241755205))) (node (node (lf 1243006692703223812) (lf 69825498701855) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 55528088969221) (lf 128108608659625) (lf 55528088969221) (lf 55528088969221)) (node (lf 1432213954964602910) (lf 16577781975) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15101206673) (lf 3211631) (lf 15101206673) (lf 15101206673))) (node (node (lf 17593863946260) (lf 123710025212065) (lf 17593863946260) (lf 17593863946260)) (node (lf 1384489) (lf 893029) (lf 1384489) (lf 1384489)) (node (lf 55531042086981) (lf 69827176415294) (lf 55531042086981) (lf 55531042086981)) (node (lf 46734747664404) (lf 1638472) (lf 46734747664404) (lf 46734747664404))))) (node (node (node (node (lf 1204357) (lf 1761367) (lf 1884262) (lf 1204357)) (node (lf 972878685320454294) (lf 9445746396616225063072) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 97318121824421) (lf 1957999) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111478853765) (lf 9445881521099197104318) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 40134926082057) (lf 119311307448473) (lf 40134926082057) (lf 40134926082057)) (node (lf 3468267126628559306774) (lf 9003074085041039229124) (lf 3468267126628559306774) (lf 3468267126628559306774)) (node (lf 11879702697) (lf 1007715) (lf 11879702697) (lf 11879702697)) (node (lf 468414498119122952) (lf 3244303) (lf 468414498119122952) (lf 468414498119122952))) (node (node (lf 11879456905) (lf 12839366271999406669900) (lf 11879456905) (lf 11879456905)) (node (lf 1319057) (lf 7047274597) (lf 1319057) (lf 1319057)) (node (lf 4161159206) (lf 2056419) (lf 4161159206) (lf 4161159206)) (node (lf 15906480325) (lf 3227975) (lf 15906480325) (lf 15906480325))) (node (node (lf 5838659603) (lf 123710025162911) (lf 5838659603) (lf 5838659603)) (node (lf 15369314469) (lf 15638012073) (lf 15369314469) (lf 15369314469)) (node (lf 12416589985) (lf 17114816731) (lf 12416589985) (lf 12416589985)) (node (lf 6107619411) (lf 92369177608216) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 2483101701) (lf 51682885648406) (lf 117661971955796) (lf 2483101701)) (node (lf 14698143899) (lf 6778806307) (lf 14698143899) (lf 14698143899)) (node (lf 486415150853947404) (lf 17114718439) (lf 486415150853947404) (lf 486415150853947404)) (node (lf 954875284611965060) (lf 2105569) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 148437157003280) (lf 1008925627771322520) (lf 148437157003280) (lf 148437157003280)) (node (lf 10671579287) (lf 61029808365639) (lf 10671579287) (lf 10671579287)) (node (lf 1450129) (lf 811059) (lf 1450129) (lf 1450129)) (node (lf 8560262142083443769540) (lf 3211543) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 1543675923) (lf 15101305037) (lf 1543675923) (lf 1543675923)) (node (lf 2617548835) (lf 7047274537) (lf 2617548835) (lf 2617548835)) (node (lf 1515689) (lf 1728691) (lf 1515689) (lf 1515689)) (node (lf 1712209) (lf 3244363) (lf 1712209) (lf 1712209))) (node (node (lf 86871620378770) (lf 1843297) (lf 86871620378770) (lf 86871620378770)) (node (lf 2751782947) (lf 7449960491) (lf 2751782947) (lf 2751782947)) (node (lf 140750240481440) (lf 893021) (lf 140750240481440) (lf 140750240481440)) (node (lf 14295916691) (lf 117657945423896) (lf 14295916691) (lf 14295916691)))) (node (node (node (lf 11074084997) (lf 8191327264458147414166) (lf 11074084997) (lf 11074084997)) (node (lf 14765260954) (lf 15772459235) (lf 14765260954) (lf 14765260954)) (node (lf 7449468967) (lf 16040730801) (lf 7449468967) (lf 7449468967)) (node (lf 179226167279687) (lf 3227907) (lf 179226167279687) (lf 179226167279687))) (node (node (lf 2214731789) (lf 14832853147) (lf 2214731789) (lf 2214731789)) (node (lf 53328528793625) (lf 495453140528185382) (lf 53328528793625) (lf 53328528793625)) (node (lf 1466515) (lf 2056437) (lf 1466515) (lf 1466515)) (node (lf 1925325) (lf 3244321) (lf 1925325) (lf 1925325))) (node (node (lf 945853788618670227) (lf 69825498701915) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 55528088969251) (lf 7047028777) (lf 55528088969251) (lf 55528088969251)) (node (lf 1564735) (lf 2007253) (lf 1564735) (lf 1564735)) (node (lf 14027432137) (lf 3342673) (lf 14027432137) (lf 14027432137))) (node (node (lf 18143619768341) (lf 53332622835744) (lf 18143619768341) (lf 18143619768341)) (node (lf 10847144907794660253730) (lf 7315742821) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 46734412161093) (lf 69826438225983) (lf 46734412161093) (lf 46734412161093)) (node (lf 51132995510293) (lf 109962437656616) (lf 51132995510293) (lf 51132995510293)))) (node (node (node (lf 22541666164741) (lf 119311441764553) (lf 22541666164741) (lf 22541666164741)) (node (lf 2080595991) (lf 486445941139456068) (lf 2080595991) (lf 2080595991)) (node (lf 16040452263) (lf 1153052362330144944) (lf 16040452263) (lf 16040452263)) (node (lf 14362935495) (lf 3326211) (lf 14362935495) (lf 14362935495))) (node (node (lf 5435957257) (lf 6241869909) (lf 5435957257) (lf 5435957257)) (node (lf 123705863954585) (lf 9076843046387410583718) (lf 123705863954585) (lf 123705863954585)) (node (lf 16376021156) (lf 2056439) (lf 16376021156) (lf 16376021156)) (node (lf 7315628109) (lf 3350935) (lf 7315628109) (lf 7315628109))) (node (node (lf 1237015) (lf 12913153249393756520478) (lf 1237015) (lf 1237015)) (node (lf 6778298373) (lf 15638257865) (lf 6778298373) (lf 6778298373)) (node (lf 17114325167) (lf 1040507) (lf 17114325167) (lf 17114325167)) (node (lf 1728595) (lf 3285391) (lf 1728595) (lf 1728595))) (node (node (lf 13745371906056) (lf 123709890896033) (lf 13745371906056) (lf 13745371906056)) (node (lf 468400752277372964) (lf 893005) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 55531042021381) (lf 140204310257855) (lf 55531042021381) (lf 55531042021381)) (node (lf 50583239688212) (lf 1736788) (lf 50583239688212) (lf 50583239688212))))) (node (node (node (node (lf 1335443) (lf 47834326425623) (lf 2080894) (lf 1335443)) (node (lf 972878685320454280) (lf 1859683) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 401445) (lf 69826438324327) (lf 401445) (lf 401445)) (node (lf 125907571875973) (lf 9445881518900173848766) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 756688309946753156) (lf 123709622395033) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 10805829783) (lf 9003074085041039229092) (lf 10805829783) (lf 10805829783)) (node (lf 1450159) (lf 1007699) (lf 1450159) (lf 1450159)) (node (lf 468418346611163144) (lf 3260687) (lf 468418346611163144) (lf 468418346611163144))) (node (node (lf 14026940553) (lf 15101305051) (lf 14026940553) (lf 14026940553)) (node (lf 15100813457) (lf 57731273498697) (lf 15100813457) (lf 15100813457)) (node (lf 4161159190) (lf 2056403) (lf 4161159190) (lf 4161159190)) (node (lf 13758931085) (lf 3342663) (lf 13758931085) (lf 13758931085))) (node (node (lf 5838725143) (lf 140202833862815) (lf 5838725143) (lf 5838725143)) (node (lf 15369281669) (lf 1925227) (lf 15369281669) (lf 15369281669)) (node (lf 104465954111648) (lf 139654822969562) (lf 104465954111648) (lf 104465954111648)) (node (lf 5839151123) (lf 1245208) (lf 5839151123) (lf 5839151123)))) (node (node (node (lf 2483200005) (lf 47834259308566) (lf 125358553464916) (lf 2483200005)) (node (lf 14698111123) (lf 7181492323) (lf 14698111123) (lf 14698111123)) (node (lf 3288719399) (lf 16040911023) (lf 3288719399) (lf 3288719399)) (node (lf 1026932878649892996) (lf 3162371) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 1302673) (lf 6376104027) (lf 1302673) (lf 1302673)) (node (lf 12819095703) (lf 61029808136231) (lf 12819095703) (lf 12819095703)) (node (lf 417827) (lf 679987) (lf 417827) (lf 417827)) (node (lf 8560262138234951729288) (lf 3277079) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 3025491222364862709779) (lf 1008927827197329612) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11208532131) (lf 57731273269289) (lf 11208532131) (lf 11208532131)) (node (lf 1515673) (lf 9224480056518695862450) (lf 1515673) (lf 1515673)) (node (lf 53331750395977) (lf 3260747) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 117658348617879) (lf 53332555735073) (lf 117658348617879) (lf 117658348617879)) (node (lf 3154452519) (lf 16040960235) (lf 3154452519) (lf 3154452519)) (node (lf 1153025970560958624) (lf 8188166236) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 14430134419) (lf 125354526933016) (lf 14430134419) (lf 14430134419)))) (node (node (node (lf 11074117765) (lf 9076770979996205891734) (lf 11074117765) (lf 11074117765)) (node (lf 14765260940) (lf 15369789603) (lf 14765260940) (lf 14765260940)) (node (lf 7449600047) (lf 15906709681) (lf 7449600047) (lf 7449600047)) (node (lf 179227241021511) (lf 3252619) (lf 179227241021511) (lf 179227241021511))) (node (node (lf 5435957261) (lf 1810525) (lf 5435957261) (lf 5435957261)) (node (lf 53328528744465) (lf 9076870068535266394310) (lf 53328528744465) (lf 53328528744465)) (node (lf 12349489316) (lf 2007267) (lf 12349489316) (lf 12349489316)) (node (lf 15705260236) (lf 3326247) (lf 15705260236) (lf 15705260236))) (node (node (lf 46730922074131) (lf 69825498701911) (lf 46730922074131) (lf 46730922074131)) (node (lf 2751766533) (lf 15638257893) (lf 2751766533) (lf 2751766533)) (node (lf 8523341871) (lf 17114783975) (lf 8523341871) (lf 8523341871)) (node (lf 15101206729) (lf 3277149) (lf 15101206729) (lf 15101206729))) (node (node (lf 18143619768329) (lf 53332488618016) (lf 18143619768329) (lf 18143619768329)) (node (lf 127005338443943) (lf 893035) (lf 127005338443943) (lf 127005338443943)) (node (lf 55531042054213) (lf 69827176546398) (lf 55531042054213) (lf 55531042054213)) (node (lf 50583239802948) (lf 116559507521576) (lf 50583239802948) (lf 50583239802948)))) (node (node (node (lf 40134925950981) (lf 123709622509769) (lf 40134925950981) (lf 40134925950981)) (node (lf 6375596059) (lf 486445941139456036) (lf 6375596059) (lf 6375596059)) (node (lf 1450033) (lf 1153052362329948336) (lf 1450033) (lf 1450033)) (node (lf 1646665) (lf 3350935) (lf 1646665) (lf 1646665))) (node (node (lf 3288604689) (lf 6510321749) (lf 3288604689) (lf 3288604689)) (node (lf 15100813471) (lf 9076870068535266164902) (lf 15100813471) (lf 15100813471)) (node (lf 16376070308) (lf 2023651) (lf 16376070308) (lf 16376070308)) (node (lf 14832771277) (lf 3178821) (lf 14832771277) (lf 14832771277))) (node (node (lf 1677910035) (lf 140202833862875) (lf 1677910035) (lf 1677910035)) (node (lf 11342749859) (lf 15638257833) (lf 11342749859) (lf 11342749859)) (node (lf 17114325151) (lf 1007723) (lf 17114325151) (lf 17114325151)) (node (lf 5839167571) (lf 3252619) (lf 5839167571) (lf 5839167571))) (node (node (lf 17593863946248) (lf 9445746397716005191840) (lf 17593863946248) (lf 17593863946248)) (node (lf 468396903785332744) (lf 15906726117) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 11953940561512800755716) (lf 140203773386943) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1098999269854716114) (lf 1753174) (lf 1098999269854716114) (lf 1098999269854716114))))) (node (node (node (node (lf 10872832132) (lf 52232641372183) (lf 117661166649416) (lf 10872832132)) (node (lf 155037179559963) (lf 6913040483) (lf 155037179559963) (lf 155037179559963)) (node (lf 892977) (lf 1648378493627318318) (lf 892977) (lf 892977)) (node (lf 125908377247941) (lf 2105599) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 900812294115631236) (lf 977398781112287384) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12819112095) (lf 9003056068993060733092) (lf 12819112095) (lf 12819112095)) (node (lf 11879653521) (lf 1007667) (lf 11879653521) (lf 11879653521)) (node (lf 468418346611146760) (lf 3326223) (lf 468418346611146760) (lf 468418346611146760))) (node (node (lf 11879587985) (lf 14832853205) (lf 11879587985) (lf 11879587985)) (node (lf 1843361) (lf 57731273498665) (lf 1843361) (lf 1843361)) (node (lf 3355754518) (lf 1859795) (lf 3355754518) (lf 3355754518)) (node (lf 15906611405) (lf 3162443) (lf 15906611405) (lf 15906611405))) (node (node (lf 10256777031044749778962) (lf 140202699612375) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1026913085091496068) (lf 7449976939) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 140750240546992) (lf 1007725) (lf 140750240546992) (lf 140750240546992)) (node (lf 14430150867) (lf 109961363914776) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 4630683653) (lf 51682885550102) (lf 125358687682646) (lf 4630683653)) (node (lf 119857371898002) (lf 6913024035) (lf 119857371898002) (lf 119857371898002)) (node (lf 4228259887) (lf 17114718383) (lf 4228259887) (lf 4228259887)) (node (lf 1630279) (lf 3187075) (lf 1630279) (lf 1630279))) (node (node (lf 1433745) (lf 14967087323) (lf 1433745) (lf 1433745)) (node (lf 14966579351) (lf 495453140528414758) (lf 14966579351) (lf 14966579351)) (node (lf 417811) (lf 67076786634802) (lf 417811) (lf 417811)) (node (lf 181426532859980) (lf 3277083) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 10403111059) (lf 1826911) (lf 10403111059) (lf 10403111059)) (node (lf 1351717) (lf 7047258185) (lf 1351717) (lf 1351717)) (node (lf 12416524441) (lf 16443547861) (lf 12416524441) (lf 12416524441)) (node (lf 53331750363153) (lf 3342667) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 117658348609682) (lf 53332622934096) (lf 117658348609682) (lf 117658348609682)) (node (lf 6912548903) (lf 16846266603) (lf 6912548903) (lf 6912548903)) (node (lf 140749837828256) (lf 2089087) (lf 140749837828256) (lf 140749837828256)) (node (lf 14698569875) (lf 139648178307096) (lf 14698569875) (lf 14698569875)))) (node (node (node (lf 13221601413) (lf 9076798002144061472918) (lf 13221601413) (lf 13221601413)) (node (lf 4228128799) (lf 15772475619) (lf 4228128799) (lf 4228128799)) (node (lf 11879702695) (lf 15906513073) (lf 11879702695) (lf 11879702695)) (node (lf 179227241136199) (lf 3260675) (lf 179227241136199) (lf 179227241136199))) (node (node (lf 2214731785) (lf 53332555817045) (lf 2214731785) (lf 2214731785)) (node (lf 1297054836638023696) (lf 9076870068535266394278) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 134152768077988) (lf 2007251) (lf 134152768077988) (lf 134152768077988)) (node (lf 5436448837) (lf 3211583) (lf 5436448837) (lf 5436448837))) (node (node (lf 46730922074117) (lf 53332690001951) (lf 46730922074117) (lf 46730922074117)) (node (lf 6778331173) (lf 128108608659657) (lf 6778331173) (lf 6778331173)) (node (lf 8523341855) (lf 17114783959) (lf 8523341855) (lf 8523341855)) (node (lf 14027399313) (lf 3211615) (lf 14027399313) (lf 14027399313))) (node (node (lf 18143619751945) (lf 123710025212113) (lf 18143619751945) (lf 18143619751945)) (node (lf 95668787273890) (lf 7315693645) (lf 95668787273890) (lf 95668787273890)) (node (lf 55530236715013) (lf 69827176546366) (lf 55530236715013) (lf 55530236715013)) (node (lf 50583239802900) (lf 117659019165736) (lf 50583239802900) (lf 50583239802900)))) (node (node (node (lf 22541666230281) (lf 123709622509721) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228112407) (lf 468429893160960036) (lf 4228112407) (lf 4228112407)) (node (lf 3288719401) (lf 1153052362061512880) (lf 3288719401) (lf 3288719401)) (node (lf 44535120453701) (lf 3162383) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 5436088337) (lf 6510321741) (lf 5436088337) (lf 5436088337)) (node (lf 1319065) (lf 9076870067985174806694) (lf 1319065) (lf 1319065)) (node (lf 4228276247) (lf 2023635) (lf 4228276247) (lf 4228276247)) (node (lf 15906513101) (lf 3227973) (lf 15906513101) (lf 15906513101))) (node (node (lf 2080579607) (lf 123710025195679) (lf 2080579607) (lf 2080579607)) (node (lf 15369281699) (lf 15638241481) (lf 15369281699) (lf 15369281699)) (node (lf 139650795946142) (lf 1007707) (lf 139650795946142) (lf 139650795946142)) (node (lf 6107603027) (lf 3187075) (lf 6107603027) (lf 6107603027))) (node (node (lf 17593863929864) (lf 9445746397716005126304) (lf 17593863929864) (lf 17593863929864)) (node (lf 468400752277372936) (lf 15906676941) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 125907840344261) (lf 9445881521099734106334) (lf 125907840344261) (lf 125907840344261)) (node (lf 1098997070630109380) (lf 1835104) (lf 1098997070630109380) (lf 1098997070630109380))))))
set_option maxRecDepth 65536 in
private def p2436032 : Prog := (q (q (q (q (q (q (q (q (w 0xabc208c32b0285 0x5d40fa441381de 0x10561fc840107f6 0x105e1b083630369) (w 0xe6e000839d0735 0x6bc1c983dd0795 0xe541c944198002 0xf841d043938002)) (q (w 0xe56000802b0722 0xe001800501cd 0xa1c002c0d70539 0x10760ec827e8837) (w 0xe9a20fc0ef0285 0xf141cec02b073a 0xabc1958146874f 0x92c12281b48843))) (q (q (w 0x109607782ae8847 0x4e2213c24f06e9 0xf841e444298266 0x10ae01581af0742) (w 0x7fa216c129063d 0x7a40fe442f868e 0x10ce09881368863 0xc2091c1230061)) (q (w 0xde221ac15b02ba 0xf240d7443784aa 0xa5614a82a48873 0xde221dc1810545) (w 0xa1c14e443d864e 0xe3c1e381ae887f 0x4ac0928030871f 0xbf414982a2878f)))) (q (q (q (w 0x60416b82a68883 0x11c01844438522 0xf6c1dc40478152 0xb3407e40a9874a) (w 0xce409e43a581de 0xb5c15d4135826a 0x4f614883590332 0x23a1dcc02300f5)) (q (w 0xe641e6408f8156 0xe661ea80ab835e 0xa921e6c0d50201 0x8c03f42d985b2) (w 0xa7c19481f887ab 0x13e027808e853f 0x7d2047c2870535 0xf2c0d7444583ba))) (q (q (w 0x111e16a82a48797 0x1126071814b026d 0xaa225c1dd03ed 0x5d404743a18742) (w 0x17c02e8394811f 0x11261a88448889b 0x6ba0e7c1cf0349 0x52c09a43cf879e)) (q (w 0xd5418582b4889f 0xefe1ee83be88a3 0xe361ef838d0001 0x822229c35b06f1) (w 0xada128c1e304a2 0xcc419a80f5061a 0xc3616f82a281eb 0xe0a198c32503e9))))) (q (q (q (q (w 0x48a19dc3850676 0x2b40184123824e 0x101412a83fc8707 0x2a4015438587fe) (w 0xcfc10b40a982b2 0x5c422242138426 0xf7c1d8421787fa 0xe7e01580b7073e)) (q (w 0x67e137819f0411 0x6f60de81c70639 0xc1c1e483e107b1 0xc4c19d41af835e) (w 0xdb2183c26504fe 0xcac14e431386b6 0xf260ba82a08763 0x3f21ecc23d06d9))) (q (q (w 0xd6c1ec43df81de 0xe461c8800088ab 0x82a22bc061028d 0xad222cc1dd00c2) (w 0xaba22dc3590332 0xd4c214445d850e 0x110e1a7844288bf 0x10fa07ac2dd01e9)) (q (w 0xb1c20d443f8586 0x61cb80008837 0xe42015c3a30055 0xf8421c439187c2) (w 0xe8e1ee83c2872f 0xed2000c3db0001 0xcf415e43b58776 0xd2c10042b98572)))) (q (q (q (w 0x70c10042bd8672 0xe9c0cb41c3838e 0x3ac06880fc832f 0x3b4075844c8673) (w 0xe9e22c83fc867b 0x1360f0805d0099 0x1fe00f80b500fd 0xeee12982590855)) (q (w 0xf0e01583a30329 0xc321edc0d7081d 0x8dc0fb417f82fe 0x2641bc423783be) (w 0xf5c12d4099812e 0xc3608e80fa84b7 0x4600d80110201 0x3f21ebc28f0561))) (q (q (w 0x2c07f43dd8046 0x34c14e400b81f6 0x55c0aa83a081a7 0x10e60ea827e87c3) (w 0x9d2230c1210201 0xcf40a2446380ee 0x3ac07d433d8286 0xc1c1e3446581a2)) (q (w 0x6c1e6430782d6 0x34a1e6c4650726 0x440be40d38516 0x90e1cc82428023) (w 0xa7a0efc1df03e9 0x101206cc17b01b2 0xe1c14fc3ff08aa 0x118c0fd43998716)))))) (q (q (q (q (q (w 0xefc1e8817d03a2 0x9c20fdc3cb072e 0x7ec11b825300ee 0x40400d8023003e) (w 0xdac17a81070212 0xffc20282f905f6 0x7ee1cc838b070e 0x1e604c805f00f1)) (q (w 0x7ee1f281fb07f5 0x8de1e5828b0725 0x10d2145c3290561 0x44407d43d1883a) (w 0x9841d341118226 0x21c0264113849e 0x11561448004883b 0x44e08983d1060d))) (q (q (w 0x1740fc83b90021 0x461df83cd03c2 0x7861278263074d 0xad4011818f0349) (w 0x72c16a829106b2 0x9f420183f9044e 0xc0c182843904fe 0xf941bc8377049e)) (q (w 0x70404581b48397 0x78404a809304fe 0x72c0a9816b078e 0x11542008113080a) (w 0xb9417a83d907fe 0xe6a045c3fb07ca 0x7cc0bd8079083a 0x35c14e82a10656)))) (q (q (q (w 0x47c215417b81a6 0xf2c03c80110242 0x4b41f0833c8023 0x15c1e6839b0242) (w 0x10140bd801100aa 0xe5c1e58113075e 0x9041ff80ab079e 0x461b683d90476)) (q (w 0xa4409e82170545 0x3bc1fc840305be 0x3ec1a8802301d2 0x41c08484010202) (w 0x44178836b05f2 0x461f283fb0116 0xe6c0be80230671 0x1e61c783cf077a))) (q (q (w 0x51c19c80ed0729 0x2cc05a807300ee 0x1403c81b704ea 0x15402b811307fe) (w 0xd9c0fb81f5080a 0xda41ad835d06be 0x441938323064a 0x461f283fb03f6)) (q (w 0x1c0f781330699 0x39406f81b5082e 0xa8c15382ff05fa 0x6641fe844502e2) (w 0xd44148835508a2 0x3dc017802880e7 0x11141fe8095027a 0xa940b8818501be))))) (q (q (q (q (w 0xc4c17882a302fe 0xa441a88073080a 0xbfc17e81b480e7 0x93c10e83a680ef) (w 0x7541c584390506 0xfe4039823d07fe 0xfec1f284010806 0xb0416882d30596)) (q (w 0xca40fa40118022 0x46c07b40738536 0x1617c800480f3 0x10ba045c25506e9) (w 0xd3c0c082a7066a 0x46e03081488227 0x4b6096812f0721 0x64a0bdc2f308a9))) (q (q (w 0x19a0bec3910782 0x50c000809f075a 0x38c2274001828e 0x38406e80068333) (w 0x7740f88414836f 0x72e093816e8383 0x640c541e18186 0x60e0c181fe83e3)) (q (w 0x8220f9c05b0425 0x7c415141fb83ba 0x84e191836c83e3 0xf2a10bc1710401) (w 0x4cc00342278472 0x2bc03542638262 0x9f611a821680d7 0x3ae07680eb0729)))) (q (q (q (w 0xab415cc2b90805 0x63c181814701d2 0x82c107808b065a 0xa2e145820885cb) (w 0xde01d803704e5 0xfc201dc34f0875 0xb4c20083058332 0x4ea183c3f9059e)) (q (w 0xa44153818504c6 0x1e422d418586a2 0x10e209ec291027a 0x93c1c580c70846) (w 0xd6c045837507fe 0xc0c184830b080a 0xe2c0ea831e864b 0x244052806c864f))) (q (q (w 0x7bc046802900a6 0xc7c03b82ff03ae 0xd6c172406d8636 0x1b41c38405070a) (w 0xff4030832707fe 0x724014406d87ca 0x4ac04480930122 0xc940368163078e)) (q (w 0x4e40a6813d07fa 0x37c072800704c6 0xa61a88199030a 0xa420182cb0609) (w 0x4d2014c3070582 0x29622f806d836e 0x7840638435053d 0xfec1cc816702de))))))) (q (q (q (q (q (q (w 0x4a417c814b014a 0xa420082d107e2 0xc2414b82b68053 0x104050802a814b) (w 0x58e087827504e2 0xa6a0c2c289046d 0x4ea0e4c1f90652 0x37c21941e186a6)) (q (w 0x6a40cd41ef86a2 0x8de1ad83748353 0x5fa13ac18103fd 0xa44223417f85fe) (w 0x23e162808e853f 0x4f2026c12f0099 0x154026413d85ae 0xb161638004809b))) (q (q (w 0x5a408c80430705 0x8d4189411982de 0xc1617e82a485cb 0x1f2183c2f90625) (w 0xdd2192c0b5003e 0x4ea193c379022a 0x5d40e4433581be 0xbe41ec41c9859e)) (q (w 0xc7c0df831a867b 0x15e02b80d8837f 0x10da010c021039d 0x1740a340d986b6) (w 0x12c0a341cf825e 0xd9e10282b08637 0x5221b4c2f9087d 0xd4c09c436b81de)))) (q (q (q (w 0x3940f5800686ef 0x2fc0b2437981be 0xe160c882088707 0x3da035c06b0421) (w 0x27c03e438f819a 0x61e0c381b4872b 0x10220e8c1d104dd 0xd321ccc2d305a2)) (q (w 0x61c153434d83da 0xc8609583208737 0xe9e19381af06e9 0x204013c013004d) (w 0x2da016c02d014e 0x12c10640a78766 0xd3c13a40b783ca 0x106020827284eb))) (q (q (w 0x1a143c2870589 0xaba162c0e501be 0x102157c32f06e2 0x33403c403d807a) (w 0xa82020c2bb056a 0x5c0c640798376 0x636077845c802f 0xacc210818f03e5)) (q (w 0xa2a0ddc0ef0596 0x1b20f9c2cd0322 0x7fa036c14f0852 0x53e0c0844306f2) (w 0x7fe00380e50269 0x1f203cc1b900f1 0xf4c0e84037806e 0xdb20dcc39d0776))))) (q (q (q (q (w 0xb4c08041d185ee 0xba40d741018046 0x37e06f8294835f 0x3fa145c1dd0709) (w 0x9040e842958046 0x5e0e2801683a3 0x37a0e2c14d0269 0xb1c0c640df86a2)) (q (w 0x4607c8010831b 0x53a016c0ad0059 0xb3c1e440ad869e 0x26c21e8144829f) (w 0xb0c204409b813a 0x6400341458592 0xa4e14983048033 0x82a0bbc1770345))) (q (q (w 0xbfc15141e383c6 0x9400981128587 0x6040d681ab008a 0xe5c12d83a6804b) (w 0x44e11d81de808b 0xa720d5c1f10549 0x61c16141ad8426 0x7c604b839483bf)) (q (w 0x96e0c882c90561 0x82c10480650785 0xb0e12a820e80cb 0xa52163c1d7063d) (w 0xb941004295859a 0x50c04f80668593 0x740d24067828e 0x10ac1d081cd0722)))) (q (q (q (w 0xa4416c401d8042 0x454031801c8043 0xa3c1468411028e 0x94415982570656) (w 0x3bc0c881f304b6 0x9f4189401d85a6 0x42408041a58542 0x4340cb41f3820e)) (q (w 0x65e1788312821b 0x35c0d64251846a 0x8e41b641ad85f2 0xb7c01d427d86be) (w 0xde05a80368543 0x4041d2810d01f9 0x8c1ef40b58046 0x3ec01c80fc8203))) (q (q (w 0x43616a84028073 0x100a148c2910805 0xc2c2014297852e 0xad615a840285ab) (w 0x100a15dc2bb0805 0xafc20142b7856e 0xb6616d8402857f 0x100a16bc2d70805)) (q (w 0xd6420142db85ba 0xb961aa840285bb 0x100a14cc2990805 0xc4420142f78612) (w 0x3d607a840285ff 0x100a14fc29f0805 0x4f420140a5814a 0x1060208402827b)))))) (q (q (q (q (q (w 0x100a056c0ad0805 0x1ac10a40218042 0x96404c827080d7 0xc160c983d68133) (w 0x3fa184c11701ed 0xdfa082c0fd020a 0x45c1c7430b85aa 0x3fc00f802a822f)) (q (w 0x8fc1134311879a 0x8841ff416382c6 0x31e06383fe8443 0xffa113c38907fd) (w 0x3141ff43558716 0x30606083fe818b 0xffa124c24907fd 0x9841ff424b8496))) (q (q (w 0x97612e83fe84c3 0xffa12fc25f07fd 0x9dc1ff426584ca 0x9e613c83fe84ef) (w 0xffa0eac1d507fd 0x9ec1ff41d983b2 0x89611283fe84f7 0xffa10ec21d07fd)) (q (w 0x8641ff421f843e 0x91612283fe8433 0xffa05ec0bd07fd 0x3241ff40bb8176) (w 0xa0e14183fe8193 0xffa13fc27f07fd 0x9ac11442818502 0x936135824c8453)))) (q (q (q (w 0x77a115c26b0455 0xb3408041df8362 0x25e04b839e8203 0xee16b82910075) (w 0x96a056c2210159 0xc2a0a0c32b0282 0xa4c1cd425b85ca 0x48c18f426b869e)) (q (w 0x47c090844c8527 0x40414a833901aa 0xc2185c0ef0046 0x8421acc0bd018a) (w 0x3140b7421184c2 0xc9402583cc86f3 0x10ac1e5807f0242 0x96e12e825a80ff))) (q (q (w 0x7bc1a8842903fd 0xd2c099806a83df 0x11341d1830480d7 0x7fe030805f0056) (w 0xf212ec1330699 0xfc137403d84aa 0xcc01a8272807f 0xc8c155808a8067)) (q (w 0x22e1b382ae806b 0x95419480350411 0x22e04581468413 0x4fe196813f0415) (w 0x19201fc03f04e1 0xfc0ee81f5033e 0x1840f1842a80cb 0x9bc173839f039a))))) (q (q (q (q (w 0x9541898271007e 0x67e06c815502ae 0x8da0e6c14d0705 0x4a40b241e384aa) (w 0xe140d7832e82cb 0x8e411f81fd03b6 0xdc40aa819f046a 0xd4c12a80d9027e)) (q (w 0x80c0a6822903c6 0x3c07541af833a 0x51c13681e5034e 0x1ec03e80370416) (w 0x67c169802300c2 0x4fc0ab83f507d2 0x19203dc25501b2 0x6bc03d828b047a))) (q (q (w 0x55412a814d0296 0xfea032c1e301b2 0x1ee0f1819f047a 0x8042008235060d) (w 0x4c4131801901ca 0xddc22f81350696 0x196032807b06a6 0x82415482ad0115)) (q (w 0x4fc0aa81570786 0xdc107807b84aa 0xe4201bc25500c2 0x42c06580f301aa) (w 0xe5c1da82eb05ce 0xab40ca83c1078a 0x22e105814703ca 0xba40ca83a30795)))) (q (q (q (w 0x22c102832f006a 0xcc01e823f0472 0x1940aa807b007e 0x8dc06c813f06b6) (w 0x5341f2403384aa 0x3640328237006e 0x60c131403584aa 0xd4c1bb82230696)) (q (w 0xb0a01bc3fb07f2 0xdc1f280610066 0x7ea01ac065006a 0xce12a80350066) (w 0xc6201ac15102c9 0x754141403783aa 0x2ec018403d8442 0xd5c10840658192))) (q (q (w 0x21203dc21903ce 0x8640fe408b8182 0x92401e40bb83ce 0xf1a01ec355018e) (w 0xd540b48167017a 0x32616983dc817b 0xc6a065c2cb0849 0x3407e40d9825e)) (q (w 0xd7c1e540098012 0xb1409d400d86ba 0x26c12c80a281e7 0x4fc0a3409b80be) (w 0x89404540a38236 0x2cc0ab809a8117 0x42e019840a8137 0xfaa08dc03307d5)))))))) (q (q (q (q (q (q (q (w 0x6e2097c3e90432 0x61209fc03f064e 0xa0202ac0550482 0x66c15c406580ca) (w 0x54605282f705ba 0x802032c1d500c9 0xcc40e8405180a2 0x7b4079415582f2)) (q (w 0xfbc1ab806b042a 0xd440dd824f046e 0x51c02d818d07da 0xacc0c780cb0656) (w 0x5f202dc2cb01de 0x7dc0ce800901b2 0x1ae1f4822b047a 0x84c084810701f5))) (q (q (w 0x59609883348213 0x19c0c48049000e 0x8fc1cb83ab0402 0x79c08482350472) (w 0xd44101805b00d6 0xa3c194818d07da 0xcac07782b3051a 0x3ca024c2cb0196)) (q (w 0x16e1a88235057a 0x16c10982f10541 0x84a02dc181050a 0x33c11a80fb020e) (w 0x4cc0f5813b0402 0x16e0c0835100b6 0xfc0048393014d 0xfa411e81f704e2)))) (q (q (q (w 0x18c10383e700b6 0xfb402483eb003a 0xacc1478329031a 0x107c0778147013e) (w 0x7616580cb0656 0x3641c683a900b1 0x12619481f70012 0x2c08e835502d5)) (q (w 0x31c0c980630832 0x8ec12083970782 0xcac0a3819d0092 0x43c090842a8093) (w 0x12c0fc81a101fe 0x9041cb83ab00ce 0x3bc0a3809f0476 0x12e0c882cb083e))) (q (q (w 0x7dc00480d90001 0xb2c07781910096 0x402483e68003 0x54c146828f0652) (w 0xb2c195841f01de 0x88416f80248003 0x6ec21383ee804b 0x6441f5812f00f6)) (q (w 0x41f4802507ce 0xc8c159818f003a 0x3e40c683ed0196 0x5f2000c0ef0596) (w 0x5aa005c2950016 0x54c1aa801d818e 0x184159800b023a 0x73c065828f0842))))) (q (q (q (q (w 0x96165841301de 0xe4c0c9800907a9 0x412004c1630746 0x2c012800900ea) (w 0xacc147828d00c2 0x73c06584130842 0x600080ef0596 0x7140e680cf0619)) (q (w 0x40a980ef0596 0x7ba000c2cb0826 0x8c0824009829a 0xe4c0f8802a8017) (w 0x3541b58121023e 0x40418582950672 0x562012c0ef0046 0x64c22c83730142))) (q (q (w 0xedc1e0832b0562 0x484188402b822a 0xac0a3805f089a 0x73c06a8391022a) (w 0x64a024c0d101de 0x10440a482b100c2 0x3441c883c10092 0x12607781cf01aa)) (q (w 0xdac0a3812d0055 0xe4088801b03fe 0x4012804901fa 0x6e07782cb039e) (w 0x25a00fc01f08c1 0x10dc138803f064e 0x9611e835b04aa 0x592015c22d06e9)))) (q (q (q (w 0x464041403986a2 0x12601983f6807f 0x202025c25b0809 0x9d202cc0830352) (w 0xa7202dc1e70436 0xfca031c28905e6 0x6d2033c41b011e 0xcdc0bf81e90882)) (q (w 0x75c190406b8302 0x1ee070844e80eb 0x20e12082fb06d9 0x1012047c2610809) (w 0x6cc0ef4097844e 0x184051409f869e 0x28e08181168143 0x552032c22500c9))) (q (q (w 0xd1c03540a78482 0x2d616980b480d7 0x1012065c3570809 0xd8c20240d186c2) (w 0x366172840481ab 0x1012070c3870809 0xb5420240f386fa 0x406187840481ff)) (q (w 0x1012081c37b0809 0x99c202410584d2 0x4260ad8404820f 0x1012087c15d0809) (w 0x994202411185fe 0x46619d8404822f 0x1012090c3810809 0xdbc1b2412d86fe)))))) (q (q (q (q (q (w 0x51e1b7815e825f 0x4b415f808f0335 0x10c2088c2970222 0xb6401b4149848e) (w 0x55616c82c6806f 0xff20acc13103c1 0xfec126808f0382 0x8bc1c780f702b2)) (q (w 0x8d4090812d0212 0x43407f80e101b2 0x3440da415b85b2 0x56e0ad815d81aa) (w 0x35c1ed80a107d9 0x4dc0a683f101f6 0x464199824f020a 0xc2408781310242))) (q (q (w 0x6f408e83c70146 0x3a4160810d02b6 0x28e07f80e101b2 0x66c0e981c70631) (w 0x3540688105036a 0xa640908119056a 0x3641e38309021e 0x932068c0ff01c2)) (q (w 0x9dc1c780f702b2 0x4840968109045e 0x3440de831f02ba 0x36407080ff0146) (w 0x19401681348147 0x5bc09283c70162 0x462032c0c1017a 0x12c0da40d58202)))) (q (q (q (w 0xa4a07bc09702ba 0x4b409082770162 0x1ba058c2db01b2 0x1be0428081043e) (w 0xb8c0ea83550859 0x43c0848030810b 0x3ee063816e8063 0xbb40e382450369)) (q (w 0x5b40cb80308203 0x8d418b827b03b2 0x94407b410986aa 0x4760e380f785fa) (w 0x4ac05e83130061 0xbc411a8109063e 0x48205ec3550202 0xc04177825101b2))) (q (q (w 0xd5408081c702c2 0x94401840bd817a 0xc7c13d81d902d6 0x3dc1aa8101017a) (w 0x34405240bd838e 0x474180825101b2 0x75404282d9063e 0x2961aa8101038e)) (q (w 0xd5417780a30221 0x36405280bd05b6 0x6d4118804a814b 0x9441aa81c7014a) (w 0x12c00d83e48097 0xfc40a6824907f6 0xde2042c101010a 0xc4c0878031078e))))) (q (q (q (q (w 0x8d4178808506aa 0x9e406a8358810b 0x32c09640a586aa 0x1cc1fd40bd811e) (w 0xfea065c2f1046a 0xfe412480cb02ea 0x57405883f28197 0x514167839901fe)) (q (w 0x2c604b81c70196 0x3c41c9800d06d9 0x4640a981410286 0x644127820d016e) (w 0x3c0b9804b0516 0x103c22581dd088a 0x25c1788235017a 0x574124840d0812))) (q (q (w 0x3608081c70162 0x36006824500ed 0x25c04280a502d5 0x462007c315001a) (w 0x4ac1e38031022e 0x75404b800f063e 0x361288101001a 0x3e07f80e10241)) (q (w 0x3f405a817701d5 0x8c02e805f00c2 0xc40ae800e8097 0x26409f405d81b2) (w 0x21606281ca80bf 0x296181800101fd 0xd6c11c825300bd 0x3b40e783cc80bf)))) (q (q (q (w 0x1fe1e5807f023e 0x2c613f800d0639 0x5a40b7810f078d 0x2d6070814d017e) (w 0x304112803f0115 0x9e0218026807f 0x554021c1bf00b9 0x152045c0e105b2)) (q (w 0x724039829b01b6 0xb3c17c8113029e 0x9c037405582ea 0xfc0b48003005a) (w 0x31c0a6813501f6 0x1042001c3e5012e 0x22c0cd82bf01d2 0xbe420d8005050a))) (q (q (w 0x3cc081815305a2 0x1608783c7011e 0x76407f83c70161 0xc406280050836) (w 0x1617c8097021e 0x3a40648457080d 0x4840cd8343057e 0x106c1d880d90116)) (q (w 0xb4417c8097014a 0x23c1e3800501ae 0x3fa013c401022e 0x25c01381190836) (w 0xc200800505f2 0x2140a5800387e2 0x160188003012e 0x1404b81290039))))))) (q (q (q (q (q (q (w 0x12c03e40038006 0xc2002c2d10046 0x760b3816f0186 0x48c01880b902d1) (w 0xfc40a5801d024e 0x1004143801d81c2 0x30c1e38042804f 0xb607f80e10172)) (q (w 0x1d418c81d300b9 0xc607f80e105b2 0x4201fc14d00b1 0x41415a803f0386) (w 0xccc1a280af008e 0x3c08c81c70686 0x4ac092810f00ba 0xb640458031078e))) (q (q (w 0x3e06c80e101fe 0x7c03f80b30009 0x9f411f83e507f2 0xb4406b81ad02f6) (w 0x9c00780b505f2 0xe0018401003a 0x2540488233009d 0x39c00980150102)) (q (w 0x2fc09c81350262 0x61414e4005829a 0x4e0a583f0801f 0x10641d780870099) (w 0x4c09a401d8156 0x1002009c0cf01ae 0x7e001835b067a 0x2241b480f5028d)))) (q (q (q (w 0xcc205806900a6 0x1b40998035066e 0x10041f481b7017e 0x9e22780cf0006) (w 0x113c013845f036d 0x7c1fd40278296 0xfac0f381a48063 0x4c1f1803305a2)) (q (w 0x9c0188353000a 0x7c20082f90006 0xfec22f8006800b 0x52c03d844f01ba) (w 0x5ec03f4013803e 0x8fc04d83f105a2 0x1400983130472 0x16001840105f2))) (q (q (w 0x52c1aa812901f5 0x19200fc0050027 0x7c013c355029a 0x11200fc3e5000a) (w 0x55c168841b02f6 0x93c22c845307ee 0x8ec141827f043a 0xfec18980a7046a)) (q (w 0xbe40638013007a 0xd5400f835b0802 0xc6001800503aa 0x7201ac05507e5) (w 0x3c1d3804d013a 0xb44069805702f6 0x8ec120803501ae 0xbe4189835b00ce))))) (q (q (q (q (w 0xc00280130802 0x90a007c01f0062 0x18c03c83030056 0x10406682c1057e) (w 0x33c00a843f000e 0x1441a3833f0276 0x66c00b8201057a 0xd4c05d8093012a)) (q (w 0xc4c11a800f07f6 0x100417c80c70026 0xc4001800506b6 0xfc4002c1990007) (w 0x66c083826a800f 0xbc0958155071e 0x57415b82b5025a 0x36407f80e100ba))) (q (q (w 0xc148810d013e 0xbc403582c8801f 0xd3c0c0803b05ae 0x91c10b40158006) (w 0xaec0c781b50346 0x8c00580e902a2 0x79c16e83f905a6 0x434148809f069e)) (q (w 0x3a40a840178006 0x524169800b036a 0x27c00b8229080e 0x1c4148834f021a) (w 0x3c01980150006 0x2340c3400f81f2 0xcfc09d82010032 0x3a40a882bb0682)))) (q (q (q (w 0x4341fc82d30016 0x31c04980390522 0xd3c12480bb0336 0x1c0078003015a) (w 0x260048002801f 0xa007c00f07ca 0xd44001401585c2 0x760718002802f)) (q (w 0xa00fc2a50005 0xb7c00140238546 0xbe07280028057 0xa018c2a70005) (w 0x37c00140358892 0xee0d580028073 0xa01ec0770005 0x434001403f853e))) (q (q (w 0x10e09e80028083 0xa022c2910005 0x16c00140218042 0x6c40d9812e8007) (w 0x64021818b04ba 0xe4011801d005e 0x3c0228041007e 0x8200cc2dd002e)) (q (w 0xfea010c017003a 0xbc4007835b07b2 0xa403f40198032 0x20c17a81f300be) (w 0x1241ad80990236 0x8f418982f10042 0xff2010c00f0216 0x42c0108071004a)))))) (q (q (q (w 0xf6200cc00f0032 0x5c4178823d0662 0xfc200fc031003e 0xb415b80a30022) (w 0x11407f8041016a 0x1400c80d9001e 0x6d417b80368033 0x914125800d0076)) (q (w 0x5c00780450022 0xfc40138355018e 0x3e00c80050082 0xdac12b81150151) (w 0xcc03080a1064a 0xf941fe80ef0002 0x14001800f07e2 0xd2400f400387f6))) (q (q (w 0x5c00a801d006a 0x1400d83f0800b 0x2400183e5001e 0x1600983f08007) (w 0xf1c13f825f0079 0xc0c18c831f001a 0x7541aa802b0002 0xc002800f018e)) (w 0x2c1f2400187f2 0x1c0778001059a 0x9001e 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2436032 : (runProg 5 (evenMask 217) (s2436032,get4 s2436032 0) p2436032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  intro h22 h27 h28 h30 h44 h56 h58 h60 h62 h64 h74 h93 h120 h126 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u30 (R u22 Z1509 22) 30) 62)
  have u32 := (R u62 (R u30 (R u22 Z1515 22) 30) 62)
  have u26 := (R u62 (R u30 (R u22 Z1518 22) 30) 62)
  have u14 := (R u62 (R u30 (R u22 Z1520 22) 30) 62)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u3 := (R (R Z3907 u29 29) u93 93)
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u78 := (R (R (R Z3964 u14 14) u29 29) u93 93)
  have u90 := (R (R (R Z4018 u26 26) u29 29) u93 93)
  have u96 := (R (R (R Z4050 u29 29) u32 32) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2436032 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z2168 u74 74),(R (R Z4059 u29 29) u93 93),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z593 u74 74),Z2486,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R (R Z996 u28 28) u148 148),(R (R Z2804 u86 86) u126 126),(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩,⟨Z1752,Z3259,Z1752,Z1752⟩⟩,⟨⟨Z160,Z2260,Z160,Z160⟩,⟨(R u7 Z725 7),(R (R Z2567 u58 58) u178 178),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u22 Z1194 22),(R u120 Z2911 120),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z1822,Z3384,Z1822,Z1822⟩⟩,⟨⟨(R u7 Z344 7),(R u62 Z2346 62),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u78 Z797 78),Z2647,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u27 Z1355 27),(R u121 Z2938 121),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u101 Z1935 101),Z3644,(R u101 Z1935 101),(R u101 Z1935 101)⟩⟩,⟨⟨(R u27 Z503 27),Z2414,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u90 Z904 90),Z2689,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u96 Z1637 96),(R u121 Z3142 121),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 Z2074 57),Z3868,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4108,(R u1 Z37 1)⟩,⟨(R u78 Z626 78),(R u57 Z2493 57),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u30 (R u22 Z1094 22) 30),(R u120 Z2833 120),(R u30 (R u22 Z1094 22) 30),(R u30 (R u22 Z1094 22) 30)⟩,⟨Z1758,(R u96 Z3300 96),Z1758,Z1758⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R Z2274 u124 124),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R u71 Z740 71),Z2600,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R u57 Z2926 57),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z1853,Z3412,Z1853,Z1853⟩⟩,⟨⟨Z387,(R u78 Z2368 78),Z387,Z387⟩,⟨Z802,(R u60 Z2655 60),Z802,Z802⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u121 Z2943 121),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,⟨(R u101 Z1940 101),Z3663,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩,⟨⟨Z523,Z2427,Z523,Z523⟩,⟨Z917,(R u37 Z2712 37),Z917,Z917⟩,⟨(R u96 (R Z1655 u94 94) 96),(R u62 (R u30 Z3168 30) 62),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u121 Z2096 121),Z3951,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2217,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u78 (R Z699 u74 74) 78) u94 94),(R u121 Z2516 121),(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u7 Z1139 7),Z2843,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1773,Z3319,Z1773,Z1773⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u101 Z2310 101),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z751 71),(R (R Z2618 u59 59) u179 179),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u121 Z2930 121),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u101 Z1891 101),Z3469,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u65 Z431 65),Z2383,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u22 Z865 22),(R u60 Z2662 60),(R u22 Z865 22),(R u22 Z865 22)⟩,⟨(R u96 Z1437 96),(R u121 (R u90 Z2981 90) 121),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R (R Z2034 u39 39) u56 56),Z3690,(R (R Z2034 u39 39) u56 56),(R (R Z2034 u39 39) u56 56)⟩⟩,⟨⟨Z546,(R (R (R Z2458 u44 44) u64 64) u176 176),Z546,Z546⟩,⟨(R u27 Z932 27),Z2753,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z1712,Z3226,Z1712,Z1712⟩,⟨Z2117,(R (R Z3983 u29 29) u93 93),Z2117,Z2117⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2250,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z714 7),(R u121 Z2529 121),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z1163 71),(R u120 Z2906 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1799,Z3324,Z1799,Z1799⟩⟩,⟨⟨(R u7 Z340 7),(R u62 Z2332 62),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 (R u78 Z787 78) 96),Z2643,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u94 94),(R u121 Z2934 121),(R (R u90 (R Z1337 u74 74) 90) u94 94),(R (R u90 (R Z1337 u74 74) 90) u94 94)⟩,⟨(R u37 Z1910 37),Z3610,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z2392,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z880,Z2677,Z880,Z880⟩,⟨(R (R Z1577 u29 29) u32 32),(R u121 Z3039 121),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u120 Z2057 120),Z3820,(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z2465,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z970,(R u62 (R u22 Z2771 22) 62),Z970,Z970⟩,⟨Z1729,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1729,Z1729⟩,⟨(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z4053 u29 29) u93 93),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z2141 u44 44) u58 58) u170 170)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2170,(R (R Z4060 u29 29) u93 93),(R u65 Z21 65)⟩,⟨(R Z595 u74 74),Z2487,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z997,Z2806,Z997,Z997⟩,⟨Z1753,Z3261,Z1753,Z1753⟩⟩,⟨⟨Z161,Z2264,Z161,Z161⟩,⟨(R Z728 u143 143),Z2588,(R Z728 u143 143),(R Z728 u143 143)⟩,⟨(R u96 Z1213 96),(R u57 Z2923 57),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z1842 u44 44) u164 164),Z3385,(R (R Z1842 u44 44) u164 164),(R (R Z1842 u44 44) u164 164)⟩⟩,⟨⟨(R u71 Z366 71),(R Z2351 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 (R u78 Z798 78) 96),(R u60 Z2649 60),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u121 Z2939 121),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨(R u101 Z1937 101),Z3645,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u27 Z509 27),Z2415,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u90 Z905 90),(R u120 Z2692 120),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u96 Z1649 96),(R u121 Z3143 121),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 Z2076 57),Z3940,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4132,(R u1 Z38 1)⟩,⟨(R u78 Z629 78),(R u57 Z2497 57),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R u22 Z1099 22) u150 150),(R u120 Z2837 120),(R (R u22 Z1099 22) u150 150),(R (R u22 Z1099 22) u150 150)⟩,⟨(R Z1760 u97 97),(R u120 (R u96 Z3310 96) 120),(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z2275 u124 124),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u71 Z742 71),Z2606,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R u57 Z2927 57),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z1865,Z3424,Z1865,Z1865⟩⟩,⟨⟨(R u1 Z389 1),(R u78 Z2370 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z814 1),(R u60 Z2656 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R u121 Z2944 121),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2011,Z3665,Z2011,Z2011⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z2435,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R u27 Z919 27),(R u37 Z2716 37),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R u62 (R u30 Z3178 30) 62),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u121 Z2100 121),Z3952,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2218,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u78 (R Z701 u74 74) 78) u94 94),(R u121 Z2519 121),(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R u7 Z1148 7),(R u120 Z2895 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),Z3321,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩⟩,⟨⟨(R u7 Z336 7),(R u101 Z2311 101),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z765,(R (R Z2619 u59 59) u179 179),Z765,Z765⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u121 Z2931 121),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u101 Z1892 101),Z3471,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R Z436 u74 74),Z2385,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z868,(R u60 Z2667 60),Z868,Z868⟩,⟨Z1553,(R u121 (R u90 Z2982 90) 121),Z1553,Z1553⟩,⟨(R u120 Z2049 120),Z3696,(R u120 Z2049 120),(R u120 Z2049 120)⟩⟩,⟨⟨Z547,(R (R (R Z2460 u44 44) u64 64) u176 176),Z547,Z547⟩,⟨(R Z940 u3 3),(R u22 Z2760 22),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1723,Z3231,Z1723,Z1723⟩,⟨Z2135,Z3987,Z2135,Z2135⟩⟩⟩,⟨⟨⟨Z155,Z2251,Z155,Z155⟩,⟨(R u7 Z716 7),(R (R Z2562 u58 58) u178 178),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z1174 71),(R u120 Z2907 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z3327,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u7 Z341 7),(R u62 Z2335 62),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z791,Z2644,Z791,Z791⟩,⟨(R (R u90 (R Z1339 u74 74) 90) u94 94),(R u121 Z2935 121),(R (R u90 (R Z1339 u74 74) 90) u94 94),(R (R u90 (R Z1339 u74 74) 90) u94 94)⟩,⟨(R u37 Z1913 37),Z3613,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z493,(R Z2404 u39 39),Z493,Z493⟩,⟨(R u22 Z883 22),(R u120 Z2679 120),(R u22 Z883 22),(R u22 Z883 22)⟩,⟨(R u96 Z1588 96),(R u62 (R u57 Z3106 57) 62),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2064,Z3823,Z2064,Z2064⟩⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z2476,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨(R (R Z992 u28 28) u148 148),(R u62 (R u22 Z2773 22) 62),(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩,⟨Z1732,Z3256,Z1732,Z1732⟩,⟨(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z4056 u29 29) u93 93),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z2143 u44 44) u58 58) u170 170)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2185,(R (R Z4064 u29 29) u93 93),(R u65 Z31 65)⟩,⟨(R Z598 u74 74),Z2488,(R Z598 u74 74),(R Z598 u74 74)⟩,⟨(R u30 (R u22 Z1087 22) 30),Z2817,(R u30 (R u22 Z1087 22) 30),(R u30 (R u22 Z1087 22) 30)⟩,⟨Z1754,Z3262,Z1754,Z1754⟩⟩,⟨⟨(R Z188 u67 67),Z2267,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u71 Z736 71),Z2589,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R u57 Z2924 57),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R (R Z1843 u44 44) u164 164),Z3386,(R (R Z1843 u44 44) u164 164),(R (R Z1843 u44 44) u164 164)⟩⟩,⟨⟨(R u71 Z367 71),(R u78 Z2359 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u78 Z799 78),Z2650,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u121 Z2940 121),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨(R u101 Z1938 101),Z3651,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R u27 Z512 27),Z2418,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u90 Z910 90),Z2700,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z3155 u93 93) u126 126),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u57 Z2080 57),(R (R Z3944 u29 29) u93 93),(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4134,(R u1 Z43 1)⟩,⟨(R u78 Z632 78),(R u57 Z2499 57),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u7 Z1135 7),(R u120 Z2839 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1761 u97 97),Z3317,(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨(R u71 Z320 71),(R u37 Z2278 37),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z748 71),Z2613,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R u57 Z2928 57),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z1868,Z3427,Z1868,Z1868⟩⟩,⟨⟨(R Z410 u137 137),(R Z2376 u126 126),(R Z410 u137 137),(R Z410 u137 137)⟩,⟨(R u65 Z840 65),Z2657,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R u121 Z2945 121),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2022,Z3666,Z2022,Z2022⟩⟩,⟨⟨(R (R Z544 u67 67) u91 91),Z2450,(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,⟨(R u27 Z922 27),(R u101 Z2729 101),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u96 Z1657 96),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u121 Z2106 121),Z3954,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2220,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u78 (R Z704 u74 74) 78) u94 94),(R u121 Z2523 121),(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨(R u7 Z1149 7),(R u120 Z2898 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u39 39),Z3322,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R (R Z1788 u3 3) u33 33) u39 39)⟩⟩,⟨⟨(R u7 Z338 7),Z2329,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z776,Z2641,Z776,Z776⟩,⟨(R (R u90 (R Z1335 u74 74) 90) u94 94),(R u121 Z2932 121),(R (R u90 (R Z1335 u74 74) 90) u94 94),(R (R u90 (R Z1335 u74 74) 90) u94 94)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3506,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨Z444,Z2388,Z444,Z444⟩,⟨(R u22 Z876 22),(R u120 Z2674 120),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u27 Z1571 27),(R u121 Z3036 121),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u120 Z2054 120),Z3746,(R u120 Z2054 120),(R u120 Z2054 120)⟩⟩,⟨⟨Z551,(R (R (R Z2461 u44 44) u64 64) u176 176),Z551,Z551⟩,⟨Z950,(R u62 (R u22 Z2762 22) 62),Z950,Z950⟩,⟨Z1726,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1726,Z1726⟩,⟨(R (R (R Z2138 u44 44) u58 58) u170 170),Z3990,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩⟩⟩,⟨⟨⟨Z157,Z2254,Z157,Z157⟩,⟨(R u7 Z720 7),(R (R Z2563 u58 58) u178 178),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1182,(R u120 Z2909 120),Z1182,Z1182⟩,⟨Z1818,Z3328,Z1818,Z1818⟩⟩,⟨⟨(R u7 Z342 7),(R u62 Z2341 62),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z794 96),Z2645,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R u90 (R Z1340 u74 74) 90) u94 94),(R u121 Z2936 121),(R (R u90 (R Z1340 u74 74) 90) u94 94),(R (R u90 (R Z1340 u74 74) 90) u94 94)⟩,⟨(R u101 Z1933 101),Z3632,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u27 Z496 27),Z2411,(R u27 Z496 27),(R u27 Z496 27)⟩,⟨(R u90 Z892 90),(R u120 Z2680 120),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u96 Z1589 96),(R u62 (R u57 Z3110 57) 62),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u57 Z2067 57),Z3854,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z2484,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R (R Z994 u28 28) u148 148),(R u120 Z2780 120),(R (R Z994 u28 28) u148 148),(R (R Z994 u28 28) u148 148)⟩,⟨(R Z1735 u33 33),Z3257,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R Z2166 u74 74),(R (R Z4057 u29 29) u93 93),(R Z2166 u74 74),(R Z2166 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z2188,Z4106,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R u57 Z2490 57),(R (R (R Z623 u5 5) u14 14) u29 29),(R (R (R Z623 u5 5) u14 14) u29 29)⟩,⟨(R u30 (R u22 Z1091 22) 30),(R (R Z2829 u39 39) u56 56),(R u30 (R u22 Z1091 22) 30),(R u30 (R u22 Z1091 22) 30)⟩,⟨Z1755,(R u120 (R u96 Z3299 96) 120),Z1755,Z1755⟩⟩,⟨⟨(R Z190 u67 67),(R Z2273 u124 124),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u71 Z739 71),Z2591,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 Z1225 96),(R u57 Z2925 57),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R (R Z1844 u44 44) u164 164),Z3390,(R (R Z1844 u44 44) u164 164),(R (R Z1844 u44 44) u164 164)⟩⟩,⟨⟨(R u71 Z368 71),(R u78 Z2362 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 (R u78 Z800 78) 96),Z2651,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u121 Z2942 121),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨(R u101 Z1939 101),Z3661,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R Z515 u3 3),Z2420,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R Z913 u86 86),(R u37 Z2703 37),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R u62 (R u30 Z3167 30) 62),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u121 Z2093 121),Z3948,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4141,(R u1 Z44 1)⟩,⟨(R (R Z651 u69 69) u93 93),(R u57 Z2503 57),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R u7 Z1137 7),(R u120 Z2841 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1765,Z3318,Z1765,Z1765⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z2304 101),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z749 71),(R (R Z2616 u59 59) u179 179),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3446,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨(R u65 Z424 65),Z2382,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z864,(R u60 Z2661 60),Z864,Z864⟩,⟨(R u90 Z1434 90),(R u121 Z2980 121),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2029,Z3670,Z2029,Z2029⟩⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨(R u27 Z926 27),(R u101 Z2734 101),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z3211,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u121 Z2109 121),Z3959,(R u121 Z2109 121),(R u121 Z2109 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2221,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z713 7),(R u121 Z2525 121),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z1161 71),(R u120 Z2901 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u39 39),Z3323,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R (R Z1791 u3 3) u33 33) u39 39)⟩⟩,⟨⟨(R u7 Z339 7),Z2330,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z779 u14 14) u32 32),Z2642,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R (R u90 Z1336 90) u94 94),(R u121 Z2933 121),(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R u37 Z1906 37),Z3608,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z455,Z2389,Z455,Z455⟩,⟨(R u22 Z877 22),Z2676,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u27 Z1572 27),(R u121 Z3037 121),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u120 Z2056 120),Z3752,(R u120 Z2056 120),(R u120 Z2056 120)⟩⟩,⟨⟨Z557,Z2463,Z557,Z557⟩,⟨(R (R Z964 u67 67) u91 91),(R u62 Z2770 62),(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨Z1728,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1728,Z1728⟩,⟨(R (R (R Z2140 u44 44) u58 58) u170 170),Z3991,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z2140 u44 44) u58 58) u170 170)⟩⟩⟩,⟨⟨⟨Z158,Z2256,Z158,Z158⟩,⟨(R u7 Z722 7),(R (R Z2565 u58 58) u178 178),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u22 Z1183 22),(R u120 Z2910 120),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z1819,Z3382,Z1819,Z1819⟩⟩,⟨⟨(R u7 Z343 7),(R u62 Z2343 62),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 (R u78 Z796 78) 96),Z2646,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u27 Z1353 27),(R u121 Z2937 121),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u101 Z1934 101),Z3635,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u27 Z499 27),Z2412,(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R u90 Z899 90),(R u120 Z2685 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1605 u91 91) u93 93),(R u62 (R u57 Z3111 57) 62),(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨(R u57 Z2070 57),Z3866,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z2485,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R (R Z995 u28 28) u148 148),(R u120 Z2791 120),(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩,⟨Z1750,Z3258,Z1750,Z1750⟩,⟨(R Z2167 u74 74),(R (R Z4058 u29 29) u93 93),(R Z2167 u74 74),(R Z2167 u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2436032 ok2436032)
