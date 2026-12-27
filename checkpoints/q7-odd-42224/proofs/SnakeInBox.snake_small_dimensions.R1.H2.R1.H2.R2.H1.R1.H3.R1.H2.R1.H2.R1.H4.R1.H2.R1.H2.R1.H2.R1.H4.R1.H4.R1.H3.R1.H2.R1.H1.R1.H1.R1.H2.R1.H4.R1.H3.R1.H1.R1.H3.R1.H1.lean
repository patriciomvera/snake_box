import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s2425682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369446043676) (lf 57349) (lf 57349)) (lf 127004935774371) (lf 8855446076609906966728) (lf 139104396091565)) (node (node (lf 7379454317793297612932) (lf 14227767363) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 62125695639569) (lf 53332287234073) (lf 1728691)) (node (node (lf 5704491029) (lf 131956831289446) (lf 5704491029) (lf 5704491029)) (lf 17114325175) (lf 53332690051161) (lf 3285391)) (node (lf 3394345040695296950284) (lf 3837319128084159954952) (lf 62129454243941) (lf 3342691))) (node (node (node (lf 1089541) (lf 11544100904) (lf 1089541) (lf 1089541)) (lf 468400752277372936) (lf 14698569875) (lf 110620845065368920025317422)) (node (node (lf 647215) (lf 13422420040) (lf 647215) (lf 647215)) (lf 16174686377) (lf 1008925627771322520) (lf 16577781975)) (node (lf 47830836387863) (lf 140750240546992) (lf 6913040483) (lf 3178785)) (node (lf 14966579355) (lf 1695949) (lf 7584161865) (lf 11274616839))) (node (node (node (lf 73735) (lf 1409091) (lf 73735) (lf 73735)) (lf 15772000427) (lf 1098995421161226388) (lf 508967238281003056)) (node (node (lf 5435957257) (lf 15301640271) (lf 5435957257) (lf 5435957257)) (lf 100617327796375) (lf 53332555767885) (lf 17181941996)) (node (lf 13745439023113) (lf 55531042021381) (lf 59930162274341) (lf 3277119)) (node (lf 11476967587) (lf 7315628109) (lf 1080992018976014504) (lf 14228185172))) (node (node (node (lf 40134926082057) (lf 1491023) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 53332287348821) (lf 1007715)) (node (node (lf 12013707411) (lf 139652204838996) (lf 12013707411) (lf 12013707411)) (lf 104465551409306) (lf 69825498701855) (lf 141304359002353)) (node (lf 1270031589472165906) (lf 8412670172895966150788) (lf 9003074085041038983332) (lf 3293515)) (node (lf 95119098552483) (lf 62127843418185) (lf 62129722662989) (lf 92369177608216)))) (node (node (node (node (lf 548883) (lf 13087506460) (lf 548883) (lf 548883)) (lf 127005875298467) (lf 5839167571) (lf 130307497500845)) (node (node (lf 95117487743109) (lf 15033172035) (lf 95117487743109) (lf 95117487743109)) (lf 11879702701) (lf 119311441764553) (lf 16443547861)) (node (node (lf 117108525670547) (lf 139654083887216) (lf 117108525670547) (lf 117108525670547)) (lf 12819292319) (lf 53332555735073) (lf 3211529)) (node (lf 10537353356) (lf 8560262142083443769540) (lf 7584161895) (lf 3309933))) (node (node (node (lf 4630814725) (lf 109962437656616) (lf 4630814725) (lf 4630814725)) (lf 128104984289447) (lf 51132995510293) (lf 140203907735783)) (node (node (lf 1433745) (lf 123158724870216) (lf 1433745) (lf 1433745)) (lf 1466419) (lf 8255152219) (lf 8389615723)) (node (lf 118207768879251) (lf 680003) (lf 6913024035) (lf 3227943)) (node (lf 999903581552459926) (lf 1794255) (lf 132506789404901) (lf 1490951))) (node (node (node (lf 1122439) (lf 1695916) (lf 1122439) (lf 1122439)) (lf 97318390292621) (lf 52232641372183) (lf 141303419347153)) (node (node (lf 11879456909) (lf 16107044943) (lf 11879456909) (lf 11879456909)) (lf 9076653869361651925158) (lf 53332555702301) (lf 69826438225983)) (node (lf 396334361072549896) (lf 125907840344261) (lf 486444291670442020) (lf 3178821)) (node (lf 15235080355) (lf 1062963875027648652) (lf 7449960547) (lf 15033491552))) (node (node (node (lf 92918464454789) (lf 15033876576) (lf 92918464454789) (lf 92918464454789)) (lf 4228243495) (lf 53332287348809) (lf 811059)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (lf 11946770586) (lf 123710025195735) (lf 17249067249)) (node (lf 10537361555) (lf 98531217785703672605851654) (lf 4353927054535982596134) (lf 3342673)) (node (lf 125905692598437) (lf 62127843385361) (lf 13429788193594314408012) (lf 13087473688)))) (node (node (node (node (lf 1335429) (lf 116558702215196) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 5839151123) (lf 1957999)) (node (node (lf 95118293049477) (lf 15435874371) (lf 95118293049477) (lf 95118293049477)) (lf 16174686383) (lf 119311441666201) (lf 974951)) (node (lf 117108525670533) (lf 140200551833759) (lf 436899747296051232) (lf 3244303)) (node (lf 2214846487) (lf 8560262142083443753096) (lf 7047274537) (lf 3342703))) (node (node (node (lf 13221568645) (lf 117659019165736) (lf 13221568645) (lf 13221568645)) (lf 8560118005452542083208) (lf 414377900465750036) (lf 8855513644349823500462)) (node (node (lf 1433759) (lf 138551887888456) (lf 1433759) (lf 1433759)) (lf 12282388643) (lf 14967070875) (lf 2072701)) (node (lf 100615985488019) (lf 1728707) (lf 15369789603) (lf 3244337)) (node (lf 53328528777241) (lf 1925339) (lf 132506789404841) (lf 1597575))) (node (node (node (lf 1122313) (lf 15302230116) (lf 1122313) (lf 1122313)) (lf 130303739125901) (lf 4353854988144777674774) (lf 8892402629997261095088)) (node (node (lf 14027202705) (lf 17046683727) (lf 14027202705) (lf 14027202705)) (lf 9076653868811560468630) (lf 105180088500219139439820828) (lf 572024230268092478)) (node (lf 119309428007049) (lf 125907571875973) (lf 130307766132933) (lf 3162439)) (node (lf 2751766563) (lf 778319) (lf 15906726059) (lf 15436144742))) (node (node (node (lf 110512261111941) (lf 16912924796) (lf 110512261111941) (lf 110512261111941)) (lf 12819243183) (lf 5973401625) (lf 2007267)) (node (node (lf 46731190509587) (lf 126458870415456) (lf 46731190509587) (lf 46731190509587)) (lf 1564735) (lf 140202833862815) (lf 17249050849)) (node (lf 14698143899) (lf 8486430125394151096454) (lf 131407277777095) (lf 3178845)) (node (lf 1026913085091496068) (lf 123709085556937) (lf 132507057873069) (lf 116558433779736)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (lf 26940786663433) (lf 14698586323) (lf 62129856897071)) (node (node (lf 385041) (lf 16912449603) (lf 385041) (lf 385041)) (lf 11879686289) (lf 123709622395033) (lf 7986798679)) (node (lf 954848893111279748) (lf 12752191664) (lf 140752589668560) (lf 3211543)) (node (lf 6375596055) (lf 876623) (lf 62129454227497) (lf 10200743943))) (node (node (node (lf 13221666949) (lf 131952670539816) (lf 13221666949) (lf 13221666949)) (lf 11745468587) (lf 1098997070630109380) (lf 62129856946257)) (node (node (lf 1187857) (lf 14362001487) (lf 1187857) (lf 1187857)) (lf 417829) (lf 68725987057755) (lf 68727664902236)) (node (lf 7895918115861830975622) (lf 55531042054213) (lf 1876069) (lf 3309885)) (node (lf 1335331) (lf 6241787981) (lf 128108474212521) (lf 1695751))) (node (node (node (lf 40134925950981) (lf 17047060606) (lf 40134925950981) (lf 40134925950981)) (lf 8707655931444491223180) (lf 9076770979996205891734) (lf 1007735)) (node (node (lf 5570224147) (lf 125358553464916) (lf 5570224147) (lf 5570224147)) (lf 12416524441) (lf 69825498701915) (lf 1153061708850118846)) (node (lf 7969822186296669536392) (lf 125908377182341) (lf 9003074085041039229092) (lf 3162443)) (node (lf 6778331173) (lf 1827023) (lf 62129722712165) (lf 16912539772))) (node (node (node (lf 110512261243017) (lf 647235) (lf 110512261243017) (lf 110512261243017)) (lf 16040452263) (lf 5973385289) (lf 2023635)) (node (node (lf 46731190542357) (lf 126459138850916) (lf 46731190542357) (lf 46731190542357)) (lf 1564831) (lf 9371954918371161129118) (lf 3187075)) (node (lf 18143888236565) (lf 44535120437257) (lf 9076843046387410583718) (lf 3211615)) (node (lf 56628003282983) (lf 132506252353737) (lf 139104396091621) (lf 126454038577176))))) (node (node (node (node (node (lf 155653) (lf 11544002588) (lf 155653) (lf 155653)) (lf 100617059377319) (lf 8265082710607389065360) (lf 132507057627309)) (node (node (lf 7379454317793767399558) (lf 14228676692) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1369121227842846736) (lf 6510288921) (lf 1108019663920054450)) (node (node (lf 5704425477) (lf 138553901154406) (lf 5704425477) (lf 5704425477)) (lf 17114325167) (lf 53332690051153) (lf 3293443)) (node (lf 86322065875085) (lf 128107668906183) (lf 7047274597) (lf 3178861))) (node (node (node (lf 2483101701) (lf 12215189544) (lf 2483101701) (lf 2483101701)) (lf 468400752277356552) (lf 1744981) (lf 110621361578709332567638062)) (node (node (lf 9961593105864873607174) (lf 13893173320) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030800529) (lf 1794139) (lf 16577781943)) (node (lf 10256777031044682629126) (lf 17181376688) (lf 7181475939) (lf 3244321)) (node (lf 12819095703) (lf 1679555) (lf 7584161833) (lf 11275395112))) (node (node (node (lf 188423) (lf 1597612) (lf 188423) (lf 188423)) (lf 15771984035) (lf 1098997070629994644) (lf 508967238012370992)) (node (node (lf 3288604689) (lf 15302516836) (lf 3288604689) (lf 3288604689)) (lf 105015642742935) (lf 68725987057749) (lf 16980541676)) (node (lf 18143619751945) (lf 97926090784102505085681668) (lf 486445941139456068) (lf 3309887)) (node (lf 15235063971) (lf 15906513101) (lf 1925227) (lf 14362001415))) (node (node (node (lf 79791760533807327459983364) (lf 1695926) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228259887) (lf 48934106603593) (lf 1007699)) (node (node (lf 14161191059) (lf 123159664394326) (lf 14161191059) (lf 14161191059)) (lf 12752142506) (lf 69825364451415) (lf 141304359002337)) (node (lf 1270064574955216914) (lf 1630279) (lf 1892455) (lf 3342667)) (node (lf 125905424130211) (lf 62128917192781) (lf 68727060930637) (lf 11543969816)))) (node (node (node (node (lf 9518817198302440767492) (lf 109961632350236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 6107603027) (lf 139104127393965)) (node (node (lf 95118293082253) (lf 15033983072) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849709) (lf 119311441764505) (lf 138554908639444)) (node (node (lf 86321931657349) (lf 139654889193596) (lf 86321931657349) (lf 86321931657349)) (lf 17114325175) (lf 436900847076180048) (lf 3326217)) (node (lf 86321998758028) (lf 8560226109437932765320) (lf 62129454243913) (lf 3162479))) (node (node (node (lf 2508919334607006007301) (lf 11274936360) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 6789194545579406164104) (lf 414379549934633028) (lf 140203907735727)) (node (node (lf 1695889) (lf 125357748158536) (lf 1695889) (lf 1695889)) (lf 417827) (lf 6376087635) (lf 8389615707)) (node (lf 100615985504407) (lf 811075) (lf 106993846205060452603936802) (lf 3309863)) (node (lf 53328528793629) (lf 1925327) (lf 128108608659657) (lf 1491079))) (node (node (node (lf 1237127) (lf 14228488276) (lf 1237127) (lf 1237127)) (lf 130304007577771) (lf 4353854988144777773126) (lf 141303419314353)) (node (node (lf 14026940557) (lf 16107823216) (lf 14026940557) (lf 14026940557)) (lf 9076653869361651925142) (lf 68725987057693) (lf 572024230805094494)) (node (lf 396334361072533512) (lf 112713432342661) (lf 486445941139210276) (lf 3195205)) (node (lf 15235113123) (lf 1695823) (lf 7449960491) (lf 15301640199))) (node (node (node (lf 110510650499205) (lf 15302312036) (lf 110510650499205) (lf 110510650499205)) (lf 7449468967) (lf 6510288983) (lf 679987)) (node (node (lf 15944596496403) (lf 138552827412566) (lf 15944596496403) (lf 15944596496403)) (lf 104465551409306) (lf 140202833862875) (lf 17249067233)) (node (lf 120407060603027) (lf 98531217821735768159698950) (lf 4353900032388126785574) (lf 3227987)) (node (lf 125905424130181) (lf 62128917192721) (lf 13429788191944845590604) (lf 109961363914776)))) (node (node (node (node (lf 1597573) (lf 117658213859356) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 6107586579) (lf 62129856929895)) (node (node (lf 112711552966797) (lf 15436636262) (lf 112711552966797) (lf 112711552966797)) (lf 11879686313) (lf 123709622493385) (lf 974935)) (node (lf 702645114753925252) (lf 17248542905) (lf 1153045214564909264) (lf 3260687)) (node (lf 4228128799) (lf 647245) (lf 57731273269289) (lf 3252619))) (node (node (node (lf 10000375941) (lf 123156577386536) (lf 10000375941) (lf 10000375941)) (lf 8560118009301034123400) (lf 414379549934518292) (lf 9372026984762365821102)) (node (node (lf 1695903) (lf 139651399532616) (lf 1695903) (lf 1695903)) (lf 12282388627) (lf 14698569883) (lf 8389615725)) (node (lf 118209782145171) (lf 1859779) (lf 15772475619) (lf 3309873)) (node (lf 53328528777233) (lf 1053962173398220994) (lf 128108608430249) (lf 13422362631))) (node (node (node (lf 22541129293829) (lf 15436447846) (lf 22541129293829) (lf 22541129293829)) (lf 130304007577741) (lf 9076798002144061571270) (lf 9445818464107209818288)) (node (node (lf 936845489248239752) (lf 17047347326) (lf 936845489248239752) (lf 936845489248239752)) (lf 12416639145) (lf 105181121531399715726917660) (lf 572022031244836926)) (node (lf 828746454143238280) (lf 125908377247941) (lf 128108474179749) (lf 3211591)) (node (lf 55528088969251) (lf 909391) (lf 16040943787) (lf 16107044871))) (node (node (node (lf 92919001391241) (lf 17047142526) (lf 92919001391241) (lf 92919001391241)) (lf 16040468655) (lf 53332287332425) (lf 2007251)) (node (node (lf 5704425491) (lf 131956428636256) (lf 5704425491) (lf 5704425491)) (lf 174826577051678) (lf 140202699612375) (lf 17248952545)) (node (lf 14698111123) (lf 8486466157489704943750) (lf 9076870068535266394310) (lf 3195229)) (node (lf 1368103) (lf 132505178579145) (lf 139104127639781) (lf 117657945423896)))) (node (node (node (node (lf 1597587) (lf 131951865233436) (lf 1597587) (lf 1597587)) (lf 26940786647049) (lf 14295916691) (lf 69826572574767)) (node (node (lf 647185) (lf 16913031292) (lf 647185) (lf 647185)) (lf 16174686381) (lf 1008925627905638600) (lf 17114783975)) (node (lf 1237015) (lf 140750240546992) (lf 1153045214564909264) (lf 3227927)) (node (lf 6375858207) (lf 745539) (lf 7047258185) (lf 10201653272))) (node (node (node (lf 13221798021) (lf 138549740404776) (lf 13221798021) (lf 13221798021)) (lf 129204361732267) (lf 972894631594852500) (lf 62129856946225)) (node (node (lf 5435957261) (lf 14362992726) (lf 5435957261) (lf 5435957261)) (lf 417813) (lf 53332555816989) (lf 140754468897004)) (node (lf 7896026205551422750854) (lf 46734143692805) (lf 59930162520101) (lf 3326269)) (node (lf 2617548835) (lf 7315529805) (lf 132506789159081) (lf 1105999))) (node (node (node (lf 22541666230281) (lf 1491011) (lf 22541666230281) (lf 22541666230281)) (lf 1062946280693907596) (lf 9076798002144061472918) (lf 974947)) (node (node (lf 3025491222364862709779) (lf 126458065109076) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 101717040758936) (lf 53332690034719) (lf 1153061708849987774)) (node (lf 972878684850667656) (lf 8412670172896167502018) (lf 8707908163813707907236) (lf 3195211)) (node (lf 55528088969221) (lf 1958095) (lf 68727060930667) (lf 17046683655))) (node (node (node (lf 6198790635083801870468) (lf 1695811) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040583343) (lf 48933972287513) (lf 2023603)) (node (node (lf 1677893637) (lf 131956697071716) (lf 1677893637) (lf 1677893637)) (lf 2089151) (lf 9371954918370892693662) (lf 3195139)) (node (lf 2214830101) (lf 3837319128084159971396) (lf 9076870068535266164902) (lf 3244383)) (node (lf 10846892702916925472774) (lf 123709085524113) (lf 132507057823949) (lf 131951596797976))))) (node (node (node (node (node (lf 286725) (lf 12215091228) (lf 286725) (lf 286725)) (lf 127005338443943) (lf 8855378520966094717072) (lf 139104127590605)) (node (node (lf 1155085) (lf 14362001475) (lf 1155085) (lf 1155085)) (lf 1369155862660497424) (lf 5973286937) (lf 16980549861)) (node (node (lf 86321931657363) (lf 139653412798566) (lf 86321931657363) (lf 86321931657363)) (lf 17114325151) (lf 53332690051105) (lf 3326211)) (node (lf 86321998758028) (lf 114912455598217) (lf 57731273498697) (lf 3195245))) (node (node (node (lf 4630585349) (lf 11274838056) (lf 4630585349) (lf 4630585349)) (lf 97318121824421) (lf 51132995625029) (lf 110621361574202983892762670)) (node (node (lf 1187975) (lf 116561655005256) (lf 1187975) (lf 1187975)) (lf 16174686353) (lf 6376104027) (lf 16577650871)) (node (lf 87421443301523) (lf 565315) (lf 6778806307) (lf 3326245)) (node (lf 14966579351) (lf 1794253) (lf 62129453998121) (lf 1409031))) (node (node (node (lf 319495) (lf 13423181896) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 1761367) (lf 508966138500743216)) (node (node (lf 5436088337) (lf 15435874383) (lf 5436088337) (lf 5436088337)) (lf 135802505322663) (lf 53332555767837) (lf 2089087)) (node (lf 396334361072549908) (lf 97926681115943859833552900) (lf 486445941139456036) (lf 3326271)) (node (lf 11476983971) (lf 15906480325) (lf 7449976939) (lf 14362402902))) (node (node (node (lf 79791760605864921497911300) (lf 14228570196) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 5973401685) (lf 1007667)) (node (node (lf 10403111059) (lf 125358687682646) (lf 10403111059) (lf 10403111059)) (lf 12752142490) (lf 69825364418591) (lf 17249067261)) (node (lf 87421711769747) (lf 56630687899719) (lf 61029808365639) (lf 3178833)) (node (lf 125905692565667) (lf 62128917192777) (lf 68726792429645) (lf 12215058456)))) (node (node (node (node (lf 1106053) (lf 10469629980) (lf 1106053) (lf 1106053)) (lf 6715398561535624495238) (lf 5704933395) (lf 9298240007368016167116)) (node (node (lf 112710479126669) (lf 15301640259) (lf 112710479126669) (lf 112710479126669)) (lf 11879702697) (lf 123709622509769) (lf 2023543)) (node (lf 117108525703317) (lf 17114325151) (lf 436900847076180000) (lf 3162383)) (node (lf 10537304204) (lf 8560262138234951729288) (lf 62129454243881) (lf 3211631))) (node (node (node (lf 10000343173) (lf 13892911144) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034123428) (lf 414379549934632980) (lf 140203773485287)) (node (node (lf 1302663) (lf 126457259802696) (lf 1302663) (lf 1302663)) (lf 417811) (lf 4501428942933745877018) (lf 8523833451)) (node (lf 118208171548823) (lf 1614019) (lf 15504023779) (lf 3326247)) (node (lf 53328528793625) (lf 1794243) (lf 128108608659625) (lf 548871))) (node (node (node (lf 1368199) (lf 14362706006) (lf 1368199) (lf 1368199)) (lf 95119232770189) (lf 4353854988144777773078) (lf 9445818464107210014928)) (node (node (lf 11879456905) (lf 16912449615) (lf 11879456905) (lf 11879456905)) (lf 9076626847213796245654) (lf 68725718556749) (lf 572024230805094462)) (node (lf 119307280507029) (lf 125908377215173) (lf 130307766132963) (lf 3227973)) (node (lf 8338730055520019054755) (lf 663631) (lf 4501501009324950700074) (lf 15301927012))) (node (node (node (lf 92919001325701) (lf 15436529766) (lf 92919001325701) (lf 92919001325701)) (lf 7449600047) (lf 5973401673) (lf 549504032302579762)) (node (node (lf 1677893651) (lf 139652339056726) (lf 1677893651) (lf 1677893651)) (lf 1024029) (lf 140202833862871) (lf 141304224686305)) (node (lf 14698127515) (lf 127008023060679) (lf 4353927054535982366758) (lf 3277139)) (node (lf 125905692565637) (lf 101553310987325458780586000) (lf 132507057873125) (lf 10201194520)))) (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 102157552558725185994768402) (lf 69826572574827)) (node (node (lf 918820095555379332) (lf 16107044931) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318390276241) (lf 123709622493337) (lf 8523800679)) (node (lf 954848893111279762) (lf 17248542897) (lf 123709958062288) (lf 3293455)) (node (lf 6375612447) (lf 630851) (lf 7584161893) (lf 3187075))) (node (node (node (lf 13221601413) (lf 125355600674856) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034107016) (lf 117112149942421) (lf 9372022478413690945710)) (node (node (lf 1695919) (lf 14227767375) (lf 1695919) (lf 1695919)) (lf 1466531) (lf 122060489244826) (lf 8389615709)) (node (lf 118209782210711) (lf 1613893) (lf 15504007331) (lf 3195197)) (node (lf 53328528744465) (lf 1679437) (lf 132506789388489) (lf 13422878792))) (node (node (node (lf 22541666164741) (lf 16107536496) (lf 22541666164741) (lf 22541666164741)) (lf 792728653582860428) (lf 8191327264458147414166) (lf 9445818464106941382832)) (node (node (lf 1204243) (lf 117661971955796) (lf 1204243) (lf 1204243)) (lf 12416639129) (lf 105181121517887267174711324) (lf 141304358887647)) (node (lf 972861642219094152) (lf 117111747289221) (lf 130307497435301) (lf 3227975)) (node (lf 6778298403) (lf 1712335) (lf 1071986469458690218) (lf 16107233392))) (node (node (node (lf 110511187435657) (lf 13422362691) (lf 110511187435657) (lf 110511187435657)) (lf 11745452199) (lf 6510288981) (lf 2007219)) (node (node (lf 15944596496389) (lf 138553498501216) (lf 15944596496389) (lf 15944596496389)) (lf 1564855) (lf 140202699579551) (lf 1157564759124345056)) (node (lf 981871590655615122) (lf 1646665) (lf 9076870068535266394278) (lf 3244381)) (node (lf 25841275035683) (lf 114912724066449) (lf 130307900350637) (lf 123155503644696)))) (node (node (node (node (lf 1597603) (lf 138548935098396) (lf 1597603) (lf 1597603)) (lf 468400752277372964) (lf 14698602707) (lf 69826438324327)) (node (node (lf 253959) (lf 17046683715) (lf 253959) (lf 253959)) (lf 132503030833297) (lf 1008925627905638552) (lf 17114783959)) (node (lf 17044108140563) (lf 17181425848) (lf 140752589619408) (lf 3195163)) (node (lf 10671579287) (lf 876635) (lf 7047258153) (lf 10469212167))) (node (node (node (lf 7231862348606289805445) (lf 139649252048936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611234467) (lf 1098997070630109332) (lf 62129722499121)) (node (node (lf 2214731785) (lf 15033172047) (lf 2214731785) (lf 2214731785)) (lf 303125) (lf 68725718605909) (lf 140754468897004)) (node (lf 1253401) (lf 55530236715013) (lf 55531981545509) (lf 3211583)) (node (lf 3615787041520735256611) (lf 6241755205) (lf 1080992019110461640) (lf 1695879))) (node (node (node (lf 40133852274697) (lf 1597622) (lf 40133852274697) (lf 40133852274697)) (lf 1062944631225090188) (lf 9076798001593970114710) (lf 974931)) (node (node (lf 10134659219) (lf 131955623329876) (lf 10134659219) (lf 10134659219)) (lf 12819194011) (lf 69825498701911) (lf 1153061708313116862)) (node (lf 972878684850651272) (lf 7822338331541218279556) (lf 9003056068993060733092) (lf 3244363)) (node (lf 6778298373) (lf 1712209) (lf 68726792478821) (lf 17046757502))) (node (node (node (lf 7379382255801213173892) (lf 1597519) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1450033) (lf 5973385241) (lf 1859795)) (node (node (lf 46730922074117) (lf 138553766936676) (lf 46730922074117) (lf 46730922074117)) (lf 12819292335) (lf 9371950412022486253726) (lf 3227907)) (node (lf 6241394717) (lf 3837319124235667931144) (lf 9076870067985174806694) (lf 3318163)) (node (lf 10847144907794593103878) (lf 132505178546321) (lf 132507057823917) (lf 138548666662936))))) (node (node (node (node (node (lf 548869) (lf 10469531676) (lf 548869) (lf 548869)) (lf 127005875314855) (lf 1728595) (lf 139104127590573)) (node (node (lf 86321394720901) (lf 14362894422) (lf 86321394720901) (lf 86321394720901)) (lf 97318524526761) (lf 123709622509781) (lf 16980549845)) (node (node (lf 117108257235091) (lf 138554572243056) (lf 117108257235091) (lf 117108257235091)) (lf 12819292335) (lf 53332689952801) (lf 3350935)) (node (lf 10537353364) (lf 128107668906121) (lf 57731273498665) (lf 3244397))) (node (node (node (lf 4630683653) (lf 13087604776) (lf 4630683653) (lf 4630683653)) (lf 97318121824393) (lf 46734814781461) (lf 132507192090855)) (node (node (lf 1302673) (lf 117661166649416) (lf 1302673) (lf 1302673)) (lf 8855234388183685070992) (lf 6241869907) (lf 8523849851)) (node (lf 100615582834835) (lf 581699) (lf 7181492323) (lf 3211559)) (node (lf 14966841503) (lf 1925325) (lf 7047028777) (lf 1409159))) (node (node (node (lf 581639) (lf 1409103) (lf 581639) (lf 581639)) (lf 97318390292645) (lf 47834326425623) (lf 141303419347177)) (node (node (lf 5436219409) (lf 15436734566) (lf 5436219409) (lf 5436219409)) (lf 7010591510958326464662) (lf 68725987057741) (lf 69827243663423)) (node (lf 396330512580509704) (lf 117111747322053) (lf 468429893160960036) (lf 3350935)) (node (lf 12013854883) (lf 13758931085) (lf 7315742819) (lf 15033171975))) (node (node (node (lf 84122371432581) (lf 14362787926) (lf 84122371432581) (lf 84122371432581)) (lf 4228243499) (lf 48934106603545) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 126458199326806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12752076954) (lf 105784551419033653416149022) (lf 141304358904033)) (node (lf 10671595675) (lf 98530627489893313900199942) (lf 4353927054535982596166) (lf 3211601)) (node (lf 95119098552453) (lf 53331750363153) (lf 13429734148749317144652) (lf 10201096216)))) (node (node (node (node (lf 1204357) (lf 13892812828) (lf 1204357) (lf 1204357)) (lf 8486285992611741450374) (lf 6107619411) (lf 9298226494919463764140)) (node (node (lf 112711552868493) (lf 15302418532) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849705) (lf 123709622509721) (lf 1040503)) (node (lf 117108257235077) (lf 140200551833775) (lf 436900846807679008) (lf 3211535)) (node (lf 1302559) (lf 8560262142083443769480) (lf 7047274569) (lf 3285391))) (node (node (node (lf 11074084997) (lf 116559507521576) (lf 11074084997) (lf 11074084997)) (lf 8560081976655523119240) (lf 396363501956268052) (lf 140203773452463)) (node (node (lf 1433735) (lf 131954818023496) (lf 1433735) (lf 1433735)) (lf 1499315) (lf 14967070931) (lf 8523833435)) (node (lf 118209782161559) (lf 1630403) (lf 15772459235) (lf 3178801)) (node (lf 18143888220177) (lf 1925315) (lf 132506789404873) (lf 1105987))) (node (node (node (lf 1630343) (lf 15033794656) (lf 1630343) (lf 1630343)) (lf 130303739125925) (lf 4353827965996922093590) (lf 9445818464107210014896)) (node (node (lf 14026940553) (lf 16913129596) (lf 14026940553) (lf 14026940553)) (lf 9076653869361651826838) (lf 68725718556701) (lf 572024230804963390)) (node (lf 119307280490633) (lf 117111478853765) (lf 134706081112293) (lf 3342661)) (node (lf 1351717) (lf 647239) (lf 16040960235) (lf 15435874311))) (node (node (node (lf 110511187370117) (lf 16107618416) (lf 110511187370117) (lf 110511187370117)) (lf 11879702699) (lf 48934106505241) (lf 2023669)) (node (node (lf 46730922074131) (lf 125359358771296) (lf 46730922074131) (lf 46730922074131)) (lf 21207416860) (lf 123710025162911) (lf 17249050865)) (node (lf 10671579283) (lf 7896134315035445444742) (lf 4353927053985891008550) (lf 3342675)) (node (lf 774711505958748292) (lf 101553901283135817486237712) (lf 139104396091627) (lf 13892780056)))) (node (node (node (node (lf 1335431) (lf 125354795368476) (lf 1335431) (lf 1335431)) (lf 22542605918217) (lf 14430150867) (lf 69826572574823)) (node (node (lf 253969) (lf 16107724912) (lf 253969) (lf 253969)) (lf 132503030833321) (lf 119311307448473) (lf 8523800663)) (node (lf 954846693886673028) (lf 17248493745) (lf 140752589668568) (lf 3326223)) (node (lf 4228112407) (lf 745551) (lf 62129454227529) (lf 3219847))) (node (node (node (lf 11074183301) (lf 126455112319016) (lf 11074183301) (lf 11074183301)) (lf 1400875) (lf 119311307415701) (lf 1974385)) (node (node (lf 927837191354318982) (lf 14228774996) (lf 927837191354318982) (lf 927837191354318982)) (lf 1466515) (lf 53332555817045) (lf 8389501021)) (node (lf 6715326495144419672198) (lf 55530505183301) (lf 15772442787) (lf 3244349)) (node (lf 10625756950164884652048) (lf 5436448837) (lf 132506789388457) (lf 647175))) (node (node (node (lf 40133852209157) (lf 16912842876) (lf 40133852209157) (lf 40133852209157)) (lf 1062946280693907620) (lf 9076798002144061571222) (lf 9445818463007429755056)) (node (node (lf 1812111379) (lf 123159530176596) (lf 1812111379) (lf 1812111379)) (lf 101717107875993) (lf 1826911) (lf 1153061708850118878)) (node (lf 972878684850667668) (lf 125907840311429) (lf 9003074085041039229124) (lf 3342663)) (node (lf 2751766533) (lf 1695943) (lf 1941613) (lf 16912449543))) (node (node (node (lf 110512261177481) (lf 13423370312) (lf 110512261177481) (lf 110512261177481)) (lf 16040452267) (lf 53332287332377) (lf 2023651)) (node (node (lf 1946361877) (lf 139653010145376) (lf 1946361877) (lf 1946361877)) (lf 1564847) (lf 8265145767599913156766) (lf 3162371)) (node (lf 1286173) (lf 40136939708425) (lf 8781695141208057757862) (lf 3277149)) (node (lf 56627600613411) (lf 132506252353741) (lf 139104127639725) (lf 125354526933016)))) (node (node (node (node (lf 873787397950718084) (lf 139648446742556) (lf 873787397950718084) (lf 873787397950718084)) (lf 468396903785332744) (lf 14430134419) (lf 69826438291503)) (node (node (lf 647199) (lf 17047249022) (lf 647199) (lf 647199)) (lf 11879653521) (lf 1008925627905540248) (lf 17114783927)) (node (lf 47830433718291) (lf 17181425840) (lf 1859683) (lf 3244315)) (node (lf 12819095707) (lf 12175328519692063703106) (lf 57731139051561) (lf 10470088732))) (node (node (node (lf 1105927) (lf 1491116) (lf 1105927) (lf 1105927)) (lf 129204227498147) (lf 9002984002601856041108) (lf 508967238281003088)) (node (node (lf 3288473609) (lf 15034081376) (lf 3288473609) (lf 3288473609)) (lf 3355738132) (lf 51133398294557) (lf 17181942004)) (node (lf 18143619768341) (lf 55531042086981) (lf 59930430971941) (lf 3244351)) (node (lf 11208532131) (lf 7315497029) (lf 1080992019110232232) (lf 14227767303))) (node (node (node (lf 40134926016521) (lf 13423263816) (lf 40134926016521) (lf 40134926016521)) (lf 1062946280693858444) (lf 1777753) (lf 974899)) (node (node (lf 10403094675) (lf 138552693194836) (lf 10403094675) (lf 10403094675)) (lf 12013887643) (lf 53332690001951) (lf 1148553160883421374)) (node (lf 1269787) (lf 8412634141899923931268) (lf 9003074083391570215076) (lf 3260747)) (node (lf 10773348921001831055364) (lf 53331750395977) (lf 68727060930661) (lf 85772107743256))) (node (node (node (lf 7379454313395251101828) (lf 1695939) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62125695688745) (lf 6510288969) (lf 1859763)) (node (node (lf 5704458261) (lf 139653278580836) (lf 5704458261) (lf 5704458261)) (lf 12819292319) (lf 1843297) (lf 3252619)) (node (lf 6241361941) (lf 3837319128084159971336) (lf 1908841) (lf 3228003)) (node (lf 100616656707747) (lf 132506252353681) (lf 139104396091597) (lf 139648178307096))))))
set_option maxRecDepth 524288 in
private def p2425682 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x624567c2dd04a92b3625083710d96135c2294acb8d4a04d41654ab188fa2ac2564c04b009a1f7434f82d0958f0b54562c2f506312b0e097845495830abc025804d058d2ace1e587b910f6232c46987ef105a11f407f8ab313b12afe2f18aa0957b01e40ae4abb855e2ae612082e2933f0abc4cf4ab78fc207643fb4ab5947a198c35c8ab38bc6176c5504ab181fe28e2557c1d911f52ab6085806d02a52aae11e801e955317f42b0429185222a02553c1c9038e1a0a552c17505c92a8e17d86dc954328e421681d703a210342058922953f1394271894e953b109c215429185f60a4437489cf02ce0b9c172867b056a299c36c472181461c343ca8720953717f40f48560953311f417687de8a370f641ea851a88b70bb440f445588aa19e422d4a978d420db422d47138e26028a54ac2db063124ce14d893295271a3c4394a9188ea11f43fa4a8f83b22142546c4dd14b52a2e4d6825a95131a4c433493387fa24ca543c08b03090d861968360950b0bc418f4a8385da200a540c2fb063d29fe2d786290ca929f6176880494f707644e44a7985b20c8a53bc98b05c5109e33384270a8d156e0f4852d0ab529d60978456931f0b2c164812b131d283610182c892e31a3c50642fd85fe0bf405b493d927a169c2c78836927b24f44144311853e25c2187c30f062202da539c12f02b529c603980d294df0f6c1ea86548ac31584338855a94db10242274a6b87ca19124f4c07113d1294e2968a5294d314b4297863494cf174c1224a6588f2286a531c1e1047a0952530c23d0399297e0b4818694bb01dc1194a5b8d4e1b3a52cc08b03191bde3ca86f700151d363c9874c94af07642a24a558d720af44fb4a538d3618a42b94a518d3614d43414a4f8ce61afa4bac2d312e92936149831a8ec71d8c1cf4a4b83b216641114a49848a0baa523c5d70d85291633c84389487105c244843c88870f9c1bf443b887619cc22144638812118c520c339085d28fe03c838c947b130c2164a3780a228da51dc663085928e615f866b085928de0f98220946b0d942b5491f85320a2405b42838506247c0514a1589022852387c70f014528ce29085669463182c4fd4a2f840e0b22516c409085928ae2d48558945303e450a4a2782660b32512c75d073d288e097845894430ce42cb854a943f040450ec4c51431286e2a38667085d286623983390865285e09782ca942b06c45074a13866a10ca508c47b141f01840a54a0d8d222412505c1cf057d28262d68558940f03fc2174a0581fe0afa501c27d063128062dd865693ff07fc16449fd86a6157a3afc7770e030e7c380875e93f7024c12f49f980c212140a349f78cc215124fac24104b927ce4ef81eb046215642ae83c500620d724f8c5a507ca0dfa4f7c52d0d420db42d5857893db06740ba49eb855e0bd4172478f853e0b6419047138e261e3c3a049e983d608c24f3c1ed03ca007a4f2c3530871278e20c844093c314b41a685ab0ab9277e34481eb06b215724eec6270a6615ca4edc12b016d0a3e14780b693b31a9c35c49118d1224424ebc5ed0a5e155a4eac10f087d01be037834f0719274e31482070ae9274619a8952939f0a9414880b68eb30ff405b46f98df21d641cf49cd825e0db422c49cb8c2e137436849c98a4215124e3c7970df5271617284b10dbd270e2e7863304f609dc17149c188121132369c37d01820dea368c6d30cb21b424dfc65f0cca1b3a4dec08b133f26cc4cf80b6936708e44d949ad847226b24ddc34d0aad26e630b863e936f1b9435e49b58eb60e7a4d9c30705c526c634f82ca935f13b434e86da935b059c05b49ab898610ca4d4c23d05d1269e08689a58d0e105c21e49a382da0eca4d0c2af133f059c18482e492f30bdc4bc499d89ba1b3a4cdc66f0d7d26661f8851c932f0fe424c851c8dc71b8c4b5499589ba143a186c3030619264e11981bf0469264617a82ca931f080c05b498d852e07a411a498b856e0ad400f498985da20ea4c3c52d0aad26163038558930718a436c498186da1a8422c497f8d120d342ae497d86021a7c36c497b803e0cb4197838c92f30be405b4975840625d417e82cf8cf60b3a4bbc1ff05620b1a4bac2fd058d25ce1468203046525c614680b692df0bec172496d883210f24b5c6870d7d25a6204842e92cf0fe4379865692cb0db42bc471d8f2e1c724b1c5950a8d258614982a110a9257e34286070d7925760f485b9045d256e26284750865220e441801e92b314842c1854692af1f0445b80b692a710244a949558836039a4a9c465085d25460d08174929f028c1cf870f129b1e5c3ad494b882e11624a4c19d01ca04da4a3c5d70d7925162fe829d04be032c32b494388e2229a4a0c41708a524fe083841b087924f62c888ac927701440a4493982ce0b9249bc08b04bd1c5e3ab870781461c1c38b493589961432499c08b01a524c60e28210925f0a6c18f492d866a10ba495c5d70d8124a62db82a3046a033c32b49278016028c37d87970e1d1bfe00586ff0df924962fc86ba9247002c1cf86fd0f261d72490c3ff05461952382c00b0e0e1c12186c30d016d247e38687950e5d247616e825a923716c4103823292330ebc00f491787c61324288491588d6120c3f9491388be11ac23f88a711aa24461a68438921f243447c858911f524362ca85831201) (q (ReplayFast.packedGroup 6 0x21de196844090bb08e411e877d016d210e01a8094904f096c12a85f10bfa007400981f085231ba4148401f8faa007a3e4c7c910b920263ec88428fd31e6c3f447c18f56209a3d3c7c111051e7e3e288088f2f1f443cb47958f3e1e523c9c7cd0f251e2e3ee878a8f0b1e8c3c247818f4e1e023bfc7b50efd0ece3de83b28e8f1eec3a3432f809e0cba3d8c04d12610dce1eb837286df0f5c1b7437187ae0dc23bec7bd0ef90dae1e7836a86d30f3c1b44367879e0d9a1b5c32706d50da6193836886cf0c9c1b343b38f620eca00ec01d0765004e00983b28037006c1d9401f912e007a42ec88b003d210e44d801e8fd31fa400f482790ba007a404c887003d1e5e449801e8f2b202400f4793911e007a3c5c89f003d1e16413801e8f03210c00f477f90ee007a3bec87f003d1d1e43e801e875b0eb400f432f865e007a198c331003d0e8e1d1801e865b0cb400f43338666007a3a2c7470e891cee3a3873a8e5b1d1c39647258e8e1c92385c7470e150e7e3be839e81471df4051400b8efa002a295c7930a5510563c984148e531e4c394471b8f261c6a3aac7930ea91dce3cb89b48df71e5c37d476f8f2e1e123b6c7970ee51d2e3cb874a8e6b1e5c39a470d8f2a1c323b5c7950f151d463ca87508a571dfc29547618f0214aa20ac76b08291c563b784148e231db420a439f8ec20e7a051c71501451c3638680a28e071c44051400b8e06002a55ac52d15d50a4655a8290931f0b5c4c74ac7855e0b8a4f9c01313e51d6e1e9875a945311cc5144a2d88ca28b24e1c3db1385244e23a8912956b0a6c126455b8b5a156a037c49700dd27d62fb89f49543160c4e449b3855e26ca4c6c5b7131925ce169897283fb01140fe41fb808a07ea20ac329082914ae195852a8c470f4c31143ef879a0fba310c3d30c4118961e9862489cf0f442734345864a0d121a1c32506850196020806480c70104031436b808e0daa1b4c04706d10d9e023836687db0f341f641238086048a534c3db14d12a661858abe93c31a244f049e38d0e278a1aec32d06b901fe024807e80f7012403d407d809201f2041c049010510161ea840488070f54201440187aa100209cc04b027104ee025813a826f012c09b493184ea24c2107c04d041d18c61ed8630841b01341064211809a084227cc3d909f10d6e196835a86bf0cb41af463387b618ca27ec3d909f913de1ec84f689f70f6427d4373865e0dca1b7c32f06dd18d61ed863486e30cbc1b8408180920202533c27714cd2526025894894fb0f7432149a38f7a1ec417a8abb134528fe30b89bd8a4215a2092c125137a0bb440749bd824a28fc54c82ed14fa0bd418c82d3063e28fc09287df100203fc55a881f0d1e1a9c3ef80ff101a201c3ce89bd1542206a4dec6a70fbe03fc40688070f3a202421186f3102a130c51e864915ca10cc2038409039e07642eb83bf066a204c4de8816956b2034403879d0dd6093440a86fd10352ace350836d0ae528fe5638a7c938f0db451f47198016271c38c4a7d824a29f24cbc2ed10291bf62618ab485c31bcc4cb424d8dd22a02092c12505c21fbc07f847d10f61ee41e583d907b6093417a831f06320b4c4168abf11a61a9c3478acd117e1bcc4658ab30b461bf435b875c959b2b7c3244abf8d3e1b7a550c5a30dfa1d742ed86b7157d1d76366864104fe2b3237ec0ff0d4e185430d86170dfa1e4c3ae8aef08661ae41df8aa095df12f457746fd81fe1bf43948af10cd60ab41558a07001607f402a8029043d2bc63bf86fd057e075c0e881d9001614ac570c40d0cd92b36365864103360a04389c71305e526f655085610d4a17142da85a915990b86126812508460bd417082af0036004c08b89bd03190936431824c95bf073c1eb887f07b2130c51e8433080e198c204833515ca22ec2eb854104ae097c461823d0122007c0b4818701ba11744c5c6770cde157a4a6c4e7073e25343bc46fb8df6002a126c12508462b8418c82db10ba262c56f81e703c2093400f816905cd2b865708978824b0494563886295df13341cf4125958e0492576c6170d992bae35185750a9e1a0a574c32b0cd92b9e2ce85a311f52a2e31f86450c2a0a044a7423f847e095a1d7c1950a1504961d78a8b10ba0492545c85d15152b9626186b895a719d41714ad186720dea4f3c3390a950ebe358897901162964568818901d2041408581cf123a175c1d7864910d2279c3798ad293cf208c0458ad1039e0afc42e886f0cd2279c2d1854510d51926261847514710ebe16c8a7114c607a419186490786007c1d7860c95c714c40e649fb8cd215124d6c13305950b861578abb13162b7c049824d076605b4170498b931627ec4d64ae181162b4456fc18d031200dc0b4811695bb151456dc669057d2a2e4fd8a8a95b313b41fc8ad7891a144a4d6c9ad031a062412a816d02d2174408b83b3005a0f0c069498b84ae097c11e8091003e262c555c16905c92a2e545818c85170a7414580b695170414085801f131629de11e82e2824b04945558a8b0122093453b4a8b95160622555c08b14b2096c082810b155527ee048825114ed26b60c489ad04a9049612f808b04be095c4fd8091047208f4120898b016e007c1d98167020a049421080e695ab08fc0e64ad3811629641ff851d029e034a3adc39f0c421d6c3cb878c95a3) (ReplayFast.packedGroup 6 0x31360e7855c989703fc5f14c498cf210fa53dc5df14f5311e19c8bfe988b07642a54c438b32076410e4c4189c61a5c30b86ca987f186c30a894e987b0f942c589b8926b06c449a4c3b83e615b21f4c05f07d230e62c5836506fd30de2c086950c2e28ca51fc581147d30d633086b898670cd42a14c3185621a8c10482d0985f0f942874c2d88b2114c0d2813781ba04da615caed0cc2159a614c3650ad930863568c20984f10242254b578bb22d5a612c4170871308e30b8aed0da21ab45924c218d5e253a60fcadf057d3076333856682b3043c21f803102b1306e35786ca98330d3c4ea4b1987d62c6260bc27d0c85305607b8a148b0f07642c34b31896e13045984c1386ca159a608c7050e9d04661f285a50c85045608a800f0231303e14f8322981b1ce41774bff81fe2ffa605c359006e1582604c52d0af1301e340843c980b125c21f4c038ea60d9a122c275048929de0ee82be85470ad453b4245838a0912147c2a3051d2646157899097ff076456d8bfe98030d9c3aa8a2497ff07642a347178ad2159c0fc871706cd2ff61fc839097f710e45fcc43d00720d7a5fbc3f70a392fd60e3820c81eb015407a814a93b70b5417e82c90596082c4ed4bf3881e10444914bf185620acc19649278242047c4934bef86861d2c3844bed8ce219f421f4beb89ba142a5f4c69709ba1b2a59ec69708962cf43654be784f208325f2c5430cce10aa51ec133083e26024b4c46712d104fe26184090d2e137451e844d027e14325f1c47714792f86339855697bf0a6449b4bdd881a10ba5edc191033214325e2c05b178a052a5ecc26b04ca08725ebc5230a8528464fc819114212f5651285250dfd2f4e3ce8807129d2f4614d81248e671a8c29a82090ae906ee1a081db1435028e38780a30df61ccc14281ba8247048c0a44bcf8bce0e7c3c44bcd890a22923afc3191596247a268c75f09a126c618089b0979701841bf4bc9899a2f1e2f186b8978b0a04062864497870f341e8850a97830ca4192842a977f0f341e9863e972f14945cb4bbd8bae1adc509855e9777103406d4bb98a5a16ac2ac4bb7908e1e94420894e976b230444687cb129d2ece18089ae976314c42af4baf80aa076c11141bb844606ec1104bad836205125d5c09307912d665a68b590bc21dca5d4c47d01de04740a24ba78bc217642a087630e0a1034077842e974b233c00e801300362022441c8b7110524963428924835f016c0d7814a974718043058ba191960074009801b003d270634989c0973f0fe428c4b9d84fa0c7a5cdc1d9057d2e660ec8adc972f074c2a24b95835a2e4e0cb8144972306cc2884b8f839e0872596c645165a0fac387477796ea1dda011c21d004608825c6c061043d2e2e02180410291136e26d850c97131b9437888f6970f0f341e98642970b0ee41db843297070cc419986828e73002c39c4b81879a0f442874b7f877e10ca5bec27f00c20f94110826b0c852dee02a802904452de637288d096ef0f8c260850a96eb10b41de842e8eef1c043bb84d296e71bc437788f296e305f42164b6f96be139a5b6c329064a10ba5b5c27d04392da645e86ed11912d9e37286ef12112d9642c88ff16c7181c5b0c6850d852d7e20584a5085912b620584b709b212b25aec409081a1c6638c8122832b064c0ca86ce8e431c840db4b5b87a60f443654ae986522ba2596c6450c820f8c5964b59969a152c19f877296ab20b45aa4b578bc228925aac013003a006c3c24b5385e20c625a8c6170d2a1b2a5a7c0df022d2d362ec85230a892d2e20584b708590c4e166831305a12d2630a85d90c812d1e1a485ab0aad2d162f986c29107004c4414b4383e62d0608d82d0962b004c58a4b3f808601040a34b3d86c618442b945878a42161c2a24b3b8236051a59cc863003a004c00d87c0966f11dc07c84c508592cd62b9857904f218ca599c3350a8d2cc60798103124509ce1398630965f18443204b2d8c2a1dca4cec69713392bb634a8aec9657167c19c8a1a9653067c0d384b4964f18043604b2589b213844a74b2380b606d40a54b2180c216941114b1f80aa087a58ec84910aa17fc58bc013162d2c6e206842c96330f8c4a74b17803600743c049f180c227c258ac01d00361e52589c061090227c2441c01d11052c461e7871706d52c3e2eb8544961b15742ac83c506b92c2e34d862d0ae52c26477859d106504ee0ce80e502752c1e44488bd0f8e249a582c2f505aa2c0c18c8289123e04ac5804b0385260b6418c4b01855e0b1c16586a305c608f41074ab9856e2ae400d4aff917e120c3f74aab856e2aaa57ccaf9117d2bf606f82e495f71ffc24188f695f311ac45d494395f2250c3f54af988da12143f94af7890611fc3f54af588aa115c350837095e71a24297868295e30adc15a83ac95df01d41fe80d295d705b44f54adf85560ab437f4acd82e227aa546c68f12e208243c543878cee0b42041c3590d12158444f803d0cfa020c1c3843e936b0abc18582e280d301a4069489785120a6444b49318cf60b92388c4d909ba1d8c38087110e0a1494336489f8d12157a44dc2b712a9225e4bc80b702ce0b9a449c2b505d1223e33a8681088115ee40081d9102d15de2bb86770af5222e0b983ac910f22dc11e82410026220e00d87a690ff0bc417d8a8d11a521f633a8681056a))) (q (ReplayFast.packedGroup 6 0x9c613882a2852b096c12a85d7039e1512138cd11052a09c400b8011135208f468a889304aa209c0e782f510da21c44378c9710d5224e00b823d112d0a563438d0c84e3344400b8a63052a09c46878892955f2abc41c4d1583ca342412e49fd83ca18244fe4d138d4e2672449c23d112534262fa8d089a23005c04589789a1f067c05b4d0d802e00444d486c31a17182c2fb801c904f096c30188269a13182400e4d07912e0952682cd050b3216944554d0591f6167c4574d038bbe152a221c34f022210fa02fc05f088526a60b68af113512e9e07f8a77174e0afa07ec0fd037503be0778b1a9a030a0413f8b2499ff1abc26c86cb0c72142a19ec5a300c22c8410f85810a962e5c13f833d19fb1bec39381fc99e719541e1864e923b20fc14d8cdf10e2247418c87ab024a219467e8093012233fc0c3887d19e533fe048810903061f0411e82e699fb0634086811102120b6c53187c0923b20fc14d87ab10c625e40458189123a05b430185f1167133ce0b68cf3167133ee2cd833908f210ba67cc09104bd33de367826d0d9533d6030885e99e72aac17182430f8133c62f6855899df08e412a4ced82da0b922e8c5d105c5021e043818c99d701840a44ce983ae074437f4ce78d3615dc2b9853512fa18bc1064ce585aa0b2a530c2b50a6a07845304ce38c0617c45d24ce1848217c431385d497c319f45f04cc78b2a190a574c07302a51c4657487109977016c6274c01864e300264fc671193d2d761948b5c939b1a944e64c53882e314a632c3d707b615da388c3d10e211d765ad875c95172efc54544619702319209fc461027d32c61928cb0987f0f4c61f4b19879a2c62493c043124d2a7e1e88a9e96fb16945be4b9589062e52659c6970d952c961e88b24851b0b4c1464c0187a2300264fc67d19750676169819c991f00546474c4185a6331a53dc58d14f51bde19286f697e71abc62047598dc21d625e9c32917e52d760218b5c93e720345e949e993d227ca4e6c49113992c562d68b1492e70b4c4b9487d856e21f211fc5f5047d0b0633d82c080e316e40384c858b72327a629c687190918ae374862a97471a746294a238d4a288a515c52d145512b635784ac968f14b45a349c188ca2702588c04716212c765d18b1c951b2a345494a278d4a289a62ec6a5196531662d78c588bf317e462e4b458d0a2d125d1c5f71745337e3778b26961714cc5854b1790922c5a421c3c710850dce027837286e3013c1b8423f83ca08fa66ec18d030e02440b4878a999f234c0098cce99b707141074cd984720b8a586c66f0cee2c3266bc24105d101ee067807a99ab0d3421f4cd387ca162c1bd4cd1867a07742a34ccf91a6007400d878a983b162c1b28c1d089d333633b866f0ab1332e10386a31811330614f8c8a99370bd415782c892cb1a94644428d8b661a8c103836d12ca15e414f828d1981259610385b319362592600c4dd09b230024f4c5b913d1326e33f8677040e16cc64d4cc98b72155a663c31d181e0bf2604c5ad181133162eb863e925b147c333892d0ab92e9e0ea8ba685831a04160845c99872cdc40e4cc18cfe32fa4b9c97304060a34660802f045932e617a8cb886df013c1b74cc1815201f44b94cbf85fa2b2c05b423198fa01f41184cbd855e080c18382c8997710e421e803901ba0cca65cc2af13d632de64482ca98f3162c30b8c78943b03e450e4cb586be1102659c41f026611721f3c3e70a1d28d60b4818a8b0b16142908a3499630cdc19e892283470b340d182c8995f1a9c3654cad82662022655c2b3027132a6025804d0599329e116802f046532960f3823493ff0ac44ff4ca38cfa1102038c07106a20e2a644c0e51911326e64d82c9046601dc17e419d855e0bd416582c904060c6414f80b7033a27aa650c61717d1327e03881eb046932763538aec99370124026823299330bd418d462b860618ac36c4c978bbe160264ac4e10d9d160629085810a8928fe34a8a3e991f0acc17e8c8f016d324e2e78634992314842c08568991f04c41654c8d80f208d2645c077046932260ce8138870715d41c1857c990f043424b843a80af03ec02b814a990b121c21e44eb89d61b6a641c2b104120b3203fc07f02b50d860ab802d02b500c6018836099030ac41974c478b3e311a63fc00f003207c263ec22d019a08c263dc10101ee1fc2513c2b3144d2c5629681eb03c60cbc2bc42cf901e2c52163c2cf058d31e61b2869709ba159c33086ca97f7105c243868717f531de10686a3041d31d60308481029526de30389b68843108406f84b498e704045164c7194761ae2637c1d9055a03b415f442f885e31b63338542974f15045d3840b085d12ee25d84d90a1931ae1f2850a97ab148c5ea4c698c2e15a2631c12f0d4a122c4a5462f8d3618ba587c4bb09b2142a532cb0f18c5276e35189da93070ce45324759834e1a6c4c189cf06061d6256dc439087a0cd40748adb0a8d1bde37b874906852cce599843a8c5f18bc18186d898cf151c2a283bf0685319613185110a1a031c0cd870298c71a1c35d4c618d36260a62fc1d50dfd31762d4852d18b71a142ab4c598c4e14cc559475994fe069c3ac4c57817e03043224c5586020c72529c5a914a5314e27686e70dad26ee34489ba834f18a434d86d7034e1b62628c0c1017a143a627c1b50291) (q (ReplayFast.packedGroup 6 0x19a42b4886304d20b4408d814700b63492041c7ef075202ac1d583a101d203dc07f82cf116e05a43be809101050d461ba81c702fe1a9c5768b510336177c46185db0bc6175c1d483ab07420afc0e881d705da1adc16781690efa0d44255851f0cce227c21688b68957071c30b817f0d4e1a3c2d1887b0f720f2c2b3866d180212ac5e9894c823b05fc0e385df1186175c10986370cee19bc4c58ccd0b7e0d3445b847d01fe2ef206dc7ef01b61a8c43140db82fe071c2ef88c30a5a158c2ed85e30b46234c353868f0c6e21ec3dc83d707560f6c2be8b3503e616ac451848500c20884140827f0c7618f436686cb06fe066c54f8b10807b05fc3f781c70b46280c46986a70d1e057c35886370f720f5c1d483ab07420f6c42482ed059e05a44318b1d05ea0abc3ae82a30c2e186c30a877d118e008404886a314ae15f459a81f30a9e19a406d821d043e0afc13e805101d2097c01e85510c19036e3338669038e168c43d87b9079607440ec82bd0ec22f143828707023a036a2a7c3d707b6295c2be81f3038e168c69481d90572230c33685ab080e228c34180610a9e088413e825e9a53071c2d1821f0a8a018446185ab1145295e0e385a30a3e14b452b88c294070f641ed8aa282ff280c431417b82fe05ec2864a03940621224b2c2c912ca0b1a606c2d50631280e0e388cf0b460abc17a887b0f720f2c606866f0d0a1a1c46188b703b22d3450187ef163a2ffc55880ff01fa0cfc15f8adf0e6e289425f82ee9407071c2d182d5059207cc501821c981b0bd415782e305ca1ef41d480b3015634c40ba885d004202446068d290fdd30360bb88cf038e168c43d87b90d862d8c2eb88c3172e31bc6064d338e6e0bba698c1c7119e168c15782f505ca084c1d480b507560e84072816916020b3c16a87ef01ee1b0c5b185d71732230a697c1b10a192dc60bd8b70957f0f641ed8abe9a5b1df4695c0911a53042c0c64d278cc62d42465c41b066106f629281bc8c1f046c22841c79092232c30781c707aa0f6c14d86509a3f19842b44a178d4a285a68ec6870d852bfe0f681e50ef908361068afe8c970f5c1ec84871a35183e0e388cb07aa0f6c325882d0542194c37486f30dde234c45f88cf105a0ea41d583a110920bb4167860f158633e60f38cf88c1f1a9c1eb83d910c60b4c62e860f1175346617682ce95f3079c019825e95871ef405980ab0efa21740f082568e5f1cbc142464b90c6232c32587ef163a2be445f8d1911761a4c68e88d309ba2b0c37788cf1a42344c6578cf71a3e03b426e857f10f61ee4693809700b606d4179850f0e7e031c67482229a4f1374465887b079634940d681210a1a143c0a484b9098e018445183ef0b5e1d9c463861d0ee534963dc83cb0e25347e3dc83cb16462e543894ac3838e232c1ea83db158534761ec83db0dd2347a68cc57f0c961fbc57c88bf1a3222dc68e88489a471bbc3604d1d838e232c3de83d507b60a6c32986ef024a233a68cc6a5163a21ec3dc83d707960f6420b894108ba122408d88a300c227e465d8149035a03b407d80a3057a088c5a9c261043d2c761eb83d908be11c423e8d1c95f3232c1ea81c707b62be2325c1c711960f541ed864b15f31bcc561464b838e232c1ea83db0c962b0e69386528c9722fc16a864b0dd21bbc46988cf10fe22ec353860e90ff0b543528647825e2642307cb53133908361eb83d908be2b0a0e3c8cb15f20ea41d58b1d1186233c1d583a10c1e071c46585d71a32191c106886285bb0f541ec8ae50a3222fa106c20d0b0e231a106c57f07ae0f6c2d786a3041a15f428f8a56841b0824690820d07aa0f6428c420d91461ee41e583a907560e8445f8ae5116e07645cb85450a961ae429184cb097232c416780d50efa072604881110319071e68c82dd0bae232c1eb83db1a46230c2ce8d290dd21bcc37788d3117e233c69288c703b2071c35185730a3e15120e3cc650d1e084c1eb80b507b608340e481c70ae61a84171887f1175349646181d91a4934a61ea83db0caa349e14d88489a4b2a844614d2391962be62fe884895872b0c57c4d2187b20f6c3538a9911a532661698c989a3f0c0436e4d1d917622dc68dc6a5128134664658849105a0a5c43182d31589345e1a6838885bb0ea41d58b1d05b92a8e54c886294df115445d42dd9092232c46785d707520eac1d0823d0496094416e8a6f0dd21bcc46988bf0d4e2b9445b82ed1a2d0b7646788cb0bae092c323825115460b744694aa387b20f6c5514d17859e34460c4818d02d204443be42dd8d4e1ae41d483ab07aa0f641d0831f0a320b7445f818909960b3a686c6f10a31341e37286dc992f0bd44314c0f981e25e418e49a995ce20e2413c1d911f109c600b81cd0022006411e8d0d112e09c40c68117160a209a449c82f0b3a2362413c12510c90a5617882a284e3073400b8011135208f46868d15037205dc44b8a6304b6342c12a81cf04b6175c46f87d7113223f441d859d052a31143348341057e0bbc0798738839b005c00889a9047a343468a827114c2325c15a8893104e0a8c29a8d07039a073c57382f5031a03a415f886b0cd20a52687c5df13b1341e6868017047a06fc6834d0d9a220a8a530c20114c1325e00b823d112e005c00889a9047a345441a8255104e073c41c8595052a19a415f80e90319) (ReplayFast.packedGroup 6 0x169c0308c2911fe07646688c6f0446087c0f9826101460bd4537c2af16810dde3478c41121229bc48582ed103e1a4c476813d12e22a4c346837709120db403d85af147a23fc2bc83db151a03a457f4c418d1e29bc485869311da105c4b88a930d1a168c3dc88ff18531a2462047b98cb61ee2537c68f0d0e29bc5b386be94df1a3c62688ff03b21a3454989710d2623b461488b30d0e22743ed8a6e989b1a3c3468a9312e21a4c4768687158531062968a0298531a1c20b837709121a0c51e82b10e761e2a5fac5310d0518ae31586e90a5a18a42d486830aea25f45fa4c0f86a618242b04bc58dd20db431485af19cd093e12789b4977b16ac1064ba38c522e8a529c36f11ce294c4744b9b8d0a1afa5c8cb63109d2cd634888db163b0f5c47c4b0596c6214a57fc34f08752b0e2968a5680f7105c344834d0b5612241b6838d0712110c03d4abf803a1dfa55cc359154704442204a6f87b603b4523833c8dc31b8435f4a57882e280e157868293ff012c027845893b723f462388de939f197446b808311dd267e0cb8148931f03a43a149798a5a07a42ae495f83e611ee17882c6810711ec041494d92be212a48fca8f1041234e1ac879488ab105c22a403d807a303a138c03d04e10a3601e828c862300f418848cf807a342a463c03d1a11230e01e8d14839b00f40e6419d807a067245fc03d191d22ee01e8cbe916f00f46204759807a1d62451c03d13b50a3e01e828e8ebf00f43af4013807a004a00dc03d0035225e01e8ab890f700f448f4863807a225a00ec03d0039217601e8b0485fb00f417e430f807a0c3a186c03d06190a4601e8290909300f44c7428b807a0a2a416c03d139d203e01e899e8fdf00f44bc40b7807a02da3dec52d0bfa26ea3dcc1d90bbe15123bec82310d60f5c43247658126095401b818c8ec318243b0434b80d60d2c1fa839086ab04441aa843a8ec307b41ab85608e870cd421d42318b5a08c239dc439007210f2325c5d9129d08c62968b1513d208c22e6ca470a85153e07082b50f81028e65d8149035a028a28dc65f087a12ae07482be88ab122448843db8cbe2e6a1ecc11b13210f5e0ec865f14090f562cc8544877314cc67043ab91ca181c42643a98a1a0ee428743a18cb6319a1bbc5350cfa12244c082c18096327a106c65d0cbe03fc50382bf066a3132041c339140d00f6041803c838f0d9466940b38c2a1732038c3eb172100f664b80b3119e01c410686f106ee22ec43182c111a600f416986a3038e231a1bbc0710d4a218a16ec73b05dd083633780b30d7e233a0e3c1c70c2e162445f820d09ba2fa433086630ad211340f9811b058d0b0605988cf07b20f6c68342958de21afa08ec7050ead01c643181c70166233c55f88d3007a0b4c08e88c70c2e16244ff83d707aa0f6414a81f3192215a42b688c30a3e1984333868516a20b743f78b1d07423174160877d05961a0c038811b082e228c45b80ff140e0ddc0a343a1807a0b4c65c42dd807a0b4c08e88c70166233c55f88d305ba22ec26e8365117e228c37884990a350b761eb83d9025e0b046724295807a04de1698c9a823b00f41eb83db040e0b2433f857c816702cc08e40db81da03ec38240b381b6071c31b86c50d620b7437a80b307aa0f6424a8514816702cc06dc3a9116d02ce1d081c70c6e1b1435882dd0dea0f5c05983d90d120eac25588a301b6231c14a88bb082e192c22a8137087912ae01e83d707aa16e468b43ab8742071c31b86c50d620b7437a8487092622ec451829501b6231a1d0c1c70c6e1b1435882dd0dea00f43de83ab07aa0f641d0860d05da212440782930a2a049445b8487092622ec4518295118e2984688809115860f2e0848a5e875300f43de884906a30a4c09242dd807a21241498c9910c5036e01e85ad01b6218a14ac1c70c2e162434786a7007a11b41b28c1d0ada2bb408d81f305e2218c0bfc2d3058d00f601e882c81b700f4416820718c902ae1b2844a807b218c0bf83a907560e8468c82f501b600f43de80b301560b9c424885d012200f40c440db81b60eac1d483a102fe0bb4167803d030d036e0bf83ab07520e8415b803d12de234c353884905da0b3c0e380d50f7a03a408281090fde22dc5e480db0d6e0b740928189062a092417340db88fa071c0bf887b0f720f2c4ec8ab1085a176c674840b144902d619a854a807b00f41d483a107560b3c176817e807b218c17a83db07b22a6446982af02fe348404181c702d200f435885a3042618dc43d87b9079602d405582d5063a0c6437a827d054e13fc580812f1176036c463861715da2d443ae86430336138c2f185db073e1be43a1876505e602641348c2907d9036e35182c9041234b2041c3d907b61a3c55188d2807b05fc0e385a30fde21ec3dc83a907560e84041803d1092073c50188d313b20bb4167816915fe230c6378d03172e2b741de80fb01fe0cf437b408382fe036c041811d9406234a06dc1c71092177c46183a907560e8457f81691a31020e0bf86a70d8a071c424811d01b6231c041829515d904763f783d707b2117c58e8471129229ba041c2130bae05fc0e385df1186212404187ef023a02d410786a7118e2bb45a8819b0c2e1a3c31b83a907560e8425583510b7e0bb435b8561059e0cd40b484330efa0d6445b44ab85e21fbc0e385a30552)))) (q (q (ReplayFast.packedGroup 6 0x25c409bc207026d08361598c8080f71a3c03d883d0d2620c44118301041a1bac4d7420d8d1e01ec10682ed10020e84417883d10460c044108aab055e27ac0b3827113661e1456480b707af044404343a180f620cc4a6820d80f61a3c41e882306021a4c4188691106e197c346883b0dca30a436d84f316aa08345a0882f01fe0afc48f833d8c161b02106c07b0d1e20f41d0883a80f701ec35d86eb0a3608341808a8909da145c243877c841b01ec35d86eb0a36083419e89af0d2623941eb88d4867b1bac4d786930d221bac34684eb15121f0c44288e711ca30a40ec824f07b603b432c88a7067a1d0a35dc51b00f61a3c47f86bb0d1e146c47f83d711c11aee347869311da121c35d433d8bbe0cf235dc59d03b2197c15f865b01d22cca28dc51b05f601ec28d86930dd61a3c34689af0db62a2427882af063e2b2443d884c811b02340c646598926266228dc20d0d1e2a4c3ee851b11c20bb440f8859024a0a64407451b8d1e1a4c47689710a5a2a4c346868914ad083603d820d0a361bac34986590dd61aec27686e3135e0c04182830310d621943d58c47016e217c1fd8ad68d771a4c32f88e503b2167435d8a0511a91aee375865b14c9146e03d820d0d1e197c48588ff0d260764476851b140a238228dc687082e121c28d420d841a1bac34986590dd61aec3a587b985f626ba3a5c6eb0d261a443468a8911ce0c044be84eb0c5a093a35dc6850d7519664388bb311d5093e009801b003a1e7a106c68f12161bc45cd407b8cba01ec127820d1896265a106c69100f6083458e820d00f603fc467820d0f721962106c659041a1d2a4ffc01b002600743e4420d8cb2093c03d820d0742207448eca291161083603d824f041a1a4432e8b3710310836127807b08fa14b42d5865d041a1a146614659849e01ec347865d11ee2cdc40f424f80f6093c32c80ff0d1e24744348301109e0abc4f58ac913e3059c43d8124929b03fc48ec65d17c5196607f868f0cba2f8c47b424f80f6093c32c842316691966127807b01fe1964467c3db11f9196612786590f731b9403d80ff0d26197c34683db11ca21ac180897d0db618b427982bf123e1b0430588cf0036004c3c9424f8cb2093c3a5c3a111e9093e32c807b08fa03fc34986910f721d2c1d08871116231d412789068f731a441d089028e97196403d847d01fe1a4c32e865f0b560e8443888eb06da2c2c15f8a07039e0cd42b088570c122bac5d2465980f603fc347890b0cb20f6c47f465980f61a3c47b847d01fe1a4c34886850cb222cc35f824f16cd196634289710a5a11f45de4443839e087a1bbc5a70b3a22aa03dc37700f6235c221881105da03dc46f83db0dca253446c44438d22236c4328c7511ba168c32d844311b207643dc854511be175c37286c088871a4446d886518ea237424185a30d26235432c85390742237c22188a500c20f9412789f1070203ec1b587530e960d141df84c70d71110e29683010b5627bc1b68ab304122c2c5558aeb136a1e9c441876114cd0e863728b9a80f71a44620844300f6028e176881880f7310403d8443123a0ddc051886918ea23ca051c74305da0e840518804923b168c17687b9102d110e03d8c4106ee1a4422188f110d223bc5848c750f7223ca221c07b18820ddc348844310da23e4180859d10a61ee448086e9125d110e620807b06ee110c3a183a1014623ee48e886e8147120c346830118ea341447d8aaf0fa6232444a88af07b6018407d80ed0446087c0f9826114de028a1d0c4170906196c346837509120db45e2898112822b9c47d8aaf0236135c1ed80fb19760e842a2874b0bca1adc3b387cb87de142a3a1c693151231d447444439882120c03d83770d261a4434686370b461ee447287cb111a105c22185c11156018457d89f1049e19c41b1836b01f603b42bc875303e61bec0e8821e8887168c3dc886b06021a4c47284170d1a12241b689ff147a250427984430ce21d0c074843b068e0d3c1968209003a18b42be47438cbe0afc48f827115761e4c1aa80128887110c3c982b114a101ee620807b0d121a4c348868d05da204c40c8ac3100901ee34486930d221a3403d88f111c62b0c434407b86ee1a443a1807b10da240418086e90c552a361ac83530766294e00d801d065918ae497885280f71a243498691027a1a34296807b14a6105c3158683055e21ba3a1c4830d121a4c348874311ce105c57d88ad069a122421c474389061a241bb813d0a5a01ec3a18a8910be105c57d47438906168c34486930d221a3454680e914ae04f4453849f00c20f943a18380951b093c52b88a6849f2df454689f080f714b4349807b13c216ac54489bb049e2132620c3770d2231045a088f510e2240c63a8c67120d31d6374862912f9319e47e859d03b21a4c475841709061a44481865b0d1a18dc1ed80e90a8e0cd463388b10b8201844f8821f06c607cc2bc86710881319e19a84890875319607b8a15115d313600d801d00261e5a5a0c687168131061bb86930d221a343448c4110e2240c56188ea8d77181435d4c418dca1a2435f4c298c5a25f25a0c6e50d7d0dde347837711c12bee03085a70d261a441f28b7d13e20e0419a8a8d01d21102546cb2318ea06b458843778d1e1a4c4768417027a2bec47b89711526234444e87db0cb61a3462083771166) (q (ReplayFast.packedGroup 6 0x280a4bcc5ad12f11ef62d487bc93fb14c44fe44578d4a115a615c4ff185504de1578136934f1a744d346d78d3a1b5a28dc69f0a350236351808c8a9f0abc2a74cbf8c02338a599c3c71665261629689849637168c3f0437996362144342837887db190432183bb07d932e60258135016d1dde35686af0cc61dda659c5d70c9932ae3028b16957f006c0098abe9917182c59c4c6d91720f4c1e88cb2851f16ec1478c6d040608b2098c13102ca039a636c5bb051e322c05b443198da10c21f0c3e1153d32a62be8363089d329e193832b0acd1b264af858f06ca1b242b64aa5848a0ec45524a2f8d4628ba64fc21702950d7601a835c94cf07b45334c998bfa195a22bc41f0266115a64bc0610b4e088a3bbc7771475324635282d08183256c0a580250181323e13b86348f9705b457882e48ed31c1c59287690f952e16134856887df131451c43798c0a1b0a060c477086614440a580c1170a0de41f780650e161da2641c34115bd32066288148882b2b7c20a866c853b203c14e893698eb17dc120825698e70cfc2194c6b89820f8c2884c679696248a625c52f0ab1311e0778ce91561310635784d90d9d0ca619483251102281c3f34b1d877a2c72615c48315221fc2604c1d116b92fe630b8c2a97cf1a1c4b647158e0a1c52564cac910252f8e437886718f2217a5eecbf918492f3628f866c9467160c5194bbd81e62f725d9c3d307a21b425bec1e703c21f025b3c1e919990a1e1438cee86ab13742348c6a839b0734340841908360cc417183550482004a59ac6810832106c0ba82410d86182c167417585c605d41744b1b962e2d144284afb8a6a2a2615a8a888e3f185c57d462f81e62c6a0bac19f02e90606239862e82c70adc0b48cd7003502ee2628101166a10b438f8703081a06cc0b18511017606021ebc10507ad2cd60808a39085a10346744b33806a0d7a1ebc2b702520f5a08ec11d06d12cc63538bc9187d2cae30086c2963b0f042a54b0982da061a0dfc1bf17cd2a1e0618a8687af107c1eb4afb8ad219845a84ae79a4e11324afc58f06ca183c4af4ad7880e112a564c819103631e44054ac3832e1132557c34d0b6a0e2254ec4dd08992a4e1df86f695131a1c3414a87818e143a511c68919a9273615789cc841b1a041068a2294df1bec39381fa92bf112c33186670d9e257c2b54877866221da533c5fd0516097a532c2af05c60b2413ac27519b5295e628822294a3131463949e991c621324e6c9e913991d0e021804708a101260248742949b00540b48a87016d27a616881c505c5273e30586c2939b0b441718275041d238e26e89c087cf06cc1f3478f8086011c53687c28d772d8c40146478d46320a317c1d90672151c27a8b2b0a46149459844f586722a7450c44eb99ee1d6c36543db820a042c3cf41378d46082c18382d0811b14d4471407b811a1aec348886d00f627a43fc408d94a204dc03d87e5011a208c17d8b03107d0f5e0b480e6826f0f6c09b8a510d1e01ec275820706020b4c163812f07ad13ae1ed808d00f61a343f082d50c8d0f6e046869300f61a343f9883105ae081c64d4137826e1a345288a8900f61f9404688230f561b9431782d907b60c14188832287b71e3c4e786da826f294409b83da82b304bc2458c6302b20cba1d0c6750cfe081c1d084ea869712441a543db94a2023403d87e10dca0c041698a4d0fc5023604683db09ea21c452882ed100a20fc17d8271155634ac3e044f587b61a4c528830105aa2b0427a868d0c8d13d642e884c87b70234528868f00f61f941ebc7fd06020bb43ef87e3055e27ac1388aab1592059c3f4880f10f604941eb87f0807300e42ae408d94a21b9432d808d026e2e6c435859d03b224ac2a2413785aa1962046c9cd14a21b94317868f00f61a343f2830118521b6c09b84f512e21afc33a86870d0a2b243fb80b707b603a463d808d0fbd25c6009801d12e1273652886e50d2601ec54487f305aa3152067c0cf0ca10d2e097836d139a28f42d589ef152e2c2c20e804d0416082427a8331016e0d2c00949d58d122752528c68f00f61ffc34988ed152627a6097868d05aa26424eac35913a9273e27a80b6935f0a9432b49a789e61b7a4ccc35903da227a36bc4f30dad261634281e91309265e24589a692e3006c3f4494d8026006c00e879291c708242bc48cf99520c3c42447b995e62a32033c06702b91d2e03a815c8e8701d405b43a18b5a27a209bc4f30db501ee34681370d220e84375807b0d7621b4276874280f704dc1d0807b027a1d2c3bec6eb0f711d2e375868d1512081c18082d30e860b1c16484f119551d0e18086da8dc711f45e6465d8b420dea09bc07b0d1a1a4409b86e28cb31b9462a41378d2619641d0807b027a1a3409b88e310d2081c18082d3058e0b24513804b0cea0a344548231139d04de32c807b0cba1a3409b88650e86312c43847438d1a01ec1d0813705f61b943d58a890d1a1b6c27a8311063d196603d868d0cb21a44371c86d033b0b4c0ce804d19351aee348869311cd19661d0807b0d760bb432c88050dc6072441f46e3907e0bec5308aab0f811aee1d08659168221c232cc07b07421964103830105a60b1c025813506220c6232fc67f040e15e4653820c8cb301ec34681371511146e18582af05a113ae103820d18110e8603d868d1526) (ReplayFast.packedGroup 6 0x24040c288db08ea01ec5bb818f01d22d2c42988c511221f3c286850f09860fac481890d187e175c36586ad16c61b0c51288f90cde21b46a4819d106d063e0c2807b11b611d407480a912022d2c42988c511221f443e7818f09c221ec5bb84cf10320f2c3fc8125035a2e544818ba90d9e26fc5b186ad057e23e4499cc5f1449133e26284ce921b2ddc3cbcc3f193219020c1c49114e5045608a80df02ce060c08b887b006e2b3c18f462b86460c7414c87ee8c070bb4429847390320f2e082810b1a310616429818507961e5c50c82a2830b061440c842301d20084087803700661fe417689030d0e2d8c35f8d1d13ea175c3058c4d0946106439d845f11f206c4054890100f6231444887cf0dca2414486814515ba245c41381d5106e0a4c12a8237057217c45ea89230d5a11ca2f8c11b023e239c43686a505a62642239c66d0a86036437b80b319610f2e06f81cd93d621b20c2c11102123462054c8c50f9e0614054883703b218ac377890305da214c40c8271039a22b423983cb11b50a761388187039233520e6c185015220dc0ec862b0dde240c2ce82ed1032214c14e82bf01d207342f8860303e32c2462641cd830a02a431586ef12060bb440c885304e20a6c29c87d103e234dc3f783d70632073416d41f183e22f7a14ec271106e076429c87d10cd2151443685d7053a203c0f8c1f1005e24ca1ebc6750fde336449c41cd8c561bbc481885305361f441768819024a236c24b86e9120a0f5c4738d1305e20a8c55581cd18321e5a1ebc2ed1032214c20b8c1907ad18ae3158a1985ea21b232ac31d0caa0c8a500c7ef1271195615287ee815302a440c82ed12060bde66f885281531f4417b82a10caa22b418f829101521fba32ac2f7030a11fc15088c511221f3c53c87f90caa206450088db01fe0ce42398a19177a317c2618d32940334ec429465585420bdc53c87f9030a0bb450e890312d6236a17bc6e9120a1bbc48186a70c6e0bb440c885304e20bdc3cb8d5f0bae2b940e488da85ef214c17688190fa22aac17b82f906a2293408488da81530ff405485bb0caa324c500418591f206146aa8902830b1f44176881910a609c40c28d77811602443f78aab0f2d06163e885fd053609c412f81ed0f2e05a40c28109024a236a68ac417091610f220ac07b08291f2e42987d10122022c0498d15061a1f2a6bac5b513751aae35584b90d712abe1fc8493155d133e0d5850c889b133c5164435883210d422640b58bae02d26b9cb63104d0f5e1eb8d189ae305b468a4d6f920635b61768853103234ee13883cb83920f2c3cb48c7918e2ec2226c6890cfa106c69d8330823b1134225811f023935ae0da805b0a22031c1114d698b8e19b25d5c3f11755359e2328d269a7303fc55886b715b9129e253866c98cf165407f8477156207740ea8d39067e18bc6334a098a5a28226b2c5b10cbe28ba094c41f0252116203fc36100fd358e3368cd1111b10442078bd319622232522c66f1489294e1a7834714a535861d9801d0026006c196833108712b9e33c8cd28d2f1a5c57346198c3207e42b64c4f80ba313a549ca930a8d0336066838a9abf258467c4d5d850209fc4a74d5b8d52177435c4d5985c609dc36c4d5787fa19524efc2710fc5232e29689e11222277c0f188ca9a6b1a7c69a4cd98cea0bdc66c4a7d94fa0e2a6aac6ef124934263098d089aa7328c44f4d518b2a340a369c36508961b4c54f4d4f883224426a6c4871849326636586d104c630824e9c5b7193113d634f85b113a511ce19c84730b36286c07981031a7a13d26a5c7970b061e4a6a4c59d03b206ec60f499f8326267a6a3c5fb0cad3516340841919a5312e2fa8c4a935b0acc4d64d438bbe23626a0c4d708a1342e5468d0a9a7f19e42204c5f83ba317a69ec4c1096e10a451a4d3b918e157a49cc939016d34e607f8ba7085d30d661a854494030ff45004ad98dce2b6269bc7d1101e214a69ac30b059134c617185d1048934b62c4856884ef174c13b863099a70ecc6694d2b881610b2669c01b19a531ce2608c729a530f446134b9383262e4a442c8b91109309e1e78c271171349e3498c2692a312c44a84a998d3e2a644e28950910b22143e1894e9a4b2d6c35388cc946b2f542a343c7946a024c0b1435d878e0d721abc357059d3486138883e9a3309c43cb4d17867211e42cd89e7057a10ba68ac85304e2058c3cb4ce1868e0fcc6704949848a0b4225ac949096934460fb821e9a1717ec2ab4d098a4e159a2c5c58b0b1a20a2683c1f3147d3416023804106fd33c608481110f9133be599843a99cf10f421c873b02120cb2671c40f089533863018baa99bb14bc6784aff821e2bfa66dc52d0b5228ac2ab808d007700ec1964067821e019a66bc10902221fa24b1c047008a15aa446c5e50a850cae192832b12c6223266ac1690f2d334e009801d170532a63f18b63156d10c619f85e1086126162d6898489eb11cc27a49e78b36279a467c69f119d271e2d989c693fb1a244fe49b78d0a26da3b4cbc30ed11dde3498ca88b3f1a9c3bb41818b3e06023afcac10ebd1c7e34a871e97f31a545fc4bd586562f520acc41702b1307634c8c1c999b09c466e4a67801a299a467c2d7119d197e33d865e938f12444e34131856604c260cc4971831161634c8584874319ec1d04cc38d3e))) (q (q (ReplayFast.packedGroup 6 0x13c052c2d50f35013e3d586a50f8a012c02680ad014a02bc28d87dd002e003400a87c909ba11ac35180a30d1a19e433782af0f5e1eec01f80a9009e1f64353813f195e33dc49a89570c3a1e543c08abb19da0ecc21c83b5068e0d4c19a87b50f9a352c369852115b633440ea888c809f005c00680150f921eac56086a3014619bc16987a30b22013c08a87d4815304f43d586a5002e003400a87c9158202a424f87ab0d4a1f14025804d0a361f7426e846b0d46028c00b800d002a0b4c3d18591009e1f540c287d9126a1e544f5878119c2268a0c2c66f022b1bbc35f404f8f561a943e2804b009a146c3ee84dd08d61a8c051868d0f5e1eec01f86970e3e272c027812104d21ab43578713163206d428740a9855e04f4026804b05ea324424e404f809e01340258b510d9e1b2c3e882f10c221a8c2be867f05a1028e05181851205028e05480a311e2045403d87d10de2109441b851d0a2e1afc36083dd09ae1a1c34285d70c96236c47c859d079622b417083fb12021514322866104fa0c7c178830d0d9e2412054c115014623c424c8495115a236c345883701520f2e0c289030d7e1b0434285d70c96279c47c418585da214c1e588188153045405188f1092a236c3e886f11206180c054818510a51a2e08a80a311e20b6421286f11206180c0544425822a0b643e5403d85b200f21e5c115079606340c38093012235c217bc2a1063d045608a87cf11b5045617b8903084a1f444298115030b0c5c092411585ee240c176881908461f440c2811485ef028c47886f117360bdc47c80a311e21fe437880ff084a243c36085d715ba076441b82d310d910963e788db0fa2109448182ed1032214c092818510f610be0b38188884b1cdc3fc87cf11b603fc2178837112223e441384250d1623162ce892b15b922463e788db0fa21a1448182ed1032214c092829907ad1f3e6b689030d0e1cde051829511e110be217873712d635ba39bc42f014623c43788d6e885f028c47887d111b61f2c3788736884b23e43fc847d01fe028c478807b0de21bcc37589031202243c48285df1a722764353842f057214f4212866c8f970c8c1498852822b063408a81888c97209c3038852830701e40c1462f8d3e0c0437286da8be311ac54e44c985aa0c6413e887b0256054c51b82c6817b02f41bf429d85b607c617a8ac683570fac1408644830b09c43e88d7681531f44176881910a629640c387ef02ce21ec18c40a3830a02a448080a311f2243c0d5881903e2117c241846b08fe11d43fc88e7115a236c4d28c8712060cd42ef8c4508e620da0f8c1f111b606ac14e8818886317dc68e44278bae34720f8c0a311f202a4487890108c2109c21881ab1032240c0e780a310a6209c41b82931462061426485f703e113260d588190fa21b0c5ef83d688e70b6403c849102b910c605489011696286c19f8a18884f02a448080a311f2243c2308903035620642188185118a1f443e780f30206061c0af84ad057a109c69e842b067e2f542a285d70d86214c52c83d688c3130c2ef8a5507cd10c648281ab103206143e886e5031a1b044298a5904a60c3418f43e78986177c63841ab8152028c48788f905da240c1f388db098a040451688e703562414372869d0d7e0bec33a8d5883671c0c239894e835711d408084c500f602a4480842d080e287c4568a2d11ce10c45a58a3b118a22443e784610ff2124426481ab036624e461f85070c861b3431f82630c95132628684d710da1a9453a446188ea0404262807b085a19ac51d862f03622ac46338c5f1692185423086cc87cf061405188f90152243c1768903120223143e7868707ce1fe424180f70362051448b8a4715ba1afc361882703ba1b944298837120a17dc30585f1097631345ea8c3313c50f9e0c280a30152243c17689030d0e240403d88c511221f3c68a88e708d61afc42986e50d8624142fb860b039a3134456849717cd07361f28b0f06aa1374264850f07ce06ac61f8c990c85028e58289030146073446d829d830a0a7442941cd839a20643e58b0512051f2e0c287d110a627c40c346fd88ea1bf239bc90306a2214a0e6c85305da1cda0c7c07905b208d20c2c0a91202063c2d1883710a6243c0c288db0fa22d8c1a88902831f214c0c2818f120a073440c88db0fa20f2c3e58189022a059c372887b024a240a0e6c1cd106e061446d847510a603a42628a3905da28720e6c18f120a061446d88530fa20a4c1a88a810dca240a0c7c18511b611d407480a912022d2c429890d09ba239c0c78c6b039a1cdc47c8a19104e21b441b8a4d8d4a067250cc8c511221f3c5a68a1b144a0d0460f473796c6240a239cc5f1699073605484ff0d8a1f4435886f50c0604540e6418f921a063c0c288db08ea03a405489011696214c44887d10f9e141c23981b50e6e04945988c168e6f061446d8475121a14142398ab1036218bc42988910f9e240c5b182ef11f2317c39b447390a61fe4239818511b611d4074890d0a0a10b433584331476063c5a588530366286417682bf143b35cc4814a1980f602a448088c511221f3c41b8b0305e21b3430d8c3f05060efc596490d831e061403d88db08ea03a405489011696214c46288910f9e2ddc4868939036a1fe41e581b3103127d61788b02927330fc3658c9914761424321490d8152) (ReplayFast.packedGroup 6 0x1f2449f8107092e32d201ac419036e2d8c47786870d86182c2eb80a910660b64149814f007e306401a840112f500fe01f818f06bd053e20c868713c610e4083814f021e125c11a822b0f920dc410044d380b623d40db80a9106623cc3438b6311de1afc5c4886905a60abc17a89eb106e341c4b244ab8a6a16ac1588682861b03a44f141b78d0e2caa054c8f31a3a168c2eb86070bee182c47789ff03b231141ea83350cd212ac4f1405b861a20cc05488d701fe016c47a81b711e6168c36085d7173223bc303884e861b23d40db84d2859b081c2d5865f061a0b340288b3a8d1b1fbc17244d390d223cc05488d7027a016c269830114020c6a269c92d11ed0c6e169831a842f0b5418e8323054a0bf20dbccdf109d016e02d80a993e21fd202dc8d711ea2e2450c8b7310d2016c05481d9172223ba054c61708fa03fc2d1807b0f8e22f455882bf0cca19a43358aed16a215a45ba8b9304d22d7c17987130e7a06bc3b684d280b70abc17a847d01fe01ec3e38889015207cc4c3811b028a051c02d821700aa2ac415f8adf02fa19943918195036d02a623e80ff109e1a3445485a300f6087415f80a9043e09fc33282ab055a01545838b9303321b3a454c1d914111a3642780ff13f222a450e81cf03b223bc34286070d19287607f847d028e016c0a285a300f61f1c45e8ab1043a0afc0be827f0cca06543904a1991ea2dcc5c488d7106627c4434892d85a61fd403d8a9101fe23d417a89eb055e0c644b28837044a08a40f985890c2e28fc2b488ef0d0a24b2504cb6311dd27c64f8886894030a4c42749f190ba213a4f7c2d9062a0c444f3c12b058d11ee30b858906ca30ec23d49e18b56326a4eec30b0fa927365de810317a9271e17a831c934b0a7c5384175803208f413881749347007c481c2ed1206206a4a4c5ab191225224c3c5ab05a1261620b85b30d05260606980b692f729c43f78b02801b00345e8403d801a00f2264c00d099118ae006862a87af00341eb4655801a19524bcc00d140110d60068434814700340514957801a294a01dc00d00750d460068350927b00346734853801a214a147c00d051d21de0068876851b00341464311801a0c4245dc00d117522de00688b68e6700343994939801a2fc2351c00d0d45246e0068b82911700344454919801a2bc243dc00d10f521f6006887c865b00341964333801a0cca1d6c00d0759243e006897a921b003448c4331801a0cc2431c00d10c50e8e00683a2920b003457a485d801a2172092c00d02490bf600682fc861f00341874291801a0a42424c00d10910a2e006828a905b0034416480f801a203a3f7c00d0fdd02de00680b6920709c442a436185da241a106c20d025e0b541b049018d0e353247dcd4311b923e669088048e33010c38c48f191f62012473c4e1032a143246dc48908a5158e07b8bac88f70d942c78617183a046c23d8bf884e7158c13948cb8ac6323a13bc56304ed028e46580a2915b282405148a38ac63562448cd65014513d627a80a290db2774051485399b6028a3bbc777014520de51780a2904f332c0514819930a028a3fccafb01451f762b18ac88fb3158c53247d58ac6273209bc1370145191e32380a286970d2c05143a18742028a32fc65f01451f4661480a28f9f261c05147cd978a028a3e5cba301451f164bc80a2811b023405147bd938e028a13ac56304e91eee54b80a28f6b1ef405142318462028a146c28d01450ee61dc80a28f63298405143838706028a3d7cb1501451eae55980a28f473184051479b9862028a3accc5901451cde51580a28bf317e405141a7834e028a399c75901451b4e59e80a28d47228c05146a1947a028a34dcb4701451a365dc80a28d171ccc051464b9616028a31ac563127918c655a80a28ab7156c051462d94fe028a314c9e10145189e4f780a28c072604051420b8416028a102c2050145080610080a284130824051436d86da028a2e6c62d014516fe31380a28a6b14d40514207840e028a2b8c571014516f634d80a28b671a8405145b18b62028a2d6c5ad014516be2d980a28b571a8c05145a98b56028a2bec5af014515e62b187b0841f158c10745778ac618c2108c563042115d62be80a28ae715dc05145338aea028a296c5790145146e2b980a2897b158c487449d8c52028a212c53301450f2e29680a286e7158c1b943b38ac618d21b8c5630b790d1e2b18370861b246c05142e18b52028a0c2c5630b7d04fe18f831d05260b6a057c4bd1a5502b633a8c068153087405f821e814b19bc69f404f836a3202014caa10052150a026c0fb14ed012e37486da807f15fc19a835f0a8616cc29080a2802f03a40aa40158a421732006c7ab001a012c02682af05ea0b42006c7ab05ea19bc00b800d002a013c01f879505da0a543ec403f815a19bc02787ab052a1f64352804b009a146c57584fd13d61a8c0518ac105a61e8c2c887c5014a11c434687dd002e003400a80a90f6a02bc3ea803f14f61e043e68349134502be3798b9e807f1eac025804d015a146c3ee86a70d1a1a8c05186a50f8a013c052847115820b4c3d1859115d613f405487b513d600fc00b800d002a185c3ae87810bae2eac4d140a98f5e00fc1b2806106fe0df41ee83b71a1a14643ec86f30d4e1f545a883e90c32342454f40a5814a2b02027c7ab1582)) (q (ReplayFast.packedGroup 6 0x13a401a4487890e00d2247c48f0069123624680348933126401a43ff87fe00d21fdc3fb00690fe61fc803489df13bc01a44f189e200d2276c4ed00690fde1fb803487e30fc401a46e78dce00d2378c6f30069125624a80348ddb1bb401a46eb8dd600d232ec6f10069124e24980348c0b22d434380171142077c30285a90cb9181634380171142077c30284250cba17cc4dd46058d0e181432ec8c10d7e0234415859d10f20e5c1c980a1013e1edc1e686ef16f223245238a8a8c0b1a1c04680171142077c1e586050c520d344dd842913c6181c20c803703de12ac4304295852a00d2302c6850c0a1a6a2fcc475178502360ef808d1032211a214c01d0036004c3a3408d91820f4c1e685f90fda023413e82a1198e2322046c0171142077c03d8429011a00d424188c103be0f4c1e68595170218fc0d885d70d862034423867519b225e467c87b101161d1c0c680df031117e622888c90b2a2e1c13e8a79108e2de44fa8bb288a31bbc1508a7888532324399845111a10236046801711420f441e78429091a124c45c8d27116910a600b88a111821bc41e983cd0a3a1b041fc85d7119208162ca863e811b077c00b88a10b5e0234378803c811b117c3f6847d08e222d445c86870b660db420b8c5312961cec3b680dd011a1d1a0d3c5b306da14b202ccd271171005e02c85a1002e20ac0ef8bbf0bae211c0d388b5036e10a446041b78d1207a445641a7879e0f3423c837b066a0ce42ad88c080b3016401a801710560dd40ef88c90b6206dc468849d0dce24843e5836f0ae608140d380b6836f232402c803506ea06dc22f846d08f222e445a86f317ee0dfc4928bfa86ff01ec69241b79192016403d8d2516d201ec69283cf079a2494460859b06f60ce445a81b7108d016600b882b00f601641bf88c9054211466928bb30dde2a121bfc47f079e0f342d085f90bae34941bd86c30d0a1a1c46083391169016623f83cf079a016419a837f0cba232202cc0171056077c02c88b508a2230434487c5108d17e62d08bbe88a3016445a83d3079a166c1bf88c90c7e175c214c5df1a3a23321bfc47f17020f441e6850b11a205f447a405988fe0f3c1e680591182086e2cd8ad080b3005c41581df0b5a086c02c88cc843711fc2b7405987960f4c1e685f918b623242eb85a10c7d005e1ba81df079e0f3403d85a70e4a1fb43fc837f06f6014402c8335002e22d419c8d291182114401a821b085223342b7c4c3178510a62d383d3079a1a142fc88c90c7e2de44a3421b86ea169c03d83cd079e1c943f687f906fe0dec19a805100b2005c45a8d2906722304228803503be0f441e98d250bf22d6c28588c90cca10a408c821b057d11460ef83d3079a114434285f9119218fc378894688a301ec692877d11a1005e03d833510f20e4c3db83d1079e108c45488d1117a00d424a88890896114433584110236005c0ec81d10add005e00b82be917b01ec1e883cf117a22e4225840711e6233434383d1079a142c5c0817d11de1102479c3cf07a201ec45e88b90896199c20383cd0a16132c406810d08821a2446081d90d6e151245ec3d1079a122c45e88cd0a16132c21d88ef821a203245ec48b0d0e3092454c3d1079e0f3403d8d25115200d45ad850b1702198c0be844b101a265c45c48a98d0e0f441e78495120222e456b84388ff301ec1e683cf0e4a1fb41ba81df08be11fc2368479006a22e445a85b3082e22244688d250d0e24fc39d87f90e8d222645c841709da241409788608e4b169c454456f98220d120efc39307a20f3c1e6807b0ade19a433385210a5222f401a88891142163c451847f11720dec1bf802503be23bc1a2874d0eea0e5c1c983d1079a142c5c0817d09a9077e012833508fe23041c983d1079a142c26188b5068a1a2420b8c250e9e1104245872501d21fb415f806103bd222644488b511df22f401a84750ade14844608bc3098623345b1884691132224468856f0a42230428f83d3079a1a241a688ef1192162431f85d70abe211c43081ed03ca1d1c20d8cc291df35d42fe8846917b15bc29088c11112234447788c9108e0a4440682ed117923be2c4888911a20f4c1e686eb10c20c0446bcb9d0c8522f64db88cc911301ec2b7866116b515be03d856f1182160c444456f80f615bc4648589111115be45e882b07a60f3c03d88890ade163c0f988a111ae355469248d780f6234447988ef0fda235c45a847d15b234a2479c03511e61fb424188d10fda00d41e883cd0a1e06c447ac291101923ce4798297108d23ce03c895d108d23be2db849900f22ff415089670aaa063a46bcaaf08aa0dca45ec07b0b222222454c4851795228e23680aa91130f3c1e9856690d301944cf43df87be131c288486397263252427c933179d030e0618731050920560ec89588f8f006400881128e7b19bc62440358f8e213c01a82ed102a09c439e446f88de30e2419c86304a91f1e46b8035109e1f1c40a87f5815204923e4c2f5063d1f1e17680348edb16cc1b68c2c8e7b33c452f81c90f911c8e157830b0d3e228a32fc5bb1919134e12085f504b910c61e58d74885f2a940f8435f855e34d20f0c5310665053e1e586828153218c43d8249085d016e1b68128807f12243014035909e23d402d84d3036e02a441984310d0e1b0c5b1860b13fe106401a81e703c2) (ReplayFast.packedGroup 6 0x33340168ccf0e8f05b40c4808b01222464346402d84e2024c0c4816902ce1e2c01b8765005a097c11c83c31301076e0ed8b1e8e431bbc59388588e2f0bb4485471385ea27ac60689648e1f16e44bf470d8b8e171437e47078d4a0bf450688ba8e070c4414f81670d1904c6093810515d204c405b4701821604143c540538502014c11146fd8b1e304a37cc7ef05c51b9e23684dd0ef9194e1b7851a85170a2c32946d78bbe1ae433083d48bdb13541a587708a270ffc28945bf8b761eda1dcc69d09da1b6a106c3cb0b7e33744eb85ed0baa0ee404f81c1007501d609782d502b6083403a82fd142d196e2d984170ff119361a1864b8e9a028a316cbef00c9183e2fb8c8a861b0cd418646058dfe028200bc017109d17e600b89cc839b005c0e6459f802e1bf20d9c017036515be00b888c89eb005c5ab44d1802e3572265c0171ac512be00b8c988923005c69e448d802e248a214c01714690fce00b859e87af005c61043d3802e2f521e8c0170e2502ee00b80ba879f005c5d34283802e0a0a1e6c01719610f1600b8c22873f005c5e94399802e249a1cbc0170e2d0e4e00b8720871f005c4a7438d802e2f3a1c4c01709a10dfe00b8b5886b7005c1cf434b802e1be2187c0170e01086e00b8772840b005c3b141df802e1c1a0dfc0170e1d033600b870c8147005c51240a1802e1c0a04fc00f003207ba04dc827040e289c1b7408d8cba1b02043c4af0d05016625986828093005c3bd87790eaa1dcc1b38d08802f077c04388cd00922304102834b014622d400b845f08ea11e4450803187f2147200bc0491182028c45a83cf079a005c10d88a0802f005c05188b5010e23342b783f8802f00c402c8017011a228202cc05900620124460834b014622d432d868f01362344450849d0b360ce46598542806306fc01880598afa1e5a018c049014622d41e883cf013e0d6c01887cb014622d41e883cf071e0db402c409f809223041a580a3116a021c46683c50c9a127446886a718da0f5c450848d0a39026e2be834b07320e5c1c980a1013e026c347869311a22214430849d06da1d6436b87a308520c3c1f980cd19e502360df83f9011906fe04388cd014615bc45a408d8afa028c45a83d1184e0db4246838880931e5c024882b07320e5c1c980a1013e026c0468885051a2182024c08700920dfc46840498732026c050809f07260e5c02487ed011a22141b685b30426028c45a847d0b52021c46683d3079a1f3432588c90b4615bc31f848d09da175c2298be1083a0d242144049809222e4046c0a3011a22d2024c5a906da189c1e587ab04f20e340df849109de02dc02483fb071d0e36248836d010e233405188b507a20f343dd812d016e01241c783fb098611d4285434b810e01ec0df86eb111106fe04388cd014622d426185f8814701ec3cb838d069e028c1a588b908d606fc33f8087119a0f441e781df0a6a10943a3895705da2034084816b0c1e25521c6c1bf0cfa19c40ef853509961fb424b8c19087e041c3a3434b891206fc33e81df0a6a0b0430141bf837e230404388cd0696081610288c886970e6404d80a1013e0e4c1cb80a3069611ac442847f1142077c2be87ab11521274468434b86960cd40df88c1010e233405183d1079a0e34415859d188a1adc285438d83be021c46683d107a632bc46884f510c10d2e1c688c906961e5a1c6c1bf0c5a23021a5c4cb0fda125c0518399072e0e4c050809f01360d2c2358885082e077c1c6434b89961fb41a58604899706fc460862d119222a446880a3010e23341e88483126a23d21c6c57d034e1eac1b6860304f20e3409680488697028c04388cd09960d2a0dfc087119a0f441e981bf195e23421a5cc87101906fe00b88a1069a077c31485a90796028c1cc83970726028404f809b0dce11ac24188850fda069c3d587bd069606fa373c0171142077c1e5868907a20f3c22a88b9089621842038cc28c0b2f0c051c0a30c0a234437388188c5b021c466820587a60f342ef82048c0b021c1bf40a3908e028c464801711420fe40ef860511522344278882d0c5922a60438d248c0b0e641cb83930142027c04d868f0d26181446848479032211c3cb83f90a25222669288d090f3105c5ee484789261e5a40cc8c901470e641cb83930142027c04d801703be22842498819177e168c2ca882b01462ed240cc0171142077c04388cd07320e5c1c980a1013e026c2eb85df176a16a41e589ba8ff30db446d47b787f2195a3cbc01711411816276888487af11e41e783cd043502361e883cf1acd021e43c83970726027c04d87b707a20f4c1e6807b011a181441587970dde2de432e88c90bf213142d1880d0da2190c36482f104fa175c42386c3155609c41eb8747126e00dc04347978f2e232466f88468f97123402c4797811a20ac1e983cd0b4624ac31f46c9977e1e5a2d8c6950d910b362d882cc8efb1a544af447b8d2a11ea399c30b1531060600b81808e4b011453746f5874a342a055c6990155028e2d680a28c33163430c44818902313a02dc49100b5060e16a81828de716dc54d4515892e2bfa27fc4ff0de9126e27f849a894313fc250449f89fe127a201c4ff0805100627f840089f313fc27c44f789fe13da27dc4ff09f500d628a80348a33146401a45178a2e00d2289c5130069147628e803489d3))))) (q (q (q (ReplayFast.packedGroup 6 0x86c3a2876705e6026413482630ada0d941f641398eba190431f8263018f031c141402f84e61a2403d88590c6e00bc30b813903e634c42b685690a3e1a0c20b884d06ca21141a68cc904ea0b8a09cc68905920b4416a82ed100604e420b81330396054e55c8780827332244f540b18d4e01ec3ae402f8d1221641e58683130a101c20d884d005e0b4c16a88210fc611c40a982d10236322409c8777016218cc2e982ea82a7106c1e581f3041234c43c08359113e2f840e785a9043e0184422402f8d120f2c4c2884d0d06106c203807b05920b2c41b81f30412046c410878106b217c4698889f17c2073c01b802f0b52087c0a9884500c21f8a139c5a30b1220842d5820705a60e8416441979096029c42c819704e5072e1588bf4832f072c33c85ab0d4a213434388410f4a185c2c486c30d7e175c32e89b90c82244c26e89cb17d2031c1f182630d2e065c1eb41cb8d0e0a4440182af13d60b8c36186bf168a0b1432e824500b20b2416881cb05820b5408d845f0ac61f8a148c53915d60de2139c84b014e21644288273123e0a442ca8687055e27ac17186c30bae17445508545048a147c16482d1130a0b54644429190961a1c2d58a47154109ce428859500f600e416987e304e616ac3528617109a126c23882c702361a5c26e877a84e70b4c42882af106e341c16440a7814e1a7c0ce40a784e6212c5a08857014e2c5c5758a82814f212c14882af0d3e029c579891f10a20ec442a88210b460c0453d85df05da311436b87d10b9a200c1de86eb0dbe268418a84f7074b21fc3f140a787620abc34f8301082e26d42e9897d0dbe1bac27b80a703421a32139c69f033a212c5a08857052221541578273076a0e9c1d2869f060220844f589b5048a0b2416882d50586046c6448417062a1a2454684550882211407489f8862b20843d28851123e177c18a4273874e0abc375897d06020ee44f5831f04e631544da82d5129115362d1858909fb1dc44104291909613f442b8291150513f634386e0897b1bd458b449b83e626f4103426b86ce159c2b5826b03f5119634484170d4a121c34185311279118e09c8c8901622922227c0e505c911364b586ef10a9069e2d781a6881f14c438743db867e0b7203ac46508f21f8c42680751089053e342814e87230db43018941034a13e218acc6f0b320c541ea854b172e1bdc334804c86e71a9c65043158bbe16946378b97188a2d3435583cc85af042408883a2858b17cc6554215842a1902161c2d50fc508d624a815684531bac1904227872212241b9422585a60bfc17e831114b907fe21285d480db01b4652403980720b5c0c18311158900e617a8039044a20320c1c2ff13cd057627e803482b7103c2274153892a0572098c7dd103d00e601c88b681c70a7c18c4039807204c416b815302b601cc11380e282a704c416b812b05860c4418c413185ae27bc115807301c70bf418c403985ae2b14071865d092a126437886eb091e117c157877105ae0c4414f89ef062a04ac42481f30452089c0a985b10cee19bc074813100722c32098c77105ae20ac4238861089a118c09888fe81c70abc3b882d70306038c188829f13de04ac467870703fe089c0a9849b021e0f6a071c4bd0ee2060c15782d706320bf4180807309fe08ac11a81ff05860b141b881530d0a197c48d80e30d0615345b0465f806601a420083c316c112f617a87a287b70d1c631883283070b5c0c182a10cbd060e3b8818306e6125c03c845f055e0b5c442827d06220a7c4f783150256233c42481f303fe08a40a986770cde03a425e88e911da23541ed85890c2e204c53e84c5142512f6074812b0ee20b5c3808589097a23744e8855c8e031c0442784dd155a041438f801e910b0b5c562470191c21c04442486191d22184476488594a2207a430ca3f11c9213e26e871f11ba294440d41318ee21a4416b836508f629b440d811b12ea0b2c4bb8aad0cf204c400f4833820e20ca423c8af115628fc45948338f3e1dfc373878a83d71a240f588768b63285c22f89b1058e13fc0f9849511c2237c45288dd11aa1a9c2d88aec9057241c48588b108f623aa40cc8df021e2022406c2d7063107ae34481eb06b2354a38bc4a309190cc61df83bb06f5080620d8330834f14d410081a68d8f14741abc3ff0fdd00c6249803085bb0b7410242f78de20bda14ac6870529091e14c887b051219ec49882a305c61c5c0b8824704821e541ab898a8153206c05488548b9317241b48be90ea61ab410d45c98d8e19b42b285c88ff31f7c4ef8cd68b9317241b4875501451fb66ad89d90f6e177c2f287688f9b125c48840e181c22bf23dbc7b70a191df626e846b0efa295a397c0cd0e5d159626e8667089619842b28be88f9704543fd47bb80f2125c0ae47b7818a142a2b9c6110ae51e8e16c879785420c623bec4dd150d1dee32e88b68ee71bc445b477185a6081c4f0476585da00b642c802d103d1c5e15b868d02de02da22dc019001e00b440f82f51576116c33789311116333c4e7871688b70bd455d82b70032003c22d890b16c627ac4d9888b02de039405b8ccf10f60b2c047860b05a631fc12f47638532022412f445b805a116a269c2410bea1a2429784d304ae157c14c88428eb31fbc18f402d84e200b41d383b102c61e2c1208091106600dc666402d8152) (q (ReplayFast.packedGroup 6 0x1d64168a84805f1bc416d8654804720fc42087a5005e01d401182d305aa20843f180ff0192034442b80af02ba175c0ca819d0146176c42a86f10c9226ac0e7891f066a065c2bf8560833b13345bf41978f4a2104017807500460b4c41082d50fc6034442b815d032a175c064807b01fe176c35485c70b8a215437886e9164626ac2618859066a239c366856101422e1417041958d6e311a0aec02f00ea008c16a87e301fe01ec0688857015e0b4c41080c910821e9463884cd09861bc4375885510b2168c05886a7173209cc30a861b01461ca40a6815385560ae456f81fd163d053603d82bf03a233a42958ae081a3008c01782d310420b5406482af00ea01ec3f180ff0f4a197437286ef10b2215414e89eb0b4603445cc88510d0a2d143618245058a270c57584b30c62200c30b84c514761d72068c02305a6208406486ef10aa168c017807505aa1f8c07f865d169621043d285d70d861a1442881bb09ea2b7c1e740c9805e008c16a87e301fe0b4c41080c910a22a3c2ce8add1562175c35b86c110ad0326011802f05aa1f8c07f80751736215c17a82ed100602bc169882110821e944d080c901a22ac4077843319d20efc05185db10aa20b418f40d18d6e03260178075004601ec16a87e301fe0bb440189a105a60a7417a80af104221043d28c710986133418f827d105a09bc42a80b70b46190405c80d10c2214644be84d710b2296c5c986c8814f169c5c64023804601d6017845f08fa01d2011c2f5014e00bc011880305da215c064866f0d4a1afc4268a510cb9032632c8859056600bc4d682cb109a046c18e88e30cb9029e011831d005e200c17688570cba294442686a5055e326c565842e804700bc42087a5055e2bac4f581f11342057c18e831904fa1c0c1378821014e20b4153885710aa0324068854d031a03a4057859f0dd621643538bc9029a07cc12281c5043a008c2e18c7703a2028c165848d15be046c5dd414d858e2594097814d02b9029e157831d06321c0c410827d13d62bac32c885906f21bbc32e8855188607cc1638965005e046c09789e8805f0bd4017409f840e16bc112402f909600bc04f844d10ad027e0178855014e21640a9809f12c20b4c4488195108a293442686e70de20c6a0cac96110aa0b4c44880390fc6175c03d85bb032e0654526884c832f1bc42df419588e2175c3538be909ba18442e2861f0ca20f74285850f078212e40da8195176d027e0a985d7014e2164353802f10aa01ec42588410f4a20840cb809f10a2247c2f285dd05da200c575819d0b56070442280310d6e070c4268be908d61df45ec88e70ed1070e20b8489072107062ee85e50d4e01ec42087a503821adc0e1847f109a239c43f87e300c2325c6b5821f04c22c941e88a5a83871a9c2368be91a261df45ec88e707a10706378831f042e09f464b87e2833b212c03d80a7005e215442c8153013e247c15787a5104221442ee85d7032e1a9c2908959033a21140e08cd1109a16140fb84cb0ade0ab445184e30799067629085dd0bca212c42a85d7032e029c42c86a700f621043d283750d6e00c40ce884d10fe1f8c2418d6b11ce1da430f8396833b11ac0ce40318de200c20cec6a717d21374473861f0fd9027e42a85d710421a24157819d039616d41a68d7513ae2f842b086770386027c0f78c0b18322fb424484630fa9072e344853910aa175c0cb86a700f621043d28845068e072c42684170d4a318c3f1848500c20834121838d0bce128c3c381c115e6073c0eb8ce9151a2b7c2098bcd0abd090e1df83bb0701083635284170d4e01ec2e385c50ad21b3436581f303ee07e40cd84d705a2114c08d848713f2120407d80ed0c09072e420846d06ca1c34198838d09c6338a0e0c8410f4a21fc35287e3090a018464b821f03e607dc0fc82d1023627e40a480fb01da1bfc061419d8d120f2c2188737013e214c4c2836e832f169c2ce8591108a10c44284153805e212c0a98a83032e2144157885519da0b2441085910419065e2ce858309f9054e05388590d4e00bc42a807b10961e9417688030d720abc6768197058618740ce86770cde19e435281f1155621340a98851154214840ee81d50572150c33683bd073d054e0a9824303822a3458b85fb0abd06761578ced033a20842c388510d1227ac55587d90faa0b54644841703961ee4551878085871a9c35c807b05da200c42a86cb05860b2418a8821055e27ac3ec87d505aa046c3f18c8908aa119442285010a0a33aa18ac6a70d4a2684426882d17d20bae378831e85932154169879685870abc03d88511542247c4b082d309361c4a0cbc0a710b21a9c35c807b05da215442588410f4a1dc4410820d10a2247c0cb8b97163a151436586690a46129415f8389040a2fa406d83a51099083634482e10796083425e41979042215442087a510a2247c5cb8b1d0a8a2f6433485230c421d6c15f87910d56036c37882170fc500be053885900f6212c3d28637032e215c01788510b2a177c4ec82730b561dc4410891f07aa31140588b1d0a3e19a419a8611057e03a421d82c109fe0c5416189c68583124c24382918b82194a139c6a70f4a04e664e861716a2066c09c402f814e216403d819710ae1a9c42588410f4a09cc157802f0b561a9464e861716a221340cd8be909c604e42f185db040a) (ReplayFast.packedGroup 6 0x2d342a58a1b0a8e17842488525066110d621a89108a6b132c669446788ce138c36940238a6a008a26dc4db004507a60f480228c131d1c011406d80da008a1e0c3c10045181e307802285170a2c01144d389a6008a22dc45b0045091e12380228c0b266401146038ec6008a0bac175004506de0db80228c031f14011455b8ab6008a21ac435004517fe3d88022801b0034011413f827e008a0e4c1c9004517f631580228993132401145fb99b2008a1b8c371004517de4e98022850f0a1c01145f59896008a2f9c6f3004517be5be80228bd7273c01145e798ea008a2eacb350045058e0b180228ba7303c011427184e2008a2e8caf90045173e3b080228b9332fc011423f847e008a151c2a30045170e4fe80228b7f230c01145b1925e008a2d2c75f0045166644380228b1b225c01145859606008a2c0c87b004515de58080228adf21740114125824a008a2b5ca63004514de55d80228a1b26cc01144cf931a008a045c08b004502260448022847708ec011425184a2008a129c2530045092612480228497092c01142898512008a120c2410045132e2fb8022895f17d401140918122008a11ec23d00450a4e149802284bb0974011425984b2008a12dc25b0045024e0498022811f023c01144ad8c12008a239c60b0045095e12b802284bf097c01141e783ce008a0f6c1ed00450a5e14b802285330a6401143718a6e2b521a8c3b110dd08e61a8802280f3122c03c41618472008a03cc417184a24fc39d832c80b708ac116807906e1005623f885f08ea2194235886709061f942398823002a21c417681611009005602d847510ca11ac433847f10be117c3438455184a21ac19a8583002911ce02d847f10be11d44328473066a0d3440a886a88e7117c23a88650876120c3f2847510ca0434402847510ca11ac433845f184a1a1c1d5c2ed10e10956083873d0251016e23a886508fe217c24187e50a2a120c3f2846b10ce11d4432847f10be16cc02d87c1095e0eac12a88708757105c544425585da23e20d3c255004501be2d9805b06da01e42d781a700de243a1d0c6a500c505e601c887f10610586086847281af1364357868f095a239c20f8b4b0a1a1c740bc80d702c10d2e1a587830bd501d637884d709de01d4367438391d623941d586850cba1af21bfc8c700450cfe5b5831e867b008c378892e86030b6c19042a58fea008a0ddc2e505c609dc4e282a50dbd057e18d83d0817716ac031c3b1195212d417a89eb00c61ffc372897d0c5e132c2588971067a008a031c0230fee08a41808c2b067e1fec58d87f10fc2018c04cc1030375018e1148b1b0fc21f9c3cc818113d6057c256837f169a1ac41c18063013202e405d880f0fbd018e3848063037e2d4c525438389c22ddc26782dc867f0c046aa87f707622adc3f0859d0fe21e643f38d230bae17bc2ff854b0a8a2e5c5cc897106820cfc29180f30e2d0c06011868716c61fdc1808b2b0ff50c063438a47076214e43f0868705ea0abc4f58abb139e25c402c851f156e0f52114c65d0fca1afc33783830ffe0c041d082d304510e8635f86870fe20e0c3ff856b0fe618bc26b83010a9a1fec34287f70cde19d43f089c102360b440f98b9d18850e0e2a687fb0d7e1a143fb85950cde19d4338877b0fc22adc1d087eb0d8a1b044e182f5173a175c322858118860f740f983830a390e8635f86850fee1a1c3f8854d0ff624ac510409f813e0e822b5c4ed0c5d159e66f80228a9b149c37686c08a6b0b944e28171111615dc05b808914cd14ae30380228a4f180401145018bfa008a27ec945004513de32282650c7d137e3488a3289b716dc5b341e98b7207a40c743d78b1a185c1f283eb07c60e34266871f0da21b2c0fc86610cc61ab41eb85670436031460144cd8b1a185c1f283eb07c6137427083970a4e2c946008618878f0bb440b80230e8e0f1c3fa88d8878f09c40e4879302120f1a265c5cf0ba62b4c35e44bd8f6a008a25acb63004507960f2802289670074009801b065d12be29a8332893707a4011448193260842111c05504450fb667a882284531bac11483ed0db511c63488d1e87430e8441b44658b4229aa062c4df158502f606280bc889713745f4838d0da2199433185c90895118e102874505e511362f085d90b461a3c1f280610702150464b863b1a020a0461786d1032612ba218c4b919fe1aaa217c6a70d1e186c36682630c8510ae2638bc6883f33dc3db81be883b14a40fb8c68881f2aa401142318136081c118429b8536008a1f6c4f106210f363db8cf70ed10f06340841d083e0b8c151891b04821d8400943b997260f421d8c02305a60bd41498318874b0c9432583448723121c4a0437986f214421c6c4d918350de6252850e86af12dc215433188561034205848c863709b45c241e383c6103a18ac5830d82175c4e442c788820b1c21d42c9890a0f3c16442cb96961232164c0ff19f50b1e20b849e858b0af40768c350a8a131c1e942c3948e031a153cc3f0d92140c31f42a5834213da139c34d0b521f3a137c6670add09162498d4e844b0d0c01380250295083619a888e83df175c04641cb8c7e099414141c5835a136a0e1cd5b0d72179410241c189d212d4482419d92321a0a0cbc5bd0a35057615280d281a31ad433640c78c82031c31f40c985e2296c26b83570a31))) (q (q (ReplayFast.packedGroup 6 0x9d40d1402b900215bc3ef84d700962044403879d010a00cc06a805f1026138c10280a309a2123406d8ce916f60154015405f890e115a019c04b102200643ca803300bd037e149866081bb008c2c4807b001e1e7406e86eb01bd0376011858900f61e7406e80df903e1a9c09c40dd804618dc3918804817f1bc432a40238096204401186810832106c087817511a5008e1e5814d0096204434480e4801f012c40886890a720384405816f09a6003c40082930046140425682cf0832037405f814d0c020f2c1ac819c81bb038440580230a02206c2d085d707ca18fc308846502de012c40884d3095a0b3c355800f100211fc29c879d05f6269c409836f01ba16b41e5819681bb0f9431f84f70c26071c61c802518ae0e9414184c7075e0f7a011c00f10020a4c0b780e11016012c40886890a7200640db825702c2008c06e80bf05f6023c0f540bf90360f942c7847f0d62012c403879d103e13fc35389b908622d4430b842f14f210ac2ed8643164a1f7c05181b5017e1d3402b834502a50376149825f0be616dc42184fd0ab2032c37486208047003c400829302de095c12f804b102206dc00c84d301c217443ca8201056e037c06e896f1196008c40d85f30b6e210c06586508047207c35383470c6e32745a8813105e2135c498845c801f003c070880b0426175c280881b022630f440f82fb00462012089c16f0096204426984ad059e1064344814d0796039634182af1009003e342800e803308f415a86f90532095a007c16f01c2202c00788050fbe018402588110b4e00640f9822104fa097c12b8033047a017c3ca4019855e0bd402588110032017c3ca823d15c5017e344860506b2328a00cc7df00962044074811313f2181408d8386801f1f7c0b780e11016012c408800f0032035415b880505ea017c0f9817301be0374072405f900a01842d3847f100e1e74110821f03ae33a40e88731032a017c04b81ad050a30bc0cc814880bf017c050419585ea084c02588110d12099413f8263103602c401184710d9a207a02fccbb150e112402f416f8bba126c0f281ed0f2a05bc40282d5024e14342bb416f81c2202c0e7849b100207940f6879502de012c40887df192e029c13e81f3152a05ce15b8537089e0adc100868911360b4444586a5151a127c21f416f856e012c408810701be03743ef8805014e0bd40f980e592620b42070c04b10221a241a680e5021e05cc13984410f8e038424d81ed0f2a20142a785dd01be037449882e704ea0b42070c04b10220d3434484410ac216d40b787950bba03820b9c04b10220d3408780e50d1211043e3804b10221a241a6810f0882115425684af059e14040b7879511162464070842112de0be427d416f8096204422a88130d120d34220881b006e18a41b9881f05f605bc33b867f037505be02588110d12330c402410f80962044344867d0832106c1bf87950c0a12b425782ce81cb012c408834d092e10ec0258811092e043c083879503ca10d2011c537055e1a7c28682a305ca277401180e513d9054e1f2847f0701023e15b82e305ca05840b9816f016e1634188808f04bd053e25a881c816b03a436180b5088105362d588048163140439b403f882e00fa057c29303d1012e240814f103a0d7c1f3881f0d4e2f2402588070f3a20042d186850fbe11f407f80af0986028c3948195173202c40a6861b02a5130e2ed8615016105360a680a280ff0c5c03f43e7829e20741af804b100e1e7434287df08fa03fc35484c30b3e26ac1f38c7110020cd440b85d70ab51aa60a7881d05f6012c2de86a88903053c24046a98dd6049436d84f10b011a162b7880486bf206c0a7835e842f11f407f8b990d6e28e20a7c04b100a16ac157877110021a1440d86ef042e293c3ef814f01fe205c2bd88c48d0b12d4402804b0ee220042d1856f0fbe11f435888070f3a205c2bd80fd140a19b656f8d32878b159c40e404b80960f14240c2391039012e402861f078a207402586a710021644403879d08fa03fc05784811036185c05885db179206540514481878a0d7e006881c8097177440f8805055e07c44f5869f06be1f5424081330e662544025827686bf07c416a827506bd0f1635d83c50ace206a2eec2f510090d6e2f4835b0f110f1640b83c50cba11d4372881f100e1e742ee8219100a187e2b787de878b0f142eec8010a7f0ec4402453b85aa271a1e2c8171256161a10cc5830d22185c51f83d7071a07e466389b9050208642ec85e1078a267c1c7444988921c62283c2bf131e3112209c2610e5d104617684830bca177435986b70bbe1e74403807b11ce09b415680ed18de0afc29d853f0a8219b4208841301b2070c10d8145028e1c2c3a9841f036a141c03289f306f60dac30f831b0d9909b603d848311ce1a1462084d9071a09b43db83d08d0b028c56f807b0906239c10d841f002e2ac4388466185a60c6232fc59d058a2e6232cc67505c9194e17686370ade23c2325c54507aa165e2cb88288c93310426c8cf707a118c617a85b086ff07941bf462f85420b4c16640eb823e03ac0a2462b8eca1c8448543f787ee351a019c03302250e4e0c883928c4329a4328460f8072219a2c9c5931825120615782e519122772119c4810465182e3cc87a900721e82248c351107110362db8cdc81e31034078842c8663) (ReplayFast.packedGroup 6 0xf32235c46b17d5149e20884d10a4d0d3e088834f111d15ae03081528acb022c14c830b06320b543fe82af0a6e05d44f5816902da20245d283f51162156c4ed81110319156e0f684ad0c050fd603583f501a5153e18582d50a7e0a6418c453f855e1a8a293c421083a113a27fca5111bd042e048810b031911fe458847f09fe21c228cc16105c5141e17d831880670bec01944ff89fe0f6601c82d30ffa0f642b144ff87fa1a9408744fd8b4222c42d1883b0b2a23f42c4809f10e113ee2fd80b689f3022c04887ef0546202415b81690d1902b6249818d030e02b40ba809109e705a4404428f8526073c230828f06320bfc438428f91620a3c43844f199de0632276c66919a1136e26d80e4834b132c68e406f891201bc0d244db96660632269c169030d09ee37184790fd508ce13d83b3046601cc268c305060602da266c3fd0616115a261c25101a512de24481a488cf19c4337852c807f00fc233865a893b15f46ab42e985a60a84448414f8bf2150a065c2e909621464065856b029e222a242c08b001d1206045818c8493003c12482e688d30444100443d821210f20bac23d02ea05b417441a5882e00fc32d876d034a2f9c22f445988b2119e0d2845e861305a41d141a982da061a0c4c09304bd05de1848167035102560bb8094801f0624007418b8316003a0c3c187001d022e045800e81230244007410b8216003a088c111001d0416082800e8213042400740938126003a0b6c16d001d059e0b3800e82cb0594007416b82d6003a0b4c169001d118636284fe88bf1b1427c43b38d8a0eca22dc6c50c6500b636f802c88af1b6c016444f8db200b2226c6dd00591126278802c886f1bac01644358b9a00b2182c30500590c0e181802c885f13cc01642fb85f600b2210c49d0059107e36a802c86170c2c016441d8dd200b2209c6e5005910462de802c88171a7401643fd8d3e00b21f3c1d90a0d0f7e357846687af239c20f43c5890a113208ec74302390e5e4b1839687831a541eb43bd8d2a1332014c5210051021e159808687771a3c36543b98ce60f02118c03904610ede34a8564875f1a6437e438b88ea11821c3c6911a590dce34c859282a716840a9401983ca00621afc3250c990d5e34a841c868b102c1ab433d8d2617c2012c0250c5902a614d80a885f31a9c36642b5890a283a09cc6890271027e169809e82eb0ad40ba42558916095214bc2970bed0b5e01c897283d714bc0f542cf8a02136a0c1c2d503050a961a889a8832b12140ca414d820e0532142c6870bd509ce34483a70de909c65a582bf1436320c051425d8a5234b2126c57904b107fe12081fe848f0edc1dd854a80830104022821e844f13b4016406f892e01ba0abc1570059035e25b80d6844b33b4007418d831a003a111c6ef0536149c3ac83fd135d0816113838a83d712bc30240878266105c02c808701ce10dc22b41e985da237a0f3caeb001d072639f82f2838f106450141bb8d4e2fa20dbc54d1161068e1768197854a003a0cac19711620654371816385da003c30482710392058c3bf419d85da22c20cbc6e3027a250c22f81950d0e12d443c41958dc6065445882ed001e024c13882d7031906563718483052905ce34489e482df27ec502415785f616120a7c31103ce069a0a6c12702ad052620b8489144504e61a6824506fd04c63de8866822720a463c8830821f22c463c88ea821b0c6c0cd80c681cb10ec070c10d001d037600782011279036e0da8c570295012e138800e805b00b441e83b110e500b6025802c816b169465b408588d2071a025c04b0c562422025c87305da242c2b782f508b61ffc151878b00422d9407b85a3113a1f6c0ec8c6f057e19a41558adf0a8a151c38285d709ea17843a7808d0046305424181b10449008e23a81011695003e0258811010a20740118b41001e207a011c04b052a2042007c6850fbe012c4088085103a1a1c007853f0af6200440b802310361654403879d0906086405a881301b6202c2e080a716260f9422681f306c615cc31f40db882e122456d40b58f3a201c29f88010046206c00788170d0a1f7c24182190af601ec2ca877d016a198c35789f70be217842268121187e112a05ac00f102e008c40d85950a7e20042bd877d09ba1a143ef8483010a207402588110d0e01ec3ce899d19ee0ee42ea80b4810b2014007853f0af6200440b80231036165402588070f3a29ec2ef8d510dae2e5c1ea83bd0cd20afc013861f18de1bec37b8727014e325c02fc27f03f900ce149831880470a6c2ee80231002198440240238bba0cf41e286530fbe120c011881f0d4e1a3c31b800f102e1e742ce803301f6076c5d78b2310c6104a019c3c50ca61f7c2ee833d0046207c00788170f3a1044355865e80470a6c126400f829e008c40d807b001e1bc42ee85b0804703743598023100900ae1788c9c804700cc06e85e30bb6175c01185890c6e01ec00787230ade0bd406f881f0fbe200464e861716a2107426b819b00be00ac12f827d0c860f7428c405f89ae012c40888070f3a017a019c0dd0bc6176c2eb80230b1201ec007804b1022201c3ce86eb103e32745a882f109ae066c402856f0fbe037c400841d0066017e0e781ed03ca1e5406a805f1026138c2688223091900ce375881f100a0abc2c4802b04be09742c08317048e)) (q (ReplayFast.packedGroup 6 0x22c40a08cbb005a087410f814303ea03342928b970a8e18f41bc835e83eb0f8c58e8510819b07645a686f7091a311431e8378805b22c444c87d7084607cc06681f50dfe09941d3802d06da23aa066cb4d19fa14945cb85470bc20d7c1a18749019a071425484a6828307640a0415b90e20c2c14e88710616113c074859d0906108c458814104a6241c5a681fd0a4a2e5c2a385e1066a0d7c1a1843b0e9212243a888eb06d2056a0fec59d11321f5c37d86ff0e4e09940fe833e84cb226413f8bd90c8619041ee85d709ea128c4ab8ba504bb024c1e44141823605043cd821f03e6261c159834f101106fe3fe807b10e20aec0268c6f03b2167424188990fae108c5508959077e099420e8907169a097437b86fb091a029c64b83e503f20a041bc81ad037d09760fb825d0c76087215dc2a90aca0ae2132c7fd03b20c2c21189c704ca0a765ce8c9684cb07643fe8aa100f625641df852118de16743eb829d083e03ec15d83430dee1d240fb876b043a15a40de82650c76149a20fc2bf028e0aac02a86f6853b1ff463781d904261f5c08d829d009a0afc37b81411a210a761fe82a905a209d414e43ef80c6032c2a741b991321f5c0da81ad0b1a06340c381bf174a02440b586fb037220221e3c063019605d407083c710761674438830b099100b62088425086a15d401683631a810db6208865b06da107c2178575084a2e92065c41312d5018e07281750196018c46f83ef0ffa12740728477107621c41fe83d887df0fbc24ec1d905ed0fbe0ab883a84e331bc5cc82bf01ea305433482ab1525018e065827102ea018c2098c7b0939018e0318323905e0ec4432429f8ace1242031c0e51856104c262829f00c6133426b8d2e853f104c28c4271819605d413884130a7603940ec82f710c909c614f84130a76208a065c0e502ea032c3eb889911be0c8c20e890704e21ff41f7854f907621c418580de84e305d407280cb0646237c23a841d041e241c44c87d7078e20ec0ec8b4d0b460c2c2a784c91542256407483bf04e1168e0658870878f00e4438432391be22643eb83c70ffa0c8c2ce81d917fe2814210c3410cd90c8e41d829306460b4c43843c78a7621c2129c42105360f1a065c0cb02ea104c24e80e908261b040c6808b04a6168a065c4130b960ec420986bf0d8211cc26580cb1671175614d85768b971afc36080cb0899038e17d83fd05a6038a165c4c501f203c41654577883a0bec18f457381c21eea14fc2d908260c7414f8a788a8700942a1454b8d0e278c4478ae708811306070854b02aa004c43e414f88ea0ce41a28be50982053a2a5c16d02aa062c048891880f31a1c03c415388ea165419c83e5068a054c1bd805d06d62c443aa84f509ed03be2628a510ac6256c55880ef17b60d040ea871889330d040ee895888af0b1456e41cb83961912226c4730ae5112607f849c861b1674622830d17310fbe241859d03b22ac407f8b4d098209c2031c3fd00c508961858224860b10d40ff42f788ea04041f742b18096038424b82b10cea1a0415b8c190f090ac63a582b8841b08342a542a581162bba13bc485169e0632072c2fb01ca10dc18f85810892266c22b420f82ea165415240e581ca0bec13b83110892083a13bc437063d089e149831e841f10dc17b84570cf609da072c43701ca133421b80e5061611240c1c581063d0396072813d05b615da072c437044e0394114887107fa0c2c16a832105321604144853f025704ac0c1820f05623392113c43710460c143f040e581ca1f940ba843706160c7c2ce843704fa160414d84490ff611342ef8b2e81cb0bb40ba843705f60c7418f82d50b020394478844910ca177c11384990a2d113e2088435089d169617d831f0b4a16021c2c437060b0b54185831c80bf0184590805f043d04ee2c084490999039621b80e505b604fc182832281cb10dc24a80e104a2039428e8187070a04ea2cbc4370a330bec09f43038c2200b215cc519060602da068c07b057203422b9c4cb16a9149e2e58622893b0764462422984521ff20a7c4790672166c0a78cfa844f345c42f41558a320c0c2b9818c8277145c0aa822702750dde0ba83770b2e12421e3c41d093a149a0bac175078e23f2071c2af197a038c2be45a58892115a17bc2fb05ed15de21b84db85f60c72261c30b0a6d12ae18c8317862e1602182c3050b010c5e0b3824884a3125407084da82eb130c2d2865d02ea12ac0d880f70906104c0a580510ac6046c41a82b501ea22ac2e888d90d0e0a1443589eb03e20bd4286823d048215dc4a683170832222c5668d1d0e7602dc128848901a623941ee89948ba3120c2b180f700f6131459b8a391476239c60444ab89561fda03cc5ff00f112ae2b7886a807f1a1c20b8a43007e044425583ac82eb21ac4f582af03e214340f3816702d205d4120857d0b021e4c4a6808b031200dc0c6459f8b3e16f4361418988e606222e6c091031916f60b68485001e1fbc12882e689870ec443540cb85f605b432c40778ce619d4149877b027e1d6459480cb07f601dc26145a590d61b04125c1f105ea092c18f45a389a20c7a2cfc6750bf605b4242857c8b272f6c5ae4277889a0b8c22b827708211636049818c8afb1a340b380b6853f0a7c2684519860a15ea181c3030a3115ee0b382e48ae7022c05b43cd91ce) (ReplayFast.packedGroup 6 0xbb4098815b80720b5441d865d138d04c60b0882280f70a4c03d40a58b2a03e423e80fd1732076463785e10bb20f3c55882ab097e1232018c0a50062030e24a820c81671fbc2d840ad8d8e16c2052c03105da15bc0ad4053831a061c045816705b61fbc2c08318808b05d42ce80010c2e2a8410a8a3e8063014c05282ed008a00c4249890303fa044408489a2808b014c17680a5015202b402287fb0de21f22022c0a901660bd429b831f0de222bc02280e90b1a061c0b68ba0815b014c09880a5816605d42ce80010d4e07643478213084618dc36b85df05da340c53d832b169a2c741ea83350712147c33484a5057e0f9c36580e90c220294160405380a602b414a8031120d02b6029822902ea02cc0ec815b0186325c13e804501d203dc0c681a50116241c17e82ea808b05d40ec80a7008a02b415f40c3836e22ba056c1750b3a07643348547064a325c05382b519a2098456f80c280a708a40c88053052a07d4056405386ea05d4059800118de07642ce868f084603dc14a82bf0fae199433482ab07aa151c2f086f700a62ebc13f863b0d9a1b2c0cd83d0832305d405981d9045206440ca829511621f5c0ef8c9700c203a413f828102960e4c0a34191832a05d405981d9065631bc07b82bf035e19a41558191052a22c20c8c1d90b3a325c4fc82b519a209fc1cc81910e3108760888109042f23e43e04157820e049c11a40b382ae02cc24a829510760bb4106c0e101cb012c0fe40b38166124c0ab829510760bb4072804b13d607f40b481110f0903960ab88228167055c072863706ee20a40008295107605d42ef86a70f422764176810d041a121c418882305ea16ac09b853708b60a4428f864b19a203440f881d504de08dc059420d89e20444084804b0f0907f60c6843b030e02440b4832c82c30a4c53c865d10e1055e0ab8160834b06940c6858d1666152a0fac04b0395077e27c818c83970424088880882c30ec40adc29510e104de0b08137060e3224173415781ca0bb41d887a9021a17fc0ab818d030e0244045816902ce13ec43b415785da050608481110f8104360ba80010d1e16542ef86a70a42185c64e810d16a1039624880310282039424886f102ae0b6c2fe41578922053e37886308283020c176825081cb020c072849082630bb447840e580021a3c37880c9044d020e248854d107615343b98870802f124400b856711bd01a622c8452802f005c14f883a802f11d4248800102ea258403483750b360ce450f8345177a0394250832911e20b4c4e386ef0fae1ff409880ff010625a4166898318e6050c20388eb068e005c352861d08a6135c1dd40e582ea287c01c88f080d3000423a849102ea050407280ff00d223c4169862f167e0ca424c89c70dde19b414782be8287000435682dc828300e42b38870826305d42cd814e81cb1ff43f585bb044501be411887110ca01bc43340c18262208a01fc4890d4200fa05ac7530eae086c0ef86ad09c22d42034c0f90362131423a80c080c703640a240338dde0c52016c111003f042400f4027835a06d428481ca8003018c0138175005a03940198141041e01a40ec8217016a177c36b8d51169a06fc35584c7008e0004589835e816b141c0ad88f080d304f403483fd06160abc05a89ea80d30bec18c8293104500ce072802d004e05d40ab85950bbe0e2c355803303b231145cc86d7169a06fc07d84c706be0114053403381ca00b40ba802702ae16541c5803305a620bc02582af13d60894261816916aa050c3c2403382ea0394016802702ae05540df81cf0c6e04f435882db0526012c019808b04be069c120860d0786003c0348308837f177c355859515ba063e07d8456806705d4072802d00960a4c2ef86ab0b2a0e2c31b86b105720aa415b804d08ae073c01980b702c20a1c12b80930122243430640338096059c3e08865012200ca0abc13d02ae084c0ec859d05b634e40c5c15b06160c7c20e88dd00960abc4f58225098605a45d08143003d056e14c82af0571055e2ea849082ab1e8416987a8828704442c640338222062a013c02d004e0bb40194141883a1952019c2fb0955009e019802d0426009c16d82ed055e0ae414c808b024a1fc43fc818c804f00b41768026819710742d8402782ea00b4019859d01ca0764065838b0bbe354436b8a7b169a0cac2a286ab098e19a410d80a3057e1e343a68027068611941f2827f0c4a18fa065c2d511e1018e176802c806700b4176802d01ca05d403180cb09b610740a080330fc1050624885df0922050c0a082fb05620c64414827d08c9050e0ab882e82831614070857309a21634200808b1349032e016806302ea032c0a087f10fc20a4c3fc82fb009615dc24885df0b1a050c15b820d0fd2073c048818b05be069a0a1c2e505c605b4120897082830b6441780e102aa0634048887c819705d42c1859b041e094c3f582d91051018e0ba802d01ca018c092838b0151018e016800d041d00b6072817500c6108c06587d7005a0fbc2ce81d90282120c0d880f704e105063fe80cd8ade21c203dc5af031d00b60ba8063019601ec07283c70ffa0fbc10981d918de21c41fe830b0576013415f80e9037e056c20e8907005a0dd4053856b162617040f9833506c6119c651852c805b07642ce807b169a0afc026887118de120c44c87d70846)))) (q (q (ReplayFast.packedGroup 6 0x435380230016120c3478175000a16740ec8c6f008200a60df80290d72356c4738d6b013a1794324838f175e09840ed402982ea167400581d9008212e435b818f1731000e00180550245001600086a70046002c241868f018205d402785210b06258c01488e70762001426c87b70c9100160ba80010016008c290868f0b06258c35380290d7217942eb8d5b021a124414d84830386028c10d872d0eaa0f5c26e8005013a2b7c06a80ed057e073c06c40058a420014668826a805305d4000800b0a421a3c2c189630d4e120c25c84c70d6e2a8401482c503aa034443180630776296c67b861d08c5013e060804f07621e82027c0010016008c35384830d1e05d4060804f00e21ae46ad84910bae179414d83b1012e166c06b809d01aa03b406c82ad1415036612f8257012208f43c240d789da013204bc00b0002025c1e6404f82ea000400580230d4e120c34780c10972035c02786b701b2148c2a281d503ba0af4068886300c6296c67b83d1036a31440a540638016120c000801709ba1414031871481b300040058175098e12e435384830d1e0c3c051874101b2296c67b84eb05e606fc15e8b9281b31d54000800b02ea1adc25c848309ba140c28280e506d620a41bd8057058a115c0a2853d01a2036462f409781ca20a2027c1750002002c01182f5098e12e435384830d1e005c2bf85950b3620a435b80e5195e296c67b84eb0c22148c34580ef012e0d0c2a482bd01a2218c0e483d118be036402740978e9e1d3438581c9012e21a2077c02103ba1e141008549021205a419a865908810396005800109ae137432d883081af0004005848305a6271c23082e90c5e0bf40748480818321c400086a70046002c241868f02ea1ea447885950bbe01c4218842b037e0af443180db054d02760ba800100161a9c4ec8d5b0bca09b204cc0e1092e0392011c023013215bc3fc82f50a6e00ca04cc023002e15bc3f840338b1a00cc0c340718002343c0ba4047822204243f4403382da25c2011c01710ca1f940708187021605a410b40178346008c00b88990ace225200bc00b0846068c011801701e6068c0118071008e002c21181a30046005c04c80fd02ea002c21181a30046005c0ec809d006615bc3fd409d8ade02ea04cc00b0846068c0118017013203f43fe40998046068c483829b008e05d40058423002e0b5418c82fd01162bbc0c088b0808f002c21181a30046005c079804680e31f5c2b387d2808f23c4011c00b08ea008c211813d0652030404c802300021a3c0ba800b08ea01c40218047013a1e843c788e3186e0a340a987b280e3008c000868f02ea002c23a859501ae03bc26281b101f22cdc4ad80711476245c335834111ce30fc36683d104d2098c1338b490c820b2c2a081bc81df03bc0ba85950182026401181a302c205bc078c1cf055e0bd41d885370af6079c2c0818916a903be06080990c6e068c005800108c222dc41d40c181de1ea406040ef804604f4005847508460ca2060c02302ea002c23a80ff01de02640ba802310460a4c2ca808d034605840b781cf015306242f3859f167102660798098804700043478175001611d42ca80a9098a01c45e080f1004604045288c73085a28ec33388e701e603043058c3f03661b3418d81790ee21f82060c1750b2a02a4079800b00021a3c23a84c5020228ec4738433066a10b43338c7314a2287c0118071178203c43d48c3f03661b3418d87e50182217a079c175093a002a054c09901e602a4064c3b10fc102a62b780f2813305d400584750b2a076404c80c9008202a2079c14f011a03cc08181cf10460a4c2f38189167205b43f28585090a1fba081c175001611d42ca8b4b18e62db40d18b4d05b903ce3d482bd020603cc054414f82ea002c23a859503b202643d480a901930ab407982be8153002c23a800102ea165419580d7169a068c1ed8330811b068c438408385ea1f5203bc0a9024900c633a85fb0af9002e01880770016017e2b78864801705d4064859d042600c403b88810f7e00043f8808d11be020c46e88fb13b201145cb81d918de31141ea8b1d0cd2013400586f70e56017a046c65d011a17f412582da819301dc0188322814b05a43d34077829e01da041c6f10c620004347829b0de20324180407780ee020c0528167120e1bc405f84f901660ffc0ae81510a39059e05280830cba0642052c175014a08a40b3865d0891059e052822900ee226407e408380ee05d405281d9065603f4114856f010503f60ba81d90b3a11f407e80ff140a2cfc336416188fa05d41e7866b0842281a052c0a5029f01dc0cb4131853216040b387ef0491029603b80a5107602342de844c814b0ec403b808390e202342de860680ef00c403b82ed11be19740418c7b0a762192041c175010601dc01882ed11be07642ce82bf0cd20582041c077006207a40188077105e1dec432407785da04c4114807702ea167407c80831732175c0468907029e21c2041c131045203e423e817500ee2db459f80a480ef020c03b883b036f0ec443840778cba0234125808d099611cc32e813110462ce403b86be8107020c098822901f211f40ba8b6d036e29043358b3f059106de41483b110bd04c61768130834b184414541918a9a14ec437413182ea04c42ce810103b20afc2b7866910e205860f785448263) (q (ReplayFast.packedGroup 6 0x27e04f8000815f02bc000400380060e0a0b8c52b000105be167800082cf181400041618ba600020aec003069505662df800082a707940004151896a00020a7c3b9000105360f18000828b000c1d24143848a000209ec7cd0001026e04d8000825f16b40004123904e000208ec3cb000104562d48000821b18a400041038c4e000207ec2e1000103ee1bf800081f31a6c00040f3852e0002078cbb1000103be2fa800081db17cc00040eb93aa0002072ca8d0001036e5cd800081b3173c00040d7847e000206ac5c3000103464bf800081931ebc00040c5990a0002060c40f000102ee2678000816b12bc00040a98aba000204ec5510001025e2da800080f712b4000407986a60002038c555000101be2a9800080cb0d6400040638aae000202fc559000101762af800080b7158400040598a62000202ac52f0001013e2808000809b16dc000404586920002020c34d000100fe2dc8000805324a400040258d120002011c1a108bd006e00085ab07961a241708273097a14042ab836f0c0a214c49c886d020e049c4aa8059003500860008689058d005e0008689038d002e00085ab013e0b4c118400588aa0002001c5390003000400b8881000a05d400182ed11321a1c08a83b1112a20940ec832a800b216c000c017000a017c000856f0009001e16a848b025e053432381588003001400581750006001c2ce87a905da005443880010042219a000c0010d1e002c0ba800303b2167426e877d02f60afc332866b137e33dc06283d080431a1c0ba81d9082e122c56d4007800a002c0008175000e1a1c411829305b211442488021147e30dc0f9836300b6073c2f78959020e106c19a8c0504aa2f8a010c00b00021a3c00a8451041e1ea4001802110be073403c886680430b6424b807b157a041c2f7400582ea000c00b800b000a1efc3f88c2b18f606c443283b1105e224c0114005800a002c01f802109060e8448a4021807e1a1c1428021004a02ec3e58a470089009600181750b3a03dc2138b98804300fc0648175001600040018017036203dc5c584bb02960bd41d8850d022a27ac29b82a316aa083c24881711116245c01480b70042291c05c8065004a1c245eb821a807f002c001803f0906002201fc00b02ea000c00b82ed0fae1ff40d880f7076220ec2ce802383b209c2002c7e5000e1a1c001800b000205d424180f70f5204540118a1510de086400240238006002c08a820f090606c407b814b0f5205d400b8491122e00a4523802301b614842a140298016000c0d880010906245c25d83e5185e01742708c3f198a1b0a011c00b000606c424181150922245c10780f702961ea43588175002e291c06d8add004a07540ee8bd7009d002617687fc800f0eac00140058016120c000868f02ea000c0d884bb171603d400b886f10be245c25b886709ba112c075850f0c2a0f4c246863906be074c2a4400380060c940ba8007000a2054412400587620012003c003000a05d41cd8395064a002400387ad0ee220942ce81d90851001642d8003800a05d401f859d002e00a43df80030d6201540114005802e00a4001856711ba00140ba803f00461efc09e800b00020f1445282af05ea14340f381f10afa166418b808b07ea09da01fc017005200141d8882e8053008c01f81750006159c10786b103b201042138028807f008c000800b00060a7c34781750906159c1078687007e148430b84df12c6013426e89cb0d2e111c062831b05850136000868f0016185c1c68567041e05d42908963070e137c68e85d7187a26e4320836707c60fac13080b4807f000c00280010d1e008c00584830ace083c3588d1d0bae00fc26e874300dd00fe00180051a3a175c14f80010046002c2418567041e1ac4026803f00c60f94682806f81e200a2031c3b1105101361d88830800b005c4328175009a16740018687000a0c3410e8c45066a11044478679050a14d4361405583b200a2026c01710ca0014026404f8016120c000868f002e217c03784dd07520e7c08e404d82ea008c001829f0b2a1ea43588029039e208c14980a8805305d44fd8add0a8a013417780ed0a4a1ce2002c4270007008c005800102ea1a3c24180050fae00a42ce81d9000635ac02782190b0e25641df8055073a1abc26c85e90ede0f5a02ac1750b0e1484637800b0002050c473835b0c3a15a45f481f903ee0e5c05080d70dfd013e0058175005216740118005090600040ec80031ad61f5c3478055009e1abc0e2864880ab05d42ce801711be002c2418001048e142c23584d711d6196c4588061066e0e02027c175005216740118005002e237c00081d900061a3c0a180550a4615142eb85c50d9a0bc402740558436002c0ba859d090600046b587d7002e237c34788e707ae0e3c26b84dd17b223ac366865b04c6325c4584003800a00a401187d700aa05d4000800b03b2167458e8c6f0906005c26a85ed0eea148c356871b0a8a17141dd8be909c21414001841480ab05d4000800b00460014060801711be00a40ec859d163a31bc3eb84830d1e128c35784d9188233dc1788537009e175c2e48b971732311448380e901f61bdc0dc8c2e809f13e40c68317039608f412d4029800a03041d8883a800b008c005848300021a3c0ba80170d4e00143df804f105e224c0ec8c6f0051013e1d880c0800b) (ReplayFast.packedGroup 6 0xbb400ec09f01820072022c19710c9007604f801d0132241c4388045012710dc185813b063d011600387fd0d22024c46f80ff08fa226430b83f30d9a0bc40f384f90a6e00ec5d283f1008a0f2204fc01d032e024c05288648137065c4174099812e02a2049c0250082124c09c843b08d210e200ec01d0132024c4384099800e007405782d50a76026423083fd06160c64144812b0b01026616a829b06320a9417e4093832e15bc04c8864806f0bd407182d3116e1e5c230401d803a108c01b801385ea079c29b819700262e9201bc871032e007600e800f10c9007600e8093006e0104012809b0082072c0294037806e0104012809b83ce03ea034c007078226e2031c00713d632243ea4037800e1a4401b802500c603a408881090ff22cfc10083a30f0a0eb419785911646026c3538863013e1e7c352848900d1027e0038691076e057c689409b87fa0abc2618cd281270104012809302a603ec2de80f081270504031c04100a5015633f805519a5014e01284410cf20094220888f0cfa10641008167031e01ec669404785a6053401f829302f2031411680d119820ccc1018677117d00de2418915008e052200ec03f008200940bc80d102c203bc02d86770cfe16f4669401b80c601742bf844280270abc28689eb012615f2003c151000e15bc00e400b81b2004a003c037000e00742d5809b11be1ff4029809f001622c441d8a290035027e00388df08fa16ac04f883b003606c426282f70ac62cdc07a81d10b25014e04d801d006e028c005883b000e237c3fe80ff05760afc0e7805281470c2c0f380f881370bb400e8037032e001c15781e709860ae44f58883012706440b48117090100de01b809b000e00742d5809300160bb446f8229116220ec13d8c7b00c20abc17a82b51422051c08d82d103e6029c0eb81d116ba2dc2049c0370136007417682f5000e237c114847d0202027c41d88990fae045434785ab023a06bc05489070a6e13f404981f30416116c3d5851b11d60d8c20483df12a6359c536811f09ca2dd419a8c3f0192199435682bf19d2028a064c6cd0eba0f442eb827f171e016a049c1150b5604740818533026e116a01bc09b003a032401b400b8b56002a01bc5ab000e0abc17a877103ce003c13d8197045222c441d80ff0b4e01840938146801f079c17a80ad0a6e220c0498131031a003c12f803702d2045a064c09b003a03240cb81e705ea03e2064c007014b079c17a80ad0a6e220c02283f104b9026e003801d0b56029407e80150017081c097812300160b5c169836f0cea22ec04d80c881fb041c052801d0b560abc17a877101fa068c3fe88b1107603fc2d3806113f2049e08d82d103e6029c11081cf04fa00ec086c4f904bd03f600e877105ea041c34780071856029446f88a50fe220bc2d3853711060ed408680fd08c223745ce84310ad611945bd85db02890436049800701b2012c3d38169001d03260648c7c814b001c00e809f021a007409382f5014a068c07cc115007614dc5d2804501b203e402d865902a613ca052c115000e047429b8883008a01ec06c805b00c6054c0528658824f007404f8007020e04360f482ed021713143fe883b1562075c2e8410783ce0072082c65d01b5014e27c813100a600ec12f40e582ba1ab46b44017809e005a03fc48f09de04b403f8516818313e40858053031a0414404823d02b102b603d80b50b7a220a054c6f107f20a6c027865680cf1bc4056401d82a2001c0468864802f03041ae825e802b0bb446f87fd123a20ea003c151002a001c2088025023a0abc00b8683003a063c0b3807b002500ee03d80b51749005643880070029006e21b85a4802b00ec17680e10b1a130405a8304800f00ec00a82d50b56006c29f8007092a055c03388090412326a003c03b004a001c47582d50b56108c64d89910412046c0938819067a202420380650881006e00a803b004a001c00d80a90163118429d403b807602c403d80b5007616ac0128d45007616ac012811d140502c608e81670b5600941578683003b106410080d50412054c1b8801c80e30c941938875032a01ba011c2b3082e01c40998c5d0046039a043c06502220082038c025075a04240438020807701c401d409d8826036a038c1711a3901be2d3806106f901360268350802b21c401d80a900de00ec23082ed01c200540bd84d3042d0056437810d10be168400a82ed01c21ea401e858d104601c404e886706aa06ec26e8d130d6e186c617819303560f4204ec0e1004a122c4b6809c80e304740d4807081530bb4061409d804a105c24585b300d210fc2b884b3013a07fa038c025015203bc072406f807603f408e8025009e02c40b3806302a60cb4176810709a5014e0b6800e807721c4176816502a605ec100802500e200ec037805280e3054c0bd8201004a01c4029c141088100ee0b2817902a60474012806300760424029416585da012c0d981a100ca02741968109030e06340b58165011603942c080b70476095a0d0c025036a106c0d041b5828200942e688768367047401280ef01520394032832d02d604240c341a182121102000c1e1000106462ad800082e705cc000418f83d6000200cc019000106262068000816302c4000418187ee00020a4c149000104e609c800082f707b40004179893600020bacd4f0001))) (q (q (ReplayFast.packedGroup 6 0x740ca89430fd61f8423c804d02de05e43f88181004a0e440c484e912e1004600384910a9a0014458883b0b1e004200ec00700320024248854d003a163c4c48011800e0a6c02786f1009a03b407981790c9e060419a83dd07fe0e0402880bb045e0b4c2bc8279042209640088094803b153400e401989220a6c00486f100260c7c17a802e802f08cc012818880271bc407983ff009a00f411382fd00310026009809d002e15bc004401d800a0672004c01d000a00fc00380050012007431b8185002e004c31b800707fa0c2c00282af03ce1f5429b82a300c615ec15c800b02661604045808107461004069401d800e00240028041006e005e009809d000e002431b8013000a007400b8185003e21c41768007000a0d1c17d82a3032e2194070802110ce021419a80528043102c0a7848b01d604a410b4017800a019400b401d800e002431b8013000a2bdc00e82db030a1f9400e801f05f6001c1f2800510460fb42b58c39066a219c003840b0b1200842eb807b016a18fc0118b388043016c0e7831904fa2c8200fc00510bd00760028065052605e400e801f0ffa008412f800101161342010c0b504721fc43fc8032803f001c1f2829302f2084c2c487a90c6e001401084d10172022c12f85d700f6191427b801f08020a0c06981ad033224ea011c42f06050086000807b016a16f459c401f800e0f942c48c2f004e142a000c2a3052605e412f808f01160244000832d0062017200ec2fb0526001400e807b016a16f455f401d854605e412f808f01221dfa00bc007052605e416c858509a201cc045822b0af2069a004c00900260272004c0130012005c00383fd06160b5401c87d8802f23c41b080130ba9002600280130012108c00e8017007e007c0cb8906801300841b080050042004c00e819d03d210740118989182a0022011c04f000a0b4c026817901e600a40b084028043004c0c5801c803f0c2c065401d800a004c47885d5008d006600e801680270544003801f0026001400c8097021d00660d18018803f001c00c8013000a007c16a802111621b9c43f88ea80430034058401f90e20bb403b4015800e001416c8351009a0a840bc80ed009e08b41ae824c8027001c00c8021002618dc23084750d2a185c2c48ca7071a22dc00f83e5187a068c68286430ffa20ec140827f01fe01842b58357142227e4050824306762d7456f80e48027008400c8423000a005c00a80128043023400c4017800a005c1a8401f800a068c458401982a2006200dc0070156199c1b94019800e00ec0028019114a006c16a86e710fe235200dc01911be0bb4007803a803300ec2b78049003200ec00386950c2e00142c58ca715ee18dc0c28025003e1f5c45887fd021e20ec0348c150bae008c00d401f800e1a5430b80050b16329c35381bb195e10ac00f8113114e1f0c08c8d010bb630f200fc0070d2a185c65784d70c6e11840028c9d05e20d1c20b86a508ba04d40c14019807615bc01d80050032241c1768903003e127c02a401f810e007c0104055810e017a00cc049000a00fc01d8049009e015402c8005093e013c043801900bf009406e4059809e006c02780188037001404386a5004a008407487f902121dfc196800113f2018400d82af05ea2d0a02ac005004a006404380550f0a080424f843c80ab021c01081090f09008e02c815300bd008600386a5082e00941a38087004221dc03c8939004604cc62e80550962039a024c00500d60d4402480178542005a035c03b05a618dc23089c680cb01040034049800a00ec01c82d306a2013415082d7000e00940bc80ed0176013c0c4806500fa0ecc0674047892231943fd403b82a20eac01d8871000e001431a885b0f521a9c47886370c2e32745a8846105e2235c00383e5077a20a201fc2ed11621ff460a883a807700ec00388df000a1a9c14980170c6e2bb42308a84802f05e41a8804d002d00ee024804700760b641a8804d054200fa024c03b11e218dc23080e105b229e418e8311033e061a01fc007009e05e412b8579045900ee01d803f008f001c002804185da11fa01fc0070c6e1184002829302f200fc4588c3d0bae043201fc007193a0bc409f403b87560d44026801d800e0a84002804f01da05e412f806504ae022c2bc807d045d00160a88005013e0332002c09f008e00140498870800b001c00e809f0ffa03dc34888990fae011c1ba800511be11f401d89070c2e162401f883b10e206bc17a853700822e941da806b15da2d443ae80491726138c0ae83d10b8e0c6a035c00708fa03dc3328a3b08e228140be8c9e8093001c2c4847d0d222bb45a88b9316be01245b74041855e0bd4566858105460b94286888b016e0fec035808901a500fe04f81b68077011c04c4005800e027c02380410286124c01d887105ea0abc171853713d609d45d283f1000a291428e8c89062500ee01f803b02f2016a023c09f014623ac00e84ff008e125c0208025027a14540ba80fb0401028e023809f012f21fc43840478146007404f87fd11d624540d880f7008e20ec4388a5111be158c0a5811b00a20bd404b800707fa1f5204bc007008222643eb84dd0a1e0f741e08205012e241a023c01d09fe011c43840a3813e001c3fe8483003a21c4352800511be028c085830b0faa046c2b140a38d4a120c1ec801c813f) (ReplayFast.packedGroup 5 0x18430b8ca706ca11bc00d83e91a1218641f0400b84260414438800303ce012c17a80070d4a14dc3ea800b1959003e0048105120e1bc41098631005d00361768007000a000410985910022003430b86a716a213943488c9d05e218dc0c28357088a250c009800f002a058c1b283e9183a186402183d0802b036400c4013800e001422289430426004c2c8869105b6217c3f2831906ca0fa460e827d00de18645bd8398801b0bb40038005002211144a1800104261a9c3488009001a003c00a88af0ff60d94481806f066a00b40294011800e001400082130d4e00240088637193a2d440c282f109ae005c17684d70c6e003c00e81e70a6e093c005801981aa163408483a2801f065c00740178c6e219c176801d008900460088009003223a4176801705120a642c08cb909de05da00bc005024a005c46e4019800e1a9c34880158de20a6c18f804f0de20bc417f82fd0d9a0ffc0d2401380e21f9a008c00104260024006c2db017e21ba000c00900020044082800d0046001c002801f105211b441182d508f500360828491002620ec2488013001a20bc24a80668027001c14d804f0de20134079801300720b640bc806d03020ffc1168095049900460038005000211144a186910012041400886170b12329c00a883b10521e843f082f906ca2fcc60e83af1a1215b4090852904d207ec06387270bc6086a00ac007000a0004222894300221a4400481050b12185c00a88b106ca30745fc856d02360bc40f9817f10e100560008011000e001422289430d4e2d4427286170d22162417c82f10526329c18c80df02aa1f9442f8365183a0ebc2b6811f0a5209a439283d1017a015a008c009000a0004222894300320bb400840018012005400080210c1e20c2010c10500460bb408280210047056c43840218186001400f882f024a0a6403f8580803f001c0158584800300540048001000e000c64e82f11062037c43340018012041400089890002002408282ed036d00060038009020a005430b8637000220ec35383bb09ae026c00ec005090e105c00b8173006a0a642024001800e041430b80050526005c00088990ffa237c0ca80ff07e60eec5768b5f0336139c3bc873505dd000600382930d4e049457682f1015a000200bc007068e0094243841702e61cec02f80d71ac213a468d81c0802b001c00484910de21534027829b003a00544758831024a01340bc803905b2235432780170641005600384910de21534348848f002a20ec35380b300ea144a00ac007053600141a3804d01da05bc0bc803905b201b40948015045a0cb40128417154d00760038491053600243788005068e)) (q (ReplayFast.packedGroup 2 0x141c28009000210dc00180db10e1000e0048003000b00140008009012500160048597000300240008005020a0332002c0010012000e17680c30ade0112000c0070002084c0048005001a003c31b8185000e001411481950b22084c34881050fae22c443880110006002c35280f713f2046c0414011800e) (ReplayFast.packedGroup 0 0x90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425682 : (runProg 6 (evenMask 217) (s2425682,get4 s2425682 0) p2425682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  intro h22 h26 h27 h28 h30 h58 h60 h64 h80 h90 h93 h96 h110 h125 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2425682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3960,(R u1 Z3 1),(R u1 Z3 1)⟩,Z947,Z2058,Z2794⟩,⟨⟨Z191,Z4085,Z191,Z191⟩,Z1201,Z2241,(R u121 Z2944 121)⟩,⟨⟨(R u26 Z459 26),Z4158,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u96 Z1586 96),Z2436,Z3324⟩,⟨(R Z674 u142 142),(R Z1844 u164 164),Z2648,Z3774⟩⟩,⟨⟨⟨Z35,(R Z3980 u22 22),Z35,Z35⟩,(R (R Z995 u28 28) u148 148),(R u121 Z2109 121),Z2829⟩,⟨⟨(R u7 Z316 7),Z4103,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u96 Z1226 96),(R Z2275 u124 124),(R u121 Z3039 121)⟩,⟨Z500,(R u96 (R Z1657 u80 80) 96),(R u57 Z2490 57),Z3469⟩,⟨(R u71 Z746 71),(R u101 Z1889 101),(R u60 Z2664 60),Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4003 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u93 Z1058 93),(R Z2168 u110 110),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u7 Z341 7),Z4120,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1381,Z2340,(R (R (R Z3208 u94 94) u110 110) u125 125)⟩,⟨Z548,Z1732,Z2560,Z3610⟩,⟨(R u65 Z843 65),(R u37 Z1913 37),(R Z2699 u124 124),Z3922⟩⟩,⟨⟨⟨Z161,(R Z4039 u27 27),Z161,Z161⟩,(R u7 Z1135 7),Z2224,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z421 65),Z4139,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R u93 Z1494 93) u94 94),Z2392,Z3292⟩,⟨(R (R Z620 u5 5) u29 29),Z1763,Z2593,Z3668⟩,⟨Z891,Z2023,Z2765,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3967,(R u1 Z16 1),(R u1 Z16 1)⟩,Z958,(R u57 Z2067 57),Z2798⟩,⟨⟨Z285,Z4089,Z285,Z285⟩,(R u96 Z1210 96),Z2251,(R u121 Z2980 121)⟩,⟨⟨Z473,Z4164,Z473,Z473⟩,(R u93 Z1591 93),Z2450,Z3352⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z1865,(R u60 Z2652 60),Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3987,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1003,Z2135,Z2837⟩,⟨⟨(R u71 Z321 71),Z4107,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1235,(R u37 Z2284 37),(R u57 Z3110 57)⟩,⟨Z523,(R u37 (R u1 Z1677 1) 37),(R u57 Z2503 57),Z3501⟩,⟨(R Z754 u80 80),(R u101 Z1895 101),Z2674,(R Z3905 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4007 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1105,Z2188,Z2899⟩,⟨⟨(R u71 Z363 71),Z4124,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1389,Z2344,Z3231⟩,⟨(R (R Z571 u28 28) u140 140),Z1750,(R (R Z2566 u58 58) u178 178),Z3632⟩,⟨(R u65 Z853 65),(R Z1957 u110 110),(R u37 Z2712 37),Z3926⟩⟩,⟨⟨⟨Z179,(R Z4043 u27 27),Z179,Z179⟩,(R u7 Z1146 7),Z2228,(R u57 Z2927 57)⟩,⟨⟨Z440,Z4143,Z440,Z440⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2409,(R u96 Z3299 96)⟩,⟨(R u93 Z631 93),Z1788,(R Z2616 u179 179),Z3696⟩,⟨Z903,Z2030,(R Z2777 u22 22),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3971,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,(R u57 Z2080 57),Z2806⟩,⟨⟨Z290,Z4093,Z290,Z290⟩,(R u96 Z1217 96),Z2258,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z484,Z1598,(R (R Z2461 u64 64) u176 176),Z3385⟩,⟨(R u7 Z710 7),Z1870,(R u60 Z2656 60),Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3991,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1020,(R (R Z2142 u58 58) u170 170),Z2855⟩,⟨⟨(R u71 Z330 71),Z4112,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1276 121),(R u101 Z2317 101),Z3158⟩,⟨Z531,(R u101 (R u65 Z1703 65) 101),(R u121 Z2523 121),Z3547⟩,⟨Z771,(R u101 Z1901 101),Z2680,Z3914⟩⟩,⟨⟨⟨Z141,(R Z4011 u22 22),Z141,Z141⟩,Z1112,(R Z2195 u171 171),Z2908⟩,⟨⟨(R u71 Z370 71),Z4130,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1393,Z2351,(R (R Z3235 u64 64) u191 191)⟩,⟨Z592,Z1754,Z2579,Z3642⟩,⟨(R u26 Z866 26),(R u37 (R u7 Z1973 7) 37),(R u101 Z2736 101),Z3930⟩⟩,⟨⟨⟨Z183,(R Z4048 u27 27),Z183,Z183⟩,(R u71 Z1163 71),(R u60 Z2233 60),(R u121 Z2932 121)⟩,⟨⟨Z447,Z4148,Z447,Z447⟩,Z1553,Z2418,(R u96 Z3306 96)⟩,⟨(R u93 Z641 93),Z1814,Z2626,Z3742⟩,⟨(R Z914 u90 90),Z2048,Z2783,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3975,(R u65 Z31 65),(R u65 Z31 65)⟩,Z976,(R u121 Z2096 121),Z2813⟩,⟨⟨(R u7 Z305 7),Z4099,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u96 Z1222 96),Z2267,(R u57 Z3013 57)⟩,⟨(R Z492 u90 90),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R (R Z2485 u80 80) u110 110),Z3424⟩,⟨(R u7 Z723 7),(R u37 Z1880 37),Z2660,Z3895⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3995,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 Z1051 93),(R Z2164 u110 110),Z2862⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,(R u30 (R u26 Z1293 26) 30),Z2332,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z541,Z1726,Z2541,Z3603⟩,⟨Z811,(R u37 Z1907 37),Z2689,Z3918⟩⟩,⟨⟨⟨Z157,(R Z4016 u22 22),Z157,Z157⟩,Z1125,Z2220,(R u57 Z2919 57)⟩,⟨⟨(R u1 Z402 1),Z4134,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u96 Z1437 96),Z2385,(R Z3259 u125 125)⟩,⟨Z596,Z1758,Z2589,Z3661⟩,⟨(R u26 Z879 26),(R u101 (R u71 Z1999 71) 101),Z2754,Z3936⟩⟩,⟨⟨⟨Z187,Z4081,Z187,Z187⟩,(R u71 Z1174 71),(R u60 Z2237 60),(R u121 Z2937 121)⟩,⟨⟨Z453,Z4153,Z453,Z453⟩,(R u96 (R u93 Z1582 93) 96),Z2432,Z3318⟩,⟨Z653,Z1831,Z2644,Z3752⟩,⟨Z924,Z2054,Z2790,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3961 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,Z948,Z2059,Z2795⟩,⟨⟨Z192,Z4086,Z192,Z192⟩,(R (R Z1203 u22 22) u32 32),(R u60 Z2242 60),(R (R u121 Z2945 121) u125 125)⟩,⟨⟨(R u26 Z460 26),Z4160,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u96 Z1588 96),Z2437,Z3325⟩,⟨Z683,Z1852,(R u60 Z2649 60),Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3982 u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z996 u28 28) u148 148),Z2117,Z2830⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4104,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1227,Z2276,(R u121 Z3040 121)⟩,⟨(R Z519 u27 27),(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u57 Z2493 57),Z3471⟩,⟨(R u71 Z748 71),(R u101 Z1890 101),(R u60 Z2665 60),Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4004 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u93 Z1067 93),(R Z2169 u110 110),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u7 Z342 7),Z4121,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1384,Z2341,(R (R (R Z3209 u94 94) u110 110) u125 125)⟩,⟨Z557,Z1734,(R (R Z2562 u58 58) u178 178),Z3611⟩,⟨(R u65 Z847 65),(R u101 Z1934 101),Z2700,Z3923⟩⟩,⟨⟨⟨Z163,(R Z4040 u27 27),Z163,Z163⟩,(R u7 Z1137 7),Z2225,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z422 65),Z4140,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2394,Z3293⟩,⟨(R (R Z625 u5 5) u29 29),Z1765,Z2594,Z3670⟩,⟨Z894,Z2025,Z2767,(R Z3941 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3968,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z961,(R u57 Z2070 57),Z2799⟩,⟨⟨Z287,Z4090,Z287,Z287⟩,Z1212,Z2253,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z477,Z4167,Z477,Z477⟩,(R u93 Z1592 93),(R (R Z2456 u64 64) u176 176),Z3359⟩,⟨(R (R Z703 u94 94) u110 110),Z1867,Z2653,Z3818⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3988,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1017,(R (R Z2138 u58 58) u170 170),Z2841⟩,⟨⟨(R u71 Z322 71),Z4108,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 (R u26 Z1244 26) 57),(R u37 Z2287 37),(R u57 Z3111 57)⟩,⟨Z525,(R u37 (R u1 Z1678 1) 37),Z2511,Z3505⟩,⟨Z762,(R u101 Z1896 101),Z2676,(R Z3906 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4008 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1106,(R Z2191 u171 171),Z2903⟩,⟨⟨(R u71 Z364 71),Z4125,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1390,Z2345,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z572 u28 28) u140 140),Z1751,(R (R Z2567 u58 58) u178 178),Z3633⟩,⟨(R u65 Z856 65),Z1958,(R u37 Z2716 37),Z3927⟩⟩,⟨⟨⟨Z180,(R Z4044 u27 27),Z180,Z180⟩,(R u7 Z1148 7),(R u60 Z2229 60),(R u57 Z2928 57)⟩,⟨⟨Z441,Z4145,Z441,Z441⟩,(R (R u93 Z1499 93) u125 125),Z2411,(R u96 Z3300 96)⟩,⟨Z632,Z1791,(R Z2618 u179 179),Z3701⟩,⟨Z906,Z2031,(R Z2778 u22 22),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3972,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,(R u57 Z2083 57),Z2807⟩,⟨⟨Z293,Z4094,Z293,Z293⟩,(R u96 Z1219 96),Z2260,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z487 u90 90),(R u96 Z1639 96),(R Z2482 u110 110),Z3386⟩,⟨(R u7 Z713 7),(R u37 Z1873 37),Z2657,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3992,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1021,(R (R Z2143 u58 58) u170 170),Z2856⟩,⟨⟨(R u71 Z331 71),Z4113,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1277 121),(R u101 Z2320 101),(R u30 Z3167 30)⟩,⟨Z535,(R u101 (R u65 Z1704 65) 101),(R u121 Z2525 121),Z3550⟩,⟨Z773,(R u101 (R Z1904 u69 69) 101),Z2683,Z3915⟩⟩,⟨⟨⟨Z153,(R Z4012 u22 22),Z153,Z153⟩,Z1118,Z2217,Z2909⟩,⟨⟨(R Z386 u80 80),Z4131,(R Z386 u80 80),(R Z386 u80 80)⟩,(R u96 Z1425 96),Z2353,(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z593 u80 80),Z1755,Z2583,Z3644⟩,⟨Z868,(R u37 (R u7 Z1974 7) 37),(R u101 Z2742 101),Z3931⟩⟩,⟨⟨⟨Z184,(R Z4049 u27 27),Z184,Z184⟩,(R u71 Z1165 71),Z2234,(R u121 Z2933 121)⟩,⟨⟨(R u26 Z450 26),Z4149,(R u26 Z450 26),(R u26 Z450 26)⟩,(R (R (R Z1574 u27 27) u29 29) u32 32),Z2420,(R u96 Z3310 96)⟩,⟨(R u93 Z644 93),Z1817,Z2641,Z3743⟩,⟨Z917,Z2049,Z2784,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3976,(R u65 Z32 65),(R u65 Z32 65)⟩,Z982,(R u121 Z2100 121),Z2815⟩,⟨⟨(R u7 Z306 7),Z4100,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u96 Z1223 96),(R Z2270 u124 124),(R u121 Z3036 121)⟩,⟨Z493,(R u96 (R Z1654 u94 94) 96),(R Z2486 u80 80),Z3425⟩,⟨(R u7 Z725 7),(R u37 Z1882 37),(R u60 Z2661 60),Z3896⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3997,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1053,(R Z2165 u110 110),Z2863⟩,⟨⟨(R u7 Z338 7),Z4117,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u30 (R u26 Z1294 26) 30),Z2333,(R (R Z3205 u110 110) u125 125)⟩,⟨Z545,Z1727,Z2548,Z3604⟩,⟨(R u1 Z814 1),(R u37 Z1908 37),Z2692,Z3919⟩⟩,⟨⟨⟨Z158,(R Z4036 u27 27),Z158,Z158⟩,(R Z1126 u94 94),Z2221,(R u57 Z2920 57)⟩,⟨⟨(R Z410 u137 137),Z4135,(R Z410 u137 137),(R Z410 u137 137)⟩,(R (R Z1444 u90 90) u124 124),Z2386,(R Z3260 u125 125)⟩,⟨(R Z597 u80 80),Z1759,Z2590,Z3663⟩,⟨Z880,(R u101 (R u71 Z2000 71) 101),Z2755,Z3937⟩⟩,⟨⟨⟨Z188,Z4082,Z188,Z188⟩,(R u71 Z1175 71),Z2238,(R u121 Z2938 121)⟩,⟨⟨(R u26 Z454 26),Z4154,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u96 (R u93 Z1583 93) 96),Z2433,Z3319⟩,⟨(R u30 Z664 30),(R Z1839 u164 164),Z2645,Z3753⟩,⟨(R Z938 u27 27),Z2055,Z2791,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3963 u27 27),(R u1 Z6 1),(R u1 Z6 1)⟩,Z950,Z2060,Z2796⟩,⟨⟨Z247,Z4087,Z247,Z247⟩,(R (R Z1206 u22 22) u32 32),(R u60 Z2243 60),(R u121 Z2977 121)⟩,⟨⟨Z467,Z4161,Z467,Z467⟩,(R u96 Z1589 96),Z2439,Z3327⟩,⟨(R (R Z699 u80 80) u94 94),Z1857,Z2650,Z3811⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3985,(R u1 Z39 1),(R u1 Z39 1)⟩,Z997,Z2122,Z2832⟩,⟨⟨(R u71 Z319 71),Z4105,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u96 Z1228 96),(R u37 Z2278 37),(R u121 Z3041 121)⟩,⟨Z520,(R u37 (R u1 Z1666 1) 37),(R u57 Z2497 57),Z3496⟩,⟨(R u71 Z749 71),(R u101 Z1891 101),Z2666,(R Z3901 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4005 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1072 u69 69),Z2170,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u7 Z343 7),Z4122,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1385,Z2342,Z3211⟩,⟨(R (R Z569 u28 28) u140 140),Z1737,(R (R Z2563 u58 58) u178 178),Z3612⟩,⟨(R u65 Z849 65),(R u101 Z1937 101),(R u37 Z2703 37),Z3924⟩⟩,⟨⟨⟨Z164,(R Z4041 u27 27),Z164,Z164⟩,(R u7 Z1139 7),(R u60 Z2226 60),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z424 65),Z4141,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2401,(R u96 Z3294 96)⟩,⟨Z626,Z1773,Z2606,Z3689⟩,⟨Z897,Z2028,Z2770,(R Z3943 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3969,(R u65 Z19 65),(R u65 Z19 65)⟩,Z964,(R u57 Z2074 57),Z2800⟩,⟨⟨Z288,Z4091,Z288,Z288⟩,(R u96 Z1213 96),Z2254,Z2999⟩,⟨Z479,(R u93 Z1595 93),(R (R Z2458 u64 64) u176 176),Z3382⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z1868,Z2654,Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3989,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1018,(R (R Z2140 u58 58) u170 170),Z2843⟩,⟨⟨(R u71 Z327 71),Z4109,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 (R u26 Z1245 26) 57),(R Z2299 u173 173),(R u57 Z3116 57)⟩,⟨Z526,(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3506⟩,⟨Z765,(R u101 Z1898 101),Z2677,Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4009 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1108,(R Z2193 u171 171),Z2906⟩,⟨⟨(R u71 Z366 71),Z4128,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1391,Z2346,(R (R Z3233 u64 64) u191 191)⟩,⟨Z576,Z1752,Z2568,Z3635⟩,⟨Z859,(R u37 (R u7 Z1962 7) 37),(R Z2722 u181 181),Z3928⟩⟩,⟨⟨⟨Z181,(R Z4045 u27 27),Z181,Z181⟩,(R u7 Z1149 7),(R u60 Z2231 60),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u26 Z443 26),Z4146,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u30 (R u26 Z1519 26) 30),Z2414,Z3304⟩,⟨(R u93 Z635 93),Z1799,(R Z2619 u179 179),Z3703⟩,⟨Z909,Z2033,Z2780,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3973,(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,Z2086,Z2808⟩,⟨⟨(R Z295 u69 69),Z4095,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1220,Z2262,(R u57 Z3010 57)⟩,⟨(R Z489 u90 90),(R u96 Z1641 96),(R (R Z2483 u80 80) u110 110),Z3388⟩,⟨(R u7 Z714 7),(R u37 Z1874 37),(R u60 Z2658 60),Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3993,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1022,Z2152,Z2858⟩,⟨⟨(R u71 Z332 71),Z4114,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 (R u93 Z1279 93) 121),(R (R Z2325 u110 110) u125 125),(R u30 Z3168 30)⟩,⟨Z538,Z1712,(R u121 Z2529 121),Z3599⟩,⟨Z776,Z1905,Z2685,Z3916⟩⟩,⟨⟨⟨Z155,(R Z4013 u22 22),Z155,Z155⟩,(R Z1123 u94 94),Z2218,Z2910⟩,⟨⟨Z387,Z4132,Z387,Z387⟩,(R u96 Z1426 96),Z2354,Z3245⟩,⟨(R Z594 u80 80),Z1756,Z2586,Z3645⟩,⟨(R u26 Z873 26),(R u101 (R u71 Z1988 71) 101),(R Z2748 u125 125),Z3932⟩⟩,⟨⟨⟨Z185,Z4079,Z185,Z185⟩,(R u71 Z1167 71),(R u60 Z2235 60),(R u121 Z2934 121)⟩,⟨⟨Z451,Z4151,Z451,Z451⟩,(R u96 (R u93 Z1580 93) 96),Z2427,(R Z3311 u124 124)⟩,⟨(R Z647 u69 69),Z1818,Z2642,Z3745⟩,⟨Z918,Z2050,Z2786,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3978,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z992 u28 28) u148 148),(R u121 Z2102 121),Z2817⟩,⟨⟨(R u7 Z311 7),Z4101,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1224,(R Z2272 u124 124),(R u121 Z3037 121)⟩,⟨Z494,(R u96 (R (R Z1655 u80 80) u94 94) 96),(R (R Z2487 u80 80) u110 110),Z3443⟩,⟨(R u71 Z742 71),(R u37 Z1885 37),(R u60 Z2662 60),Z3897⟩⟩,⟨⟨⟨Z87,Z3998,Z87,Z87⟩,(R u93 Z1054 93),(R Z2166 u110 110),Z2875⟩,⟨⟨(R u7 Z339 7),Z4118,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u30 (R u26 Z1305 26) 30),Z2335,(R (R Z3206 u94 94) u125 125)⟩,⟨Z546,Z1728,Z2551,Z3608⟩,⟨(R Z833 u145 145),(R u37 Z1910 37),(R Z2694 u124 124),Z3920⟩⟩,⟨⟨⟨Z159,(R Z4037 u27 27),Z159,Z159⟩,(R Z1127 u94 94),Z2222,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z415 65),Z4136,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u93 Z1487 93),Z2388,(R Z3261 u125 125)⟩,⟨(R Z598 u80 80),Z1760,Z2591,Z3665⟩,⟨(R u26 Z884 26),Z2011,Z2758,Z3938⟩⟩,⟨⟨⟨Z189,Z4083,Z189,Z189⟩,Z1182,(R u60 Z2239 60),(R u121 Z2942 121)⟩,⟨⟨Z455,Z4156,Z455,Z455⟩,(R u96 Z1584 96),Z2434,Z3321⟩,⟨(R u30 Z668 30),(R Z1842 u164 164),Z2646,Z3756⟩,⟨(R Z943 u27 27),Z2056,Z2792,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3966,(R u1 Z7 1),(R u1 Z7 1)⟩,Z952,Z2064,Z2797⟩,⟨⟨Z284,Z4088,Z284,Z284⟩,Z1209,Z2250,(R u121 Z2978 121)⟩,⟨⟨Z470,Z4163,Z470,Z470⟩,(R u93 Z1590 93),Z2444,Z3328⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z1864,Z2651,Z3813⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3986,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1002,Z2126,Z2833⟩,⟨⟨(R u71 Z320 71),Z4106,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1231,(R u37 Z2281 37),(R u57 Z3106 57)⟩,⟨Z522,(R u37 (R u1 Z1672 1) 37),(R u57 Z2499 57),Z3500⟩,⟨(R u71 Z751 71),(R u101 Z1892 101),(R u60 Z2667 60),(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4006 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1103,Z2185,Z2896⟩,⟨⟨(R u7 Z344 7),Z4123,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1388,Z2343,Z3226⟩,⟨(R (R Z570 u28 28) u140 140),Z1749,(R (R Z2565 u58 58) u178 178),Z3613⟩,⟨(R u65 Z851 65),(R u101 Z1938 101),(R u37 Z2706 37),Z3925⟩⟩,⟨⟨⟨Z178,(R Z4042 u27 27),Z178,Z178⟩,(R u7 Z1143 7),Z2227,(R u57 Z2926 57)⟩,⟨⟨Z436,Z4142,Z436,Z436⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2404,Z3298⟩,⟨(R u93 Z628 93),Z1787,(R Z2615 u179 179),Z3690⟩,⟨Z902,Z2029,(R Z2776 u22 22),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3970,(R u65 Z21 65),(R u65 Z21 65)⟩,Z966,(R u57 Z2076 57),Z2804⟩,⟨⟨Z289,Z4092,Z289,Z289⟩,Z1215,Z2256,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z481,Z1597,(R (R Z2460 u64 64) u176 176),Z3384⟩,⟨Z705,Z1869,(R u60 Z2655 60),Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3990,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1019,(R (R Z2141 u58 58) u170 170),Z2850⟩,⟨⟨(R u71 Z328 71),Z4110,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 (R u93 Z1274 93) 121),(R u101 Z2313 101),(R u57 Z3117 57)⟩,⟨Z529,(R u101 (R u65 Z1698 65) 101),(R u121 Z2519 121),Z3545⟩,⟨Z769,(R u101 Z1899 101),Z2679,Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4010 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1109,(R Z2194 u171 171),Z2907⟩,⟨⟨(R u71 Z367 71),Z4129,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1392,Z2348,(R (R Z3234 u64 64) u191 191)⟩,⟨Z587,Z1753,Z2578,Z3641⟩,⟨Z864,(R u37 (R u7 Z1971 7) 37),(R u101 Z2729 101),Z3929⟩⟩,⟨⟨⟨Z182,(R Z4046 u27 27),Z182,Z182⟩,(R u71 Z1158 71),Z2232,(R u121 Z2930 121)⟩,⟨⟨Z444,Z4147,Z444,Z444⟩,(R (R u30 (R (R Z1524 u22 22) u29 29) 30) u32 32),Z2415,(R u96 Z3305 96)⟩,⟨(R u93 Z637 93),Z1813,(R Z2620 u179 179),Z3706⟩,⟨(R Z911 u90 90),Z2034,Z2781,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3974,(R u65 Z26 65),(R u65 Z26 65)⟩,Z973,(R u121 Z2093 121),Z2811⟩,⟨⟨(R u7 Z304 7),Z4096,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1221,Z2264,(R u57 Z3011 57)⟩,⟨(R Z490 u90 90),(R u96 Z1650 96),(R (R Z2484 u80 80) u110 110),Z3390⟩,⟨(R u7 Z722 7),(R u37 Z1879 37),Z2659,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3994,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,Z2158,Z2859⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4115,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 (R u93 Z1280 93) 121),Z2330,(R u30 Z3178 30)⟩,⟨Z540,Z1724,(R u121 Z2532 121),Z3601⟩,⟨(R Z782 u32 32),(R u37 Z1906 37),Z2686,Z3917⟩⟩,⟨⟨⟨Z156,(R Z4015 u22 22),Z156,Z156⟩,(R Z1124 u94 94),Z2219,Z2911⟩,⟨⟨(R u1 Z392 1),Z4133,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1428,Z2382,(R Z3258 u125 125)⟩,⟨(R Z595 u80 80),Z1757,Z2588,Z3651⟩,⟨(R u26 Z878 26),(R u101 (R u71 Z1997 71) 101),Z2753,Z3935⟩⟩,⟨⟨⟨Z186,Z4080,Z186,Z186⟩,(R u71 Z1171 71),Z2236,(R u121 Z2936 121)⟩,⟨⟨(R u26 Z452 26),Z4152,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u96 (R u93 Z1581 93) 96),Z2430,Z3317⟩,⟨Z652,Z1822,Z2643,Z3746⟩,⟨Z921,Z2051,Z2788,Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3979,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z994 u28 28) u148 148),(R u121 Z2106 121),Z2824⟩,⟨⟨(R u7 Z315 7),Z4102,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u96 Z1225 96),(R Z2274 u124 124),(R u121 Z3038 121)⟩,⟨Z497,(R u96 (R (R Z1656 u80 80) u94 94) 96),Z2488,Z3445⟩,⟨(R u71 Z745 71),(R u37 (R Z1888 u5 5) 37),Z2663,Z3898⟩⟩,⟨⟨⟨Z88,(R (R Z4000 u22 22) u27 27),Z88,Z88⟩,Z1056,Z2167,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u7 Z340 7),Z4119,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2336,(R (R (R Z3207 u94 94) u110 110) u125 125)⟩,⟨Z547,Z1729,Z2554,Z3609⟩,⟨(R u65 Z840 65),(R u37 Z1911 37),(R Z2698 u124 124),Z3921⟩⟩,⟨⟨⟨Z160,(R Z4038 u27 27),Z160,Z160⟩,(R Z1128 u94 94),Z2223,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z418 65),Z4138,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u93 Z1490 93),Z2389,(R Z3263 u125 125)⟩,⟨Z599,Z1761,Z2592,Z3666⟩,⟨(R Z887 u22 22),Z2022,Z2764,Z3939⟩⟩,⟨⟨⟨Z190,Z4084,Z190,Z190⟩,Z1189,(R u60 Z2240 60),(R u121 Z2943 121)⟩,⟨⟨(R u26 Z456 26),Z4157,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u96 Z1585 96),Z2435,Z3322⟩,⟨(R u30 Z671 30),(R Z1843 u164 164),Z2647,Z3769⟩,⟨Z945,Z2057,Z2793,Z3959⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425682 ok2425682)
