import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2295883 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11543273516) (lf 155653) (lf 155653)) (lf 29139809902597) (lf 110514274869385) (lf 69826572574823)) (node (node (lf 1695919) (lf 15033172035) (lf 1695919) (lf 1695919)) (lf 486413501586505740) (lf 101553901283135817486237712) (lf 2089153)) (node (lf 118209782210711) (lf 3959840803) (lf 6376087635) (lf 3227975)) (node (lf 6375858207) (lf 1564735) (lf 15101206689) (lf 15033491552))) (node (node (node (lf 1105927) (lf 12080242740) (lf 1105927) (lf 1105927)) (lf 56628003282983) (lf 12175328519692063703106) (lf 62129856716849)) (node (node (lf 10805715081) (lf 14362992726) (lf 10805715081) (lf 10805715081)) (lf 4228243499) (lf 50583239802948) (lf 3293443)) (node (lf 14563877013) (lf 12282405033) (lf 12839366271999406604316) (lf 3277139)) (node (lf 18143888220177) (lf 140200551866551) (lf 64878568857638) (lf 10201096216))) (node (node (node (lf 40134926082057) (lf 14362787926) (lf 40134926082057) (lf 40134926082057)) (lf 26391030841380) (lf 7315628109) (lf 8121147495)) (node (node (lf 46730922074131) (lf 139652204838996) (lf 46730922074131) (lf 46730922074131)) (lf 62125695688745) (lf 531476438915268630) (lf 3326223)) (node (lf 120409073901723) (lf 16711491737) (lf 53332690034775) (lf 3285391)) (node (lf 88521223381137) (lf 1581245) (lf 1117024664621220008) (lf 105563585773596))) (node (node (node (lf 112711552966797) (lf 136351925076026) (lf 112711552966797) (lf 112711552966797)) (lf 102815948431523) (lf 647239) (lf 15839494332)) (node (lf 99516339658901) (lf 106114751783085) (lf 123709622493385) (lf 3195179)) (node (lf 121506572230797) (lf 855787295844155546) (lf 9371954918371161129118) (lf 1491079)) (node (lf 225203073663139875) (lf 98530627489893313900199942) (lf 62129722712109) (lf 105564391079976)))) (node (node (node (node (lf 1335431) (lf 116559775957036) (lf 1335431) (lf 1335431)) (lf 3557138469) (lf 128106595147913) (lf 69826438324271)) (node (node (lf 2214731789) (lf 17046683715) (lf 2214731789) (lf 2214731789)) (lf 130304812884109) (lf 5839167571) (lf 1974497)) (node (lf 18143619768341) (lf 29140480991253) (lf 14967087323) (lf 3162443)) (node (lf 10671579287) (lf 69823350956079) (lf 1925283) (lf 16107233392))) (node (node (node (lf 581639) (lf 123157382692916) (lf 581639) (lf 581639)) (lf 100616656707747) (lf 1794255) (lf 62129789599792)) (node (node (lf 7674638256168252833928) (lf 15436734566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449600047) (lf 120960776315076) (lf 3211529)) (node (lf 7969714099905612644488) (lf 12953510041) (lf 121510733455517) (lf 3244381)) (node (lf 53328528777233) (lf 9371810785588751483038) (lf 16040911047) (lf 116558433779736))) (node (node (node (lf 110511187435657) (lf 16644489336) (lf 110511187435657) (lf 110511187435657)) (lf 8560081976655523119240) (lf 14027432133) (lf 7986798679)) (node (node (lf 15944596496389) (lf 136353804124246) (lf 15944596496389) (lf 15944596496389)) (lf 62125695672361) (lf 118761685827734) (lf 3227927)) (node (lf 51129505521691) (lf 1531963) (lf 53332690001951) (lf 3219847)) (node (lf 123705863938193) (lf 1613893) (lf 7315742763) (lf 13892812828))) (node (node (node (lf 253969) (lf 12885549120) (lf 253969) (lf 253969)) (lf 129205167055019) (lf 1695943) (lf 69826975227967)) (node (lf 98966516727957) (lf 97318390276241) (lf 136903762026649) (lf 3309873)) (node (lf 8117414157133615939732) (lf 12685107381) (lf 53332690051105) (lf 12886007872)) (node (lf 11476983971) (lf 1035941177416278150) (lf 7315497005) (lf 13892911144)))) (node (node (node (node (lf 2483101701) (lf 131952938975276) (lf 2483101701) (lf 2483101701)) (lf 95119098552483) (lf 8560262138234951729288) (lf 110621361574202983892762670)) (node (node (lf 3288473609) (lf 123158724870216) (lf 3288473609) (lf 3288473609)) (lf 8707709974640019669132) (lf 5839151123) (lf 1144050660901912768)) (node (lf 17593863946260) (lf 29140413874196) (lf 1810525) (lf 3293515)) (node (lf 14966841503) (lf 11732417495893935505438) (lf 884772) (lf 17046757502))) (node (node (node (lf 1630343) (lf 139650057355316) (lf 1630343) (lf 1630343)) (lf 127005875298467) (lf 1679437) (lf 1007735)) (node (node (lf 5570207763) (lf 16644694136) (lf 5570207763) (lf 5570207763)) (lf 11745452199) (lf 120960574849172) (lf 3195149)) (node (lf 50031738724379) (lf 16711606425) (lf 15101305037) (lf 3277151)) (node (lf 53330676293657) (lf 35738289045536) (lf 132506789404841) (lf 131951596797976))) (node (node (node (lf 1155085) (lf 109963645616186) (lf 1155085) (lf 1155085)) (lf 58826892337187) (lf 15906480325) (lf 8523833451)) (node (node (lf 46730922074117) (lf 136354475212896) (lf 46730922074117) (lf 46730922074117)) (lf 35737416572945) (lf 136903762043093) (lf 3244315)) (node (lf 3394345040695296950284) (lf 549473243359494186) (lf 105784551419033653416149022) (lf 10470088732)) (node (lf 8265006124671490523280) (lf 5704884293) (lf 16040960235) (lf 126454307012636))) (node (node (node (lf 1187975) (lf 123158187999296) (lf 1187975) (lf 1187975)) (lf 1417261) (lf 53331750395977) (lf 572024230804963390)) (node (lf 1237015) (lf 132504104607913) (lf 9150593986187843240088) (lf 3309887)) (node (lf 2214846491) (lf 12953559221) (lf 53332622934048) (lf 1695751)) (node (lf 24741763391523) (lf 40136939708425) (lf 16175177933) (lf 126455112319016)))) (node (node (node (node (lf 4630618117) (lf 102266661453876) (lf 4630618117) (lf 4630618117)) (lf 94569275629730) (lf 745549) (lf 9372026984762365821102)) (node (node (lf 5436219409) (lf 139651399532616) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 51132995625029) (lf 3227907)) (node (lf 10268893333) (lf 103366241058964) (lf 53332555767885) (lf 3244369)) (node (lf 53328528793629) (lf 106115691405487) (lf 7248314404) (lf 98966247473176))) (node (node (node (lf 40134925950981) (lf 13423263816) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663461) (lf 5436448781) (lf 1007667)) (node (node (lf 5570256915) (lf 123159530176596) (lf 5570256915) (lf 5570256915)) (lf 1450033) (lf 52232641372183) (lf 3211535)) (node (lf 10404369013426501148690) (lf 16711590057) (lf 14832803997) (lf 3244397)) (node (lf 87046201075363972919820304) (lf 35738289045536) (lf 132506789159081) (lf 94568469331996))) (node (node (node (lf 9887797121270329483268) (lf 117660227125306) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10994736874783114616866) (lf 15906480269) (lf 8255135803)) (node (node (lf 46732801187861) (lf 139653412798566) (lf 46732801187861) (lf 46732801187861)) (lf 91880723694654925561987088) (lf 123709622509721) (lf 3309861)) (node (lf 414348759850450956) (lf 4501284809600976371738) (lf 140202833862871) (lf 11543830572)) (node (lf 3422855203) (lf 13691846853) (lf 16040943787) (lf 94569274638376))) (node (node (node (lf 1302663) (lf 139650862661696) (lf 1302663) (lf 1302663)) (lf 59926403915789) (lf 53331750363153) (lf 140203706269886)) (node (lf 10256524826167014998022) (lf 8855301943827363070096) (lf 6376104027) (lf 3195205)) (node (lf 2080595991) (lf 103915996946589) (lf 15101321433) (lf 14228185172)) (node (lf 3020202019) (lf 40136872591368) (lf 1957999) (lf 98967589650476))))) (node (node (node (node (node (lf 286739) (lf 109962706092076) (lf 286739) (lf 286739)) (lf 3557105701) (lf 114912455614601) (lf 62129856897071)) (node (node (lf 927837191354318982) (lf 15435874371) (lf 927837191354318982) (lf 927837191354318982)) (lf 486415151055273996) (lf 114912724066449) (lf 2040049)) (node (lf 819742003801809030) (lf 3959840787) (lf 8255168603) (lf 3260743)) (node (lf 10805829787) (lf 35738356244527) (lf 8302034753247350751392) (lf 15435874311))) (node (node (node (lf 73735) (lf 13893009460) (lf 73735) (lf 73735)) (lf 10846892702916925472774) (lf 1695949) (lf 62129722499121)) (node (node (lf 14026940553) (lf 15033172047) (lf 14026940553) (lf 14026940553)) (lf 7449468971) (lf 50583239802900) (lf 3326211)) (node (lf 10805780617) (lf 12282405017) (lf 12839352759550854397980) (lf 3293523)) (node (lf 35736342732825) (lf 140200551866543) (lf 64878098825254) (lf 109961363914776))) (node (node (node (lf 79790579942186610048679940) (lf 15033876576) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 22542538801160) (lf 6241755149) (lf 8121147479)) (node (node (lf 29139004465171) (lf 123159664394326) (lf 29139004465171) (lf 29139004465171)) (lf 62126769446959) (lf 122060287959238) (lf 3178773)) (node (lf 119857371906203) (lf 1116998272919437480) (lf 69825498701915) (lf 3309935)) (node (lf 106113677893785) (lf 565315) (lf 1925227) (lf 10469531676))) (node (node (node (lf 112160656195725) (lf 139650460008506) (lf 112160656195725) (lf 112160656195725)) (lf 129204227498147) (lf 778319) (lf 2089087)) (node (lf 117108525703317) (lf 132503030849709) (lf 123709622493337) (lf 3309867)) (node (lf 121506572181645) (lf 103366643761306) (lf 9371954918370892693662) (lf 12482723847)) (node (lf 11208532131) (lf 98531217785703672605851654) (lf 7315742765) (lf 11274838056)))) (node (node (node (node (lf 1327238) (lf 117659287601196) (lf 1327238) (lf 1327238)) (lf 3020201989) (lf 8560262142083443769540) (lf 69826438291503)) (node (node (lf 3288473613) (lf 13893173320) (lf 3288473613) (lf 3288473613)) (lf 6936768500368374268044) (lf 6107603027) (lf 1974465)) (node (lf 18143619768329) (lf 3557179428) (lf 14832853147) (lf 3195211)) (node (lf 12819095707) (lf 69823350956063) (lf 15705358498) (lf 16643981319))) (node (node (node (lf 1122439) (lf 126455917625396) (lf 1122439) (lf 1122439)) (lf 100617059377319) (lf 1925327) (lf 62129655382064)) (node (node (lf 1543675923) (lf 16107044943) (lf 1543675923) (lf 1543675923)) (lf 4058562945784431853606) (lf 990910679573102740) (lf 3227913)) (node (lf 1269787) (lf 16711688375) (lf 14832853149) (lf 3277149)) (node (lf 53330676293661) (lf 9371810785588483047582) (lf 15503777959) (lf 117657945423896))) (node (node (node (lf 110512261177481) (lf 17047142526) (lf 110512261177481) (lf 110512261177481)) (lf 1400875) (lf 14832771277) (lf 2039929)) (node (node (lf 29139004497941) (lf 139652339056726) (lf 29139004497941) (lf 29139004497941)) (lf 35737416605713) (lf 122060220711062) (lf 3277079)) (node (lf 18143888187405) (lf 34638576115755) (lf 69825498701855) (lf 10200743943)) (node (lf 8265006124671624773784) (lf 5167980613) (lf 8255299691) (lf 116558702215196))) (node (node (node (lf 385041) (lf 13893107776) (lf 385041) (lf 385041)) (lf 129205167022243) (lf 1827023) (lf 69826438225983)) (node (lf 116558702772373) (lf 132503030833321) (lf 123709622395033) (lf 3309875)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 53332689952801) (lf 548871)) (node (lf 1368227) (lf 1035945575865442438) (lf 13429734148749316948012) (lf 116559507521576)))) (node (node (node (node (lf 4630585349) (lf 136350985551916) (lf 4630585349) (lf 4630585349)) (lf 99517145063587) (lf 8560262142083443769480) (lf 140203773485287)) (node (node (lf 5435957257) (lf 126457259802696) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488437388) (lf 6107586579) (lf 3162371)) (node (lf 13745371906056) (lf 3557064724) (lf 53332555817045) (lf 3342667)) (node (lf 1318945) (lf 11732696719620923834398) (lf 7248314404) (lf 85772107743256))) (node (node (node (lf 1122313) (lf 12483739706) (lf 1122313) (lf 1122313)) (lf 127005875364007) (lf 5436448837) (lf 974931)) (node (node (lf 1812127763) (lf 17046683727) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 1761367) (lf 3244301)) (node (lf 50031738707987) (lf 12953493673) (lf 15101304989) (lf 3318163)) (node (lf 53330676293649) (lf 4362584112) (lf 136904835915977) (lf 136349643374616))) (node (node (node (lf 24740957888517) (lf 12482895930) (lf 24740957888517) (lf 24740957888517)) (lf 58827831877675) (lf 13758931085) (lf 8523833435)) (node (node (lf 46732801155093) (lf 139653010145376) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446953) (lf 119311441764505) (lf 3277083)) (node (lf 414348759850500116) (lf 549473243359494170) (lf 105785658228184424664121374) (lf 11274616839)) (node (lf 1335331) (lf 5704818693) (lf 1941739) (lf 131951865233436))) (node (node (node (lf 1302673) (lf 126456722931776) (lf 1302673) (lf 1302673)) (lf 26941055131685) (lf 62127843418185) (lf 572024230268092478)) (node (lf 17044108140563) (lf 132503030800529) (lf 9150593986187843141784) (lf 3326271)) (node (lf 2214846487) (lf 106115557073053) (lf 53332622835744) (lf 1105999)) (node (lf 29139809902627) (lf 44535120453641) (lf 16175177901) (lf 131952670539816)))) (node (node (node (node (lf 2483200005) (lf 105565196386356) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 876621) (lf 1974385)) (node (node (lf 2951695242168969035784) (lf 14227767375) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 4228259887) (lf 51132995624981) (lf 3252619)) (node (lf 119307280507029) (lf 12819292311) (lf 53332555767837) (lf 3342673)) (node (lf 35736342749209) (lf 106115691405471) (lf 1892455) (lf 12215058456))) (node (node (node (lf 22541666230281) (lf 1491023) (lf 22541666230281) (lf 22541666230281)) (lf 26940786663433) (lf 6241755205) (lf 679987)) (node (node (lf 1220629) (lf 126458065109076) (lf 1220629) (lf 1220629)) (lf 26941189365801) (lf 531476438915366982) (lf 3244303)) (node (lf 102815008792731) (lf 16711590041) (lf 14832738461) (lf 3309933)) (node (lf 88521357631641) (lf 4362469408) (lf 136904835670185) (lf 98966515908636))) (node (node (node (lf 95118293082253) (lf 123157785346106) (lf 95118293082253) (lf 95118293082253)) (lf 10994736881380318609451) (lf 8707854109071898083468) (lf 1941725)) (node (node (lf 46732801122309) (lf 136355548954736) (lf 46732801122309) (lf 46732801122309)) (lf 91882494582086001678942224) (lf 136903762043081) (lf 3211559)) (node (lf 88521223397525) (lf 105015911211163) (lf 140202699612375) (lf 12080021511)) (node (lf 2886000675) (lf 14228750533) (lf 1925291) (lf 98967321215016))) (node (node (node (lf 1433735) (lf 1695811) (lf 1433735) (lf 1433735)) (lf 216197523944275980) (lf 62127843385361) (lf 2089209)) (node (lf 10256777031044682629126) (lf 3959857203) (lf 6241869907) (lf 3227973)) (node (lf 4228112411) (lf 12685058221) (lf 15101321377) (lf 14362001415)) (node (lf 3557072931) (lf 43985364631560) (lf 62129856929895) (lf 12215222316))))) (node (node (node (node (node (lf 548899) (lf 11543371820) (lf 548899) (lf 548899)) (lf 2751766533) (lf 128107668906183) (lf 69826572574767)) (node (node (lf 1187857) (lf 16107044931) (lf 1187857) (lf 1187857)) (lf 130303739125901) (lf 132505178546321) (lf 2040033)) (node (lf 963857191877664902) (lf 11289668610479358230546) (lf 6376087579) (lf 3293511)) (node (lf 12819112095) (lf 35738356244511) (lf 1925351) (lf 15436144742))) (node (node (node (lf 188423) (lf 116560312827956) (lf 188423) (lf 188423)) (lf 10847144907794660253702) (lf 1794253) (lf 62129789829200)) (node (node (lf 11879587985) (lf 15034081376) (lf 11879587985) (lf 11879587985)) (lf 4228243495) (lf 46734747664404) (lf 3350935)) (node (lf 14563942553) (lf 16711606453) (lf 15101305051) (lf 3178845)) (node (lf 53328528777241) (lf 140200551866527) (lf 531485236082032678) (lf 10201194520))) (node (node (node (lf 79791760533807327459983364) (lf 15436529766) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26391030841352) (lf 7315496973) (lf 8523800679)) (node (node (lf 46731190509587) (lf 126458199326806) (lf 46731190509587) (lf 46731190509587)) (lf 35737416605737) (lf 999917878962077846) (lf 3277077)) (node (lf 1286173) (lf 1116998272919339160) (lf 53332690034719) (lf 3252619)) (node (lf 123705863938201) (lf 581699) (lf 7449976939) (lf 109961632350236))) (node (node (node (lf 112161729937549) (lf 12885450816) (lf 112161729937549) (lf 112161729937549)) (lf 129205167038635) (lf 909391) (lf 69827243663455)) (node (lf 117110136316053) (lf 132503030849705) (lf 136903762026697) (lf 3178801)) (node (lf 6936696433977169445004) (lf 12953559227) (lf 1843297) (lf 12483354682)) (node (lf 11476967587) (lf 98531217821735768159698950) (lf 7584194637) (lf 109962437656616)))) (node (node (node (node (lf 872488965) (lf 123156845821996) (lf 872488965) (lf 872488965)) (lf 3557072901) (lf 7969930299079227113608) (lf 110620845065368920025317422)) (node (node (lf 5435957261) (lf 116561655005256) (lf 5435957261) (lf 5435957261)) (lf 8707709976289488486564) (lf 5704933395) (lf 1843393)) (node (lf 18143619751945) (lf 3557179412) (lf 14967070875) (lf 3244363)) (node (lf 14966579355) (lf 69823216705583) (lf 7315431461) (lf 16644104312))) (node (node (node (lf 1237127) (lf 131953475846196) (lf 1237127) (lf 1237127)) (lf 127005875314855) (lf 1925339) (lf 16175145137)) (node (node (lf 1812111379) (lf 16107823216) (lf 1812111379) (lf 1812111379)) (lf 12819243183) (lf 120960776315028) (lf 3326217)) (node (lf 17044376608787) (lf 12282306713) (lf 15101305045) (lf 3211615)) (node (lf 35736342700049) (lf 1581121) (lf 1071984270166769830) (lf 123155503644696))) (node (node (node (lf 110512261243017) (lf 105565599039546) (lf 110512261243017) (lf 110512261243017)) (lf 32438747504683) (lf 15906513101) (lf 2040041)) (node (node (lf 46731190542357) (lf 126458870415456) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446957) (lf 123709622509781) (lf 3326231)) (node (lf 51129505521685) (lf 67624193450011) (lf 69825364451415) (lf 10201653272)) (node (lf 8265006124671624773776) (lf 5704851525) (lf 7449960491) (lf 117658213859356))) (node (node (node (lf 647199) (lf 116561118134336) (lf 647199) (lf 647199)) (lf 1053937981860438178) (lf 1958095) (lf 572024230805094494)) (node (lf 116560313385109) (lf 106114751766673) (lf 136903761928345) (lf 3244351)) (node (lf 8117414155484147122316) (lf 12685107373) (lf 53332555735073) (lf 1105987)) (node (lf 1400995) (lf 1646665) (lf 16175177963) (lf 117659019165736)))) (node (node (node (node (lf 1409392645) (lf 139649520484396) (lf 1409392645) (lf 1409392645)) (lf 99517413499043) (lf 8560262142083443753096) (lf 140203773452463)) (node (node (lf 3288604689) (lf 131954818023496) (lf 3288604689) (lf 3288604689)) (lf 1433647) (lf 102157552558725185994768402) (lf 3187075)) (node (lf 17593863946248) (lf 12685058197) (lf 53332555816989) (lf 3178833)) (node (lf 18144022470681) (lf 11732696719070832476190) (lf 557092) (lf 92369177608216))) (node (node (node (lf 22541666164741) (lf 12886392896) (lf 22541666164741) (lf 22541666164741)) (lf 8486285992611741450374) (lf 6241787981) (lf 974899)) (node (node (lf 3422740499) (lf 17047347326) (lf 3422740499) (lf 3422740499)) (lf 16040452267) (lf 52232641470487) (lf 3326221)) (node (lf 10404224882845128286226) (lf 12953493657) (lf 14832804045) (lf 3342687)) (node (lf 87045020344130017658339344) (lf 4362584096) (lf 136904835915945) (lf 139648178307096))) (node (node (node (lf 42334217805837) (lf 13893058618) (lf 42334217805837) (lf 42334217805837)) (lf 32438747488291) (lf 15906611405) (lf 8523833403)) (node (node (lf 29139004465157) (lf 131956831289446) (lf 29139004465157) (lf 29139004465157)) (lf 62125695639569) (lf 123709622509769) (lf 3178785)) (node (lf 414348759850500108) (lf 549473243359428634) (lf 105785658223678075989245982) (lf 11275395112)) (node (lf 2617548835) (lf 97926090784102505085681668) (lf 15906726059) (lf 136349911810076))) (node (node (node (lf 1433745) (lf 131954281152576) (lf 1433745) (lf 1433745)) (lf 26941055082509) (lf 62128917192781) (lf 572022031244836926)) (node (lf 47830433718291) (lf 7084346957107568115856) (lf 9150593986187708924056) (lf 3350935)) (node (lf 4228128799) (lf 12953559213) (lf 53332488618016) (lf 1695879)) (node (lf 2751766563) (lf 44535120437257) (lf 15906480301) (lf 136350717116456)))) (node (node (node (node (lf 4630683653) (lf 12080144436) (lf 4630683653) (lf 4630683653)) (lf 25841275035683) (lf 745539) (lf 62129856946257)) (node (node (lf 9731940489) (lf 14228774996) (lf 9731940489) (lf 9731940489)) (lf 7449485359) (lf 46734814781461) (lf 3260675)) (node (lf 10805780631) (lf 104465886920854) (lf 53332555702301) (lf 3195219)) (node (lf 53328528793625) (lf 105015911309487) (lf 61029808136231) (lf 102264782405656))) (node (node (node (lf 40133852274697) (lf 1695926) (lf 40133852274697) (lf 40133852274697)) (lf 26940786647049) (lf 7315497029) (lf 67078128812082)) (node (node (lf 15944596496403) (lf 131955623329876) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622125) (lf 531476438915366934) (lf 3260687)) (node (lf 120407194837147) (lf 12953395353) (lf 8265136760400524181660) (lf 3211631)) (node (lf 106113677910173) (lf 1581247) (lf 1117024664621465768) (lf 12215091228))) (node (node (node (lf 112710479126669) (lf 126456320278586) (lf 112710479126669) (lf 112710479126669)) (lf 10994736881380318601250) (lf 1695823) (lf 1941693)) (node (node (lf 83417800140907063963435012) (lf 139654083887216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 91882494649641645491191824) (lf 119311441666201) (lf 3227943)) (node (lf 86322065875085) (lf 104466222637226) (lf 140202699612319) (lf 12080701492)) (node (lf 3422871587) (lf 1630279) (lf 1941613) (lf 12215189544))) (node (node (node (lf 1433759) (lf 14227767363) (lf 1433759) (lf 1433759)) (lf 486415151055323172) (lf 62128917192721) (lf 2089201)) (node (lf 100615985504407) (lf 3557187619) (lf 8255152219) (lf 3342661)) (node (lf 4228112407) (lf 12685058205) (lf 15101305049) (lf 14362402902)) (node (lf 29140078370853) (lf 43985364615176) (lf 69826572574827) (lf 102266124582956))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13892943916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078338053) (lf 119310502125705) (lf 69826438324327)) (node (node (lf 1140957193) (lf 16643981379) (lf 1140957193) (lf 1140957193)) (lf 130303739076749) (lf 8855446076609906966672) (lf 2040001)) (node (lf 1253401) (lf 1482805) (lf 4501428942933745877018) (lf 3342663)) (node (lf 14966595743) (lf 69823350956091) (lf 1892515) (lf 16107044871))) (node (node (node (lf 319495) (lf 117659824472116) (lf 319495) (lf 319495)) (lf 10847144907794593103878) (lf 1925325) (lf 62129789829168)) (node (node (lf 14027071633) (lf 15435874383) (lf 14027071633) (lf 14027071633)) (lf 7449468967) (lf 50583239688212) (lf 3178761)) (node (lf 14563877001) (lf 12953510057) (lf 14832853205) (lf 3195229)) (node (lf 35736342732817) (lf 140200551833775) (lf 15638257863) (lf 13892780056))) (node (node (node (lf 79791760605864921497911300) (lf 16107618416) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26391030824968) (lf 3984911095072614285324) (lf 8523800663)) (node (node (lf 46732801122323) (lf 131955757547606) (lf 46732801122323) (lf 46732801122323)) (lf 26941055115281) (lf 122060287959190) (lf 3211543)) (node (lf 18143888236565) (lf 1116998272785121432) (lf 69825498701911) (lf 3187075)) (node (lf 106113677893777) (lf 680003) (lf 8255283307) (lf 10469629980))) (node (node (node (lf 139271) (lf 109964048269376) (lf 139271) (lf 139271)) (lf 102816082649251) (lf 1712335) (lf 69827243663423)) (node (lf 117110136348821) (lf 106114751766697) (lf 119311307448473) (lf 3244337)) (node (lf 8117288054694580748428) (lf 103916399665325) (lf 53332690051153) (lf 12885426183)) (node (lf 1351843) (lf 127008023060679) (lf 7584194605) (lf 11274936360)))) (node (node (node (node (lf 1409359877) (lf 126455380754476) (lf 1409359877) (lf 1409359877)) (lf 88253503491431971867082756) (lf 8560226109437932765320) (lf 110621361578709332567638062)) (node (node (lf 2214731785) (lf 117661166649416) (lf 2214731785) (lf 2214731785)) (lf 8707709976289488486540) (lf 6107619411) (lf 16175079617)) (node (lf 144128933447761928) (lf 29140413874196) (lf 122060556427418) (lf 3260747)) (node (lf 14966579351) (lf 69823216705567) (lf 884804) (lf 17046683655))) (node (node (node (lf 1368199) (lf 136351522422836) (lf 1368199) (lf 1368199)) (lf 100617059360931) (lf 128657491869900) (lf 8892402629997261095088)) (node (node (lf 3422724115) (lf 16643981391) (lf 3422724115) (lf 3422724115)) (lf 16040468655) (lf 118761551593620) (lf 3178765)) (node (lf 32437539397651) (lf 16711606441) (lf 123709890928797) (lf 3244383)) (node (lf 53328528744465) (lf 35738356162593) (lf 132506789404873) (lf 126454038577176))) (node (node (node (lf 756688309946753158) (lf 12482797626) (lf 756688309946753158) (lf 756688309946753158)) (lf 32438613270563) (lf 14832738501) (lf 2040025)) (node (node (lf 29138736029701) (lf 131956428636256) (lf 29138736029701) (lf 29138736029701)) (lf 62125695672337) (lf 119311441764553) (lf 3195163)) (node (lf 144131132739452940) (lf 279255615845777434) (lf 69825364418591) (lf 10469212167)) (node (lf 8265006124671624741008) (lf 4899512325) (lf 549499634927362090) (lf 123155772080156))) (node (node (node (lf 9961593105864873607174) (lf 117660629778496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064422562) (lf 1712209) (lf 572024230805094462)) (node (lf 116560313417877) (lf 132503030833297) (lf 9150593986187843240136) (lf 3277119)) (node (lf 8117414157133615890572) (lf 12685107357) (lf 53332622934096) (lf 13422878792)) (node (lf 1351717) (lf 44535120453701) (lf 15906726061) (lf 123156577386536)))) (node (node (node (node (lf 2483134469) (lf 12215287860) (lf 2483134469) (lf 2483134469)) (lf 99517413531813) (lf 630851) (lf 8855513644349823500462)) (node (node (lf 5436088337) (lf 136352864600136) (lf 5436088337) (lf 5436088337)) (lf 3288719403) (lf 1744981) (lf 3195139)) (node (lf 17593863929864) (lf 12148056213) (lf 51133398294557) (lf 3211601)) (node (lf 35736342749213) (lf 106115691405495) (lf 7248314404) (lf 94568200896536))) (node (node (node (lf 40133852209157) (lf 1491011) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 7315529805) (lf 1007699)) (node (node (lf 5570224147) (lf 117661971955796) (lf 5570224147) (lf 5570224147)) (lf 16040583343) (lf 47834326425623) (lf 3162383)) (node (lf 10404368998033204142098) (lf 12148088985) (lf 121510330736797) (lf 3178861)) (node (lf 87046200935750735069642768) (lf 35738289045536) (lf 128108608430249) (lf 92369446043676))) (node (node (node (lf 9887797112474236461060) (lf 116560715481146) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 58827831861283) (lf 14832738445) (lf 8255266875)) (node (node (lf 46731190509573) (lf 136354877866086) (lf 46731190509573) (lf 46731190509573)) (lf 62126769446929) (lf 136904298930391) (lf 3244321)) (node (lf 414347110381682700) (lf 549471593488007194) (lf 123710025195735) (lf 11543085063)) (node (lf 2885984291) (lf 117111747322053) (lf 1958123) (lf 139648446742556))) (node (node (node (lf 1695889) (lf 136352327729216) (lf 1695889) (lf 1695889)) (lf 59926672416805) (lf 62128917192777) (lf 17114587327)) (node (lf 47830836387863) (lf 8855301943827497320616) (lf 1794139) (lf 3178821)) (node (lf 6375612447) (lf 12953559197) (lf 15101321437) (lf 14227767303)) (node (lf 29140078338083) (lf 43985364631620) (lf 1080994218401956012) (lf 139649252048936)))) (node (node (node (node (lf 4630814725) (lf 109963242962996) (lf 4630814725) (lf 4630814725)) (lf 56627600613411) (lf 876635) (lf 62129856946225)) (node (node (lf 10805715085) (lf 14362001487) (lf 10805715085) (lf 10805715085)) (lf 3154468903) (lf 51132995510293) (lf 3285391)) (node (lf 14563877015) (lf 12953510069) (lf 51132995575837) (lf 3227987)) (node (lf 53330676293663) (lf 105015911309471) (lf 64878568857670) (lf 105563317338136))) (node (node (node (lf 40134926016521) (lf 14228570196) (lf 40134926016521) (lf 40134926016521)) (lf 216195324652584968) (lf 5167947789) (lf 8523817079)) (node (node (lf 29138736029715) (lf 136353669906516) (lf 29138736029715) (lf 29138736029715)) (lf 35737416622121) (lf 531472590289027094) (lf 3293455)) (node (lf 120409073885339) (lf 16711688361) (lf 1826911) (lf 3244399)) (node (lf 123705863954589) (lf 12953575585) (lf 1117020816129196200) (lf 102265050841116))) (node (node (node (lf 112711552868493) (lf 131953878499386) (lf 112711552868493) (lf 112711552868493)) (lf 102816082665643) (lf 663631) (lf 1810621)) (node (node (lf 83418980732527781374738436) (lf 139654620758136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 97318524526761) (lf 136903762043033) (lf 3309863)) (node (lf 121506572230805) (lf 104466222637210) (lf 8265145767599913156766) (lf 1490951)) (node (lf 3422904355) (lf 56630687899719) (lf 7584194667) (lf 102265856147496))) (node (node (node (lf 1695903) (lf 14362001475) (lf 1695903) (lf 1695903)) (lf 3984712917445207425036) (lf 101553310987325458780586000) (lf 2089185)) (node (lf 118209782161559) (lf 3557187603) (lf 6241869851) (lf 3211591)) (node (lf 6375596055) (lf 12684992669) (lf 15101272225) (lf 15033171975)) (node (lf 3020234789) (lf 119310502125765) (lf 62129856929839) (lf 105564659515436))))))
set_option maxRecDepth 524288 in
private def p2295883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c02143e580520f921f1c02907c50f8601483e088ff117c23f40fb804a03ea548c3a10cf1013e015804e890f119c2434105805a0412081c02d020508d601782348c2f11b430b456188d6158230cc46d0c31157e235855e8ac711ac2b149bb82be26ea4cec46b1339247e016891e8b0711ac2338582940f0f9c5034a8f8d961af635e806e934f001c4d386c694d329a43144a8d8cde189c160866d0c4e060416a86ef8dde0e42545c0d311f92a26146826300152a1e3a4801f0d2f1a5c00345838b0622921fcc3cd07f12a1629f867892a702944a94a8391fa2132171c2ef05c6020a540c0c711e91216024848494ff122c31e4699826e001c34c86d08e171084306870b0e921cf253ec53f098529ee016802f063929e607f84c49477215451d4a7784061e5253ac0d3061929ce0698a0093170dac4c5490f8742243a538c14306bd29be14585dd0a9f07bc2c8454d8a9e15344954a6d893a1282535c53f14d317e433c4a6394c601ba533c56f07de12ea532c06f036a298e35b87470da9298606c88fc94bf18042d04a5d806604a2377c6ef00dd1af63a086bc94b7142c1af4a598c862102484c85b10c6151c42c4485890a242252bc2030b212956019841294a70dac528c26506b9127624e8594949f11b423485ac949b1e140054a4b8a12130a4e7c63f139d113e07884bc8897113c225840a949315642614a4781b227ca522c2090b21290e24484be948300b40054a3f88ee18aa51ec635061928ee3b28082947303c451bc53f098d28d61088261051528ce2478541097528c602d81c102dd1a4e3a38693000d1bee3a286fa8d571d143554a2f89da16ec0268414945b0f7c1fb445788ae018a515c0d911d723ac1864a298a7212c2389c71308410d9e1b38318944f086c18e4a258406091a511c32f10952886267896a943f24144314a1d93ea0b1440a4a1b8a4e143a50cc52f09c212aa50bc47907f528562ec862e9427131c20384ca942302ec08b4a0f87020c72506c0cb022d282e069811694130f342524a07809a1042502c6370945280e1e6858e94030c3c475c63b09450bb629f84ca85c30bb4170808285b30b64475806e8d731ae403749ff859a27d24fec3df0b3d27ee16283ba93f312044fbc06f0e2a1d1c35b49cb8bea272a4fac1ab077527ce24484a293e303344e949ef88ee15d2386c70d084127b60d183b493d70b4c4f4c041048d279e24484a093cb03fc26449e3879a16624f0c1b10221277e28d89d693bb179c2c849db85a60eea4ecc3cd129d275e1e684a693ab0b341dd49d3834a27460208116939f190446c470f81a6129234fc4210d3e1c3a4e6c21b0b45272e03082929393010408949c786da099414849c585f6242a4e1c47707f5270629384b0937f034c18949bd872e0d7a4ddc50b02851a5604b8241048e0a9403786b70d2a1b5438a81b7008211fa4dcc06f072a1bbe35e87410ddd1b0e052808281bf001c06f86930e8e1b0a4dbc193076926d6172808293671d444d8c587001526be2f689ad8be210ba4d5c3e709851c2634a8709084126a630085470ce5269e3a48696934b0b5c4d1c47d0c5517461af850d0cf107462e88619056e0ad41ae41cb839601cc0e849a18122023c1dc499f8b8a163a4cec18d0a1a15824cdc489097926661fc809307ed19d6186863b094919ce33a86310ce5265e32a8350932b18d431c86709327080c4174991917a1a2445c48fb91f60c624c7c26106b92636303866c931725e4041898982760e7c1af497984be25e24c3c51109612616300862493071774330498187ce132a4bfc21701d60c624bec70b084125ee073896a92f30e741ae431185f60c421d2c3a3074a020a4bbc4ad104925d613083628737038c4b5439987320e6a4b1c5470ce1243e487835c830b0d7c1b1818512c525ce1d1835c8b93038c094425d84f60a0c2e4825c92e302441dd496f8f9e19fc3eb496d86de0d7a4b5c539095925a62c4842e92cf0ee44b2c38106bd258e159808292c3113c1ed495f86f6257610a831892b71b2c381c7410e0525661f384c892af146c0ac439b8736020a4aac02f0015254e156818501052546209841108920f6a077c49701dd253e24484a48d9f1d24367494d8f12002a4a5c78d0015252628884ac85e30bc417382eb10e90bc63ff82f11021251e3ae800a8eb31d6400549458a36129a370c7490dc1250e19b833d1035250627684e7117d24fe3bc889d010524f63b4800a92771d9400549398cfe21c249bc81b0d0e20ba49ac4ed09ba2322499c00b03ce0c62498c18d028524be22783d8925b180c2fd892b80de108435c87490e1524a61e484ae924f14bc25649258a5a12b2491c51b124306ac2b8491f8312040a48ec13f0a1d246e2a3857092330b1448bc1a30775245629c8660922701bc02386b70e8e1a9a488c0e70631243e130800a921b016c14946c18e0e1a9603786a50d81242e0fe830a9213016c054490784120c2a482c2fb1207080c1854901891218f247fc1b1076923f617d830c91f7085400548f983560ed247bc63b06a123d6003806f0d2e1d2435c469b800e1a6634d869891e70bec18548f181760c62477c00708421a643a2870c8d47001c35286a291db01bc16d88eb8d6e1d1c37248e983ca002a473c52b0a7610ba472c4750a3a15d2471c5150a8215c2470c2cd0765) (ReplayFast.packedGroup 6 0x23f45d34ba997522eb643c8bab8cfa21d25d4c6810d1623725d3c8310d02206a5d2c8350d1a210a56bc13715ad2d4632a8b8516a204425bec9370c962df45d1c3ad068d2e86344882c973f0b440d683b8973b066c0bf811097371c74398855113e610ec4a74b99891613e42514b97870e19545c081b1165a27841dc82bf0d7a1b2c07d8b9586062dc25c9c54701f52e465c580c101a212725c5cb5916e92df649b863f0caa2e04545875b10361a343458829105a2dec5bc8b8b0176033406080d10f760ddc0b7805117221ae40d78b7c9723195440e875b093b127434b4b8f8916144c2a18506971b0c040eb8356971718fc5bc882916f620743ad865517022d645718b750d712e261bb8660970f122424689a7934e03ea5a8c65502fe2d425c2c17502ee19c25c1ca6303712e0623284630cd92dfe1e3863c96fb00ec16a847d01351276180849c96f719542a58b50893b07d424e863c95eb18ac313847515e92de632a838d0c0a19ba5bacb7516ef18ec1808303094a0f4c34b4b7596e62d965ad8b650b292dce0fa82050d2e2dc6246863c96df2d6c2cc8b6587a21c7249bc9370fea2d943ee4b6d8fd210ba5b5c95f0e4d2da634187f296cb1f7c5b283250fb52d9e2f2870c96cb1fac545879496c708342ca4b5f870e23fa570c245168e044a49bc93710c22b845af4b5396a612025b0c6010c8a19b25afc7b3117e2a2c4174b5d8ae618843394b5b8bbe16425acc48b0a26128a5abc5fd16ab177c3134b51871e19c222dc3c908b52b864248ae1063e21da59ac6010c4d2b8643087b315c2236c5a88813058a2cd25a9c6cd0e352d461bd8b4f8be61982570c7b3109221841698ae1166a204a58fc64711912b864308b4d11ae0b4c3d98ae10176252c58988df0cfe23440d881eb07720e0458f831c969b161c4a54b35957a0eec1c381b111be19fc4684937926e2cd43d44b4b870e27b25a4c0cb11f92cd634386850d062bfe43688b9164222f249bc937166a2bfa5a3c21b01e20c725a2c86b085d2d0e2448b189683177452b4b3f804a008c0894b3d84060c4a59ac0d30d062cd447e885e966b1a1c59a8b3110992cee1bf866096372c6c2644b3185f62cc251cca3902212cd633d868501a623f43b1884f10a6216c43181b105a6080c512803500762cd459cca9d061d2cde0fe8312966b0ee4599c38907161a82598c0d315d52cbe24087090e292cb632a838712c52cae411842e965306c40d187ce964f20f42174b2583620ee249bc683126e211c192882c964702ec4e849378d0a1a1c57f8937109a216c590c1b113b52c7e07889e0961b11dc31449378d0e2c3441a8325126d2c764c18590963704042b084c296330334587c51b09452c3657f82d3161a0c945874b178caa258a587c67b10620e1c5874b158caa2bca589c6450c0219541c3866e962306c41dd4b0f8d0a0ee40d8832510512c36169867b0d0a210c42581b1070e0ee2585c96310812c261e4859495ff2bfc3ce4b0786ee05ba582c513160714643894b01870e0eca540c1f304022a0257fc6870cf61a0c3cf87b50f622bf61c38afb85a60eca57cc47908e22b9257bc1ff0f2d2bd62fe871c92c7191c4b14af38c8a18043374af18d421c041f14aef84062bb61e6859495d7080c1874ae9831606442874ae780a205ba572c5430a9624aa571c03b035e045a570c95f12952b7e12781e095bb1a0c46749ad900e26b44084adb891a128a56cc5e713c52b5e32a866f06b20a8c2e6806f0e86183256aca370ce12b4e26d89aa95a31ebc567c5870ea12b360e9894c959711d44954ac9800e1b8c12c4ac783622b1616983b895870fa4560c5870e3d2afe0f788f0957b0b141d94a39947215c24e1c04113852aee0ff828295731a1c3428870956f07fc2c84ab5859218aa559c4610d820f92558c1d30d2d2abe0ff89dc955b0b343154aab8bba1642554c5e70c552a9e0ff8246954b1f9c3f188f4954707ec550c88111461dfc47a490d86d6243254fc6a50e6906360a18101031a131a54ec2fd05fe1a6a54dc45508a212c254cc3a106b92a5e2858362952b080c3db497d84c21d1a3bec25f04c21bd4041477984c224f234ac1750d291dbe3c0800a8ea31d3400547498ec2002a3a3c77900151d163be800a8e831d4400547338f22002a393c75500151c8e3b7800a8e431dd4217471f8062002a1f5c46907d50fa623483e88deb1dd400543e588c20f921f1c46107c50f8623083e087cb0f141f243e3878a0f8a1f0c3c507c11bce37a86f28d9b1bd436646b58dea1ad2356c6f50d591256399849488431ccc210406f8e6601ba003c733000d1c1639987048d3b1d0434e46eb8e8a1baa36ec7450db91b263a286c88e031d1438046bb8e921aea38ec74912f91a5e3a486968e231d2439346f98e921be2358c7490d611ade3a386b6892b1c8c24a46eb8e3e125235fc72109291aee38e849488431c4421043058dd60c12037c6bf00dd1ade35b806e8d431aec03740078d42001a34ec69d000d1a5622f86948e17119438541d188da0742489c02312252a4e26d8958938f17bc4e34227804e089a111c027044503e601280f8844b009c1124495878e1252307c4650c1d120622f84808c1b1194306461188ca18422aac4630aa9154623185508aa7118c2a943d587860f52023c023008d011601180448087)) (q (ReplayFast.packedGroup 6 0x127401d8bc301760b1c5c88a7f977e2f14330449d81a218fc32a8b81019a2efc5c880c114fe12743304bc98082090a24ec8650ece2efc05d8bc5057612725c8c68b16e70c7c4234a7f819a2efc05d8661177e2dca033c63f0caa2e0433185650c96186c348831f106e2e44033803b035e0b5423e8247048a15cc314857503aa150c2fe8a7e9723195418f883716f22e045bd875f17221ae25e3c5130ae12aee01280230229127624e86b88373033405d81b917522efc3308bc705922aea5e3cbbf178a1a045c6cb8d10292f163e083190ffe0a1c0b74abb819a06e45df80bb15752f0e1238bc183de0c625dfc37106fa1f0255dc6610bba2dcc34087d702de01445c68abb10292e364af873296e717743e0831902de07bc028828705061ffa0dcc0bb019a06c41dd82c50d2a0c640f78b1c80db2df449b81b900da00ec5718a8f12722b5e0d6811684ab0b441dd406d80da2724547825512712a3e340868d11a524e649c88789393240446e868911a5240633f867d119d0956169839304aa1bc622f84650c510e4e1c2819b158909561698baf04aa10645cb863b0c6e122424683930de20eca392c4350866129a378c1a3167e0e0c35c86bd0d9e1b2c09b80fb06ae044c01a869703ae076c1204393967e04445628383151e2b5a12ac255167e276c1c98bb105a6276c0d18b3f0d6e1af437886cb15ae27221c9c1a305a62ebc25184a5072619641d982d31736068c1c186b70d721bc402089e9048a07545c686968de31c5423f862b0bba179c330869586f60df43dc43938a421cac5d886bc84ab2cfc16986330c82128c2528b9713b6068c1d982d307061adc03787250e86148420f86110c4e18a42c6869480db0e4c03686350c6209540ce811102fa05e41a9439396e606c45aa425580da18cc5cb864316b209540d889db07261e3c33e8786872706c44e88bbd0d6e1af438a87310902095e2aa857284ab01b43198b97094a128c32186310c6a2ea41e98baf04aa095c1608bbe84af2cfc03786b90de20e4c59f8b5b0bbe07d434b835106a617340598627047a044a12acb3f16b22ebc38e86b904aa15b4088890106a60b0415282a9048216343134255858218a431582a70b1a0902036cb59175e2cfc12a806d033a2744088811702fa05fc0798179006a15cc2b8851917820ee416984810e321c5c34d871d0602195c12b835897832ebc5d48bc10c72195c38986a303ea1644311824103b60d3a5e0cbc10c760d4a5e0cbaf17822d6c2ef8355047a17343134bc18e261a8c14fc3010c79095612a81b1053e2ef615f8ba787060ee214fc1b116aa045c01a89d113c22cfc590829e96ab117c2318572853f06c45ac8baf0d6e1ae435e86a10e2a1cc43658ad7172e0a7c32b871c95af122424680fa853f2d645d78b97090215cc2aa863d01ea0c0434d425596b22ebc5b98ba915ae0b045df82550e3a11d428c862b087a129a12acbbd05822cfc5ac8baf0dfe2d5431c8637094a2e5c5cd8713174e0a7c31386a30b1a095410e81e0977b0b040208477048a0a9c314429f858212942518ba70c52189c2b6858d02220904059829f054a0d3a5d3c4a50582128c154860305460a9c1f182410b1a18ac2b3856d069e12ec480811096ab1cb436382c1167e2d645aa8489091a15545de82dd006a2e9a5dfc5ff0c4e17742f0866106e20dec3ff4ba796b22ebc5d38712977b03ec0894ba7975e1a8c10e81f504812d561608b3f16b22ebc2528b97171a2e6c31e83010d361c342ff8b54973700d400f8246971b0c0c31e4b7391661a044344ad7967e2d645d786b915ae18dc32b8b970e392b5e59f86b9167e2ebc5c542dd88ea14642b741b98c7e19545c08b3f16a22ebc0dc83ad070e19c43378b9f13da2e6416e8b7316ea182c3048b8d0aa21cb4367871d172e18ec2468ad6972f128c21d84a4971b2ebc244894f094610ec5bbc69f0e5614825bacb990d6e1af439287310aa212244a784a3087614825b9c387173e2d4459f8b9685bb18fc32a8b810cc6192c30d8b790bfa1a4435c86bd0aca2e6a0dcc1b915c62dc431f803b022e025c04a806b175e2cfc1228629048e18040ea82dd0c760c0c2528227003e1a5c36d42dd83aa2ebc32a8b730db6089a0dcc1b905ba2dc636a8b0390e21a2443a46d58d1a1a2c46742dd8c7e2ebc5a88b3f0caa2e045ac82dd0222045c01a86d5071a19bc58b82a30c1224041ac863b06020c0c2518a7f8d462c0a480cb59175e02cc07d86c70d9e1c7409b8519128a23de21985748dab2ebc32a8b810d7229fc5c086bd0d962dc448042dd8c7e195416e838d0ce219bc2b482a311ee128a16ec63f175e2d4459f865517021ae45bb863f16a219545c08b3f0d7a1b2c35c86cf0d6e1b940d28b59175e18f4244848d026e03ec08980350d2e2e341ab824f03b60b7412041b98c7e2ebc5a88b3f0caa2e045bc86b9174e06e408b80350daa29fe18083030d2d1b5653f86b8837318fc5a8865517022cfc5bc86b70daa1ae45d781b917722dd25ddc4b90b3d240648080fa9773122c09885171732141a5dbcb990aa129fe5d78a7f16e92e9e31f8b79175e2d4432a8b81174d2ebe1e383c309492e9e59f86b90caa18fc5c54b7d926e2df45d780d310622e9c33f867d10522c844164baf8c962e8c5d74bb583362ece1c283b497630afc1c183b2975f) (ReplayFast.packedGroup 6 0xa743854bc1978216525fec2c516212fee15f838907652fe6154892a840b0f4c102859497ef1ae45fac1f30d2d2fce210873a97e31c5c2404bdd85a22f6e0d683ba976717f43374ba788be118c2b74b6b878e0f0c2504ad788be1194312454f8a9e0c6249bcb3f175e24aa01bc93700ce00dc3ef49a1870e0ed201bc7eb0f2a00dc34586890cfa1f843f78b5f0fed00de3ca80370fc2095c54587da84af0c7c3ee40378fe61e543a98a8b0fb600dc05d80cd018203443db837d16d605bc18c87d900a207bc1668bdb077609ec0d6824d049e2a9201bc3ad0fe61d4c3f3864b006e198c31f865516f20e1c5ee8b4b0d2219c42b28b7513422b5a01bc7f70cfe1fbc0d8825717da2ecc01b4ab183da0a2a01bcba70362045c4f08b590fc61d4c3f386bd0d4a1cc45f08ab1006e11dc2b98555091203d414f8aa497df17ec2cf4bed85ae0eea558c6a112261b240008013129e03ea12bcba70362045c5ac8a8b0fb61f8c3a987e70eaa18cc32184a51632004c3db837d0cc217744d28257173a2bfc2b98477008e1aa4558800a84af004c48986bd07ea1cc412b4ba785862e9a5f5c1ad0d412fa65cd811497cf0f842d14be584fa09ec222805697c700d4102824697c318dc32b8659172e1c4a5efc24703aa09125eec63f16a12f6e1c2819b07712e9e0d88ba697ab089c1224b9f85f62baa5cdcb4704892bfe06080f30221289e513824493ef17942ef858d0e261a8c24680c1094902e64fb847e80cf24dc03380b90f5109660d189d48173215c05c8aff1182096445e89910d162d7c436425995fe230412c882515fa271443683751011096657f88c106e20dec4368611101102e605c8bcd104902e642b86610bba2bfc460863f11361ddc05c88090c2207fc4368bd50b321a3434588b9117a2dec164862b13d22e6c23a847d07aa1bec35040b995fe23042ee889b10fa1ddc13885f3117a02e4436831f107d04ce44e842e817318fc5bc86550c960eb41c382d316261a441dc8b9f0ce218ac5ab856503361adc38a80b913d21664219847e81731af439886b90dc21a8436e87010caa08140fa869b044e0964181824506b20104085813301720f8c25f855095ff1a0433f867d15fd2f6610189be858f0b1c1234bd7968a17c443a41a18076068408b4bd58caa0e3415d866f054e09025e9c5f30bea2f46456842e979f190c4cd4bcb8c221fe25c5c03b048d01b616482d30ffd019e49b80670f3a01b44268b8b10322f2c5e6cb410cc12f2e1ba89bf03fa1ff25e2c1f50b212f0e4c186269717213418f883296df067410cc17d022101b63ce8853109e1d8c03682191032034c5bb8b6f10be1a2442d81b1022e00d45c58b33153a2baa5c5c117006a2ddc1dc82bf047a0c3c54e8995173a1a825b7c0d316ee214c427876305a629d44df83b305fa0bfc1008bbe84331e7410c837b06fa1ff448c87be84331e740368b6f0176033406080d106321efc0b78b8b10be02ec18c879d043219825c8c381144d08660f78853109e1d8c2f885f300ca1ff410c8085058a074c5c88bbf8d362cca5c5c1ef10a6213c3b182d304822e4412382a5071600ec35c869703a624ea5b7cb6f10be19842ee85f3156e1ff25b7cb770cc60eb4429884f0ec6192c30d82d30d2215945b78ac50336068c4c1863f0c56189c39285fd0c0a1ae45ba871d0ca619c25b7cb7710a61d8c4c1838905a618ac31387250c022dba5bbc03b15ad2dbe1c582d316661a9436e871b08fe01044f4824503aa089a036c79d10c619fc33e885b1642217a033c93700ce2ddc036879f0d1a1eb431f868b0f622dec5bc8655171602ec5df8799138a03643cb879306ea05a40958b8f0cc21e943a587a10bba2bd453b82d516de1ae25dfc79f063e1e6a5c5c06d171623f43cc4b8b8f3e1a343d6863f0d161ec45ac8b7b16f219543d2874b0f422efc16a8b8b0d712efe1b88b7b16f21e943a587a113062bd25d2c1a90ae92bd63158af508fa1ae25bbc06d070e2ddc3d886890f5a18443cb85f311f22cec3c94b7d85f60d4a5bbcafd00d917fe5cc84a303732e5c5bb406d8f4a1d2c3d087b50d0219fc33e879f0f5a1ec416981b913ea1e4c03680bb0bfe1e6447980c701b62ec41dd81f30d2e06cc35c45ff86fa198418c816f0bba07bc028828705061e5a036c79f05a627d43c981b90f4a1d2c3d088fd16b21e64036837d0cc217742ff89a50c56189c23a849d14fe0a9c35c86a10e3a1b742fd822694ff090400882448bff074c3a8449d8d2e1a6c35c85ff0e1901b647e8799091a01b425185dd0a3619841be879283730e140cf8ac480db0b4c315848d094615b41dd4067926e2df403680bb019a03040688067037229fc24e86d5174a18445814ba5974a1a24408895f12992e964678b4f10192e46123810d0771127605d849d00760b545e14a7f8d2a2efc308c3871579127631f8b790caa2e0405d849d172229fc164861097230c7c5d246118caa219418c876703de090430886970db61ae4113838f15e518460e9893c893b02ec1c382d306322b140f78393821a091a0dcc9c9151e24e4169839312de0df40b78661063206e41438459010a01920dcc661063217740f7862b0c4e27a4123824108be0a9c01186b90d6e01bc38a874308fe105c20d8697043e1842033c0d10182033405d81b90c7e2dec5af8bbf00ce))) (q (q (ReplayFast.packedGroup 6 0x6442654d1b84120dfc3ff4d1987b22702497c92f095d345e0fb869a9a2b00cc2074d138c8a0e24688c60b0cdd343e22684869a1b06ac3c94d0b84261d62684c36906bd341e10987489a0b19ec46e4d0388a20f6a680c683117933fe33d881499fb21b4166880899f721cc166880e99f31a1c341887499ef0f9c2084cf58d0e21b2679c54b0ce133c6219859699df191452f4acb87b6102a310cacb0c42173a676c1b3075e0d440eb829711e933ae1b4837110c20e1c43b418983120412492c4cd124933a601689b099cf1f242174ce587be191c2cf46c3899a14b460d418383061b0a4d7c8b1135d338e2db83e70b593386390800a99bf0de44884cdd84060bfc05f830e99b716344fb848b0949336628a85430ae1335e23b856e99ab17742c74cd398da12a24c3c0bb191113fe4c384ff109a0c9c4194cd181fe134c2644ccd8d16217a664c5e71489261e4c3879d019633224c3c7df130e214410184ff109a1d8c42788530d1a1a04345885b10c6217c23b830b062616445ad80d50bca2a743868ccb8a2a150c2b74987930e216c1018ccb0a22146c42b84e70ec9332e10183ed0ec6213c6658313061616442ca80c301aa0bf421e86f69997036450049299252165237bc6930dee0f524c3c4ff0d1a213227fc98710ae036427f83ed0ec6213c189830d040607ec10682ff0fbe20cc34b86a9065a1e740d18117077602440234cc9967a1f7a61cc3e709ba2792515c51b1455261e4c382030fbe33344c382030fbe30e442e81a3076a0eec15c8381019613fc2db81ef106608b418e824901e200cc0874c39930e080c3ef820d03f613fc1f68c3b10c21d8c42788530c8230e4665879d0196068c18683bb05fe2a7466786970da21aa466a8047192605f40874c3999a20eca507c0911371261e27f83ed0ec6213c185831305fa0bfc06a86930dee125c2ca8591087a0f523b2cb09095113fe50784ff0ec6213c18583130b2a0bf417f80bb01b2032c06a83c90d36215c3ce876310a61d9442d81ab076a261c524c29b0aea15c404c81810d41283e27f89f510b60c4c2ca80bb01b2032c1e488570f3a1d96271852d095513fe4288765040607ec507859b07d2332442b84ff187621844fa885b0c821d8c42983bb0766065c0d181a70f3a138c41989e510b20f7c2cf85a30552088c374c6dd0d4113fe61d88611992215c320820d03f61d8c427885309fe02ec06180cb000e1a5c3ce86e90dbe292404c809107fa0fec1e483df10b2134c2574a49987621843208ccf1992215c10681fb04061d8c42788530d7233040cb8cd1071606044318c6b0446216c2d18a49187113fe667820d03f60824101830d05fe2a7400386970d661b4437386df0446168466983cb19aa1ae46608059032e17ec0a7815909fe1c3266ac069034e022c0a7815909fe04e2669c58f0c3e330404c809107f9334632083b5032e069c66786a10d362a746624ccf853a0a642d04a0f84061f7c42e8a0f01963332507c833045a332c3ce81a302220ed40788a0e999b1e74665c32d1065332606c83cd0ce9331e0fd820d153a1a5c662c0c3061933061018cc0998707ec34d4cc184120b6a65fc2030b3132f629d85f10cc132ee42a88e6997318dc25e4cb7899e130a65ac13902a132ce0488cb1812618aa657c093011e15ca656c13d0a1d32ae06689f2995313442564ca783f60c2a652c3df0981328e0d78114994313440814c9f8182034434b4c9d817a1a6a493c0e7124d326e1c083b299330b4462c4c978a92150449549498176252264ac3130616033c54e4c938d721a8434b8a9d017e0c32648c31b098d323e1018240991b07bc1894c8b87120e2c4954c89879212c2643c3df0c92168a642c6050bfa24aa641c477130932062da85ac98ff11c44954c7d953a2cca63dc0bb147131e6301862898ef02ac07c4c758c8a319a639c64713fb18044fe4c71884a142460d4c6f817612b22e5c5cb0c7931b61e4858e846308c418e4c6b88ee15ca081c4c90206130a634c5f50cc130ee341885f0d0e2134342885b18760b4c419833116221e72081c18f0205319e300859e98cb0ee43398963033e06cc30285fd0ca624ac57a8acb088215ba631c6b70d5e015a630c0e5095931563288c5498bf122425d4c5d87120b0c1dc4b678bbe2d9a62dc0b501f131660d983ba98af180457986730ca22b9262ac6531255314e29384ac98a3194c3364acb88fa2b2a627c2c5076131362f386269897032c1894c4995de2142623c2090625311606c8312988711441ec4c418bde10ba61fc5d30bed30f660787be98771f7c197883298730f7c42c4c3788ee06ac2ba4c3583622742619c1a5022124be49784ac9863067c1da4c2f89a2130a616c6ff07c126d615889b4985708341874c2980220c3a4dac1e904d90bce17989b497ef08045fb4c2787c23096380870c9847080c2ca46c18b42167c11086c09843177c47746c18d820f8260fc2211255307607184ac98370f642544c19806a032408b4c178bc62ada60ac0f701ea23d2609c3d50df21aa2524c4e31491304632385470cd9303e1698916925b18ac313847d08ea24b2606c215127908e6322862704721682605c21512993026032816e980f12342524c0582e605fc2b84171870a05c41da46eb8dd618f2601c2a7053a09020b8c17106a530060b9811297ff) (ReplayFast.packedGroup 6 0x215217ac7751aa222b4233846d0c5e1a2c34488a510d60ae417a8b110f4d1df6110824485eb22b423684671aa219f4345886b0d1218bc3be82b907660e0437a883d010201dc19682f48efb229445a886b057210a421584231602352c1b789f519cd1dd63ba868911591dd64588dad1b861dd441e46f5931e1bd23bac8ad1b3622946a88469085210ac23584230cfa22d43ba88230efa352c1b68db103de299c3308da10a2210a4215842314e6227429c8c4b19cd299e6d8842b0852108c4568d9b114a19f445a877d1a960db445085471b7215c40d88a669b730db46a88d2a9b6b26541878b53893e1652533c8a51142151c0f7842b0852108c2b881b30356067c6738a670c760c2a533c56f03de22b46cd8d51097a198429c889d1402279c63b843314ce2d4a6d8c42b0852108c4568d9b114a19f445a877d1a9618b41b68d511b691df643d877108ba0bec5bd88f311fa0e1c32a835300360ecc1da80ad19d91dd6456867d116a22943ba8855070e0c8c6dc477586f63544456877500fe01dc3168db10ef9370e45688b11b5a366c4038dc3104622946e581b10f4e37343f481ff1b8d37364528dad116222b46cd88071b86208c6e581b1066e1e9a6e5c80707760b143f48dc9864220f26e3cdad115a201c0838dc71b920b146e54dc9885210ac21183b3077627d40d9819f19ce0df46e48dcb866e1fa26e4c381100e1dc422e8429010210ac2118237048216fc152859b0cfa01bc45a86df0c22089c6a581d304da0d726e3c77108ba0fb42d785b911521fa42ca82c50482091c1dd82210026023c0cf8dc5808a1aac3504dc3914a21ec3b8845d085210ac235842308da20f4104830b062623cc31c85911a9616542f485e31522007445a8a9d0e1a150c3388dc1966631661658c589b7f00e41234dbd88d211ac26684c29b772a74653869a9b730ed40d887a69b6f06cc3524db58eea01fc03b877d8efa0a326d9c77500fe01dc37a877d04220a326d8c2150de936b66d6886a9b5f0a641214dad8d1622b26cfc46908d6367a6cdc63f1b3535466a88429151e177455b88069b5707ac11a4da98406090a6d3c38711f135466a88429151d369645485870de935466a887e89b4708b441e4da18f4e367e07f84ca9b3719f445a4d519aa2201a6cbc3810cf1354641e85dd0b22082419088228757198c1d5426f810210ac1378d0f83da09b2517c2c503fa09f2137c26f13c7098437a426f810210ac0f6826e92a3144429c8d75113903b6076895112a71a1c435495186721a1c40d896919921ffa076c58701da365a2ddc52b1239102e681840b12a2028c68740ed86de03b4330853b0a5616ec215832f164d03b6076836f010201fc21584230cc60eb430d832f0756263c2fb40ed81da16ee2c48d9a81db25a41b783390a761a1433085dd08b2114422681eb03ce07b41ae8363027603b432784a881db0eb44f180090b7628bc076816f039e254c6a849e3875a278c3008627059a33f4501880293c7203c41588bb112608244f14d9d999220326cdc36f085e04fc0f683629b3319ec45a4d97865e19ec4254b358fee1fc459a87f29b2b0c4c06d8a9c9b27080c4154d91846204740824d8f823208c26c6c647104d362e1c0898e9b132dac063869692eb034c3d9496983ce0dac4ba826112d231041484a6f94de0a3a6c3c3a1102d36163f98203105916ce20a840d0b660faa6c1c82d05a61f6a6c0c7ef05a6233a4b4c97512d131062fa8c4092d301844b44cdf842a337a6bfc7e50fda35fc3f84b0b9616210a0afc4a902be12ba29bc3d70a6e12a250bc03f142d35fe3f98c730fed01960b4816d013e01926bec5270a6a2c9a6bdc3bb076a0c4c18582d11af32ccc6bbc0d5153925d61b5813f12e9336e0698c2b19b60c3a6bac0d3094535ce0608ada9ae30b541608ae49adf2e1c2cf4d6d840e2a726b5c13f02d535a633882a90cd91d0e03787429acf0bec4834d6583da1d226b1c1e50e91358609f835e9abf17541ae4d5d815604526adc5ed164d356607384b09aaf1af436580fa9aab25f41ae4d53840207cc34d4a638d5a1c1a0dbca63036d35460508248984f00ec65145ff975e17fa5c3c3c5184d0be61e38b8685ef0bdc03a82f898cb151c6324a8d97022a32310c45f0c412dd62318b74925b1bc449645ff88c617fa24ec465093929265aa8a489a430f0c6904af988c62be268fc6471a3d32162328c84992f118c64b4c15804a3052614c0db18511536231854c977319645dc4ae588c62b92613c463184d1bde1e186f6970f00945c34067846e019a552c753154931e61608c7895bf0c0456f4b8f8ca62e3a559c029156526b654789ac9a9f039c3a34bd381c21d42547c5ef17a524e654789389a9b201c2174d4b90aa10ba6a4c8b1085d0fae01883ea87d300c41f44861987621826a3c3b307760e0c6a2c1b30d41350e245848d0d461c1c3898d4187c22fba69fc2d3048134f600780de97eb0c3418580d517e934ee06a80c303e60b4447a4b63879e2d8a69cc8b5085d188631186209a6f2d3446b4d35896234ce2ee8c6c984f151c2a18c269a63149c29a858516d934be2ee86249a5b00b401884c89a5714443304cdb83f6336a694c36f0cc131c66178c711635349e1ec84b09a4b11e40d985749a4711e42b94d2187960f3c4774d1f8a8e258c31b84ba9a3b)) (q (ReplayFast.packedGroup 6 0x146c43087bd06de198420582f51071102e1f3840a907b191441e86d91159229617a87e4907b191c36c88a5107a0cfc19787eb0fca22d631982f4916318cc6ba48a98b0e1d2219fc8b10a5a22a436c87dd0c8e229419f88351162144424b884303621e9c0658a38915322c432286470db2229433188a907da22d41f48c2f0a1215dc58d48b5865e22c436c8d309163191432386d9114a041c25488b1116a0fb465480bb0c7e23f443083d908a2222c330820906da1fea45ac6450c8e1b6445284a9020e22c41f683d908a2222c10486470db2229465480bb065e1f6447e81d90fbd22c6454884510720f9c08148a9915222b619787f091530cbc22e87e4914b1fb4450c32f108122763228d36911718d465480bb061d21ee0698a3c8fd31fa444a486b8d16236a42ac0d3061d028603b89691295013e050804e907b33a4549441187921042411c5870edd201e322863f1a6d1fa657788bc8db3080c36c47c98d061f4a3d3c83f0a721ef23b8c8bf0a721f5237ac571086a15ca36cc6350615166636480fa8b0714e43bb446d8a72149c29a8ce688d3204c5a788da88bb161c2678a4112b10bd61e6870e80ef01dc17a88b11b32191436c42f580ee18fc4a888b50f4e1a046e1867f10d60e0447f88a480ef01dc45888ad0de907661b6866080ff004c489407780ee208c6e486f480ef254c325807703b20e0403f852d08da0bd203fc07708d21fa442a895310d60bd403f866106de0db43e48807059a0eec0c981ab034611742c1407f8bba01fc2cc446b8362275222ec4e70f4d01fe23481d912a621ac17a807f0ee2117433f88b5071220f423588a90b2218040fd85a10c4e088c16b86dd16651fa60ec838112a6343c435446983b201dc4a9886b0b3211a433f88b48b3307641c0895305ea192c236c61b1b861a42234c387107a11a442a446b8dea16dc2cc44699b7a2284236846b152222d417a888b18e636920ecc07712a621ac17a81d90f9214e4470880706fe0ecc1da82d70586064c23487a7033606c4452858309c2222c43d877108ba19842ee859116c616ce0fd8c9288d320f419686f483b30ed40c981a303561e9c45284e30a5a160a03bc95310d60bd444e807703b22384403836d06fe215453087c883b30e0464082f510f61dc422e838707120e2c42a836d06de201c3e482cd01b20eec1868313034e076417f820711e901de44e895310d61bd403b83811b8622d41c4838b107a0cb43d380d305ea21ec3b8845d08cf29d44df863b03b2129400f8c93026f0b5c5ed407780ee228444e813710aa20f423380d30fd1119e17a846d08d620f454888b512a621ac1d9830d0b6618e4337861f0b1d01de44e813710aa254c43582f500ee119c47088070dea0ecc15c8cd51b65119e4f1895310d60bd41d983b505ae0b0c1e480d30f4e031c06d86f510f61dc4234845d08ce0f34445804d081a13ac452819f0d721a8434b8a9d194d278e244813710aa12942d9c95310d60bd443d877108ba11ac236830d06260ecc1da883d0c72076417f801f05ae0b0c548869b0d422e1445a4077913a04dc42a838100ee311c2d940818bfa173a03bc13710aa0e0406c87c901a611ac23680770101108e0d98bec80ef02ec1c0842312a621ac03b835d1a960eec0c98d77114a278c2998c089aef0e2c3b8845d0a8e06cc5e78b330d9231da6a5c38106ba0bd416689e3100d04de4a9886b11e60bec47e801b0176036406381370702343e1c38c819b8622d209bc7c907660ed40c98137114a14cc0b4867f025622d432a8352826f0bd416182d710f61dc422e819f0d7233b436786970cb204dc0eb834e974b11f45d24b098d461c1a4a9c9531079293e48f84ca92a70c9c37a49518c8622846cf883c8fd3367c3d346d991521bd4234846d1b463202107c0070db2083a37ac07f0fd1166603f87e9045a293a215c381136d10a61e8858e84df0f242cc40818cf222d203fc83d04de21ac03f83290f4d01fe137886b0d0222d403f831f104501fe17a807f1162020442a863f16f209bc435887b0ee21174214842b08462d244e28ce7100e1a344528b7b0dea144429c8951113a123453980d31aa62b8c35046f58406371c2c8408184de21ac040842b072e0d941ae86f51a1d09fe2ee827e8deb09bc435839706ca1bd2137cd9b085610a421183811b8622d41c38d4b12a609bc1ae4a799aee0c4a4a9c42b0852108c1c38d4b05ea0b4c43d877108ba0da41b7836d1046339c40381fd07760c4c48581a71af11ba637482268b671bd4403407f907a37344a9807f14f21e9c234846b185e22742b28da1104619ec0698429186a222c26d8b1a80ff366445083311b42208c11b807708ce01fc6dc888b04062c2402785b29b9718dc5b04db99b9a151c19887a705ea373c4a9407f9b9a372c6d088230662295c2a387a70aca14446dc823705ea01fc03b85dd0d0e21ac0e78dcf1116139469480369b9f06c46354dcd8d0a22926e5c3310f4e1a14343867b114a21ac45a81b11235371e2ee8b3a9b8711ac236867894f311a423584df14f136e621184290856339c17a86850d0e22944358db18356276a6d6c54712453686192883c9b372bec17a48ad865e20f217ac2f50d0622b26a8c4890a8e299e1ef84ba8eeb327c35c42f58eea3544456846708da18bc345867d116a21ac15c82f51602) (q (ReplayFast.packedGroup 6 0xed41dd838105a62efe528840b08d12c7e0d589fa959f248c45f4a598a721a444c486610ac624744d74a07965a21824a4c0af05fa036c5df46d98c9a1f5406c88fd10c20db4334cb37102519361bf836f102627144304635818e33b230ac2331312020a119c233073a0c72224c07702d1104e02187db105a360c563866916190cae58f88de809b010c6c6883080871854320804306561ebc422832d0c2a190402183070c6a36cc3f840438c9a19fc567864d00861a0441a4043959e18543268a590db21f7433e884706561e6c0268839108618545b1832b0f36296432186410c6a11dc209883f079a108c021441389a60e6c3de81ab061a25244f7404d89ba0f9c02685b7140e16142098449164e156c2614acf8c9a1a04567832d0c9a38141d083811c062b3c36c87e10fce1f8c3a987ef0fbe37ec70087ea9c0b2b3c70180ff0db20cb411887269c072b3c30a86430db20cb43f64e018c6218d418680db018e0ecc1da8ced0615298e0568cec80870fdc1fe83e514c6010a6ffc53b00ba05ba6fec98f0ea137ee5608cd09bf314d46fbc585085d37d6263853f1be712b428885709bdf25a43a246e9804e1ba2458c1c10251193630a863f11611856195864d0f6618546f6c3291091376e6ed88129bbb156c33c4ddb81421f52326c6870c2b185432688489bab134c1cd4acf86562b3a6e4c1c10105370e038800a9757370c406464d865618543d9832d0c2a2eaa242c2d11a8d0bbe17781c109090dae1b5864c9b8717bc2174ced833e33b26cfc0490105185633d86149a67157c33c46158c2a22a44258645108934364258647108118561958615065e33de19687b297230ecc5c8823e8c2b18545d5c7f5060e18d44c9830a947b21cc2c3893c91170fa44f246158d0a1852326ca311315185619583310f6a191c3d586450f5e1e7c3ca864d0c9e1a0c3d882d30c2a1ea453b8a250b2a00cc1e483cd19ee1e8a43dc0c71aa5185619583310f2a1a0c3d882d30f6a191c3d587ad14ee222c1dd85391a1916ce4b48750867f17d429d866086570cac43d85b3067e19fc30a4a298b8624aa43dc5b30cfe21ea4e7c5ef1a9121ee19f88b08c2b273c46f45b39b8634cc32085b30c2a20f619388448c2b2eac2d9cd330c8216cc41188cc8b6734cc3208a29107a21ec30a85b3070228a447f886c8c2b28a443d883e8b6718d453a8ddb0cfa28a443688bd0c2a215c0d88a290eee21f444d86310c6a0c341dd80cf05ae0b0c0b885b3061518560d88d331452376c33e88bd0eee226c6e18643067e0d2451e80cb0f960dbc4b68a99027e18546cf83bb05ae0b0c1da8c6b030226e230ac8b7045a338c6e485850c2a19842c381330bea09b26e3c52b0a762c9a486c2e9121934ce1958a2910f622fa486c5f5121928a66ed868114512eae45483271b850ffe25683ff096128a66ed8a29175628a46ee86410c8621bc438876710ca18d418680bb019e032c05f87c10a7225ac18584b1099e07ec1e488670d4611dc3838dd49453376c33e8ddd0c82370c11b833f1a6628a446688d50362371c4498a3d13de0eec05d80cf017e14446f684b09b8f190431a84cf061a02ec065896b0fa128a631a8def061a02ec06587cf061614e451483c90412163c6e3880c9be314d42174ded879237b41da4def836218d422e830d077602ec06780cb017e0ed418581b11bde144429c85750fa611dc3e24def9b8608dc19f84b1079237b43e982090b1e371c4084ded853606c45aa8abb0c860b5c6f681810d7a1cc4365855501f613e408a89ef122537b62b986230b1d37ae09f842e9bd324745474de787420c726f2c3d7085d34ce6ee86431186231c0d88643147a02ec06587cd0a722754699880a9bc717d46f0c5ef0b1e377e21783c91381377619588771bb6369419588d1036228f44ea88130656125c05d80cb0faa1dc4699c37f145234cc3304ddb867e0cac46f88b1139d14de26785369bb319846ebc5350a4e34e26eac3e507ed374e2c289ce9ba312042b744d589aa26aa6e6c8c50b0e1d126e4c7cb1a1f14ec2958d0e9b870cac36c87f50c8236f63f88db98b0e1c9a6d9cd9306152f5e43a85ed17ad369633e88da9b4722e429987ca9b43234c29987d69b3f21ec4464d9b82fa04526ccc8f50ffd35e605d81109aef0e041da4d4b8536324a530c67b14c134c633d88c09a1f16140994ca78bba329a674c535168933560d88114994f17cc2c88c818412080c3ec4c418e6a1552617c9690e912c6e2ba84f90aa90cae33d832a952725a43934a618d0a234a195c33f14460caa52dca49076925461bf85390cc212a42fa83d886570cfc4a8832b1095239e4b4873280ef01dc47349e380ee31024b4c07712d1060e03b818285e701dc17942e180ee0b82217c077085d0e9603b83a485c701dc171418580ee06124c5c07713150e6603b8398810701dc041495380ee25a40054951867e21e43fb833f0d0a1a0c4698b2111b923d603b8969127922d62f78d389163161c39948ad94f6002a452ca5b19c1201e2cb83c90955136e06989e0867f0cfc403440b8a4e14d46a4433f88160cfc323884109a220fc26d88b5107120f643d88ba8b6b2a2c430440b865e0cfc36c86470c661fb426884db114a1faa19fc685067e20f441f88430c8a211436c87dd0b6a191c420863f0c661a0c4588a8b0a22) (ReplayFast.packedGroup 6 0x166c0838e2114da0fb426e886f0a8e38e45e783e30dfe1c1c54086cd0de619444b18d6902fa0e445ca80f89c432d3443888790b36041c30683ed09ba21bc2a38e39179e0f8c0b987070d9a31dc07c80b515d5183657788668b072d342c1882911a6228c440877f0fde183445c8bfb1c421f3c6628e3f1c8b39041dd83b51c870b445994e41832e069c3504e3f9aa629e2662c2ff1989388646987ef17f61dfc4518107028a388442d82fb0caa0e1c4d08171076602540db4e218e0a1fba703c03f14491c161b78e208c1b234c41487ef1c0e20a43f78bfb092e1dfc451864b0b36041c38284ef11860fb430683bb076a0b441c58b3315e21b2469d8a428c1b05145fd877f1102228c2cd81070c1a06dc04282d101120ecc1c0838710b61e041b7898b06ba203412581fd04f51c160a288290fde1dfc44088a3020e12cc26e88910e0a27ec4d08e3d901a21ec42d470597f618340db82d1007e025c5ef824507f6089c1f287050dbd18365fd838b02ee2e1457d8673132a1944186830b0c1a031c6a9873e98b7203443dc9690edd160e5a6859b020e160c1f684dd09ce21ec3ad881d104220c43ed8827104a151c2448e39179e0f8c37f87070d9a27e4540819f03662fec5784a818ae21bd4289871c93f319444b1838b18b618f243dc58309ce13741f68b4d0b36041c43d89f90fae28ac46049f99b2a38045fd895b116e226c3bb87cb0a8e06ac1dd89db0dea15cc16889f892b73654515895b0f9921ee2c184e710f61e3c44488b30f221fdc4608e3d0776276c1da82d1057e0b1446e881505de262c43188f311fa0e145404e3d918222cc444878f07da041c0cf81b31c762054473886311e62ec454088fc9c77271416281fd12160ecc18982fd05fe26e406d8693054a1a9c022823e90f7139c43d87eb1c320dbc00a8dbe90f72d346ca84dd07da166c083887b0fda256e2a38e39179e0f8c4ad8d3a9b2b0e2c6184d3b98ee03e405a830c90f713745c883ed0b362fec69d887b07760ed44d082d1071621645788e3890f72e440cf81b315e238e444f887f10b21a84479887b11f934ee5a68bfb09ba2e441f6859b1c760eec1da82d107020e2c5788d3b1c72365271dcbfb17220fb40cf81b315e238e46f78d949c73151c62f4d9590fe3652578c46115e1365644f880b0d4207f46ca890a9c6f1e444318953102938d642b8dbf9796202269dc4dd1bde151c5e780f1063a00bc4a94c25878a347c43f4b91804a00a4521877a969f151c4b18d1f13ce15bc328865307c610cc6124a1d8ca21c322c1c583169e287441887db0f7606ac4fa82c50ff20ed41b68387103128765a78583169a28747188e350f1e222445987f70fae218c47988fd11f22ec469d4a1d820e0db401c8b910fee28743eb4b9197221f9c3f187530fb21edc0d583bb076a0b2c599820914f329e41854b919af60b140fe890b07760c4c17e82ff03561f143e1874f1b7e037a01cc64b092e28ac27787c50fae1edc3e1874f0f8e1ee407f82c503fa242c4fd83b317220bf417f81b3166600e434d4d3b93ea0e1469d4e359c32134c71981ab134213fa719c7cd165a1efa718ca2b0fae1edc3e1874f0f8e385c3df4b4f8b062d345a787db0f7638c458f87f89c63192c71888251bf23872718c81f035620c4410881d0eb6146c69285710a96277e714851b13be275c06280d71c5f07d434d4e298d422ccc15f83b8969f38a43fb87d7145606ac46089fb13b637e440a8b4f11b938a63258e291c5e37e43308ca70d2137e62938df89af71ee43ab8801100a06ac6408d7a9c5f226c43e87770fd61f2c716c1ab040635ea715c5111c3938a651587c515de1eda70cce190fd52f2e4b487468b0729b42c1837f06de389c5e588309c4f383c71387f69c1f383c63ece1909a6388c4e282c503fa21446df8c7c9c47202c59687fc8b0729b42c188310fee3884460458394da160c7118819104a134c59688269c47160c5368e231c4f1fac3ef84d31c4b2cb43f64e238b0629b470c8e218a722f3270cc89b10fa1ddc42b82fb0caa0e1c4d088f311fa0d4c1d9820114c5160e5368b4d0c96262470c882509a614e42b186610d2217b42f88583165538665a6864b1312387c00a8e189c3f1fac26985390ac6198434885ed0be22db42c1c13f143500560a28bfb058a07f448583bb07660c4c31c8193033e06cc1c080bb17020d741258a2f04f60144222801502de160c6314e1d8cc217cc3484e1b81c61d1a70cc9890242049408f82331a1e14e40b486610d2204fc2f6861b1359343e49f88091a1e28c270bc2fb0caa0e1c4d0863591e623f41d982010c6938461bf836f04e620c43fb8e0f902a2714431427384e62f2e3ed8bcb103109ce70787df0fb20bec32a838711e60d4413983b29c1f383c5fd8c7d0caa0e1c4d088f3157a2dec47e8b810ce206cc0f987570ad2384263ec84f0ec6214c3fe82c513f6242c1d981b318f9385657788989c2706cc2b4820103e638466c486b89c1f080406d83129c1b251c47e893a9893240c17d8c4894db161c4a3872315de1c9a4ebc3cd14da275a705c19f0ae138261b48a06969b0cc45a64b0f891203645874e078f9e381606c8b3c9c071f2c58f88089b5b223c6d687c49c031fb43f58dad0f6d37ee04280829b6719842ee862a9b1b2cb457e88c68c9b19344174ced9026))))) (q (q (q (ReplayFast.packedGroup 6 0xed446082d1057e134c27386a1119622642a4817d1949121601c88311c1e1e3c45987f70b06236472e88151112192c72984ef118235141c08dc510c623f447983850706031c6a984850d4137161bf8791131625b452981c100b604fc090816f0a7634e26a2c78f1166397440a8791111237144c5886311fa23cc5d883b5018e354c0cf8d449b8b0fb4459878f020e021417788dd05a62b140cf8203144a323c2ca80130442371272ec2c5138a2af40fe89fb0482067c0d982211371383e01c88310fee134c26e8e1511812fe67258234824f192c0838127092e139c29c8e511c1d049e32584ef1c920fb472783871c4621643b1885706fe38ac39140398072160c0938e5d0fe21f9c3f187530f6e1fb470081ab0a8e139c3f28b4d19ca36541da88e30dea181c5fc4e5d824e00e42c181071cba125c2738e2d0a8e398c1ad838b0712399c40e88211056207c3dd8ce507be2d340d5860714661a94734c6f50e25399e2a38e6306b60e2c0838e67035633144fa8b5505a22ccc5fa86c9078a03e42604e678a8e398c08387d10f861f141ef820109750d6e2a38c2512c6347c33986510ca611841ad893b03561f44732c3df0f8938b6413877b113e21fc71687cc9c8738fc7214e6199720e2c72f85471cc6398472d4e63804a00a42604e619cc20b140fe890b13ea0c4c12382fd05fe1f0c69e4e618a8e20043dc8803100a2d345fa4e5f8f9a2c7c4054e5d8c9613bc1f68e570a8e396441287cb11361ddc43e81ab077636541688bf49cb3380c72b8e31172238e472c895b105539662a38bcf06da39341c0898f0469393623083c50912151c4d489630ce61944329860b1c9a24ea701ce031cae151c5c88e39179e118472c8e5b8ff22c7c3dd4e5994561f4439087b89caf209c3e68a2b116d049e01c864b0b06041c09384e71ca639543f887db0fce1d4c3f287ed0fb20f7c2a387210981395627384970c9628bc7074e538a7239461bf8e1c9c1f388c7078611103128be29c80e306de19842ee86910c3617cc65e85ed1ca20e044b6835d027e092c6a68a2f165539461b78c2502c2151c4b18d1f0ce61944329893b032637ac0b4493b88c20ee437a862d057e0f7c38541278072049c49d8e259c4a1f7a49dc64b09de0fb42c181071c9e0e041c3831d03d624ea727cc251c26151c59689630ce62174429876310ae18dc32886530c02182c5e7862d1c9b067c0d98d1c9c27209c3bd889f116e231442c865511e62dec4d088fd0ce2344c7094e498c22206442e8853121221643b188570e422f3a093c0390c9613bc1f68583020e049c4b48e110702391c3f887db0fce1d4c3f587ed0fb2151c24487210979391e6cf80149c230dbc7254d9f972230940b089631a3e151c24486510ca611845e7835b0c5a067c0d98bfb1a3b315435e8b970d9631da00ac36f002a2092093c1270e4d1c866ca8d3b0d961b246e0872098cb0b2c1dd47219b2a19cc1da860b03661af2316c3b90dea15cc1688b2e84e700ac6cf4161957a202a093c5830072192c2778121024a049c0b0827286b70b4c632416186de26244bc864b02c225b4529813f06b6177454782d30c4e1804526435b8cc214ec348872105de020a0b0c36f131225e41c08def06b60584224c8bb127e26a417788bc82c3151c0b0435b86de0d6c13281690a5614ec670416186de0fac1b181610bde162a0b0c36f0c96198428881610d22279c2b7828f079211bc316840e84e700e41b7864b020e11244b6835d027e09cc68e875b104a209c39185110cc21a442ea85f1165534761b78d1d002b00544044d1d87120e2c1b7835d049605145c8875918fb07f416289fb121628bc189827b036618e406d84451702318a391cba70716151c4f98bcf0ae231dc0d986c9166511261c08273957a1d6201cc1250242160c26e83e909a600e43ed87eb14561edc70884491c9209ca224c7270073160c26e83e909a61c8c2248e3118fa0db468e81ab13f6202401c87f89a3b137426987bb00721f2a63ece4b070232e41308e4706c5112639181250242160c26e83e909a6392463e827384e611240f5831c8893079c2248d1d0751112615982ad051a174c265899d089139261b78e491c970c740f4835c9c930dbc4c48009073a020c2c4844900ee04fc0b7805d085d38c672488f9070e206471888569c931eec71887ca9c8f26742654e278f761f2c57787c48e47137426987229c4314ac0b4427389ba134c1398e27104931f6708837f18fa2092391c9470e8e2bbc3914235863a0d7415882349c0f27ec40a4d238a8e2f3a65cc3b3076a0b140d587b88b070c8c19685828de7161c4a34583820e160c40d886910ca1d9c43c87e110e21bcc3e08cc51c7e28ac43684d309ce21bc4338547169a2fd40cc8cd90dea15cc38686511822258c0be84c107de267a5faccc51c7e29b46b486a0969b06a46914a6d998a18e431b830d17ea12f43638c768de7160c43888790fc2206c3b3886510d2041c0a286f310da134c273886f10ce151c53685710dea15cc23c8201097a2d345bd870510992d3669d86c70d961c4435e8d690ca6148a100c63b09220c34185820103e6037a536c5470ece21944348a6d169a05cc65c8b84969b29940358d69036a18e431b86d7061a0c2c25e80ab1aa529b604a8e068de72d342c1887110f21f8440d886510d2) (ReplayFast.packedGroup 6 0x202c6f78858845f0c8c24b88270fda00e4094822f055b2bbc447422f80660c8c4138273045e0c7410d8da8845f0e041ce8e1280fb0c8c01c80ff00fa08bc144c7bb047f28dc491422f807203fc03e822f13ca0f746bf823e845f00e42cd888b064603fc26483dd18ce20b4117842b047f273418e422f8252012420482730806251c117831d055a0adc31785f10cb619742f98c08839b268440c40a58a862f1a03ec0ff064601f450980a5073e0c741ed821b07ba168a091c36d17f10296191823f024603fc01c84c907ba28ac50987b718ce1f4c1448129032607344fd80a5013e1ee41b68dac851328ac2cd80ff007213241f483dd152a3402091c59b01fe00e426483e907ba07bc68081290326048a11fc0ff0b3600e4144823f07b5284e24b8e3087b700e44f24289864600e407f859b09920fa4204812903260734052809f0e3e125c51587b71c6227ec3dc826106da29ba11fc3e9081204a40c384c682471c7c0f18c7e80fb00e46528ced0072048c07f8d7f0b3603fc03e8dab0639059e16281fd047d048e01c859b11160f6c09180ff064613241398d0108061c7c117831d055a0adc5098c81133a1584284816702d20a243178c671b090f6e01c859b111603fc24b8129032606ec263853f0ac210941ed841508de15ca6d6c5f3052535fe0c884c69a0303fc01c84c904e6100c38f822f063a0e0415682b7073a23cc3ef8abd18ce1ff442f85f30c5d33b61ee89e4994b00e42cd888b194a10244f24ca5807203fc094819303760704264803101061c7c1178c7f9aee0c725f8c9a110c129962a384bc80730cb401c4a638d2e1b6c11141738ca2347460281730a322a045f8857294b3181c608498d8712026462a898d125528b617d830d0616006c17d83870caa0d4c4d08a63076524862888920943f06ec6e448b79a46231236cc66f1a26181c57245838cca1682276c82b14561f4226fc3690fbd047e2b483b480730c8c2c18039023e21dc43c887110e6137c27684e910de219c6a8886c823f00e408f833111a10bbe4828860823f00e42c1811f105e20c441584df09da13a4413881f1aa22092176c48914cd047e01c8583023e237c46c84df09da13a4465889911821a0c46e8477079a28b208fc0390b06047c3fa84df09da1a0c6bf411f8072160c08f82ed12821b6445b84df09d20bbc45d888d18e6340245bc1ab117e134c4648b1f140e204c1b68cec8db31f5427487ca85db0bb426f84ed1b5a22dc36c493591fa218245bc547124635443e846d994561f32176ca2b0fa9047e01c82ed023e0bbc503894106620dbc52c84ee85df232427488b6823f0bb401c86d909da24d43268a070b0613b41778813157a0e0408f848485df1e344c582ef0d211b6624b833109dd0bb601c858309be134c45f86d9143e21841c3865509ba0fa407f82ed0ce1287e26f80ff143e204c24283811579287e26f80a0942f35a42b8856f170a025c53246d7810a262a306c6c91a7506d66578246824f0f141e3887f0a8e12ea07ec6c71a7500e62c181070072206c434876710f221c443980fd0f82049c4378547161e21b4273886707be33945a684c10976182c31b849112c605f435e86cb01f1049e3e0887109a628ac43640fd807221c443c87e11036160c439876710ca21a408380fd10de151c08d886d09ce038c29c886707be33942608a330976285c303860b0c6e12c44b183c902fa31fc1fb411b90e221e42a381450fc212245e780f10236049c3ff81b5109a08d632a82fb0c7906d61bf87e112d208d41c082031b69049e43885130a321d9c432886903fa305c2ca870d07a6127c59c411b93e615c42b78c0518ee025c36486d7036903f63f0881b09a61374306886c807300e441488d3114622043bf87ef1ce21fbc3bf88a3020e05147298e6d1c7900e601c80ff01e2160c08d80fd10621e3c44488b30fee236446587d7145633144fa88c105a20afc27388991c7e0f7c3508549098103f608d803901fe03c42c180fd0fe21fb4700854709ce32943f240fd807203fc0788583024e160c01c80ff0236287c07e802d01e2041c7078e571c62151c1b689791cc6020c0428e029c1f125c2738e671c59380e72b854709822f3c1e284610f9636545fa4a1f820e380c24b84e71cc1046e2c1811b10621e3c45987f711b23974224c81511ce287a08dc03901fa03fc078864b02361fb4712854706de2f3c70f411b807203fc07885830236049e41588270a8e13045e783df104a139c40f411b8072046c07e80ff005a03c4707812708922e443bb4127807203fc3258583145e049a224c64b0b06041c27783ed0892393c1c3885912122f3c42b444986fe041c4bc898b14621444295853b08920e046f78a530e4604ca224cdef0a8e2f3c2244e0f8c96160c0838e5509de0fb47078015172231f2707ce491c4531f60a2836f002a391c1c0838b07120d741258c7d1a46202a01cc583007220a446988a311021dfc3f78e0f1ce31f3c737ccc51c7e39165fd8e449c1f234c41487ef0efe228c08381451ca6383c42d4e6d858a2af40fe89fb17f60e2c1238e6b811e06da707c87b1c1e2032729c65505f626845d88171036e0e1c04a83b29c1f1fbc4698611157a216c6e2c3811a8b0dbc242ce11046900e62c1803910621e3c44488b30fee236424287d7035628ac6628e3f0776)) (q (ReplayFast.packedGroup 6 0xdbc68744858a8e254c015802f02520c740c983810dea02941dc8ac512c619cc3288bfe881312cc51785471cc6041c00a8e39133611846ca8bfb1a761b2c64c86bc82c320ac45d88b701e20584200c80f07ff25a452641618072058203ec049007201f43e887cd04aa0f6e61c8e2684ab125c2c2825509590596379882a80fb012401c8dcd00630dbc4c480ff00fa1324119803101060704094809d02ca0d6e4ce84c68093012443887ef0efe2204451810706b6216c1c88e6f1ca50d6e3f7835b07230c8c414435b8efe220445181071cde1f3c7368c5a8637331471f41e983de24a208cc827165a2062077c0ef0f950126191811910361f84024811f81762cf2024c1190fc20c8c40d804910da07a442689c50ffe2dec17d86550ece2194434859b0072041c08f886f0a8e30445b0860710ea17cc10087c111fa33141858bf501aa07cc0d486a319b239a2100c539167507a61a481190fc20c8c40d804910da1d9c43288690b3600e4083811f10de1c143e08547198a38fc37681e91ad2258c60883910c0e066466c835a83d3151c31b86510ca629b425e870d0a3a30120b9c43d0ded04660248323023205cc0f488251032038c1c388f90f7507a605d8e1901c623f427f87be82e7046402483230b3600e40b9882510322cb4413811f81fe047a0b9c119009200e40f480ff1c320e6c0b941e9823201242cd80391c320e6c08f81739c6606ac4d088530ec6213c1ff8858823f13241f484c7095a12bc28484010ac2061c094411980920c8c08f882502e6046407187bb07b6251a0b9c323023e1f6c02481e901fe0c6c19188270a8e209401c8173095a24843dd41e98646047c3ed8049104a00e41008a2f03d2396a100c4c90062131c25685090a6a002c2c48b2a823f012408f87eb0402046407187b70e4e0f6e0d581eb18fd0806024811f0fd61d4c3f187e70b3600e410087b707fe1fb407f83da87ff06ac2a383bb1b2a0ed42b986f511c626321edc4c900620fa41ff84c7095e0f5c284800b0b122db2100c049023e1fac01c896a83c702642b9411f8092047c08c859b03c602ec18981fd152a06ac1da838102460c3440283bb10021d5c17f8e4283c7041c0a280e310fa1d1c4b481e31011047e0248323020e047c07f831b02e603c471681270a8e398c26084bd08c218dc24784911822181c1008e3f03560d6e37a870c83c70b140fe890b048e0c4c17e82ff004634f20b9c36f06ba0c8c01c839b12fa005208fc11f00720584083817303c607a61b689790646166c01c8e2d024e151c73181e90245095623687ca83d3151c2cd8381073e0d6c4b189a91a3e19cc13986510ca624ec0c9812883c7397c3dc8cb90eae2014400854703560e2c12a8bf482e7166c6bd836d12f2048c1c0839f09920fa413989b70251047e024811e82c30b140fe89fb048e064c52e407d911613246a2803100f9047e1918039073603be5e5801480930c8c02480bb01de206c3f0811f173e213208fc7e1090a02ec49e8969166e1ffa077c32301de22bc443878b0fea20bc08f8e1710c1047e19180ef105e1fd402481190176166c08f84090fa9047e05d894b12d219a2077c049023202ec19184970072041c0778e311c1a047c40c8655070e2cb43388a37104d047e05d84970b3623f43ef822f07b6046c1c0831d0436078c0f4811f02c2297c42f416186fe17cc14881630cc1047e59b87fc82372b5431c8aea81df0c8c0248119017603bc3ed8a2b0f6e1c9c4b48e1102360e04338811f11d503be19180490232125c01c810701de05840b987bb047e395a0b0c32310421d6c08c80bb0072041c4a389690ff20b1470881610702209c6a88d9e82c32d64708838109920ee41ee819f03662b545d786370ca2168c5cb8c1e81df0c8c02480ef020e08bc0248119017600e4306874512d238441c081608c1b166c6a2838109921c7c4b4842b95aa046e31c8c81061d01260248877023603c407f8d2310dd046e02483230fc2206c215884d0caa271424288770fc2166c01c8107023621bc51b81450ece21944348b610cda285c30385190a261c2439b85eb14ad10ae02483231036166c2158d45090b28ac3e0442b8646206c01c838108561f0406c851b161e128c437844f8c6e2b52215c7690b3600e403e888b10ce3544437440988062cdc0918812880706ac6bb439d85f618d41da42ad8caa2b5203ec39f073a020c13988b0809301f42a38489089e01f42a38323092e041c0248173159e1f520b9c5470966125c2cd8e3912460f7c72c87b6809301f4191859b007205cc3fa864d165a2184242878d073e0e7404181c1025201246a88896845f38e42308547179e398c2598127091239341c583890e4608bc28c8513144a32bc68e8a59125505ce03e8323165a151c5e78e391cc6166c08381730fb620646e28e4c82e738e41ef8461165a151c5e78e630966049c244859b0072041c39082ad0fca1f643ef837f090a26244bc838104e6258c4d486730252182c0c981730ae602641dc42ad820e38e42308547179e398c01c8e4d070208bc1568129056f064c1dd42ad8066289a117c38b05a21834599407d8646125c2cd807d0fda2324413822f01e20ab41918e5707b6209c3bd810707da37bc63e422f8646125c3f683db1cae0dbc4c482b7045d0f6e709838710b10ade0c989fb1342) (ReplayFast.packedGroup 6 0x1fec30ac98f0e91037e00a8841107e1f74090861501c20df406f862d108a0f9c53e8745907620dc3af86710ce619443298319178207bc1e88c030e261c2c26e8ac48c5b0fb40708015107620dc3af862d0c191cde2c8859507a21c8e5f985ea8c5b150c1be883b106e1d7c18c81ef0b2216542ee83d10cc2371c34885c30c362e1c38987090b461cdc11085eb09ba313a06fc37d002a20fc41c80e101bd185600a87dd107620dc3af8817145a2af420488328c1b19c433986370ca2194c30586010c5a067c30a44e98c1a1f72090c0150242210a0ddc5271be1048600a8835002a1f7400a81210376134c27487bd03561d7c41b883b1082151c59688331cde15c440b851106d238744fd87fa837706ec277472185a2069c1dc41bb802a06ec41a471f81b22804251848d1aa506ee00a81bb0fb913760cf8db68377048400a875f106e20ec41f87bd0356146c491854b0a8e210426e88391a4a277a090c0151086005441a812101c6134c27484970a721c7c712836f1c3e06ec09d81688e3f005409084e909a6038c29c8841165a20cc1b786611c3a1a442ee85f10bda1fec59381ff0e0b09bc4e046f393f60c2c18981b312911b363ef866995261f62326c015106918d658483e288570fb42cd80150856210230ac1b30d4a3154582856f08661282117c8171092210411788448c1b205c41f8aef1071048609084ef802a210a276c13f1c41121604b81b68243193c00a81211069078e04a81e2889f1ffc6068318855b07fc2ca4121855a166c00a8107024212cc2a384ef07da113c1c583890ebe20dc41d883f0912266c71c83e315e21bfc38381b30d9a1212227c121096613bc156801507da166c41f842b8966309471c896308c20f8c3288653169e1bfc28c871c881330bc3fd43db842a252a1cec3d30b290d0e1028044855b00544228015106a005409087dd0a8e041c156838b071221243af8837107620fc64c84890e462ccc3528b050d9227e44cd42ad820e09562a38e6312c6347c31b84bd1c9a20fa090c015024220e426e88408243048400a834306fa0952144c3871065095641f80df879a2f0200ac32d0646005406f883082371a0c46e40df802a1fdc43c811b01be1f5a08dc8d3116622243c781ab0776276c64c82bf058a237440a83b5063629243508511070a218c2f981d881bf005408d84970f1e037c1f6823f840605ce18583130b2a164417e82ff003a05ca06fc0150236051424b88890f1e041c44c820306160c4c5b182fd05fe037a0e0c2d31449046e00a811b1181058647e886312d22cdc40a411b865a005408d83231061046e00a887911a6046c3fb411f97622fda08dc8b311121e3c0838e1507da046c4fd8c99033e38ea08dca2b08921f5a00ac32d002904666e584bc81fb08242ca401586620052077c36d0ff101f64fd8810802b0c8c00a882910e21fbc3bf88811146041c73787cf1ca6216c62d88710fde1dfc4518e6c8093149c67440398cc229444c78535114900c60be84bc802b00540248a3c802b00540248d36802b00540248dbc802b0c8c01880ef002a02ec083811911fa0e744298763109e038c7378e32806303bc00a8049007200c407180fd00fa1eec4a381ab1aee363a03ec0e301fa01f42a38e63024e046c0d58b551cdd046e07189b280fb01f43e640fd8f06220c453882b1cde1f42018c0ef002a02ec024803101fa209404e87ca81fb395c2a38923167a1eea018c031023e1bca018c8bb116e29344b480f100620e0470840ef802a012401c84b301fe03bc07184c90e3e161c415807d0fa103be07f80150176012401c80ef04aa383407e82310702046c156881881fb070441540ef8966012401c80fd104a01f407740fd81fe012401c80fd09da0a24259803900fa0f6a07ec0ff002a02ec024803909921c7c4b48e11070200c461c842b103e113c5044031957a203a00ac323002a00c43f68547007203f44b587b7035637ca07ec01500621fb471287db0a8e1f8c3f380490fe200e408387eb1c0238e4244899b06de03c44c4823301fa1f941f182730dfe1c1c09486cd0326121207ec54713361d4c3f183cd129e031c06d859503f61a5c6ca80fc806300543ed80490fe21d4c3f187e7145a1f7c01c80310f6e06ac1da838102c100561918015047e06ac47c83bb1b2a2fec1c382d110a61d8c427881906361a8211fc0150812005411f81190072041c1cd839d84aa2e440938d9517f632643068655070e2e041ce460d9722214c48488590d7a266c260c6cb1a7512164fc8a80847f00e41cd823e88131eec3df87c30e9e1f1c516423f802a08fc12ace19104908fe00a80ff007208fc40c8655070e2b5211fc015007203fc02481c112b231220e0c7831106229c70b885c802b0c8c0248015035600e40e084b30a8e15c47318923024e2d542888e6f12ed07060d5807d104e03fc11f8df5104901f60d583b5070201f40b0889f0ef621fc737416181fe0c742d584c8813b226c3bb887d1cdd01f63c18883114e39ba00ac0490072041c03e80150f761f4425982550f96389c1f6895a802b01f425985471cc6012401c810706de28bc0b08485002a10244cd87f901e20b143ae8615038204a41d9809d02de14443914485809212cc517816106de26240938547007209c44bc848501e22f3c687448586de25e41388989090a))) (q (q (ReplayFast.packedGroup 6 0x1c2a306c01505ea1e643068381070e1e741b4831906ba2fce0f287508c1b00543d6874b0f421e945768ad1085710ac3064bc18b0e1eba5cfc2f5170e0054580879891370df444d4b01864a1e6a445c95f0ea10d063528ae50e36374217ac015068221b43cf80d315060d04438886d002a2c0417a83810f3e17fc28d87c106de08244454b93854a16825c3c61b0d212d8e2fa8b4496bb17e43174b01802a0d043cf89bf10d90bd61a0801510e22c04436879f01a61d9c4328b5d061a26542b4820305e92d7600a85ff0f3d2d3e2538575022e024c39283f50902011c356871a96772a2c4264b0b879a219a17ac11105ea045a580c341002a1e7c4388b0110d92c261e98a9c9603034c3b3886514e60c3c31c863b05fa0bfc4ca89630e1e152c2b48a0b0222004c4d346eb953a1baa575cd61085d1826304870c806b00d408b4a9390b60e1c54940818412312a00bc0d311d6053c53a89bf0a22145c28f80170c720bf417f86610d3617740404adb96520eea56ac5db06b92b3e53a8d6d137d271e54989c71516216a549cb290769271e0a288e1138d29f62f78265051929be43d87ce94db14ac6b5408181021c3252eca530d062042529c33f12d2294c4b6813f19c129661e884a6945f146423a8574924331741dc888f0a962d7245bc51b02a5226e47c87928daf32f445b45cf98aa24ac64285ce8bff034c4754341802a0d043d688a311021dfc45c80d31516216c186831311d618ec4218b970e1e007c54e85ff16520ed41dd811701222cca2ffc7290f021dfc45181450a4213e44ca820916661b5c40644db8c6e19442ff4341802a0d044fc8d9509b61ea444d81b111fe28b41dd838910ae248451787cb01960c3408b82fd146f02440088c92945f08246df492183620c2c1898c9505fa0bfc0678b330d2e02440f186c71726045226dc0151456136c490879289b706c45058a75137e136c1dd823d05e9248600a87a5145a1e744908209144d248600a87a5145a1e74185831305fa0bfc06d869b1242289e2d98796924337044904a17953a0c2a17ac63b05fa0bfc17a870f07a61a5c35486c7008e01a45c98cae942707ec17c49f9878e0f0c43e870f0f410d06012877709b61d2a00ac0150682212a473c8e710292796281863c93bf065c37249cd8d2213be2f888b686830d0427749c798b61f3a494c2cd16010d0600a8341106913b61b68e1c873717bc1b68265138e0a34174806286830d0406f801512910d0606f8341073513064228847108231cc41c42558ee209521cdc929002a1304276839b0f7a06ac41d88370ebe0ed41dd838b07120a241b687fb05961b92276c015125213041cd84ed0f791b9635c86a1198e29e2276c1ab107620dc3af8cc5076a0eec516838b0712336406a8511095a387405d8c470ff503562ba8a49013229e435e86b70da61abc09c815302aa035421c827500b1130600a883b106e1d7c494810709a6139c4208839145a151c4198d9509820e2437284ed0ae214443308e1d0bba29143fd44ed802a24a4273883909a621042a3883710761d7c51688331b2a041c26083890dca064c0d584ed01c61ef2372c83b106e1d7c1b7836d0f7a1fec6628b4d0d721a8453c820703ee1a5a276c83710761d7c51688331b2a151c3488497107620dc3af861b09da06ac5a683bb0d6e1a843728cc114f113b63de87a709da32f46ad866089833654420854710761d7c5858673076618dc14e81e3097a1af426049b78bce11dc55649b39306165a4cdc54b1c1526360d983b9013215d24bec0db185525de0638c0692b71194231867289db0dbc276493b84221d22494c015107e037c4a48015106a20ec41b875f145624a43de893b0ff5252619b8816927728b46178832925320d441d88370ebe3654490838904120c2c18982fd05fe036c34b8c590d7124866ca83b3076a0af416586a10d72248428c856918aa19c2490c8eb01b63624484ca9d03ee0c2a06fc01501be210a45bc5ed085d22c640688a592be1dba06fc01501be20d244fc54719ad222e44f87fe8c9b02ec18644af86ba222c1b1412188a217da06fc0150fba005406f864d02420e6c40b87bd01ca06ac25783c913f61fec1bd8bc08e4710dc391464d802a1f7400a80df02420e6c3af8837107639bc3de40df81be193244fc98f1279037e00a80df0fb9223e6428c550cdd1da633986710ca63212274c0c715b5037e274876901bd222e0c581428ed300543b4833b102d1da641d88370ebe39ba3a2c8110e6f25a44a6471f8d0620b2379c37d06fe1fe2332c7f912d2251a274c0df002a20fc3de80150676205c274866518762bf436cc683108d199655e840889d3080c144883b106e1d7c61786f30ff5037e00a80df106906a628d80d90e3e128c36886a1091a06a409c8575011a054206fc0150fba037c00a81ab107e28ac40b88f907020a241b489fb0c5910ae2a18595079a0f44215866f15e61b64303873703660b2c1dc442b8ca219946b742559c3a204a117c24514fe011206fc015020e1f743de80df09662cb4419836f045e038418c82550702222a12ac83f165a20cc1b7854704aa1d12117c769020e005441f87dd045e10ac27440df802a1ef406f838105120dbc3b480e10632222e6b1835c8f8f021c6314769802a0a241b78381107e1f7441d88370ebe205c10186f30c5b) (ReplayFast.packedGroup 6 0x15c0f78381070e0e241c58819102e0d7c1ae812b121a1eec4c4889b0ff2001c0888117006600440fc82f91412129440f89130b1a02144d28083105a0b9415885b90491001e3048663075a125c17a805703de1c843ed8381070e206440b80150f321d6c410835f025624343dd889b0ff226740d880a5103a030406882f30a32126c0fc869b000e0c1450e863c85e71f6c1c083871032205c1ae83890362208440e875b17ee15c42ba882d05e6207c57c85c30b75226e1af8a51113524360d880cd0a3605444a280191811226e3ae813f1316243459547218cc60eb43048015173e0eb43318015092e0bd4304879900ae23fc3cc8721102e0cbc3ed4721870e20640d8872106da27ec3fc472183fe0e041c388190c1b1fe44c789468c13183447f83ad0cc60054304862d8e161e52304c3ad0cc60054306805703de226c18c87210f262f4c3048af70f3918261d68663002a015c0f7862d0c1a226c18c87210f262f4c05d865516f62af433787971c56074c5ac87a50f421d2c4c684a70946007c24686970d361ae41e8860895ef25a457b472181761e943d0874b128a06ac28d8721003e266c2518e29091a38ba5fac3250fb918b631683ad0cc600545804b8b82c614ac03b89e304c60a42316c8ff0c1b015c0f78663075a125c17a8015070e18343ce828903620c843ef8b8b0176033418c8bf50f7d18361d6866300ae18b41c081ef0c1a06c455d8c0706d2342418c80bb185e0c8441d811700223024288851b0cc21ef434885f11abe37aa617c1b115760e0402b8663075a1f9c08b80111812144428d86610f6e1a442f88d5f027e2db2604c1b117ee2d3a603c66300ae0e0430681ef06d20c6405d8b8b83622e2c08b460d875a00543064b8b847a0eea316c38718760ce419287dd06d20e040ff862c953f0a04190849880af198c1d6849700ad2a4e0128d569367085439347458e8a1f4a490c43719e100d606880348b33166408a48b1886e15d202bc05712420794215c3251085079602b8921085607941be83691525079602b842b124207940d183f3101a27ec45843f3819a1dfc4518e1d0a2235cc2518a0513e6122c1f988b18fde136e190884287e7068c08881a107e60e2c2cc8b3287e70ee433882bf173a2a7c2a841e580ae10ac49088b110861dfc45183210fde0fcc162861107020e2c1c4885b06ba092c0f28b7704fa09ec2ee84450cc2318c2888019094d079605d831903ca1dba1f9c77f1102228c3f782c5077206b40cd89b31716043426d83f30cdd2e2e12387ee936719c431b86510ca6091c08681b983722812458c0571086015c4068a6f10b60e1c02b8921101a29bc42d865506421fbc215877f0cde19c412d83b9035a066c1f9c247180604345ba425b8caa19c419087ef0efe0b4415f88b101762e745ba40579242015c215837d06d226cc28d81b104b623e41c3828907760b141f9425b83622aec12d83b4936706c44d087be80af015c215892111fe0e041c38c3b0dc70d741928d648cd3358c18c462d864a18b224cc7fb083730bc3de42818cd21eda112c2d7076d015e604842b0362248455d841b044a146428d851107120e2c1c3838103622d5458882cb058a1adc3578057022e09fc1404057870e0e040688057050312641ae866104961774140449985120fce19087de84ff0034631425186ba1984125827e844b106c2158c0903622aec63281b10ae219ac2a3857516aa35cc5b5838907162ccc35c86c90dba03ec4f0811501a2327c58882c512260fd457c83f3094209442cf863b044a078220dcc0908361444348861b085606c455d838907162d5424c86e3171602444d9811697172c4421546e391da0eea24cc42b09320b445c54499885606c420d8c0915760e2c1c48b5507761a946038b330d92146416986e30222045c62785730a8e165407d8499016a18f2371cb53083710ac0d88abb1812096e0d8857504b602641dd425b836215c42a3857516aa35cc5b5838907160e1c599806f0d721b2437180fb13c204541dd8c9f18b223b4627823b083610cc12d84a10c76078262cc1b113b62fda627c6a50e3623b4020848098931fd4612c3211091127e24f83d31226045a60fccbd085d26ce24f89b2981b0b145534c0991fe10aa603c5110ca238744008b04978311ac4164a1591fe20a2490cbc108560bd441481b112420ed41dd838710320dbc1b687bb0ff2033428d894502b20b3400c8b4e92430bd4414842b036202945e08821103a1d6c50a882d18ba28bc4908381070e0e2c40c835d04962fdc28886610bba26942e74bf7871606c462e85710aea35cc4f7854708fa2ccc36480fb022a0444007891292430ee416b8920942b0bd4414842b178206c430d8a150f76033428d8945022e004c5a74a1585ea20a42158bc10fb606c4576881f076a0e041c3881710320d744b6899d05e614442dd85ed0cc10bce3ae898905e616e42ba846f0b7617b450a45bb8b7632f45954bc188560bd441481b1046e2f043418d8307752fd64fd86f2978300545cfc237068d10ae17a842b002a1e544ebc7990e170c843cd442b802a0bd43cc842b07020e1c3ce860d86d20d740f687508857183400a87ad173e0bd43cc874b0f421e94385851b0f262f4c576842b17811c2e05d8b590e961e843d284a7094618dc33789d708560f442c88c030b8a)) (q (ReplayFast.packedGroup 6 0x1ee20bbc61b02ed052640785870eb1035e00385650c3600cc0a480d70f3a19543d2874b121b2de43388485876a0ecc04a890c81af186c01980d68293186c0a48033090916ce2d98792894b122452e445f88be1292536c0db1b1102e622f80b884ff008c13f40d5853603521a0cba7068129763198d42911f256c447443f878610fa529cb55150102e601180b88e47117c3914a2786de29721cdc427073509fe043827e93fb0dfc5c5463186de294a2c1c6310b050cfe1bf833e90a70dbc536461586da29f2176c64905d913160148af088a7114c1ec44858f2623845134177829200cc0bb41b7878616520bbc007090a1c944ad856507660ed416982d705861f8c0db8323170a05dc3ed86390ca2194c33985e1061625f430f81fb0d36163c1e8870c890b2bec3ca41498066035c196814881df0da407741a78bca10a20a4c95b07661c9416987e3064626cc6c1410195f61fd206bcafb0f2a0ecc1da82d70586065c26281008067001c2b28381070e0e241c58033029220cc41d875f0f7a14cc1b786150ff60b3406b4149834e12141c38148890b069c0198b9b07020e2c1c480070aca0cb43c9836f090a37f43cb44858f4a0b341dd84851551069e0198387000e15940d3879d10a61d8c3df87df0a660c8c40c8e6d0ffa0dfc1c387df070e0c8c5e688188d9314cc29885250f722944673466984ce251a0d3c007070200cc392838b0712069c2b286690f6e14cc1b786c9059a1f644c787268d931edc1b787e701ad19a616986f107762bdc51245e1818e111617f830c834f00cc1c58389000e15940d383231b061eec1dd853310421eec1b784851b65069e2b287990f4a1e4c3ca83690a660b4c06bc6610bba0eec242862a806700cc3cd80d7066e205c5f5875f106e20ec1c583890dc9035e3af883710760e1c41983810fba39bc40b84450ff627ec0d380d6888b0da430a40d790761d7c5998381070e20cc41b87dd1cde205c1b4835d1a1204ac169838b0712001c2b283bb01ae055c05d866881af122406b8b97088a128a019c0330d920cb42f046c981b20c3431c8b810e4a2fac36447258046009c3a982d304891b2606c831307160e2410187e30dc917865f5838b071213163a587a50f421b92019c12900650526196879c82530cb408040198912253c5cb814f00320162080c3210f3100ce1c380330f3a0c8c40c40d78d921aac06b403382020c8c6c18bd50702040419188210eb60e2c1c48b330dba1b2435583230fb61d6c40e80070aca0eec0c981490ff20db401980d7091220843ad881d13e62e5c28b8b57125500ce1af812b0fb620843ad881d0aca209c26c80ff17f2166c3908033025202ec0ab41498d921aac410875b103a052426280d781ae03140a68c770d36279c5218bdf07e20112262c48913e62e5c28b8c8512561784313414990421d6c40e882701fe0c7410d824114fe07c434d80c5091a05240ab410182021e62222c5110a2e19846428bd285cb1af43988bbb176e19b41728c850a3e1c940a884450c5504063ca838106d20d7468482d30f4a1d2c0a2838b0712001c2b28e4507761aac36e81a702021c843ca812b0f421d2c26284b30912062418e821b048229fc0f78045063202ec4f9894f172e145c1fa8c850c5113163d287a10e96055c05d8bf30631055e35e873117762edc33682e5190a147c0ab84a685cb122c28b850682031e943a5838b07121adc38a82d30702001c2b2859b0c02189c31485dd086e198423f85310a4a15f42bb83ed13fa10bc1f487ab098a04041724beb85ae2f560d383ba887f29e426d830c82af10fc0ab4bbb8c6e2eea5a3c1b90ce22e745a34bd38bba189a233c0d308cd277e06981a314160c344df801113bd1546245855097772e5c62a4b9f834603345dd811093bf0bf44ef4b99973a2e6449b4225835a08925cdc32d0e9506e6328865303712d1e33786710c0a2dd20dcc637037116e65e2862b044e16e41224af9968e0452200c40110b9106e20d87fa95ef008c7354a718c020b4c3138629086e2bcc5b08d13071602e45ef8a709423284418c4a7197ba303c3ba8b748837106c4194a6f8d0a001a50ec1a3019a0442504c5d30b15096e0cd825a93bf2a74649889b17d926ce1d983b505ae0b0c4ef498d8dba088a4abc7b71902312a200c4010fa124360bb81b69137066c5f5472197be2f52304c7370fa516ee1e1858e8b73008c08687250171043e5cd810e89b7007c54e44a585a634fc1238221017300ec02080b88937302c40840eb820e03aa1f9c2cd18990c160ff827c8293052425142f3878a167a172c42d14e1015e02b82b1842e342a02bc9b30fb1001e00380570fde198c1d6849705ea079626d882880af198c1d6849705ea001c414805703ca0dec55e880c84b706b435c41e580ae2af41d68663002a001c15887ad00ae08dc24b82f5105220340f283f303de1f3c537831910b60d143b7825b17160ee40c9803685630eb43318007092e0bd42158828814b07b41464057875a198c003849705ea20a41c3885b06d2015c00380a503fe2032052c3ad0cc60054003849705ea20a4421838710b60c943d683f314dd001e33183ad092e0bd400a80570c121e640d888ff070e001c40c836d06de0eec3fc87bb04ea03344ab40078c12198c1d6849705ea1c843ed80150f3206c4410875d0eb6) (q (ReplayFast.packedGroup 6 0x20640ab8860802f024c0198017016618fc003807f0466256c06980c101a21eec299866506de1d6c40e8225059a260c1dc819b07e61814350869b03f2164203fc0b307160e240ab807e82f308b418e4157806618fc0698b3f020e125c4fc8a7502ae119a03fc01701261eec3328179046e02cc049863f000e005c3dd853306de0e0440b835f0eb6208440e8389071600cc08382cd13060fcc31585f90c0220ac116831d01e2062403f8ce3103e2b6423d81f90ee905e605980930066192c0838ba28167024c0598043105e205c19780330166010c049882f0d0a20a40d88431002e024c019861b0cc60e0405980430c8a013441787bb102e20ac1b7835f0d0a2674414832f08262b4c40f40b3802e024c0198a6f105e1f5406980a1188e204a00bc0330346005c1da401982f202cc54940178066033400b863f175e068c55d8c5d07160064233830d02af18e45c04019812620841c583810066005c0d18abb18ba03341dd82d7059a1ae407786b106be04ac00c8156802f00cc0d183b505ca024c00b8043105e0cbc40b40178066068c1dd8a6f0f1622bc0198093105e221c0d18381059a204c1b6835f02560d74125801685cb00cc17289ec88632b143ed42e58066024c06681a307160e2455d8baf13b61f6c3f389de856f303c3fa42678d0a20a2049c6c901260adc13382e5046602ec2188499059a0c843fd82170631126617283b28863238434a42e586420a2215bc26701261b2431f8033000e0adc08384970f6e1f7c1be8533070e00dc119819301760ee418c82cd00ad099e0498033056e07465a581418fbe0c84419409381261b240a081d1046602ec190836904a3341c18c423380662cfc5d782328127024c15b8db8846700cc31f822512b6001c2b28b4683a3050404983690d9218fc0198007056e186c331838107160e24684835d04660c843b0883b0f7a20dc24c8533027609c44c186611a0e07446af8319136a02ec3a4858f140601fc0e9826707a620e40418ce3010a3054420423386d20d743f387530f6e1f742998d610cc20a042ee8d5f04e20b345b689b50862116418e80f100fe02ec068831902de07bc0c982510f8e045203fc1110226163c50181ad00fd050604983690d9218fc0198007056e041c24b81450346033450e8c5d15762ebc0788141044a0ee4166823305ca0c844bf87fa85cb1f643f686e30cc217bc1724233819a03dc44789f2828300cc36481a3070234240958141064220ec2ab803307020504190883b06d20d741258d0902560e2c0668baf0346045c55d8c5d091227cc5cb85110a2e19842ee823305ae0b3435c86b1003108ce41d8cb10b9d05061c08d0902560da41ae838b00661b2450e80f103462aec62e8093056e1f9c3ee823304620504259855782ae0eea172c6610bba17d45b6858f079a155c4c087e482831d543f3824b019a2ebc1b487ed091227cc2c28b970a22145c13686610bea17745b685cf028237ea049c6c90c7e001c15b809305ca0c841b48499108a1ef416686010a662f0a172c3690c36198c172451f86ba12e62ed81ed0b150b963db85330cc20a042ee82cd1669024e01980cd175e068c55d8c5d11e2024c4ad822506422114300851e812723c425c84b300661b2431f80cd175e068c08b8abb18ba001c2b283810716342409583211076211430081570c52024c1724157871618fc01980cd175e068c55d8c5d000e159416b815691e300cc50e80f1019a2ebc0d18abb18ba0da415b87dd0fce1fc43008bf90702089428fcaf30ce62e745dd44b98066287428f88f1064212e2486c51113e512e6422884118ea180425c867291e300cc50e82b70fda03dc478451f8066068c0668117157631741c0838b1a1204ac478890d05ae0b340a78153001a147c02c86af064220ec35b490d922e00ca478c6c90c7e00cc0668baf03462aec62e8369056e186c33187e70fda1fc44f986010a2219845cf85dd16c22cd416b8bba8de30df433046e38aee15f42634367842e0d9a364c6c910920adc19c87dc8d930c9415b85b986421fd222fcb190f6d0ade0198107075a08dc15b845f0c960d1222fc2b700660b4c22f8843164a0adc22f8007108616e43de837d10920e0437182888b7300cc3198b1888bf0adc3428848856f0adc31f832511390ade15b8afa8803290c08a80410076131215bc00700660b4c0838497070e100422f87bf0a660adc03344018802166c1c48381000e00cc16982370e4a1bc422f88f100760b4c3788b330dba0da41c4838b070215940198aaf07761b244c185b891e32fa439086dd1135117e6078032881306241188955063910061c3803308021d8c42e840906fa30f2200c369046e0e045fc80f106ba092c1c3803305a628743928409080207fc13ec5e704f9102616980330de20e241c580070aca180417986270c5229c421b845f18aa07bc4788b76806700cc021863f0812243441783318662205a486c409006618fc486833b10912436191840980661e6c02187990c7e0c943d940d786462122019c61b0066001c2b280d714fa10243af883b1066195448644098c3600cc06b8a7d0f7a23842044a7d81ae186c019883b0f360ecc16987dd14fa2522447c5170a3e223a53ec0d70c3600cc41b875f136510a613084ae82ef20743ad88270852153206bc0d7065a05da52ec36f06da) (ReplayFast.packedGroup 6 0x5c45f80330bab133429684a90d8616fe228866089ab01341be87d519d627b40494033809a232426a88d1140e013426a88d1012606c401983b4865707bc625425591fe2342019c093009a225c4648255105e13542a8866306560eb417a8033020e0e04424835f031205e446b8c730b7e2efc40945bf809a21241c08093020e095441784d50cc60cac1d682f504e2082462587c70fa9155e049804d16921f541bf8d67102515461b6836f102602043ea42e3802e08ca12ac033009a3092019c04d01262324331832b0fea00cc24b84d511a206c42a3855104aa20bc4c98c4b13421f543b8886106de27ec23442558126013426a88d10cc60cac0198497112e1fd402088c9075a382417188611b4e303412a42e3809a1fd426a88d1012606c44648e09112e198c19580330a8e154446d8041181a204c23485f3081616142a388970f1a235c2df8ce5109215cc2fc846f0c5e29441cf82e28aa3024c0268dcf112d1356026889711921a2446d8c731a6d1306258841395360f62019c04d006622fa026c093020e013426a8413009a024c342868309820cbc41c88470b0e22843ba876e89830cbc26044d589aa0ce402642678baa0d8a090c0170aae29ba026c683009a024c13385510d0a198c1d6871f0fb6010c17a84d113da1edc4b58121017624d238fc5510126099c026871f0fd613444bd89ed0f6d1c7e00b8b688aa31a0c2a846e3904a010c446455780861c7a2a8c093009a099c342855110c2155c36c87a30dc62d7c44846e389a21b8c4b580bb186a241441445578aae13444bd8951119e23e43e9495189a225ec37145518aa21e8c26881210dc6255441647a392a21e8a2a8c1070aae134469683250aa1155e4a888bd064a155a4a8c01705a62c9445c47e98aae20fa3d1c7e9105901361338093009a1e8c430488d8cc60bd441247a38d061a1436c8afd11fe1fba36ccb5f119d0706073837d06310136341804d0db21a140e087e5112a2b1c44841c18cc607043f9882d12aa2af4423853906de262440886610ac637a20e0c1c10fda1dd43f741c183821e8a3b4c54d0ed1070602081c08f47209c41487758a8e373a371c2d316520ee236cc685064a20e442088430362151c63586d8809b198c1d686e3009a29bc3ba46e38cc60c946868a6f107d099e049838704ce21821adc0cb166d099e083826706720d6c26a841389a20cbc0818ac107d10d6e133835b065e20e21adc38104ce0d6c083841314fe1b64327c0ed0e91104e1338683082610ae197884688271a14594832f1082210c2a38c6a86b7198c19c87a284cf041c215835b04ce1f9440f8043040629bc44684d10d0604844bf4267820e10ac1ad838109aa134433186830242099c3278412824334b429c895106de002c33081210951104e34284130dc625563418d8518961f4a209c6850fba1f64209836d131e0fa42d587c994820c72371c2d315b5193e2688d2d04e2193c29c836f00161984254868302431624090464f8412193c62587c88c9f082462589eb0f6d099e3ed82671339135633183ad09aa010c37144d5904a005c38f435b8702198c1928d09123e1a14327835a88570e04083866308560134537895509aa1f9440f888d1072080c53f897e89ab041c4ef8a0d09aa289c3428a7f10862c843ee44d594e206c453e854709aa1a0c63587f289ab13546e787c894fb1fb426a87cc94e329f426a8a7094ff18c43e34a7d8d0a1fba538c6850f9d283633187a3809a1e8a4efc7db133b1fe431886830f76303c416495592aa1f744fd81b10d0a210a4bfcc4b0f89099e13381b112fd2556083838104e210ac331804d0f461f1c4aa81b112fe08244fd8c4b0f6d25fe4fd87da92ab041c1c082710856198c02687a30f8e1a14478c7ef111f2ca44fd47c78a720dbc4b6866106ba06246af89b506391e8e5378663075a1dd641286e38d0a0bd2215c3250fba1a14341842b1642211a364c4b103de09ba332c453096116d602085b48b9f010c17a45b5834628322abc017108d15465618ca089ab080c62544998362210a218c0f1091e12f2209c4d118e1055e161889a820325a46a740938202024c03f89930fea055c4244101812621240498cf70201055e0498cf6820301fc049882f0086198c1d687b3002a08cc0ab80930201055e03f8093105e010c33183ad0f660054119807f012620bc3fa80430cc60eb43d980150aca22bc3c5888705a6055a198c2d117a9055e1c4838b1cde055c1dd422583ee23ba049c07f01260894198433b90122f2c3e542258086198c1d68224812701fc0498795065e1e6a049c7990c9e010c53787a90f4a1e843a580930a7239bc3c94093808629bc3d4823714ee1d9203fc07f01250b964f1866084671a2446d42258d0a00520bbcc730f45055e57b824681af00a401385a2816720bc049c0d70f6501fe19d8b008067005c46d8689000d005e019807f0126034c00b89ed0465005e04980170b6a00ca049c07f002e024c019881d10421d6c40c8655016618fc003856516f219c41128b4b0466055c0cd825b0d4a327c39a829f091215420abc0330126005c03f80b30c7e001c40c86550cde17f4112867116f22bcc41583b90c3e280c40f853f09aa05da059c093105e205c197809300fe00cc30d8d8301662c9441440b381261a14417407f802e024c1c58389070e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23b4373843f1041110e1908846856f0ce4019863f000e005c19082b6867300cc31f8007002e125c19c844282432e8454581208887041c090838716960ed40c980370a661a243e94339888600cc31f8007002e2e845ec8338888700cc31f8007002e110c327868906d220443f987d3058a14cc1d983db070217741ae824b0609193e22180330c7e001c00b81a30d1220444fd87f2888700cc31f8007002e09c4344878711561cdc3f987d317ba2fec0d180cd076a00d41c0838b1a121ae409586b1029e054c22180588c5f056c18c45d584260c622dcc13f02da05a402d81848b6b1f4c29981d88aaf25a43fd443f81b210fc33a455181b6081c18944d5865a20fa050c2d31321027605087a9013a11a6234883e813b028404e809315f6135229bc4330b1d135634488bc86731a243f9427d90560f9c41340a181420ce404940a181261a2404e80170142256c191882d04661e1c44289051cde2af43a2885e84ab280c13b8aec813b024c2b283ad07020e1c12a87a910ae20fc1918825013a368c3e5836f06ba092c26a8809041226444048cfd04f913564c48979131e24fc70d8a30813b095441f87a906462094196809d0fd511a619687ea84ab024c00b8255056d0ce600b82b78d12211a12ac017070e024c090809301420c8c00b825517421a2400b83810fa622143c388ab038a14cc1b7835d0e8a092c104830b0626178417e80bb01b61a6c0b78b3300a20b2c13d4255802e095434488850f0e22ac737823284ab0c8c00b8ba084670cb43f941218d12217a050c093002e1a243d84093806618fc33183ad002a001c3d4404d8fc60f0c6114033809a2124026803311a2024c0d88339092e09543b887d50cc60eb405089a110c2198434889af1aee3582050c04d11a2024c0d8836f17e100ce19c8497009a09543b887d500661384090882f0466198415b881301420cfc2f788611a92314c171c0bb11f90ade0268121105e1a2466488da846701341b7837f10c2204c4948232824300cc026833909c2048412ac04d0672024c15b82e3105e032c47e886109aa186c12a8537102611a42058a51070227b229bc255009a0adc171882f0126032c47e886104e227b41c0855084ab013415b82e3105e024c06588fd10c20db4409820904a9147e2b986f509010b8e02683390f1a198c1d6851f10260dec70e82e30815147e026809303460c844fd87f489ab013433183ad0d210ade02682330066013419c84e10a5a024c0a28107056e20bc065808111fa204c43081d90bde17d46a4845d81d2314a204c2d30b710f6e1b48660856f01340498321056d0ce602688bf002e236c344889d000d0cae10b83448243249c3ea404d8d0a0484049884311fe048434188470d0a210c41b875f1076013419c881701260a24195864f0f790cae1c4838b16220b5c3724121865e013602687dd01261a14090803307b61a0c026810719420f9c421832b158e211a026c12107b600cc34184e5009a117428f87f10fe60c940198093020e102426a8b1510c1147e049868500660f6c341812109ca01340838409064a155c26a8861158e1b6226acd2d09aa14e429b86610016174c4b485f689ab13542c581ed01d2314c25744d5885a176c257440987020e1c28f886087b7048404983db08121f7424b804d102e080c62587a716391026204809311fe135434288228813024c26a810707020e1c430804d08120d7a26ac68502421a0c1ed804d09aa16d43f787ed0fe226a43f945b5812623fc2abc093119e20a46648a57040620342ee8afd189621843e7853903b11356049810707020e1c430835f03122fe21edc3250fba22a43418033024213944bd8093064a1a14594832b158a211a195c04d0702147c14441218d0a0eb4195832502421b8a195c6830fd10b8e2c4800a84ab312c049404d8126041c1d6868504aa013419783390242197c3718ca90176205c49a836f01d10136195868305c6024c0268b5f10c10136049836d06de0f6c026895687b72f04077435b8c020fca171c2e306570cac1b48861070e23fc049432b875a1a14049810706fa072c1b482550fde197c18a8ca900cd095634280930656095440b884310822cb4430836d06de1fec04087bc84ab0ce412a432b865e09561958255102e0b8c3ee809303622fc41b6836f0ff60d6c3de42558d0a0da4430825510850cae049832505c60cac34183db0fda2cb4430836d06de255a1edc09307b606c41b68c81189627ec52e43db9b1a2182026c36d06de3204026881106b61f4a195c32505c6024c0d887db104e2cb443089fb01dd0b8e34280930fde20a41018add15fa312c430836f0f9d0a3616687f284ab2cb4420404d9896332452e4033812601341468861070e095402682e30066249405d83db105e24d4146c2e3092e135402683db105e00cc44b80930cc60eb42ea8557102638743b885b50cc601341d6809300660f6c26a82e30baa155c4098e1d081617bc348882f092e1dc413287f505d60cac1464557809a09c4049803309aa0b8c2ea88d1036221246bb855186ba07b42ed89b50f910b8e02683db105e010c33183ad117e0b8c17a44d5809a0f6c41784d50aae218226ac04d07b620bc2a8809287b70134612804d09aa18bc44b80930fea010446881b113a202ec18c81ef07b6091c16288128c5f013426a868911b6) (ReplayFast.packedGroup 6 0x1f601a80170032196c2ee88b30f1e125c083884b06421fdc2008193033606b40d883af006e27241a4807c803300d400b801906570cac41844638cc21444475432b81a6005c01a88b30f1e0c3447582fb0a2207ac43186610346118a00cc019064a0aba00cc035002e22cc1c0849f03620cac3eb80cd0a3622dc0958d0910c60e0c00c432b875a00d424f85650d2206c4157801711be0df465e83210cc21fdc2958d39065602ec4fd8b8c8657005c01a838106fa2b544318dd30655127e1578035002e272424c8c0f09370c843fb44998fae36843784407802e00d4459878f080d118e1b787d688bf0dbc204c8fd10c5101e0d881ea8803276c46e834b8be6381a195c385070606c401a8017111222cc3c783bb13c2045c04886a515262f845ca4019819a045c06681a3143a054c0ac808700310abe00b80351095085e04882c5122500d633f8017042e0ebc0d881ad033600d40698b290efe228c18688eb05f6144442d89b906de19f4467898305b5085e10b803515762d540f542818cae18f210bc67f11461dfc01a81eb81a6005c18683bb05f60a6c10c8a0f1415072e23e8574821318a4535857281a30cac18c407d85b626e201ac01700fa122401a88210eb6207433d882f0c8619fc41481b109b60eec14d8b190f7619f4416813708d628bc4dc86b90ff21bcc0688541192e195c2e1881d0eb6208419f8b2b0a5619842ee829f16ca163c5ca8a8681a30a6c26d8643091215c42b98a530a26195c31e834b0c4100d62448217006a034433f8b2913b60c8422f86d881a3122433e890116321f4a01ac2170702005c0f58643091212cc0a2837d0cfe19f426d8b91006a04dc0848bcf148614fc23183c50cf20a040e581b1162228bc4f089db0536325c06080d11372195c190829f1549072e23181cb10b50426321813709662e4426d8381064204240d88b1116aa28bc4ed829b0fc61ae415780bb063207bc5ad8c9714a50abe08b894f0026276448941098fde1b646c08108806b07ac321867f0702085c33e84db119e06c41dd829b006a2f3c08a853f0cf20c842fc87f30476168420040358cfe19f446781b11156221419087f3006a32645668c14842f19fc10b848910862c643de421783d6190c327813709662e4426d867f06fa20ec42181b108d62c444ed87fb05361f7435c821706320abc05d80f513c10abe41b83190e9202ec0e98117129e004c34b428186fa0d746b085d9056a07b4136825b867e10ba0f8c5d9056a185a0f5c1eb050219ec204867f093107ae00b867d1a0a236a0e5c01707061ae43528b75193e1cd418085530cb218f203ec07d104e210433e88c70cfe230c0d889db06421fb203ec01700fa0e141c1867f039620843ad881d105206c40f589db08461a9439a81f10a262c142aa8c6b0bbe127c2c741f193de15c46b985551526101c5ac41eb8cfa20b20e5c3810cfe0e141c18349092e041c0f881cb03d60abc0c981b1075e22043bf88a304b60c843f780370a2235cc5f1869703ea2f7c5b2810d080b122c25142af870207ac33f89db06421f9c36c8405055e1eda202c9db0fce1014288853b0a5627bc21785c307760b5c6b98a2f0ae22a4c5cc8407822a0344489440586fa276c24b8107006e19844ea87d9067e17bc217855b0a1e015c31741eb8cfe125c421883b03d61ef4157c0cd036227d408882d7003222da0f5c37d0cfe210c0d889db0fba1d840f58dc713aa0eec3fd82b90bde085c54441eb86fa19fc42181b113b61f7430d864b020e1984361849b164e156c6ee850f123e341c26384cb09ea16a420284070e92185c0f582af0491126e2f7849a8d8717d424dc9d50ff5072e0e581b11201072e1c083830c9e0c8453d867f0692125c1d681070936072c01b85110c9e0c8433e88ab0fa61fcc0668b7702a6006450e449b86fa19f424d852b0ab600dc287815b1265126e3f983bb06fa0b144088a8f0cc22044005849b13fa257a0f8c67f03e20a0433d840909332c4446842818cf621220f8c67b1b4905060f8821f15bd01f603e83810282206433f882908d603bc306414180fa0a0433f885b0362276c0a0428180fa126433f8381002e34241b483210502066c0d681b1075e2ca4451877f0fde26244dc82a9054a090431381ef0bba0c644dd83da85030e041908d0902561b6436189db13aa0a0236cc9db0fdd126633f84990cf60eb4083834500fa0e04684812b0cfe1b6406688b710851b6611b89d5153d01f61c0867f0c9e19f4416885f0642342409588cf036201f43e986c3819a22da03ec36906ba01f4575826b129901f63f9833f00f9193e33e88468b6b358469c452182f20d1a10cc1750431136e0be8181179d10fe2868930821717e454841098212042c570443b931e22b43a4439594f6392c00542db8552189a15bc069072904860488a0a812b136c4df4017806618fc0038017012a0adc090424f8602093c4cb4095806618fc00382b705b610ec4ad83b3076a02540cd8689002e22143c3882d10222b3c15e86a088770b6c15b80330c7e001c3448389002e22143c388ab105a204456783399666226c63242db856e0ce411b80330c7e001c2b28017092e041c13882db1742034c4fc8689137e29d44758675167e007c54e843b0e52148427b8a8f0b690b6e00b81a3019a0ed41dd8abb022e0e2c1c4809105b6)) (q (ReplayFast.packedGroup 6 0x2dbc4dc4805872e21123f3c13b12d91b5e36b868b10e51f2626984ac86af0bec1ab46eb80861baa08fcc99023d1b5e192882b075a159402187c90cc600543d786d711fd1f2633e88d888530ad4350417d861a0bf418981b10222045c1da83bb02fa02440088d4a864b0c944224065884a04fc0324325863e10a419287c78cfe2332214c8d910e610a445d8745802e0272214c32110e610a407287af0f921f445268325119a0c1c3f881a311b22d2c4fd885d101e03bc4c7868907022b1446a44298fce21cc46c8325119a14b421487d106fa1d1418c8321101e07bc3f882c50c2227a442e889307b62864137c5dd04dd10a60d18b4b10ba0da418c83210f8e1fc44fd880e864b0c843f88873100a198c2b2832511ae18fc00a87af000e22ec21487d101ce0df429c8745101e0b143088b2510ba0e046b083db1abe307c3484429864a235c402863f10e6159433183210fe2001c45d80150f5e06c40a289fb1696203c42e837b09da149c2148a4c900b2364439880511760c843f881cf0fa206ac4ed867d11a9201643980170fcf0c8c3d741f18fe2235446682d3105627d43e887e711e6090442e821b07420dbc4c4831d1532358407f81f11a651f9e6c987f08e8b0de43a247c981ce038445d80170f5d1f1e10a8a4c880f23544398661080e224c27385dd0f8e314c4f18a45101d1f1e43980e30fa206ac4ed87a78fe21e8e1968844880f177423b8aad101e17d43d180bb01c623f43e88a4d080e2172310c6870d0a18823d1c3ed1a4d1dd60718b068ee30ecc120824702ea0a9457b47458f0a23ea3a1c8a711061e0c06581a30e5227b418683bb04320bec14d8a0f022d1ca60d180cb13da0c341dd838b07120bf41898a37022d1b5e3c18883114e0e2c1c487290fa21c7c46a838710ba0e0400b88bb12da0dbc29c813f0dae1982394c0cb03461b944b881168e3f04dc2228157056a32520abcb33076a055c1d946f3955e33e231ac4bd097603d431a421384262442378c1af007615d404c8246888b02fc222464f99f221da11ac04304691736151801b132e0d4c33785cd03ae02b456446478c9e1ffa182c3d70609139655b87e089a3006c64941198c8e0462197c5650cc6185c27284d110ce33e44378c7310e61e7c19786e30b2217746fc86608dc70c2c18982fb019621341b787c0865f080c3f0832f10691b660fe824089af0c9441a44d189a2135c30b46c3807a328a327c5ef16c518c66cc87c08c5f199c31e46218cf6005230bc5cf10f1174e37d87188ba3177466945a9862602ec40345538f2a0dd41b88797138a1e62290c5391a510a8e1c68351054619ba27ac425085a17da26dc66d0ce60a6c62a449f817a045a24dc8090a7205140d8863f100a20043ab8a2d0ffa0dbc330801909ee04fc48e853f0ae21bd4291872b0d3e19444b28670893300cc40986870ffd119e27384ac850f07fc3f041cf864614e41be8661050e174c0e7842e850f14e41be866101ce2a6a0e7c5390cfe0df433089110cfa0c7c07384250bee079c14381cf02dd0a36162828c855707fc4f441cf885e0aac6e181ce88c705d46cd445f98da12c2205c4650e86183a1d3c2bd076508ae33d83a7002e0eb4083878d0fea19fc624882f08be102c05d80cb0faa1dc41bf866108120aac424822b00b60ba44a58211156108ae0e7808302d20624115440b874e312422f882f0cfa005c45f83ad020e212449a83a106da25e4528835f081606240ec85210812185c2e8445f905e005c45f845f0176032c3ea8771067e25ac25884cf07b1117e424882f126a1e341b6890e881317d44e744079b1623e21d3c67b102619fc33e83a711a1100663689c0874f11ac46d42b5841a330a155c55d195908ae11583a70639092e19087b6842f0af410b409f82da027c0b4407d87460d7415a867880332a3c4d685ed1021005e00b807d080220c4203888911661e3c00c83b30556066c12589c88803005c03e84010fee006457d8017080e2722200c321002e01f442543b1999e0ec203ec01900fa19fc20088ff0032271a203c1b105550cae28c8a58855700641da407d803201f433f8a14849b0934155407d8cfe0064195840115f623fc03e440191fe2402195c01911fe210a16dc627178a180c16d43058ba610ba16dc69b11de151435042af8b4217340f0424b8586119a0f5c1f50d2d01f619087ee806b0c843aa4019849601f400b803514c21a0c682801903d60dec23588148033146c00c8489002e00d46ba883083d707ac125c035002e1f5c03e801909660e04083824b0cba025441880d3109610244c48631020a0c741ae8d5f1369092e00b8035049620c4069845f08c5092e00b803500fa0256192884a80fb00d400b807d1062025401a8017065601f601a801700fa068c125837b102a2754157851b13910abe6558018849701f40f5c0cd0346006401a801703d60abc200849a83d72434330407d806a005c46f8381092e041c3eb807d0cb6212c0f583210fee00dc0c9840083d717741be835d1abe35841258d39064217d42f887f7102a2374169830480fb006401a80170fae136c1be888911661e3c24c86610362144429d852b0776279c2b885751a720a6c2a08099086628a200cc035002e01f44188019012b17740698017006a2224459878f061a19d404a840703d6226c4e483af05b5) (ReplayFast.packedGroup 6 0x12e62cd84b8824337dc090417982f204822d7c9ab024116b62cd8a088247166c09145ab936204822d3cd910241162e4c081208b0f30e4090458599c60482118c231024115ee4ac812087cf0f9c09044558c260482214c587024108b61168120880716c409043ff8b6e04821f5c5af02410fa62d681208753169c09043938b560482192c59b0b1507c62c28120823f166c1f5407b8b3616f203cc59b07d101c62288455095100d61208091048500be332816e805b039c693402b8b22007c2c74021819e30aa004c02b00120c943ae8761064e0ea2004c02b06921d8403d8079005e00b4004866303e100260108781001219fc399402180121ccc49e802b0ec21db43b980210cfa1e240388755006a0cb43ae875105f60c3409b81b1017e0eec1618bb5085223ca038c07100f601e4004893d0e6619f43c4811f072624fa08fc02b0ec21db43b98021002e1d34191832d0eba047c3aa43a9920a1d521c9c23700561d841c98323120a1d721c9c3930c960024399893d0ec200bc0168347039e0c74201874087270024399867b0f190c9618f876083e30ea418e402b8ec201ec03c8071147600b40178009063a0e5c49e838100561d440f889ed0e8107c6004802d005e0c741cb893d00561d441c081f111fe1dba0f8c07100f601e4004802d005e0c741cb893d00561d4400b893f0a720dbc33083810d121e2447087590f0a04fc48e83630af60a14429402b805a00bc6f3879100120c741cb893d006618fc015876d0ee6008400a8323065a07c43ae875509c639bc3a081c50b9107c600487450e8d048609088cd03e21a3443942f58ee20eea0f8c2f50726203c0f88121119a0c9441588a711061e0c1ff87d10cfe236473787a687270484466832510561a2466488d485eb217417a83251ace20aa17ac2f511b204843e342f5864a20ac1c3865505f6010c441878311fa173447941f18242233419281f110e61a2446a867f11b220ac3d788a711061e0c38f41f18d1623540f8883d0fe107c6192882b0f5e048446688a711061e0c0f8887305a619fc46c8e6f15fa1f4442e83ff101e07f44fd8393062508961c3814c83e3048434688cc824304843d7884506520c9441582250dae010c42281210f5e159443981f10029089609087a2829b19542e64121844a17fc45d812110e60bd40a64225824208942ff88bb02421444192882b061a0bec422885d0cbe14e44de87d1025606940a945ff8242144419285ff1055131e26784c6880f11f416a862a844b0c9441580cb01a6089217ac3250e8620aa112c8bb029b14e43e8411f85f62bec2f0830b070a047a090c14d02420bd445d414d8b22048445d8325105605343e8822503de08246c9880f0fe20dfc20382e71396378448a4407829a1f44192882b0412203c1bf81fb041a364c36b88d5114e220c3c18873134a101c3d781b111fe2c44222829b0d2e324c3548463030231ac0234407824222ec36b8325080e20aa3c2c37f04b617bc48a42f5829a1f4436b88d50bba179c100880e82431b5c46a81a7064a20ac36b88d5100a201c41181fb041a2d6445388830f0604842c78977184104860a687d1092e0c9441580430aca198c17a837703de08244078d930fe20b9c4e586d7044a235445388830f0a1e0c2c6888d0bde10bc2dc885d02420cf43d7488d829a1f4424b83251056010c2b2866317120bd2090c0430caa2de45bd8b950cea2bd40d7812090471b5c46a8b590b2a0f444464807864a20ac0a687d1092e201402185650cc60bd41bb80d30f5e2c741928d931141201646c8681100a21cc40387a38f461eba403c3250f5e236436b856503e22112402c89d11b10536192882b029a28ac45d46758d42208c495414d844a1b5c46a8325105605343d780cb1692217440388730cea0d942c886610412378c407414d844a1f24462880509ce0534449419988ee332c44f85470a3a15cc5a68199190a136c314414d8f06220c453832510561b5c46a8043115621cc23b868111b2227c2a38573169a05340cc86e5061a18e46b448ab835627d42118c6b058615243724805864a20ac36b88d5044a229c44187830956314c1e4880510e606ac662859511c60ad45b3858e900b0c9441586750b260824407837505c919d62ee85e70cc20dd440742e381b619d400f8312844b0b8c45d80bb044a1f4428d84a30c76201244ec0170d0221ca112c22501760c9441583ff11fa2172446c3251056229c441878316b6165438683d31671208e15a8b5a844b0b8c45d80bb101e223442e889d0d020d9446c89830f06220c453832510561b5c46a82250f5e0ca4422422580862d641128823115622b43028acf0d4122b6312856711d522ae16e88a8904701ac41148a9990a136c313422580862d640ce854b16de28bc08b8aff0ce22654328830f18520892450c33d0fe12276192882b00861b5c46a880f0aca229c3c1887319f60eec003842311c223ac0ba89b90ada0aa4314488d864a02ec47e882a90470b3c57a4805864a0c3441542e3864a20ac40282e310b920164028823064a20ac36b88d5101e1ebc235887306ca198441dc5dd1489208e402880f108a02ec411832d0fe1208e1928b37105520861cb835c900b293419283ff01d21b5c415836d131e20142034807864a20ac0d286d711aa229c4418783077627b439481370586))) (q (q (ReplayFast.packedGroup 6 0x3b60238462810333f445e40158aea15c404c8c968023080419f88b4800b0014008803311be046c00280110066237c0218015001e1ed458882d314461fda008c00f10f2001443b8043002a185c0088861010214e41978c6f11f902063e08b490f3d0046002887719f2004447a800b0ffe03b437987e08023004430b800510ee21e40218015060e003c3e0808105d6191a008c61700221ffc29087c10103010c00a80810f3d004630b836d04020042175c32f08b9004630b81d90a4e0042103c589001500463bc84ae800b010c00a800f000a1e7c43c88650ece21a400387c100220c2c68d8043002a003c002879f10f20044185861710d21d9c43280070f8214e432582091c3a1ffa008c0110176001430b800f00860054434879f10f21d9c43280070f82192c18486e30d22245430d85dd0e0a2f5a008c0050c2e003c021801510d21e7c43c876710ca001c3e085390c960c3418982fb109a13b410487fe800f111402185b71692032c0d2830d022e0c4c31c82fd0022001c012854712c632bc6b486ee800f08646794005801e001c0d88abb16aa001410387d71112032c0be4207800a003c00381b100862d546ca88ff0776111414d82070f86049c2db80cb0966045c0488a92840f003c00388ff0702173c0d88abb16aa00144d0864b0e521efc04987b914ba13b4528846c812706c41dd88ff053636545aa8abb01260ce2002c007002e192c00288c10a72081c7288814840f001c00b8005118214e4444800f03622d5455d846b074e23741da886307020dbc3308cbd0bda16d2002c00f000e06c45aa8abb13420014103846b1b2a23fc1dd838105360ce4049884f110a0dbc65e81f115d5081e2e785390c96081a002c5cf0a72003c00381450c960014103ce51001e001c00b864b170e126a002c1b100862d5455d801713f6365447f83bb05360b2c19c86b90dba1c4404983c5000a105c20e82230a46169406ac66b0ae1024e0d883bb05962d5455d817d019e24246494007801e010c00a864b0f421d2c3d287b5012628b43ce80070f2614e41b784ed0cc220ec3cb40078086005400787a10e961e943da8a2d0f3a001c568864b0356336466288f913ea365406a829b0a2214742768797059624ac3508c550c0e29e460882070dd503a60a280e885d30ba416f8082830b2fbc2d1859f0e1a0a9c4c6409f813e06140b441e588660f542e9847e831b0b2415541898552183a007c00f0e3e2342032c2370455003e421806510e2003c18f882880cb0634175885b03120794007882900ca20343f787ad114a003c41480e70f9e2d2c60789c885d70794007882900ca20341bd83ad0312192c175876f131e1b5c1a283a10a4e13b2175c00f10520794032880d06f603944ae876e83cb22e400b87ad031b210c007839080cb003c414884300ca0c8c3d640df83ce002a032c84300ca037c0c488f081bf003c4148323039e1eb400b88b880cb06243f78271075a192c007882911a618fc06f80070f5a22e4308885b06d2223c0738539122a01944e64189801e07920afc4cf0af5003e3a6800f05d6057c293880d10e2062433083651ace216a0c4c8710daa186c27a415f85d6003c3a6865d02be210a081c3e70205057e406887102be0c9c3f7415f90e21b5416488710e8207f43d683c113d222444e286d910b6086c4de831d0312133c0c6815f060a24523a0c397138a216a32ec00f0eb90bae3a6800f10e21d541ba8b4105d6080c479885b04ca208442142eb86ea06ec330400f8e9a0bac3f7865d119e3604007880d15f60e0448182fb10b60db452881bb16820762007c1fd11c227ec48586d90626091c152817505fa0bfc047800f1541197665387ef0efe2204451865d0e8239bc3ac47418c36272232ec61b101a27240fe83ad0086198c00a89c50f5a216c62585210f9d0bae1d6874d00861974175880d0ec21f3c3b688d3002a1eb441d874112291db630d89008ec30eb402187610cfa00523b0c2eb101a02043d642eb8be60bac3b081d903761854108876e8ec31d843e7861b10b624041d68043002a2d243d647618be608023acc2010f9d1d063bf888111461ca41d387cf06de216a32ec74d0e8216ac32e88cf075a1a443ac880d04021f3c5f5876d06da1d8442d4197870a065c1da476d8cc206ec3b6885b04ca2a64421476d919e08043e78beb0ec31dfc44088a311fa23cc00d80c313660e141c18aa28eb333244674747854209ea32ec8cf075a1a4432e8d9d0bba09c42fa8bab0b1e0f244e080bb11fa1d1c42d474d8e9a1d643d6875d90e20ca4421475991722f643ac46d985921b623acc74d10e21d563f7832710851d3645c8043000e2724664880d0e9a1f3c43d87548e9b005c3d68c4504061d323aac0170f5a216c482874d8fde0cb4421474790861d0e25c8a988e83192c38fca6100662ae236bc26112d212ba1dec85f10ea25340f683bd06b916e621d8810801300242dc465f8012287a309c00912a516ae00485aa86d700241b541838012060a170c00905c10e9600483a4830b00240c245ff8012262a1ccc0090731020e004808289a3002447443a7874e0b2c5ed43a785f60c2c0fb830d176a13441c183a68aaf20cc2ab87bc804b00944d345cd906a172634588468b7b152c5c285708b6f032c61945b182560e04684400b8012002a2cdc63f0065) (ReplayFast.packedGroup 6 0x22c03e88bd00320f0410485a8827301f445e836f122a1774522808a81fb09c427a408b81fa1ec4045813910bd05c632a838703ad052e1e086608273204400c88850f0e272438f860881fb006403e88bd108e20441e083070116217c0ec85dd0f9e1642045c019008622143c382fb11e623f411289c8803301f445e80190412359c42f808b0fa6030e5558520811700644238c4701fa032c19687b08033022c408801911f20e04061885f06da16e2061c08b0032211c5a4890504661ec200cc84700fa22f41d6864b0fa6030c48288f30fe608340fd807d117a192c1d688470fa6030c47e881106fe245400c84f705f6010c4428787065a1ec40d884450c7a05c41dd869d0d7e02440f184b50229030e408837f10be148400c87c70a61022e31c807d117a22143c3890706160c34408814b0bba171c10087d3035627d447c80c305360ad436886e70e7233042f580690116106428e8155069a04e20a5c639120e0c3405d830b03f6083403e88bd110a1e1c12487d313ea23e4061814b05360ad435185150a3a1b9c37685b51982194432b82b6849320441bf8915080200620a5c8850f0e06ac4fa88f901860ad4524411d899a092207ec8850f0e1fcc1468abd13f607f459b831b02961d1c36c407d802e1ec43d789c914561f4c03e8811108e1cdc3e8885e80fb1ebc4e48a2b0fa6237400b87b104e2311c6b388470176217c1d0836f0f8e0d744c480fd136a379c07f811d0a5a2f446ff807d010503f63d789c9108e28ac3e98d6710be0dbc4c4890711ba0e841ae85510f0e221454e87190bc20bf4351820915da170c2ec82690d7203f4548808307a214fc0428dd08fdf23cc3b681f70d3618bc36047d1860e23cc3e7c32d1b091f1e1d08d608f5f125c3a247ad91fa311c42f836d102118be16582bd0af10f8e31783e318221bfc32885ce812f025c2b841b58a8e1e9c0da42138a4615c2046c21300150226044808d0ae5025e04b856e87d317e41f447a78a8e078a08dc5111a4a0f02089c1110236044a3d2c305012a20c23d1ccdf00150d2e30d800510621e0c3fb834b0f231ed43c6c32310951e2600285308f0b0ad418947838642212a299c4270a651e0613584ae85db0f7c1e682ed1486321c2cf8a0313320fdc0bf82a7133e1874205477f8bd2178c0fc870c8eeb007c00e83128e0b355440441e58b260794315435787060d4615a870517da15e20ebc2fb06a20ecc1da88f311fa111414b81d70e0a006c34d417185f6010c0b8863d01621a6434b835706a60a842c041c98392020a3b9c321107d1dc610583cf0b291dbe2f381ff0592091c2c9862b1966004c1fa81e48a6710b4299476d870a30c23b0c0bb029d092627084c28097012c124409f827e027a097c12f017a054a1a5c75d10621d5446088dd06fa2ea41d381b1069624523aec00511b91d5600b8ba88e531ca41048755102d1d6640b83330fb91ca613887290b211d560ff87dd066611ac41a474d87aa1bec2be47419826011a397c0e512b90036006843900b11ca62f387fa8d1b1a6c2bc411b811e1a32003c11b000d061608d81848e3f046c39441578236055a0ccc11b033119d608d867485eb046c17a417d823605f2374c11b0dd11c7608d8b6689b7046c26d471382362cba16dc11b05b5085e08d82168e1b046c477470b823626ca384c11b19151c1608d889a8373046c0dc448582361212372c11b0dc91c0608d8a9284ff046c13f46f382363152377c11b1cdd137608d84dc8dd7046c37746e3823628b20d4c11b03511b6608d8e40894b046c25246d58236336a16cc11b05b11b0608d8d468d7b046c69046b982362c1235bc11b18ad1a9608d8c928d43046c631469f82363052348c11b0d811a3e08d89f68d1b046c5c1468982362cca342c11b125519fe08d8b648cbb046c49b44218236108230bc11b0e11174e08d869e8b9f046c38e45b582361c4a2d3c11b0d49169608d86bc8b03046c35c406f823601ba2bfc11b0d6d15f608d870c8af3046c3504379823626e20c3c11b122502964ba88be806f03842b28497060e005c04e87510f6a08544b480a50bba27f433e89e307221ec44eb809d0f6a19ec27b879d0e961e843ca8345006e0b4c0c98627077217e41c083851bba19e449681870b4d029607080170e16005c07084970f2a029415c875112d208541bc83bb0326019c0b181ed052115de00b879a814b038400b8751042a0de405245658f2e005c3ff44d989c2136426145258aaa046c397872d0e02350438e447f87ce32da175c47f0a49046e17585ab0c82046a175c8af0cf622cc01982ea8ac703941e084ac8a4b1494217412188fe1494090456195ae22a2151c6550545157e0138a628ab3070c3ba453d8782368a002c68b000913c62b284f08a67159429e44f38aca13ca298c5650d21121e2b284868a5f15942b0452d8aca157a0dfc5650ac5003e0df800e8a4b149400744cd899a003a276c57f001d136626c800e89d713ac00744e38b02003a270c559001d126e2bb800e88ff14c400744658a5e003a0e2c1c5001d07260e4800e88c314cc007445d8af2003a20ec68f001d105e2be800e87f7138c00743c18a5a003a1d3c689001d0e4633f800e86731a34007432f89c2003a002c67d0d120012184c04107f50c1633d86870d0a0012175c68710d1046e23084650b3d)) (q (ReplayFast.packedGroup 6 0x178c2c881f90abe12442e580b5097d0ede2e785d30b6a1cf439584dd0c1e148c1db8d250e11063632080d70b2a163c0ff8209041607e413b85e30bd206340e081ab03620f5c2e7869709260fdc09483df14650fde28984a082530fdc094879b0f7a10fc19b8824887f375442043f78fda1e543db8dd50fd50f5e0d9819f0c82035c2c083c583920eca179c7b104f319f43da423389421234245870c83930aa45c941c18b1e165413b83ba831b17744db83c5078622142ca83f703fe082413b87e3103a0634288856d0cfa0f6c1db8783070e213a0c6c3c30b2a082440e81ef031a2dac3e181c110f906363208d250bc6035c4db81ab0aea15c40c683c507860bcc2d18595054e09dc1db81810cd6102a0c6c5e90bc6190406b80c307de1654105827902aa056428280ad0efd030e06b85a30b3e0a9c572860f08161cf42a285ce801f003c0e4408d80da030c0c6802d00da08cc433868b112a0f5c40f808d155e1f921ebc68b19922252119c18d00da08cc19c832f122a25ec41d881a84670f5c228881b000a0634119843e88a308cc0c6868b087d0b3e16789a2887f30fc48a43d780da0f5c345831f108e1ca419a879a87af063403689150bba20d419084e48467063403683d70466114421f881a88a314e46ac443f90762452213ccc900d908ce03683d70a7212c434580bb01ce08cc41685e7102e16440ff8377864e1f6a119c8fd0466332442f418d90da063418ac68b11790636036886d031a2abc3f5418d99920c52016c02d00da063443687eb0d160ce445e82c908ee2aa20c6c86d031a0c561998824831b1a2c66488bc805b01b401680c386ee0df440d836f1ace2132016c0c3005a0fb407185390cca1562016c0c3062a00b40368427087e063418f8729155e1e520c6c799031a1f6a21fc4270d02023441885e719060592213c68b16e620b218ac0c300da08cc6b382090b22179c66641cb85462122061c06d0396206c1048d67018621320e5c53901ce12c41f68c43122900b629c83ed00da0ce448a81cb084e20ec016881a839724542ee806d0396291440d42b788f618aa0e5c3a7122a14e407385f708a2116425584ed02dd06b636a8a0282932d6438641398366072a06fc5810df2163c067c3d5003a004c08b408f98da023a036c06d0ff5024631380df0c4901b6048806d063e1fe4194879701a60c9c59e87d8812302443fc831f00d9024604880cf102a01b41c083970ffa0bec02188010eae04e2085c4cf090903be31386250536037e04c82d8819f20240678c8100da23cc3fe8365163a01b41b2835d0a6a149c2ed8d4c819f0c9c03640918d0201b2047c64d096101b604887ff01be20043ab8203120a033c0368a25191e308c4ed830b15f61dd40ba808f153a0a943448378819f204400280de817f086c2d0822c812306b43cb80df0ffe03bc4018565101202fc06780910a4217740028811021620540a4860118ea163c1f7862484d31334254410b872206c463584770a7e042c31240ef81be06b42b28809017e1ffc3cb80cf0122001440885210eae20041f685dd01db11142c8813706a208340fd819b0d2e0ed435480ec812320043dc80cb034633144f6830d0626044408b821907760bf4106802501221a7a067c0cf058603ba067c3b307760e240d880ce83cf167c2d182a7044506b619687d8817f1f6405f832d0f2d04761c186e4817f037c3fe87ff10021d5c08e88f303f602fc1c380cf8722205205fcbb505f60c3405f80cf13da075c32c83b5076606b4352869904d1047606f87fd05f61ffc400875703620c3405f8bb5076a23cc1c1835101df001440840df8ff20adc3fc84b510121ffc06f811d102a200c0a480ef0176039c3dc81a309e903be3ff87f9096a202407781e70b720c645a583690ff903be25c87ff0ff212d440485ad064a10b418a85390f722d2c3fe80ef095d0c5633083db087e1a5208ec11d056f0c8c3cb411d90060adc08e81cf0f72192c083839109e60c8449787d90176274a08ec803029201e46688797062a047227ac9d106421f6218ac4b3039e1ee40d183210fb2274c020833113ea0ed405e811508c60afc38040df81be0c5221fcb4b0ff90c5600587ff096a202427a87970ff216e40d183210fb20c5426789db102210a421f867d102910fe0a28b4b0ffa03bc25c836306ba10fc648431583a6202c3fc84b5101216e43ff84f506421f643cb85a90ff212d440487ff09ea0c842dc87d90f2e20042e381a310021d5c1b483150ffa14b44fa82bf05a21a7c0888bb5017a1a32296c3c10a59171e0d18319017604440d0869f057e0eea2dcc7b90d2a24422d4c1a31831166e30582210712344c2c186728a5b0cbc25644f586461fe225ac7f90646159224cca170af912161f3857b0986063c297434f88ee2c34535856e8637149c25442b79026126467f42a38fea0c9c43b82a30f6600cc11588de85470cb43fa4297806619ec4184269852e0d3c31c8354849320943a2883084670824061422585f60e1c32a859b0dc619c41518484829b26840a6814711f9078e1cf8082829b19541c38b7c827323cc0a688fc80fb01f46b3808a80fb006403e88bd02720f04637801900fa22f409c81e307821eb4330413990be04e43e9808b003201f445e88850f0e0fec3d880cb0e3e245c4f682bd059608641bc41e38bba) (q (ReplayFast.packedGroup 6 0x1e7c18f879914ee16421efc5e715690d961b283de811f00dc193879e806f00dc047879d07ea1ec43cc8cc900da00bc3da83a106da37f2047c0370f320bec01787b5015e1d2c3d0808f0f520c3406388f30cfa1ec413cc2b50377108c3b686c1058615e2047c0370f320bec01781bb0f2614e413c87b1199201b410085dd011d06ee01b8799005e1ed405781ab07760ed414d838503761d2c3d082d70dc900de05783210f2a0fd43d882d313ea00da0e7c43b00d900de3c9802f0f6a073c3d483ad080201b401b888a88030c843ca83f507fb2abc3d843f5805e09e21f7caaf00d902be1c883390f6a02bc3cf411d832e04721f1c8f30f390f7e2a9879c87af000c1e7c20902e50f362ee85f3156e01b20ddc67d0f61062634b817e81a30344036402f8e961e8404e80af03761e741c381770f3206241e687930a72039c58b83b50f56064c510802e879b06ec3ce838711f202ba0c4c7a10e9606ec3ce81770f3202bc331837d03121e4a0ddc0af0066192c33183ad03761e243cc41bb815e06ec03683cd07020ed40d585b2879b06ec112c06d06d210ea0ddc22506d202741ed85210a4e06ec3c08750844b02bc1b4809d044a039c3c981ab13f618b2112c5dd0a9d05de0a68224815f2b4404e8497074e1ec43008b1307e61e7403683cd078a0cbc0bb80ae879b0da41b684270f310f161e0814b18d217742f783b7885e0ebe2c783c9063506263da81ab0e961e841dd8d95076a0e241c3879d06d20db43cc806d05961b920a9c1a5022e05640a985710aea021c00684390a0a062214ec62b053a1892153c6410b3d0a5e196881684ef180423b847d08ea022413b8cef0ce619b411086370ca21bcc2cf85cf006230b213bc60108ee11f42a3854b0d21040e267810284bb184c0364255806633e2111c22b0f2900c62a480308427151c60880890ce618e431b83e3097505d62f285df0c7e11dc02083fd0b1a27a430f8d7105aa31ac339817509b5079e6b480970b01077e07d80250d96087c3818be683bb087c52f418d8c961a1c14b881a83131ad42da4105820a0c720bdc0971ad20d02094c2190dd503561ba806c81870f341e884a4816b0c9c3de40b1969213fa04dc5dd080101be04d877113f6321c1dd82cb016207e413b85bb00dd02c61dd82cb013627ec6438771000616541e1806f03a60e9c04d89fb129a1dc464382cd0bce16442dd862b03f211ec037409b813609541dd409b800619041f680d713f61dc41dd83b5059a0b2c04d80b1074e231a058c2cd00060fb44c88079099a130c264849b01e235e4256409b80f202c43cd809b09b2210204dc09b10961a2405a80b68163026c058832d0f5602bc26184e106421ed43cc8689016b082450b40b18fda1e5466887ea815f1ea426687aa81371f8c41b832d0f4100fe2f185e90b9d000e00188f901860af400181ab0c8227ec0c683cf07960f0c4db803f016a36540c0817b0ae60fbc2d1859f013616442f185cf0e7a062204dc1f904ea088c2af814f0db602bc05885cb0b9d00fe32081db013600fa05ac64101ae06341e180c3057a0b2c2bc86dd000606ac4fd80d5079602d434240d58c82035c06182cb057a169c39a8003035627ec0c685a3190e16841f781e70ae619ac2aa40c393ea000a05bc7dd12921e6a01fc3ef0b3d000e3208003057a0f12001c18d07960f341e1864101ae00fc2cf85a107de0fc460680030db605fc2ba81db0a461cac2e980b58bc616440fc8222800719040c6803f0b3e0fc460683ef0b4203541e783cb079a0f0c06b80c300061b7c05b863d03ba1a5c17f80b50251076e1098574816f077c24a80b1016e311c094ccd50251000e32080d7031a0f0c1e683cb01aa00fc2cf83ef01860fc460685a103b618f40ef86bb0006088a061c7110186173c32885230aea15bc0cf84dd1881077e28084fb0add076e0ee82228187140c27e856e8113150c628403f831a0f3c1e583c30c82035c4db808903fe305c1628241154e167410f803f07ea030c2b9819f02fe102c35086e10c220972044c9b70c8206341e580d5079e0f3406b8089083e079c0cf81b3036205fc20586a10dc2150c3298671075e0e1c0ed82090251076e12e827b03be076c31e85a309f60fbc2b741e7831a26dc1da809b8c820a9c20f80d7076e1b7404d840b0cd6199c2b8857309f60fbc31e85a303ba079a04dc6410a8a026c2b8857309fa13ec1f7863d03ba168a1dbc73f0d12183a153cd2508f2084e27c85728137060404d857282ff067c0d98580811326dc320818d07860f2c1e680d702fe178c4db864101ae06341e183cd079605fc30380d50b2207e404487110a46084c0cf81d50ae1084e69280d70c0e169c2bc87350dba15542b7809b87de079a044c64101ae1b6c39682130aaa160404482cb036611e4657809a842719040cf81e707de15cc0eac181076905fe2e785d3076e1cf439582cb0c1e148c4cd868481ab190464383df0b3e0a9c519818d07960f341e180d7136e035460b817e81ab173c2e985b50e7a1cac26e860f0a46035468f417f8c82321c1ef859f054e28cc0c683cf07960f341e180d707ae0b2c03781d50b22178c2e985b5192e1cac26e821280df19041ef859f054e035c0f3855f0dbe124403784bf02fe299a1ebc641190e0f7c2cf82a7146606341e783cb079a0f0c06b89b7076e) (ReplayFast.packedGroup 6 0xbec5bd80210af21a6c5e2829f0bca123c34242ad80360ca43de40b5816a006a138c1f50e1907ce18f87bc82e31a2c00dc7c103e61f5c00d81710b560d6c1d387d282e3006c3a784c50faa06243e085ab03e61f5c0b88793055a1edc1eb82710f750ab60d8800303fe2adc16282ad164a0b1c2f480cf0df61a220b8c5ab098a1f543e0801b0e9e06241eb81710f7507ce00d81f3003629143dd8ab70f6e09c619087bc83e7179c0f9424b8b22163c10581f90ded006e00d87c10b5625bc125843b0fa609c458987be8497006c0c4896f0a7a1f042d581d90f7e0e9c58987d280371ef40c487cb0036002c12583010b1211b2180c7c1003606243e5830101ca1e4c05d81b1022e1a542d587c30e9e0b9433084f70bba10ec2c887d3047a2b1410c892c86030fbc18084c500361a5406843ef8f820c043c981b100361a540c487cb0b561f0c3a7824b063207bc2c88595087a0f24258851108da15c437885c30a7e0fbc3eb867d0fa6175c6cb8ac487df166c5724301803605c619187bc80371eec3e087c30e9e001400d82710f7e05c44b7427186da0e44138401b8f761ef42d584c500360db43a1878880371f043dd80050fa61ef43e1874f0f7e241447e88f303761edc00d81fb0d361114196879284e31f4c0c487cb098a16ac3eb853104e231d4266832f07dd09be0ec826f096105de2ee81d882e305c40bb42458c7e2de20c4c1890b5508862a08bc683131ef418087c103121eec00b83230f2507ce33e87d283130c043e080170f261ef43a787c30bc2115c171818907da140c00b8c9903e61a6c34986970e321a9c0228221048a05fc2c083b50302147a122c2bf0ef9088616989db048a08840bf418986021f0422b82e30bc21ef43e1874f0f8a00143e984770a0a07cc4ed8c790311141618087c1002e1e4c281c32d0f6d07ce0f982fd0615115e18087c1092e1d144b743018a061a2c3e9428f88ae0a3a157c29f178a0c0410f81f50916165421e8adf055e10862f584210e75140e26287d506721a043eb87c30e9e140c11d87bd06521e4a281c0b50f6d08ee320860119de09dc04482210c52261416a823b0bbe179435b84630d09131632586870cf61f5c01987c0897b325c62f84bd180a13120b0c0bb01ce002c0b0883081e703cc1a587d7034a068c49c40f39112186c1d385030a0a03cc20c834b0fae14742ba87230a6d10de21b85368a0b001441885030a0a23042e181a908763762282c61b0ea903ce444861b000a20c41d385030a0a108439d85d30e621e0c3fb878f0bd60d2c3eb8c19178a1c3405e80f515c62744088871301e60fd2282c503074e001441887830fee186c1a587550fae230428a88e31196141405d84e48a0b274451c84cf1131140e00288310a06001441887830fee14141a587d71832186c3aa88c10bd207fc3c788990e66074c29088cb099e16541e484a90b12375a290c0f50dee165207ac0f5017a0442282c00510621e0c55b87f68a071e0c3fb8041181a140643c831f109513f6193884a89f70a2c3f940c5891a031425144f9906a15dc41f44f58c9600cc69844d7802e0d92061c3d30185113e0d4844e812b025434384d6885b10b417240958cf6192c019809489cb114400544e1888610ba26ec4bb00150c5e18b892e87fb09840054215842a002a036c3fd00d90f163d1806c84e30f14036408d84e20232016c27100590d9e1b3806c8203040403644d998d201b225fc72f00d912ee36b806c80230044036408184e20202174c2e900d912d64e5806c8013002403642e585ca01b2204c40900d9096e12d806c83b3076403644af927601b219fc33f00d9126630a806c87370e6c0364123824601b2100c20100d90dae1b5806c892b25a40364493931e01b217bc27105ed12463bc806c85c30b840364485946a01b223cca5100d911664bc806c88a3257c036405b80b601b2142c28500d90b7e16f806c84cb0994036426384c601b2221c5ef00d90986130806c86ff0dfc03642e785ce01b2136c27104d90a46148806c851f0a3c036406180c201b202fc05f00d910fe2fa806c85270a4c036443b8be601b21b6c36d00d90846108806c842b0854036437386e601b2215c42b0f620c8c423409f8a56027a215c8bd108e005c18f8874858f00ec163424d98060aec11081c90499109e1e9870c85170a2c1938846851710ac46d828b10e90fde416807d10e90a2e03e84431059006600c882c84bf097c0364147851601b209ac835065a1f8204bc48b0a86194c31f866d0c0a2e3c2de81e716b20fdc04b85710af21b3c00e8147015a1a6c14f8134884719445d9440b8722264430088c087fb03944af800a87eb2c6c2b943ef9cca1f321f1c0cd0342128c5cb85170cb90dee2d3871a86cb00dc3cd42c9805e1e7a0d4c37b00d900e633f8580806f00dc3cf8327006e1e7c1fa80370f3e00e434087b4811f0b246264039811e1ec43ca83ef07c600dc3cf8039011e1ec43d48795063e1e6410280af0f2a1e843a58aef0f3e0d944de812b171e19fc1a48b5b07fa10040358085035217fc3c944018d5201142c08daf14490ff62a582dd09310f8e01b879f07c60dd21faca7706eb0c7c3cc408f806e1a2c3cf4039807201b40478795006e1e7c34583fc8073023c01b879f063e1e641ba8a7707ea1774479879d072e00e21fac08f006e))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c004801113ea0e42050c00904dd024e03284d50f51020627a88be80cb00240088107010222fc3418065117a088c5908a6081030024008867d001200441c883ad0696024c05080b9104a06c45628080817321f43bb80a10e160cea050c36d07021c12049c009002221f43bb8857072206c40498825076a11144798bb506ad024e04985dd001200441c881b10352198428885750c462c42049c00900220e4442b877701421fac049885710fa1ddc2c8844504f102864d281b105a62c943158a3f070a0e0c23a80de80130024075882500660eb408783a719920d2a004c0b90fd6024c050801b00660c1c1d6810f074e0d2c004887d0eee02740d18253077602640a840a1814238d2087c0330c96198c1d680eb0f122092080c33711fe00ba075c0b901031dcc3f5400981721fac08780090102024e3b988248013027405088570012209405c87eb06ce04040754009821e0274019864b0cc621f43bb83ad060e1e244c882d70012006c12981508013028442b80b90fd6027404981710eee21f415c812105ae0db425a8133001202ec0a8c157088a1e12090c36d0859024e183809d0572028442b82eb0a7a12641298c8c8103027443e83ad0102024c1d3410f821e2c4404e410f8142215c01983ad074e0d2c09088250c5618a42ee860119920db40874121875a00cc1d3834b01721fac050885706d218ac2ee85e70cc20ac41758461073502e6050885702ee0da40f282bf132202e431586290bba102c087c1210cc102e60bb82bf13221dbc10a80a110ae00cc04e864b02ee07941b482bf13221dbc0a88107046e0eb418c83450176040400d81a3077231741c0838b0172043a0a8c3690bca18ac21a8439124207bc18c80bb0202006c0d183b90b62054215fc1e50142215c0bb83690cc600cc325809d0eee0eb40d88531164a186c1c4838b06f610dc15f437b8aea14441e683da857f0afc0f78319017630d45bb8354857f27a4123803b06a90796050885702ee0da4019809d0eee0eb416982c5057e0b441a58991087606c433085111236266c2ba857f0e2a075c49080ab0901075e0f7823d142102ae02089d1022a02ac3804177904a00cc325877710fa198c3778203013a028442b83ad000a01f41698cc913d628945f1803b0f1214f40bb81e481430e1c05088ff0139028604e83a7075a0d241c3865510fa1ddc05087eb03ae20941b9c3210389028642b8387076623fc0504371899e0fac23f83e70af614fc0788573022a11bc52a42438046009c121402d8196034c016801a812f144c04b416f82de006a1aac37b09010d4e295801a869710ac1fb43018a52006a129c0cd01962092127c65509ee093c338853f143604ac1a983550606163c12986bc85eb05e41a342df8e8a280c43342ad88c2006c2888cab015d0a7e2f18590851b03345dc425d8fc2005c3f541f3831a20ba0e2c7e91069039e073801a836b07cc26f81b5074e07143f5821b036a06a414684fb0782096412e428d835206d410d81c50fd60fec3ca828d04b213ea146c21b036a07143f583fb0f2a2d2c137c67d002106d61378011043606d40d4426f9b4e086a12ecc610f29086e1be801a838b086c24b81c48437125c0f9874504230e4400841f386e21f820e2c7eb06e206a41be87e100361d1400881b58cfa0a344fa41838cf600420b8c211001505b60e2801a82c3307400d40e381c6006a09bc373003504a6659818681ef06bc6598a0a81e706bc6598116811b125400d4011811a212c00887a505450046325801101ee20c43c4808d09fa1fda008c08d0fee212c008832d0f690046008808d01e613ec07b8831137e0c2c2c88cc911820bec2ee83c103b2218a008c0f71062083410481fb011a1fdc09b801b067221e400b88c102520cbc10080110bba0eba09bc8890f1e03dc41884450d2e1b1c04680f309f61fdc06584fd10f2068c09b89ed0776044410c829b0d3e03ea094c0f71062082409480bb11fa38da094c0f7106208241bf83c103de04a403084b502de05b416f818282533464008409f88ca006a046c08d036a05c43da8129002e230400d837f01ee20c4482816110c6027c0084171836a02340b880f710620eb410182d3020e010c310878905e905c600d834b11b902364258879065206d400d80f71062023446087b503e606d40b8801a83e7239c5988862811b125c04680f7089220c20dac1b50f4a237a0dac0f710621d7407b88311096192c557820300421644189836d0bba036406588c10f6a052c1948788831302ec07389d10346006a094c0f3025103de07b850082e30d2c094caaf11b903de07b88c1002e1e42085c25d003503de3c187f70f1a1ed407988dd155e1e343da80f311ba1e0c3fb8c0f016b0f1400d4021920a13fa00dc0210f7607cc00d402182e21f4c664801b016a1a0401087d6816b0ce400d40218cc60ab43c981890f9602d454a87b7098a1f540b887d30f861d3c11d80210f9a03dc3e285c11792270c23b817504360f741f4862481ef133c23f810b0a121d92010c74f0f8613143ea80b50f6e05c43e982ad0f2608ec54a8043036a008431b86530b2229942f2817501ee3214109402182e21f4c05a87b7152a06d42a382ad0f26006c06a81890f962d6c02183ad0f861d3c4b18d69070200843df812908f202ec236826e8043010c2a38d6919ba) (ReplayFast.packedGroup 6 0x42075c3a100210376340801081a316f40f340b99cc618d2054cb6b0465028659f81128127035c348408b812a0d12043c64504ed021632482ec8103025406840078096001a03ec6410b4101de1e1874c80e719140ee401380261d02006c087001901ae1458d848013002467a40698e8a0022032c00910d9012e025803300220e440258080801f003c00d405f8bf22a14008404b80963324002807c8097005c004810700530d94014805f009601a429380650876022c2ee84450b2216ec10183b507762aec161835103020e4463580ec80d306c41c8402980be012c293836500ca10ec04585dd002216442dd8069005231d42d54069888a0ad40ab806b00d20d42032c20103b2019202fc3650096149c02f820103b2006c5a4886080bf0d940198011045610ec33d80770721012e025805f06ca019600d8065072201cc0084081800a00cc008867b045601de59088da80e72d2442787630e3d0196065830d05f6213c3b1817c80bf012c1b6805d085e110c0ec814b003606ac132844306da0eec1da82b907020a3c1b080730285017629a84d88097080419f84e0808b002400b80af0f66007600e804b04120074022804b106e0024515805f075a19f41a5841b0bc21d7c13c404b808a002400e804b145623cc20d8a2b0aa2178418582fd106e1d7c34b80770e2e01a40cf89d50dea15cc5768480808b0074025805d001228ac00d806500be005c01b88f30102024c1d6867d069602145768045065a1b3204ecb59061e1654584857c808b2d6c00b82d3048228946578205008a100435386ad0cfe15fc35c8b59043a29b202ec009003a28ac00d804b00ca005c02f8037075a028433e809d0696017404285e105c606ec34d82030fc502860048017065a00da049c0650012005c01b8a2b0036024c3b6832d013b080c3664093833e00241d6806500be28ac00d85710cfa0d2c635851300d2005c01b88f3036e19fc354832d0d9a0b4c1a18a2480cb002400b8037012601940cf857104122d4c62340938046009c19681670ea5019600b805f006e198c515801b00ca2ebc5b580bb0a220cb43f18abd13f60b144e281fd19320de40c9884f05420dbc573827a80cb17842a88017006e28ac00d87ef00ee07dc0fe80650d2e0ecc363838101f22f3c19687ed0fbe03fc1b7839480ef0c2c17e8a9d0d2e1acc31783bb076606cc0bf82a117c9012e00e83ad009600141a5404b8012005c00e8077006e0214664804a810b0cb4392404b803a012c03b8085001228ac00d805f002e00dc04080930ad6027431d84a107a62a7452d83ba813b002400e804b00be01dc00b80371456006c1bf8085012611d42b5804309d204e4040853f03aa027416183b907020aa415286790c4e16842ee8455014232ec33040a186fe002402f87c704b502760218675083e0272049c4e9027228ac00d80810a7e15d40cf80930c5217e464d8678813b1a1424589e481270b0c2bc82e31b7502160048a2b0036017c00b80370ad2159c0428093065a1f7a049c2d3158a0e040844085892a0e8408482d3065a1c9a040cbaf16d6213c05d851106d501de004801d009628ac1d680050696332420d405f8f5e0042025c00911e61784025805f0ebe06ec41b82b480bf0b8c2f08017006e0174196872503761a6c5b587e30ad2276a02ec1fb11e5012e004874500220eb402f401d8012005c3cc82970fb6012c40c80090eb6207400b83ad04921db464c8bb10b4e017433e834b1b06276c57d89f5070201dc00e853f0ad629a203bc56d0d7218a42e2862a803b1d6c2bf86a70b4a1b1440e834f045e007434285df178a24b4374401d891619645ac84a10a0e007405680dc80bb1d6c0048c99009620643b68bb10b4a1cc41248745075a017c28c841905a60b7423a85550c5610f44f3404b8012005c1d6805d00360274008804b13ea0b3402fc67d0695012e0048017013a004402e801b124606ac28d80c50eb620741d68081010a19f41a588e50096177421f8443165613dc02f87db1b062b141028bc50c4e060424e405f80961774004805d0036146c062875b103a251c11b81d30b2200ac107404b8012005c3cc8077010201cc02e801b0a360eb404e801106da19f41a58c37103e09cc0d5857503b214cc0258b2b00be024c15c8d83090a251a049c01b03560ee41c0860c8097142c4b3846f0572360c3118961152e0984192859107fe07bc0258393081d02061b68009002e027400883a50c1901de1b68009002e0274087801080bb002400b836f013a004402e83a3010101760048017013a00446c38009002e1e6404e8011012601cc02e865f10a60dbc1d6835d128e12541358077165602a42f880a1069609cc4db881e8153002400b809d00220eb433e834b0bce26dc40f858f0906116a050c00906de005c3cc865f00ba0d7404e8011128e09ac4298b2b092a024c1d685f1089a02a417b832d1291024e04183a50fcd0176004801701260174039813b12da02741d280108127002400b836f00ea027400883a5010319a41ae405d81060174004801706de0274008820716561f1c40b40659a2e18ba004c081075a0024050834a8013019416680090022024c3d48b110721024e2348aaf00cb019404980b9003636fc075410f84be25ca075c7eb0f52215c4828825064620fa05cc0930fd60eb404080a10696)) (q (ReplayFast.packedGroup 6 0x48c02b81430cc20484277813d1436043c1af405793aa094a029c069006600fc32583ad09ce014c02b81ab00c603944138547102e0cb43ed857113f61444091c23303b10396034803300c60eb432584e700ae06ac2d580e5065a03fc3ed84c713f612e41b6812306c6062c0de40e580d2205c031c3ad0066192c27380570356125c31f80630296049c3af80e4824f125c2c380d7024d052e3b58837024f0cb42c380ff07ae0ed41c0812281cb0eb4019864b09ce015c0d583bb1b2a23e41c486e505ae02de00283f6815703c40af406380660eb432584e700ae018c420806310fe1dec19686ef0fd9018e0d580330c7e12cc2a383bb024e398c6ca88f90f4e0e24372405782a2038c0e1814300c61982029c03f00d2125c1f6805301560e1c27388f900ad02ae40c8763047e1f7a029c32d00a5015e0a8816080a7014c2738161051223e2029c289043900fe029803f00ad01d625884ad08a613b40b7406389de048202bc06901ce086c0a884b10826198201fc03f00a601a402b806300ea039447c83a7078212b41fd802f03462d2c562885e80eb23e41d38afb1129018e05588f9035201a4031806f00ba10ba037c4430295018e03483c1084a306c1fd81d1005d015e01f805300d200cc32583ad06d201bc055805d07b2089405b84fb02420f040a5806d04d2110c017800b00ae10bc0d1826115d20ee415c814700c601d41d5832108521f9463987ec816f0da4034803f00de02ac21d83db0a4e1372055c8f907660e9c16684fa80df00fc55e805306d200fc034800b08a212fc25d802f0a4e068c3308ac50876039444a403f80a601a41c0803f00de20e43ee828906d20d7407280b680df02ac1c0803303120da4191802f0346085405d800b092627ec3f2806f022203c41184215870206241b48214831302ac1c38069092e21443ef80e5045606a44fd81ab074e088a072c0e5031200ba115c38106320c8c0f7802f0346085e0208af9179102ae1c3838b071201a4019864b0436039c10b8323063200bc0f7822b10a21f7c4f5885f074e27a40d8831705a213cc25980aa8457039c0a884c107b5085e073821b07020a2410ac35d016f134418c403f80d200fc10d8248807f08dc1c08053060e0c8441c82890ebe20dc05b83691a12068c09581cf04b20eec14582cb074e336401f81ef04ea1d8418c403f87160e242c0803f053e164c1e5870880a7085419082150b5608ac0298068820305441204053806618fc06b823707da0c1c6ca810107020e241448d09106e02dc1b4812b03620eec1288cd904ca02ec0058117029e124c029821684cb0d9c18c82cb03de160401f859084a3039c128422b845601a2124c0e70baa002a115c3a7051608ac1ad85aa84570f0419781a90ba2052a10ac21500d208ac0a585dd07820cbc6694215806608ac10a802f07da01a432583ad03622aec1248547123615cc37a85110cc204842ee861b0876094c12dc0e70d920c62129c9f511f21e9c15e838b06a9092610a802f16be16ac115821500d20924017803303622aec31f81270fda216411d88c7001627ec25d843b0a4e0762124c02f03620fb426781e90176039c08b8111049227d447c82cb057a0e2c3808001042d092601781b10066192c1d68a390a220906330823388760482117c6010b5508ae10a802f0352086c48c81b4842b08ac10a806909ce039462980330c960eb419187dd058a27d43088151106612ac1ed8de50bda0482115c06909ce158a111c76f10bd087647c8150842b01b403441e983d20c62067c0cf0b29082e258820788a605ba0acc44b159502b62c883b5077607e4105838907160b2c13a857902aa0564056869a80ab17a428e80550796111a0fec13d137903f629384f7084a00cc325881f1836205c07e8003040e07f207ec3ad074e0fec1fb80fd0f32052c12c814283fb13cc19687db058a2adc4fa81fc841f050c3304207806620743ad864b075a13342698799036223fc1c0838b07120bd407881110d8602ec2c084b1007e31b2100c0030b5507f60a18982811b0234190881a811b0cb405d830701d2023454141f79992206a02dc05b0035079e1b1835f0566099c0f381ed04d9079e248836283cb16fc1ec418183521d9c576886716b6079410288650cc214446b986f10b2a0f440c0886f091227cc25e82c10482091c10e810d04421c320c0c1a90cc214440c081a5019a15c4088853f01e2162a0f2c17d10ee18cc3208aaf163206060d481810cc100e65bc80cd051a06845a8803883bb041c20b849b055a16bc43741d582e219820c0c353027e06020e3c0e30f91070e18084ac813f038c04f84aa837f01dc2c741bd8a1a044a038c0711835043e1cf810e837705dc330418f8992063c0894145827e05120d9c0411802274206dc3130616036c17e870c830307c45a2407380e612920bec095060a206a0b5c13d14ba12ec49e406180c20a4a0a2c3531689018e0a28062803705ac00d416982d2006a0bbc37f003505c6230801a82cf06f400d405b80b6006a0b1c1630035056e0ad801a82bb071c00d41578386006a0a8c5390035050e1b7801a81c3038400d406180c2006a09fc53b003504f609f801a8277057400d4139827a006a099c13b0035048633185308227198c297410f8cc606fa084c6630c3100462ae801081f3156c00840ed8cee) (q (ReplayFast.packedGroup 6 0x177432385910b1e07bc1e48319063602ec26789d110cd028e0d289ef10ce133c63d81e8812b06944728c19092e1d9c47180f5012a19842ee8bc50b22163c0f786f716460c6204ac767092e2194288804913de170c386807703ea1652047c1070c960d1a042c17702a219842ee8a5704b6206a03dc86500da0844032807b034a239406689f11686146c58c8b590222219c43780530c6603c4602853f0a4a162a03dc21100da01fc083876710ca0194047881b0c36192c0bb8085096628f403d80a3028a196c04a85c3014e07bc18c893d02c6098c14840a7833a06bc32088650ece1654576859107a2024c30f8603048e1a140868b58814705dc07e86610bba191c2c880f903de143c0ad8318812b28bc3b38865011e206c1028511028a27bc2ba8d730ae2170c433847d012a07d40eb80a90b1a0b6a04ac46f0b2a16441e4861d0c460a9c12383dd1a290216036807f0422019408387670c36192c278886f012a01ec042811f10ce029c288813f02b2279c24380a30821029e0bb82110c3603f426c8acb014e121a04ac76710ca0194047881b02ee041c04a819301fa144432d89f3157e060204ac6430ece2194047881b02ee08145178221012a19842ee8bc50166075c2c840b38912189c315847708fa02e42b385491ae6127204ac8650ece14440a2865b1ae6170c1388180811f080c53980d316b6146404e407f829601b41088b2101c901b6099806d00fe2c7c108407f80fe01b40ff821b011e2abc04a815101ce0bcc33085dd0b260f2425584e7024a082a04ac26f0695023e03f8307030602ca03fc13300da0b1410889f500da04cc108807f155e006203fc13300da08440f9814b03fe0b142f38abd07760f7c0478283033e11d4154827f144901b603f8065012a01b41b2409580fe01940998211012a050c0af801984de00620afcdb10421050e1088db1029502560a6821102ee054402e866104de17742218095028600620a6c0290f31050e16980e3147e050c1018b2b103e139c0e141439bbe164a04ac18302a208440a587b305a6038c2568941147e225a03fc1330422125c0a1807f04de0d2c16989f5028602541918036812b050c04a8345028603842724143892e04cc108801d03e638141088133092e00740a1814b042205dc24b801d03e6060c0a6866106a604fc6a480ad05dd053624b801d0f16221c16981f30406177420484f715f60eec31382a90cfe05fa0a5c18304de236a0a1c183092e00744244133828604cc0a580b70f3d052e108881b0406052c032883514ae17740a68661009202b4010414d86da00820a5c0d90a362802099c13302872abc5d441338f3e02dc41a81330bba206c0bb8661028a02b4482884c8267295c40d40cf8362005c2c88217019e147445840eb81d6073a093c4ff1031048e37b858e81030c8434a80e70101046e2218b6c821f03ac24940fd8c62019a072c17d10ed02de1918834815b03ac23c40a18386270427381e4813f0ff44104061887e018200dc13d00b6006c1cc828506c102660ef858a80df02845c2811080c72974099835e80ab16f40bd4053834a15c201fc1a5123500be23880548057063440f84f308ee12cc1fa4003806600fc31f80690056014c3ad881f00c6000c2ee843b09de03f440c8387049d000e1d3881f005e209c2a38b2d1032000c0a8820e800700cc1d3863f0eb620740d58cd9169a15cc37a809908de27ec00189f51b2a1f6c15c84db08062d72017c81f074e1d6c40e802f0356336403780991b4e206204cc033074e18fc32583ad02460db402e85110a4e046c2b88575085e11c42e181f115ca1c241d8406f903e00cc10083a6805f05440e3802f11fe0e1c107881880c700cc029806310320eb404c83f680c701a4031815100660eb41fb8053103e192c0a18661024217740378071104e02b41fd80e302da081c04f40ad859a2d5c1ad803307e618143ad881d0c7e00bc556847308f602dc2a680ad08621c22038c4cd00e101be03481510286198402e806f027a306c22e8a1a816f00cc31f8423059a0fcc55683b90c0a11cc0cd876880df0174270406380660eb41fb8053103e01a424b864b00c604841e0806f06da017460d84cd104e31cc0b240ad8066192c1d6838105ea205a037c3ad10320e1c5a583b305920a5c6c14063875a0b344db876f07761f6c0d18817065a0b22029c05300660eb405b80330c960eb402bc61b0241014e1d6804b059200cc03483a707820fec1fb8cc90016014c056805680a70fec1e08052805700cc01f8069075a00ac19783a707820fdc031806f00163324056c36d05ca124c629838101760c3431c8af3085101be0318033075a0e9c1fb806907820cbc056836d03b201bc02e85dd076d02b624b876f06b61f6c4708381102e10a4520817880c700cc1d683a707ee018c66489291031018e0348033075a0e9c1fb806310320266589816480c70f04197802900a6015e0a684fe80a7038c0bb8c5305c900ae034803f00a600bc02581b1039a00cc025875b103a06c41f684970c960eb402b806306da017409185110a4e05440908575085e336430d85c30e46163c015843300ed018e0d880630a2214d429381510aea10bc66c89f511f202b42e180990bd21c22031c4cf09520f240e0405780961d6c0d880330c960eb44138547123615cc37a8511102e) (ReplayFast.packedGroup 6 0x5417884fb0016206c16481a908760ac414980290632058c330405f8d160cdc40d405d8d1613ea02cc68b0fc1015602881ca808701a4021402f82ba0efc041825f06c1002600488be802b015400a802f0666095a017c0150016000c04587e0802b00545578059005e1f6c193881680b3002c00181f700290146028800a80ab2abc00a40518066010e34380e4805f332400a402d8dfe1c1c2e785a70ca2152c5b0401d87ca2acc37f8c9f0365005600a802c802f000c20e8b02802b005c00a800b00062dcc43a40158d16014400e8043034a002c001801510ca1d9c14387e118320b1c60b8cd9106a015402c8867055600bc10b82bb17fe0e04572867280b3002c0d28cd9183201941f6837110de00fc28e80770b29015660b8ab70b2a17a42be80771792274c10f8c9c80a31a2c00b800b0006022a00ac68b002900a6066894507a600a2022c06902690076345800b0006005c10d85cd008a005403281511639005600580030086173451e8017008a1d9c4328015001618fc2c885dd0bd2178c1ce8aed06421f841638051109a0f6c2888d730039014632a814116f609345ca868c808b0c8414340438d16002c001801705920c8c2e6402d8016000c5b84029834a146c0668b4e803f21943b380070591007600e85bd00aa0d042a3860b0125007632987130e1a15bc10f8582802f005c416800b00061a2c40d40178016000c00a801916e216ac005863f182e000c1048a570b2a035c2f483c3003e007434587b1002e00a401683128053035c1e7401f8016000c00e83290b9900760058003000a21d200cc00509f5005e069809c802b005412a800a802b002c019886b0c9d004e28d80cd018a0522005c0dd0015004634388488017084400a800b002e006400980110b56219c23b85e710ca1d9c664859103f200bc2c782cf0c4a18ac14e85fb04ea250c3cf81a503b61af434280bd025a053a009c019002e002c00a8211002216ac1f688650ece08dc009801d0f3d004e2f381a50b2207e42c788e5059e007c1258013093d007e0618b18803b33244a14019802e002c10889ff0023004400a4017802e006440d808b0029006600b801f0015005e00c800b002a08dc00b826f09f6179c00e815101ce117a00ec4d700c9005e00b82110032002c00a8237003a125c13784fb0bce332416687990eb606c4556847708fa11d41dc83f30552037c01484628033005419b80190016206c00fc20904de277443a4019802a0cdc00b82110016005411b801d02a2038c13784fb199226dc233881e802f01ec00a400b802a002c008c26f0515002e0088015046e084402281ab00f6192c00c801f06420ac40d4879b09f2017400b83190176002c2c4842f085235f4036811711ca19841f685dd005703cc014c0130b1d007e03d80190356007424b8029029a1d6c40e881711ca00ac1b683bb17d60ed409382c307020e142bc85810b4e1bec35880430bbe163c5ad801f07aa11dc635805f0c4900ae00e8029035623940a6881d0eb6125c02e80eb024e23e40cb83bb17d60a6c2bc85810b4e1bec35887350086170c2ef858f16b610bc1e4801f07aa0c6c1f6802a808716d428a813102a60554064805880330cdc0d5829707760ed416b801906da049c196875f106e047200cc29703560ed400e805d0032010c47e80bb085e149c04a40438702073c0934019852e010c0d583b507760b5c16182b9088619842888081024e0bec1c288f303de0a4c0288155069a2dfc00c86e4810302b4257849880f708dc0c181ca808b00441088015046e060c0e5807b008a0c8404084f8808b05dc022815100ba00a40a68661102e06c42ee8443085e16442c781ef0792270405d800b022208a40f680f101420c740768a1a80f705dc1088337003a05440718d350cc101b61088079013603e45278a1a802300540368a3d002220d4190881b01620db408780ad064900460368a3d020e01ec032801502ee054433085dd0c8e16442c781ef0792270449e8835045212e4050850f01da004407c8104814304e409d82e9028d026e2798c1a812b026c330407b84220054036807b011f206c045c321106901ee43280d300f601fe28d8b0f0b6e25145398d73180a0f4c0fd802480f7042c59d406d802a08dc09a879e809708dc09a4019865a1d7a00ac211003201ec00a807f08d61f8200ac0190fc2084403d804b0fb609740da81b1020e1d4c3f1826f011602d402e84fb11ca01b433085110a4e27bc5d28b6d0b8602b43ef89ed176a0eec0978153070629240648187002a1662036c7e100961f6c5fa87f504de13ec0da81b1002e1f8c2ee806d134a13dc2c881ef0b1e0c6405d800b022e074c214801307e219040c2407b80321f84108807b00fe1e5466487db036a179c16689f501c2153a03dc01900f601fe13784fa80f700643f0879500f6023c04a807f0fb5025610881ab0ea61f8c1da83bb0fba0b5c08e87df06da03aa047c79502ee05440718661014201b203dc07b00321f841088795003a01fe19187dc80f700640c187f480db10fc08d4019842201b400c8aaf17fa2ea200cc06d020e01fc108807b175a005c032801904de06a404580b5011e03ac42f408f83622aec5de8bb511f227d419885a70702075c37e80ce80f701b41088b2100fe01b4108807b010a069404781a9012a21bc05185110cc2)))) (q (q (ReplayFast.packedGroup 6 0x27e4190881c802700bc00e8013064e1d4a009c0270016005c31f800f092e01a404b80350a3606940668b19128a2e9450288e50c760f4c2de803b190a19bc37582a505360a845ab8627002616340f04035805e0c7c01a403b8016005c31f800f16f62de404b801d092e01a400a82d916ae1a1201ac035003a00ec3ed4035801e005c0058097005e0074013863f092e01a400a80d3008a0cac07b859103de07ec106803500aa32140298b790121015600580170c7e003c1958097004e067403a4053803a1f7c01dc327005d00d609b8397064e11e403181fd05c201845b6402f8016186c24b81c5106e1d7c0178817066600743ee402f804e003c069807f002a0074013800f002e1f74173800b0c7e034c1958097008a03dc2c881ef003620cc32a8b7916f62e5433a401b81aa018424c8b2706a604f40ec801b02ce00ba00ec00b002e003c30d864b024200d400e805300760c7c3ad4053806a007418f881c807700d400e80150076035418f8819072e183201ac00b092e01a441a801d004e005406a8035167e1d6c55f8242806b20dc0058017001e009c10280970076015428d80c5034a03345a18053006a04442a586c701f500ee00580170c7e003c013823b012e08145bc8b7b007619fc01a81f50d1e12340608303080e0a04195865c80771b6c2c0803b05aa1c8202ac015083500d60f5867e804f015401a800b092e01a401382c90646206a02ac00b092e01a400e8027026a0b22013c035006e0ca401a401d8406009c121801c806b002c24b8069006a20d43cd804f866a205a01ac00b0c36125c01a81c480870cf43ee4035806a1f7419e879a806b080c3af801d004f0bfc063830e803b003c00b800b036e025c5ad859507a2036a00bc0170016125c02140179092002c24b806901ca005c18f81f2802f003c00b801d00aa033428d82031401007600b849700aa0054005806901ca212418f810703e602944c98ddb0622218200bc4970f66002c0348ded01c9003e007800b002e01a402c400f802e003c19c8064801f009c00e816d0672003c005801700d22c0c0b880150c62213405b881b05f6080c0bb800b0ece2194122804f178a01c45ad830f0176031c0b4812b0069013e00a85dd037500d617d82030016195400a82050d361a5c56486db06b2089c1c780350af100760138015003a002c19c801700d218c200ec3390016005c034884d001e0b2411b82050ece21940138b03048a05c4033819309da138c027805b0bba340c5e28071003a219c20683a908290076020806d07f2045434f801c80b70054013817703a900e6215882c801f0ce4005801700d21f8441a800f065a02ba007c3390016005c0348835002a009c0bb81711606003c01c884d08b205ac02d81e306bd011636a863b0e1e16344df40398072002c00b80690672206c069802710ca06e431f82fb16f22d444be885500de07ec17c863c801f00e4005801700d20ce440d80d3106a2c0c00a802702ee1d9c432863f0326003c505829508b2213417d8b5112fa1b540d681288073002c00b806906721f84190800b0672005c03487e1066e13e2013c339004e00e40058017008900e6013800b002e01a43b3886500ca00e440d80d904062bb4581886709d620d418782fd05fe08142c8869b0d461c743838517148e21bc1f080ff18ea15ea01cc027002e002c01c861b0646071201cc00b002e01a458140278016005c034876710ca019400a82c9019a009c40d8b030c362d24426836d00721f8404082df0b22163c10681fb07a220d422c8073045a021428b807b010502163b3886509d227cc202870d10de170c08485848107005c03283d1001601a43b388650c7e0054222870d0bfa03bc2114073802e0194005806910ca1d9c1648027103601cc58140818bca177c36a863b05fa0bfc6ba870f0a2e109a039c00b007233bc1718a750c720bf417f8af3054a157a01cc20514ae080c66e85e50bbe1b5453982fd0a2e1c32013c017001601a4581861b004e0dcc3f0402780160b2400b806500d22c0c0668205004e144425184a7034e2c2c3b3886507da01cc0ee402780160b2400b806500d22c0c06681a1040a1d9c432863f002a009c1a481d90bba191c5e2858f09ee0f4401c807b819a18fc0ca807584322bfc211870c80731d9c4328c85151a189c16086f2804f002c1648065019a0814034876710ca18fc033884d032600e45bc8b51022e04440fa823d05f22d5c1f140238046009c6d4875a802f005c19c80150016000c1e0807b103601d4042407b8672002c001801503520f045818017127a198421485dd00e101d600a802116820762038c00b0c0208e42c8406d85aa0ada02fc203002a02ec187874905f6155a00bc00b002e0ce400187e0809708bc04840178096005a019c03301c9005e0058339002e0cbc00a80030782017c40d81a900d9017e00b83390016000c1e082c9065e0054183805f016205dc036c6610bba0ebc323405f87820cbc0ec836d0c8e314c0f380e902d5005e00b804b8672002c001804a802f002c001801680b30ce407240178672023c19c83c1015e005400b80b1106a05dc03a801500b1005e1e088670016005c00a81d900e221bc63985aa80b3023449e401789f6005c005401989f6006434580648053292c0c784c2803313ec00580690032016427d805f0d16) (ReplayFast.packedGroup 5 0x64635801d13dd00660078009034a2aec40f8019017a03d408880ab104d009e005800f0012069455d823b11ca18fc2ee8175103e009c2a382130c3a15ca013c00f0016209c13e84cf00521982011c017063e0dda00bc0171069006e0078009034a002c66c801508421c8c2208574802f0d94005800f0eb200240d28abb0b5608ec2e44011801e002c31f8009034a336455d8c190026211c41c88e5020621042a3821301ea15cc2fe870d0c3a01dc0fa85968013002c004803300260024032800f002a002c325817702010026009800910fa0f0c1e38015001605442c785dd03b220dc427831f046a2072004c015026e004400b800902a20c7c34382a313262c7200bc0170026003c005801b0eee008c2d5823b0629008e008801b00260c9c3f5401b802e003c0058011002a04dc1d68151063e1a2c00d80230b5608ec1de882d00d60bec2ca8987061d006e0058015001e017431f8151026e0eb42d58601054e035c00d85471352046425b80310392260c048401b801618fc00786010112035c03e82a70cc2177464189850c4e0f8423a847d053200b2008c011002620fc00d8151004e00bc02f8c89197d00be00a80b5102d006e009883f001618fc007805d075a0054013875f003609145bd804a803700542c881ef0fba0b9c00d8832804f054400a8137130500966b8856e803b1d6c005800f0a7e151c2b48025003a1bfc02089d11aba1a5a012c00b001e14fc2a3856707ca0c2400ec82708fe207a00cc0130245005e00b8329006d005e3cd8013107e054400a813702ae038c0b7866501c6054423340098012004e007800b092e01a400b863f002600640178865004a146c06282051c0a206c00e8323059227c40d280cd007e219c2b88111006a21ba012c015002e125c009802f001601a43b388650c7e003c00c8039040a18c4426865516f600ec1578b950d2e009c0128c270b020e3468840278016125c034802f10ca005c31f800f0026006400a8631109a19543b3803b055e08145ca86970d46151c608802701a100ee005849700d200bc51e4039803a002c24b8069005e005c009834b05920c8c002881a806b14fc2a580f1013100be00e800f092e004c00c802f17b21a2c01c402f80261a2c19487b0804f181c35c401d8016125c00980690b99004e007800b092e01a40138107003a00bc01a80130fc20c8440d80d30076146c58c89450b6e29cc1e98c05142500ee00580170c7e003c0138015092e041c00e802f006a004c03487e10642206c069832b0ece025c30d8177008a03dc2c882df007607ec106884d00aa116464285610c4a024405f86270ace333c04240358fc6)) (q (ReplayFast.packedGroup 4 0x2d6c00c884109a600343b286010b22021c28886290bca009200cc00b0c7e003c0048203002606640b9400d8406134c0068764802f010c000400d83e235f2003c835009e00060048013001e002c00b80010eee001c3d44001802e0024007800b0002003400f4011800a0482006c037002a0354004809f0161000600b8009001e002c00f879b002a005c06a8009001e002c065875f000a00044e9884704760042000c009001e02c400281a50196045c0888b490ebe004c27d88e5001a0004015400d801e00240d2800b11ca336400a847718d627bc01e854b0a22321469781d88003003c005800911ca336400a85dd0bbe1c7433085d30c2e1aac28886d30d5e2e942ba8c05008e00340008cb4802f004c00b801900ca0c7c4124019802e192c007800b0032206c02b800f00160b2400481a5002a0c843f08cd9183206a43258875003a006c1f689d3008201e405d8115063207a407881ef09e62c742658527042e0644089401b802a21d421d800f0012069401180270036147447b858e804f004c00a8421037d008e2e180490cc1007600a800b001e0c843f082c9001200744e980bb089d007600a843b0016003c0d48009034a219c1b8886f1a5600fa00cc01706ea008c18f800f001600240d28c191576005406a868b105a239411d8027178a) (q (ReplayFast.packedGroup 2 0x8400440058016000401986870545000e000805110910006001800110ca001418f881d064e0132002c003106e0002001c003001500060098001000a0194194883e800b00043258005001a0c8c003881a801b00141948000800b001441a4007801e00440054005800e0004007800b002e080c3af8005108e) (ReplayFast.packedGroup 0 0x3002a002c000803301aa027c001800500160004019831f03e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295883 : (runProg 6 (evenMask 217) (s2295883,get4 s2295883 0) p2295883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h58 h62 h64 h66 h73 h92 h113 h126 h128 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2295883 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4003,(R u1 Z5 1),(R u1 Z5 1)⟩,Z878,Z1848,Z2811⟩,⟨⟨(R u71 Z332 71),Z4089,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1101 u30 30) u150 150),Z2034,(R u128 (R u126 Z3294 126) 128)⟩,⟨Z538,(R u57 Z1253 57),(R u37 Z2287 37),Z3645⟩,⟨(R u7 Z725 7),Z1553,(R u128 Z2481 128),Z3926⟩⟩,⟨⟨⟨Z88,Z4023,Z88,Z88⟩,Z924,(R u37 (R Z1888 u5 5) 37),Z2869⟩,⟨⟨(R u71 Z365 71),Z4117,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1143 7),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3325⟩,⟨(R u92 Z588 92),(R u92 Z1422 92),(R Z2353 u62 62),Z3703⟩,⟨Z769,Z1592,(R (R (R Z2616 u49 49) u52 52) u179 179),Z3946⟩⟩,⟨⟨⟨Z161,(R Z4042 u27 27),Z161,Z161⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 Z1913 37),(R u57 Z3001 57)⟩,⟨⟨Z444,Z4139,Z444,Z444⟩,Z1189,(R (R Z2195 u44 44) u171 171),Z3390⟩,⟨Z641,(R u92 Z1440 92),Z2383,Z3823⟩,⟨Z795,(R u128 (R u92 Z1645 92) 128),(R Z2699 u114 114),Z3965⟩⟩,⟨⟨⟨Z293,Z4062,Z293,Z293⟩,Z1054,(R u37 (R u7 Z1971 7) 37),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨Z478,Z1210,Z2260,Z3519⟩,⟨Z687,(R Z1497 u125 125),Z2432,(R Z3906 u27 27)⟩,⟨(R (R Z833 u49 49) u145 145),Z1787,Z2757,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4008,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 Z882 50),Z1854,Z2821⟩,⟨⟨(R u7 Z336 7),Z4101,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1122,(R u57 Z2067 57),(R u128 (R u126 Z3304 126) 128)⟩,⟨Z547,Z1296,(R u101 Z2304 101),Z3661⟩,⟨(R u71 Z742 71),Z1562,(R u121 (R u113 Z2532 113) 121),Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4027,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z945,(R u101 Z1895 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z386,Z4123,Z386,Z386⟩,(R u7 Z1149 7),(R (R Z2164 u105 105) u122 122),Z3352⟩,⟨Z594,(R u92 Z1426 92),Z2362,Z3745⟩,⟨Z773,Z1603,(R u113 Z2632 113),Z3951⟩⟩,⟨⟨⟨Z185,(R Z4047 u27 27),Z185,Z185⟩,Z1019,(R u101 Z1932 101),(R u57 Z3013 57)⟩,⟨⟨Z451,Z4144,Z451,Z451⟩,Z1195,(R (R Z2220 u105 105) u123 123),Z3425⟩,⟨Z656,Z1447,Z2389,Z3868⟩,⟨Z799,Z1712,(R u37 Z2710 37),Z3970⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4068,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1064,(R u101 (R u71 Z1997 71) 101),Z3229⟩,⟨(R (R Z487 u66 66) u73 73),Z1220,Z2265,Z3550⟩,⟨Z701,(R u126 Z1533 126),Z2439,Z3910⟩,⟨(R u65 Z849 65),(R Z1814 u97 97),(R u50 Z2772 50),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4013,(R u1 Z38 1),(R u1 Z38 1)⟩,Z891,Z1868,Z2832⟩,⟨⟨(R u7 Z340 7),Z4107,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1127,(R u57 Z2080 57),(R u128 Z3315 128)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1313 u30 30) u58 58) u154 154),Z2329,Z3668⟩,⟨(R u71 Z751 71),(R Z1574 u27 27),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4033,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z958,Z1905,(R u57 Z2919 57)⟩,⟨⟨(R u1 Z396 1),Z4127,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1167 71),(R (R Z2168 u105 105) u122 122),Z3373⟩,⟨Z609,(R u92 Z1430 92),(R u126 Z2369 126),Z3754⟩,⟨Z777,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2680,Z3956⟩⟩,⟨⟨⟨Z247,Z4053,Z247,Z247⟩,Z1030,(R u101 Z1937 101),(R u57 Z3116 57)⟩,⟨⟨Z455,Z4150,Z455,Z455⟩,Z1199,Z2252,Z3445⟩,⟨(R Z674 u142 142),(R (R Z1469 u30 30) u157 157),Z2404,Z3898⟩,⟨Z810,(R u50 Z1729 50),(R u101 Z2729 101),Z3975⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4072,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1076,Z2022,(R (R Z3234 u64 64) u191 191)⟩,⟨Z493,Z1226,Z2272,Z3611⟩,⟨(R u7 Z707 7),(R u126 Z1539 126),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3918⟩,⟨Z865,Z1822,(R u126 Z2793 126),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4018,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z913 u66 66) u114 114),(R u37 Z1875 37),Z2856⟩,⟨⟨(R u7 Z344 7),Z4113,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),Z2122,Z3321⟩,⟨(R u92 Z575 92),(R (R Z1339 u89 89) u122 122),Z2340,Z3691⟩,⟨Z762,Z1581,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3942⟩⟩,⟨⟨⟨Z157,(R Z4038 u27 27),Z157,Z157⟩,Z971,(R u37 Z1909 37),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z405 1),Z4133,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1182,Z2188,Z3384⟩,⟨(R Z625 u5 5),(R u92 Z1435 92),(R u126 Z2374 126),Z3813⟩,⟨Z782,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2692,Z3961⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4057,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1046 u5 5),(R u101 Z1941 101),(R u57 Z3124 57)⟩,⟨⟨Z459,Z4161,Z459,Z459⟩,Z1203,Z2256,Z3495⟩,⟨(R (R Z678 u30 30) u142 142),(R Z1473 u157 157),Z2414,Z3902⟩,⟨(R u1 Z819 1),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u101 Z2742 101),Z3980⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4078,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1095,Z2029,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z514 u27 27),Z1234,(R u37 Z2278 37),Z3633⟩,⟨(R u7 Z716 7),Z1543,(R u128 Z2467 128),Z3922⟩,⟨(R u50 Z871 50),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2806,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4005,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u50 Z879 50),Z1851,Z2813⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4093,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1102 u30 30) u150 150),Z2050,(R u128 (R u126 Z3301 126) 128)⟩,⟨(R Z540 u73 73),(R u57 Z1254 57),(R u37 Z2290 37),Z3647⟩,⟨(R u71 Z733 71),Z1555,Z2483,Z3929⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4024,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z938 u27 27),(R u101 Z1889 101),Z2875⟩,⟨⟨(R u71 Z367 71),Z4118,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1145 7),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3327⟩,⟨(R u92 Z589 92),(R u92 Z1423 92),(R Z2354 u62 62),Z3704⟩,⟨Z770,Z1594,(R (R (R Z2618 u49 49) u52 52) u179 179),Z3948⟩⟩,⟨⟨⟨Z162,(R Z4043 u27 27),Z162,Z162⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 Z1914 37),(R u57 Z3002 57)⟩,⟨⟨Z446,Z4140,Z446,Z446⟩,Z1191,(R (R Z2217 u105 105) u123 123),Z3412⟩,⟨(R (R Z647 u69 69) u73 73),(R u92 Z1442 92),Z2385,Z3824⟩,⟨Z796,(R u37 (R u1 Z1666 1) 37),Z2700,Z3966⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4064,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1056,(R u37 (R u7 Z1973 7) 37),Z3211⟩,⟨Z479,Z1212,Z2262,Z3524⟩,⟨Z696,(R (R Z1498 u89 89) u125 125),Z2433,Z3907⟩,⟨(R u65 Z840 65),Z1788,(R u50 Z2760 50),Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4009,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u50 Z883 50),Z1865,Z2824⟩,⟨⟨(R u7 Z337 7),Z4104,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1123,(R u57 Z2070 57),(R u128 (R u126 Z3305 126) 128)⟩,⟨Z551,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u101 Z2311 101),Z3663⟩,⟨(R u71 Z745 71),Z1563,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3933⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4029,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z948,(R u101 Z1896 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z389 1),Z4124,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1151 u151 151),(R Z2165 u105 105),Z3353⟩,⟨Z599,(R u92 Z1427 92),(R u126 Z2365 126),Z3746⟩,⟨Z774,Z1604,(R u113 Z2636 113),Z3952⟩⟩,⟨⟨⟨Z186,(R Z4049 u27 27),Z186,Z186⟩,Z1023,(R u101 Z1933 101),Z3052⟩,⟨⟨Z452,Z4146,Z452,Z452⟩,Z1196,(R (R Z2222 u105 105) u123 123),Z3427⟩,⟨Z663,Z1458,Z2392,Z3895⟩,⟨Z807,(R u50 Z1724 50),(R u37 Z2714 37),Z3971⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4069,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1067,(R u101 (R u71 Z1999 71) 101),Z3231⟩,⟨(R (R Z488 u66 66) u73 73),Z1221,Z2267,Z3560⟩,⟨Z702,Z1534,Z2444,Z3911⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z1817 u97 97),(R Z2777 u62 62),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4014,(R u1 Z39 1),(R u1 Z39 1)⟩,Z892,Z1869,Z2843⟩,⟨⟨(R u7 Z341 7),Z4109,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1128,(R u57 Z2083 57),Z3317⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2330,Z3670⟩,⟨Z758,(R Z1578 u27 27),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3939⟩⟩,⟨⟨⟨Z141,(R Z4034 u27 27),Z141,Z141⟩,Z961,(R u37 Z1906 37),(R u57 Z2921 57)⟩,⟨⟨(R u1 Z398 1),Z4130,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1169 71),Z2170,Z3375⟩,⟨Z618,(R u92 Z1431 92),(R u126 Z2371 126),Z3756⟩,⟨Z778,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2681,Z3957⟩⟩,⟨⟨⟨Z264,Z4054,Z264,Z264⟩,Z1032,(R u101 Z1938 101),(R u57 Z3117 57)⟩,⟨⟨Z456,Z4152,Z456,Z456⟩,Z1200,Z2253,Z3446⟩,⟨(R (R Z675 u30 30) u142 142),(R (R Z1470 u30 30) u157 157),Z2406,Z3899⟩,⟨Z811,(R u50 Z1732 50),(R u113 (R u101 Z2732 101) 113),Z3976⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4074,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1077,Z2023,(R (R Z3235 u64 64) u191 191)⟩,⟨Z494,Z1227,Z2274,Z3612⟩,⟨(R u7 Z710 7),Z1540,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3919⟩,⟨Z866,Z1825,(R u126 Z2794 126),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4019,(R u1 Z43 1),(R u1 Z43 1)⟩,Z917,(R u37 Z1876 37),Z2859⟩,⟨⟨(R Z360 u136 136),Z4114,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1137 7),Z2124,Z3322⟩,⟨Z576,(R u92 Z1373 92),Z2342,Z3696⟩,⟨Z764,Z1582,Z2594,(R Z3943 u27 27)⟩⟩,⟨⟨⟨Z158,(R Z4039 u27 27),Z158,Z158⟩,Z976,(R u37 Z1910 37),(R u57 Z2928 57)⟩,⟨⟨Z440,Z4135,Z440,Z440⟩,Z1183,(R (R Z2191 u44 44) u171 171),Z3385⟩,⟨Z628,(R u92 Z1436 92),(R u126 Z2375 126),Z3816⟩,⟨Z785,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2693,Z3962⟩⟩,⟨⟨⟨Z287,Z4058,Z287,Z287⟩,(R Z1047 u5 5),Z1957,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z460,Z4162,Z460,Z460⟩,Z1205,Z2257,Z3500⟩,⟨Z679,Z1487,Z2420,Z3903⟩,⟨(R u1 Z823 1),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u113 (R u101 Z2745 101) 113),Z3981⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4082,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1097 u30 30) u150 150),Z2030,(R u128 (R u126 Z3291 126) 128)⟩,⟨(R Z519 u27 27),(R u57 Z1242 57),(R u37 Z2281 37),Z3635⟩,⟨(R u7 Z719 7),(R u126 Z1544 126),(R u128 Z2471 128),Z3923⟩,⟨(R u50 Z873 50),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2807,(R Z4000 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4006,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u50 Z880 50),Z1852,Z2815⟩,⟨⟨Z334,Z4095,Z334,Z334⟩,Z1112,Z2056,(R u128 (R u126 Z3302 126) 128)⟩,⟨(R Z541 u73 73),(R Z1256 u27 27),(R u37 Z2291 37),Z3649⟩,⟨(R u71 Z739 71),Z1556,(R u121 (R u113 Z2525 113) 121),Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4025,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z942 u27 27),(R u101 Z1891 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u71 Z368 71),Z4119,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1146 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3328⟩,⟨(R u92 Z591 92),(R u92 Z1424 92),(R u126 Z2358 126),Z3742⟩,⟨Z771,Z1595,(R (R Z2620 u49 49) u179 179),Z3949⟩⟩,⟨⟨⟨Z163,(R Z4045 u27 27),Z163,Z163⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u37 Z1915 37),(R u57 Z3010 57)⟩,⟨⟨Z447,Z4142,Z447,Z447⟩,Z1193,(R Z2218 u105 105),Z3417⟩,⟨Z652,(R u92 Z1445 92),Z2386,Z3854⟩,⟨Z797,(R u37 (R u1 Z1672 1) 37),(R u37 Z2703 37),Z3968⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4065,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1058,(R u37 (R u7 Z1974 7) 37),Z3225⟩,⟨Z482,Z1215,Z2263,Z3545⟩,⟨Z699,(R u126 Z1530 126),Z2435,Z3908⟩,⟨(R u65 Z843 65),Z1791,(R u50 Z2765 50),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4010,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u50 Z884 50),Z1866,Z2829⟩,⟨⟨(R u7 Z338 7),Z4105,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1124,(R u57 Z2074 57),(R u128 (R u126 Z3306 126) 128)⟩,⟨Z557,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u101 Z2317 101),Z3665⟩,⟨(R u71 Z746 71),Z1568,(R u50 Z2560 50),Z3934⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4030,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z952,(R u101 Z1901 101),(R u128 Z2903 128)⟩,⟨⟨(R u1 Z392 1),Z4125,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1163 71),(R (R Z2166 u105 105) u122 122),Z3359⟩,⟨Z600,(R u92 Z1428 92),(R u126 Z2367 126),Z3752⟩,⟨Z775,Z1606,(R Z2645 u123 123),Z3953⟩⟩,⟨⟨⟨Z187,Z4050,Z187,Z187⟩,Z1025,(R u101 Z1934 101),(R u128 (R u92 Z3096 92) 128)⟩,⟨⟨Z453,Z4148,Z453,Z453⟩,Z1197,Z2250,Z3430⟩,⟨Z665,Z1463,Z2394,Z3896⟩,⟨Z808,(R u50 Z1726 50),(R u37 Z2716 37),Z3972⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4070,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1072 u69 69),(R u101 (R u71 Z2000 71) 101),(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z490 u66 66) u73 73),Z1222,Z2269,Z3609⟩,⟨Z703,(R u126 Z1535 126),Z2450,Z3913⟩,⟨(R u113 (R u65 Z856 65) 113),Z1818,(R u126 Z2781 126),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4016,(R u1 Z40 1),(R u1 Z40 1)⟩,Z895,Z1870,Z2850⟩,⟨⟨(R u7 Z342 7),Z4110,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1129,Z2086,Z3318⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u92 Z1326 92),Z2333,Z3689⟩,⟨Z759,(R Z1579 u27 27),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3940⟩⟩,⟨⟨⟨Z155,(R Z4035 u27 27),Z155,Z155⟩,Z966,(R u37 Z1907 37),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z401 1),Z4131,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1171 71),Z2183,Z3380⟩,⟨(R Z620 u5 5),(R u92 Z1432 92),(R u126 Z2372 126),Z3757⟩,⟨Z779,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2682,Z3959⟩⟩,⟨⟨⟨Z267,Z4055,Z267,Z267⟩,Z1034,(R u101 Z1939 101),(R u57 Z3118 57)⟩,⟨⟨Z457,Z4158,Z457,Z457⟩,Z1201,Z2254,Z3469⟩,⟨(R (R Z676 u30 30) u142 142),(R (R Z1471 u30 30) u157 157),Z2408,Z3900⟩,⟨(R u1 Z814 1),Z1734,(R u101 Z2736 101),Z3977⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4075,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1088,Z2025,(R (R Z3236 u64 64) u191 191)⟩,⟨Z497,Z1229,Z2275,Z3613⟩,⟨(R u7 Z713 7),(R u126 Z1541 126),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3920⟩,⟨(R u50 Z868 50),Z1831,(R u126 Z2799 126),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,Z918,(R u37 Z1882 37),Z2862⟩,⟨⟨(R u71 Z361 71),Z4115,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1139 7),Z2126,Z3323⟩,⟨(R u92 Z578 92),(R (R Z1393 u89 89) u123 123),Z2344,Z3699⟩,⟨Z765,Z1590,Z2613,Z3944⟩⟩,⟨⟨⟨Z159,(R Z4040 u27 27),Z159,Z159⟩,Z982,(R u37 Z1911 37),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185)⟩,⟨⟨Z441,Z4136,Z441,Z441⟩,Z1184,(R (R Z2193 u44 44) u171 171),Z3386⟩,⟨Z629,(R u92 Z1437 92),Z2377,Z3820⟩,⟨Z787,(R u128 (R u92 Z1639 92) 128),(R Z2695 u114 114),(R Z3963 u27 27)⟩⟩,⟨⟨⟨Z288,Z4060,Z288,Z288⟩,(R Z1049 u5 5),Z1958,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨Z461,Z4164,Z461,Z461⟩,Z1206,Z2258,Z3501⟩,⟨Z683,(R (R Z1495 u89 89) u125 125),Z2424,Z3904⟩,⟨(R u1 Z825 1),Z1765,Z2753,(R Z3982 u27 27)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4085,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1098 u30 30) u150 150),Z2031,(R u128 (R u126 Z3292 126) 128)⟩,⟨Z525,(R u57 Z1244 57),(R u37 Z2284 37),Z3641⟩,⟨(R u7 Z722 7),(R u126 Z1545 126),(R u128 Z2473 128),Z3924⟩,⟨Z875,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2808,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4007,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z881,Z1853,Z2817⟩,⟨⟨(R u7 Z335 7),Z4097,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1121,Z2061,(R u128 (R u126 Z3303 126) 128)⟩,⟨Z546,Z1288,(R Z2299 u173 173),Z3651⟩,⟨(R u71 Z740 71),Z1557,(R u121 (R u113 Z2529 113) 121),Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4026,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z943 u27 27),(R u101 Z1892 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u71 Z369 71),Z4122,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1148 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3351⟩,⟨(R u92 Z592 92),(R u92 Z1425 92),(R u126 Z2361 126),Z3743⟩,⟨Z772,Z1597,(R u113 Z2623 113),Z3950⟩⟩,⟨⟨⟨Z164,(R Z4046 u27 27),Z164,Z164⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R Z1931 u166 166),(R u57 Z3011 57)⟩,⟨⟨Z450,Z4143,Z450,Z450⟩,Z1194,(R (R Z2219 u105 105) u123 123),Z3424⟩,⟨Z653,(R u92 Z1446 92),Z2388,Z3866⟩,⟨Z798,(R u37 (R u1 Z1677 1) 37),(R u37 Z2708 37),Z3969⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4067,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1060,(R u101 (R u71 Z1988 71) 101),Z3226⟩,⟨Z485,Z1219,Z2264,Z3547⟩,⟨Z700,Z1531,Z2437,Z3909⟩,⟨(R u113 (R u65 Z847 65) 113),Z1799,(R u50 Z2766 50),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4012,(R u1 Z37 1),(R u1 Z37 1)⟩,Z885,Z1867,Z2830⟩,⟨⟨(R u7 Z339 7),Z4106,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1126,(R u57 Z2076 57),(R u128 Z3310 128)⟩,⟨(R (R Z567 u28 28) u140 140),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2325 u105 105) u125 125),Z3666⟩,⟨(R u71 Z749 71),Z1569,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4031,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z954,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2908⟩,⟨⟨(R u1 Z395 1),Z4126,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1165 71),(R (R Z2167 u105 105) u122 122),Z3372⟩,⟨Z605,(R u92 Z1429 92),Z2368,Z3753⟩,⟨Z776,Z1614,Z2679,Z3955⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4051,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1028,(R u101 Z1936 101),(R u128 (R u92 Z3097 92) 128)⟩,⟨⟨Z454,Z4149,Z454,Z454⟩,Z1198,Z2251,Z3443⟩,⟨(R (R Z673 u30 30) u142 142),(R (R Z1468 u30 30) u157 157),Z2401,Z3897⟩,⟨Z809,(R u50 Z1728 50),(R (R Z2722 u49 49) u181 181),Z3973⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4071,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1075 u69 69),Z2011,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z491 u66 66) u73 73),Z1224,Z2270,Z3610⟩,⟨Z704,(R u126 Z1536 126),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3916⟩,⟨Z864,Z1819,(R u126 Z2788 126),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4017 u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,Z901,(R u37 Z1874 37),Z2855⟩,⟨⟨(R u7 Z343 7),Z4111,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1132 7),Z2117,Z3319⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u92 Z1328 92),Z2336,Z3690⟩,⟨Z761,Z1580,(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3941⟩⟩,⟨⟨⟨Z156,(R Z4036 u27 27),Z156,Z156⟩,Z970,(R u37 Z1908 37),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z402 1),Z4132,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1175 71),Z2185,Z3382⟩,⟨(R Z621 u5 5),(R u92 Z1434 92),Z2373,Z3810⟩,⟨Z780,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2683,Z3960⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4056,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1041,(R u101 Z1940 101),(R u57 Z3123 57)⟩,⟨⟨Z458,Z4159,Z458,Z458⟩,Z1202,Z2255,Z3471⟩,⟨(R (R Z677 u30 30) u142 142),(R (R Z1472 u30 30) u157 157),Z2409,Z3901⟩,⟨(R u1 Z817 1),Z1749,(R u113 (R u101 Z2738 101) 113),Z3979⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4076,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1089,Z2028,(R u128 Z3247 128)⟩,⟨Z500,Z1230,Z2276,Z3632⟩,⟨(R u7 Z714 7),(R u126 Z1542 126),(R u128 Z2464 128),Z3921⟩,⟨Z869,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2802 u114 114),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4022,(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,(R u37 Z1885 37),Z2863⟩,⟨⟨(R u71 Z362 71),Z4116,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1141 7),Z2135,Z3324⟩,⟨(R u92 Z582 92),(R u92 Z1421 92),Z2347,Z3701⟩,⟨Z768,Z1591,(R (R (R Z2615 u49 49) u52 52) u179 179),Z3945⟩⟩,⟨⟨⟨Z160,(R Z4041 u27 27),Z160,Z160⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1912 37),(R u57 Z3000 57)⟩,⟨⟨Z443,Z4137,Z443,Z443⟩,Z1187,(R (R Z2194 u44 44) u171 171),Z3388⟩,⟨Z635,(R u92 Z1438 92),Z2382,Z3821⟩,⟨Z788,(R u128 Z1642 128),(R Z2697 u114 114),Z3964⟩⟩,⟨⟨⟨Z289,Z4061,Z289,Z289⟩,Z1051,(R u37 (R u7 Z1962 7) 37),(R u128 (R u126 Z3200 126) 128)⟩,⟨⟨Z462,Z4166,Z462,Z462⟩,Z1209,Z2259,Z3505⟩,⟨Z685,(R (R Z1496 u89 89) u125 125),Z2430,(R Z3905 u27 27)⟩,⟨(R u1 Z828 1),Z1773,(R u50 Z2754 50),Z3983⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4087,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1099 u150 150),Z2033,(R u128 (R u126 Z3293 126) 128)⟩,⟨Z529,(R u57 Z1245 57),(R u37 Z2285 37),Z3644⟩,⟨(R u7 Z723 7),(R u126 Z1546 126),(R u128 Z2480 128),Z3925⟩,⟨(R u50 Z877 50),Z1846,Z2810,Z4002⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295883 ok2295883)
