import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1724135 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (lf 6715398561535624495238) (lf 1925325) (lf 139104127590573)) (node (node (lf 918828891648401540) (lf 126454307012636) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 119311307415701) (lf 8389615723)) (node (node (lf 5838659603) (lf 12482895930) (lf 5838659603) (lf 5838659603)) (lf 11585104751532957909018) (lf 6376087639) (lf 3293455)) (node (node (lf 14966579351) (lf 138553498501216) (lf 14966579351) (lf 14966579351)) (lf 12953559201) (lf 9076870068535266394278) (lf 3490121))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (lf 11879653513) (lf 14027432077) (lf 17248919761)) (node (node (lf 82209907429036952849055752) (lf 126455112319016) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12953460909) (lf 9076798002144061571222) (lf 208915598884956)) (node (node (lf 1269787) (lf 125357211287616) (lf 1269787) (lf 1269787)) (lf 9224218816401005428890) (lf 1585320401457250336) (lf 3277083)) (node (lf 53330676293649) (lf 55530236715013) (lf 15638257865) (lf 3490133))) (node (node (node (lf 1122439) (lf 1105987) (lf 1122439) (lf 1122439)) (lf 1053944578930204834) (lf 53331750363153) (lf 811059)) (node (node (lf 82814444134824463330082835) (lf 138550008840236) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550856883) (lf 6241869851) (lf 1720442135247568958)) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (lf 139100905971885) (lf 15504023779) (lf 3195179)) (node (lf 11208532131) (lf 8412634141899923931268) (lf 7449960547) (lf 3375457))) (node (node (node (lf 756683911430455428) (lf 16912539772) (lf 756683911430455428) (lf 756683911430455428)) (lf 8707709974640019669132) (lf 5839151123) (lf 974935)) (node (node (lf 46732801187861) (lf 12886392896) (lf 46732801187861) (lf 46732801187861)) (lf 12282388647) (lf 68725987057749) (lf 3285391)) (node (node (lf 846764701413179532) (lf 15302516836) (lf 846764701413179532) (lf 846764701413179532)) (lf 106115691405471) (lf 130307497435301) (lf 3375425)) (node (lf 125905692565637) (lf 12101532526851584983048) (lf 68726792233005) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (lf 57727649128487) (lf 1925339) (lf 1957999)) (node (node (lf 1695889) (lf 12215189544) (lf 1695889) (lf 1695889)) (lf 35737416622125) (lf 117112082825364) (lf 1007707)) (node (node (lf 118209782145171) (lf 123157785346106) (lf 118209782145171) (lf 118209782145171)) (lf 138001528627387) (lf 123710025195735) (lf 3227925)) (node (lf 35736342749213) (lf 581699) (lf 1908841) (lf 3244363))) (node (node (node (lf 13221568645) (lf 11274616839) (lf 13221568645) (lf 13221568645)) (lf 58827831877675) (lf 1062963875027648652) (lf 1071986469257216176)) (node (node (lf 11879456905) (lf 102266124582956) (lf 11879456905) (lf 11879456905)) (lf 12953460881) (lf 119311441764553) (lf 141304224768189)) (node (node (lf 10404224882845128286226) (lf 13423370312) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139101174472891) (lf 123709622460577) (lf 3178785)) (node (lf 106113677893777) (lf 97926681115943859833552900) (lf 15638241449) (lf 3424599))) (node (node (node (lf 1122313) (lf 1695751) (lf 1122313) (lf 1122313)) (lf 1351139265060642858) (lf 14027432137) (lf 2023651)) (node (node (lf 7748434236364146507923) (lf 12080144436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 14967070931) (lf 17249050817)) (node (node (lf 10478164982626875768844) (lf 117661166649416) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 9298023808194401697948) (lf 15504007331) (lf 3522861)) (node (lf 15235113123) (lf 56630687899719) (lf 15906726059) (lf 3490145))) (node (node (node (lf 24740957921293) (lf 12215091228) (lf 24740957921293) (lf 24740957921293)) (lf 3288719399) (lf 14295916691) (lf 2023607)) (node (node (lf 117108525670547) (lf 1491023) (lf 117108525670547) (lf 117108525670547)) (lf 12282290327) (lf 68725718556749) (lf 3449251)) (node (node (lf 2080595991) (lf 16913129596) (lf 2080595991) (lf 2080595991)) (lf 860289795624386718) (lf 1062975421309026468) (lf 3506497)) (node (lf 8412526037914533249156) (lf 119311039013063) (lf 16980484331) (lf 3359083)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (lf 1333122667058085896) (lf 6241787981) (lf 13503516619794991923246)) (node (node (lf 927837191354318982) (lf 13087604776) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416605713) (lf 12618104422856248672326) (lf 16980599003)) (node (node (lf 2214780949) (lf 12885450816) (lf 2214780949) (lf 2214780949)) (lf 105015911276699) (lf 1008928926440472734) (lf 3375385)) (node (lf 2214830097) (lf 1630403) (lf 57731139051561) (lf 3178833))) (node (node (node (lf 11074183301) (lf 12080021511) (lf 11074183301) (lf 11074183301)) (lf 102816082665643) (lf 778319) (lf 1007735)) (node (node (lf 14027202705) (lf 109962706092076) (lf 14027202705) (lf 14027202705)) (lf 3557187619) (lf 123709622493385) (lf 140754468946108)) (node (node (lf 102815008792731) (lf 14362001475) (lf 102815008792731) (lf 102815008792731)) (lf 103916399599773) (lf 1153045214162190496) (lf 3227943)) (node (lf 1008911880453079196) (lf 125908377215173) (lf 1908937) (lf 3359067))) (node (node (node (lf 2751602697) (lf 14362001415) (lf 2751602697) (lf 2751602697)) (lf 103915728511141) (lf 14027399313) (lf 2056403)) (node (node (lf 46732801122323) (lf 13893009460) (lf 46732801122323) (lf 46732801122323)) (lf 169328347856916) (lf 1126021967331868826) (lf 2105537)) (node (node (lf 103914386186389) (lf 138551887888456) (lf 103914386186389) (lf 103914386186389)) (lf 35738356244511) (lf 57731139264581) (lf 3391797)) (node (lf 99517413499043) (lf 7896134315035445444742) (lf 9224444023324234498218) (lf 3375461))) (node (node (node (lf 9887797121270329483268) (lf 13087506460) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468967) (lf 1744981) (lf 2023657)) (node (node (lf 117110136348821) (lf 15033876576) (lf 117110136348821) (lf 117110136348821)) (lf 1499305) (lf 105180088500219139439820828) (lf 3178761)) (node (node (lf 6375596055) (lf 126458065109076) (lf 6375596055) (lf 6375596055)) (lf 175926223028272) (lf 108203214782563847118798886) (lf 3195205)) (node (lf 56628003282983) (lf 8560262138234951729288) (lf 139104127639725) (lf 3211631)))) (node (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (lf 11342766217) (lf 5167947789) (lf 1076488969238724782)) (node (node (lf 5435957257) (lf 116559507521576) (lf 5435957257) (lf 5435957257)) (lf 11879702701) (lf 119311441748167) (lf 1135045110511911098)) (node (node (lf 153933775552532) (lf 13893107776) (lf 153933775552532) (lf 153933775552532)) (lf 7010609527555859234970) (lf 53332690051105) (lf 3490073)) (node (lf 53330676293661) (lf 46734412161093) (lf 128108608659657) (lf 3375445))) (node (node (node (lf 73735) (lf 12482723847) (lf 73735) (lf 73735)) (lf 102816082649251) (lf 1827023) (lf 1007715)) (node (node (lf 1812127763) (lf 117659287601196) (lf 1812127763) (lf 1812127763)) (lf 11289668610479358230546) (lf 1008925627905638600) (lf 7449862207)) (node (node (lf 120409073901723) (lf 15302418532) (lf 120409073901723) (lf 120409073901723)) (lf 106115557073053) (lf 6778806307) (lf 3424553)) (node (lf 2886000675) (lf 117111747289221) (lf 1925227) (lf 3211615))) (node (node (node (lf 79791760605864921497911300) (lf 15301927012) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 6936768500368374268044) (lf 5839167571) (lf 1728691)) (node (node (lf 3556941829) (lf 125356405981236) (lf 3556941829) (lf 3556941829)) (lf 12685058213) (lf 68725718605909) (lf 3187075)) (node (node (lf 720662262378037388) (lf 14362992726) (lf 720662262378037388) (lf 720662262378037388)) (lf 4228341807) (lf 1603338648727339076) (lf 3522869)) (node (lf 125906229469349) (lf 44535120437257) (lf 68726792478765) (lf 3506533))) (node (node (node (lf 112710479126669) (lf 116558702215196) (lf 112710479126669) (lf 112710479126669)) (lf 11745452199) (lf 1531274456545771540) (lf 1908953)) (node (node (lf 954862087049461892) (lf 105565599039546) (lf 954862087049461892) (lf 954862087049461892)) (lf 1581225) (lf 6510338139) (lf 3162383)) (node (node (lf 14966595743) (lf 126458199326806) (lf 14966595743) (lf 14966595743)) (lf 12953575601) (lf 128108608643271) (lf 3375433)) (node (lf 127005875314855) (lf 12175328519692063703106) (lf 16980484301) (lf 3359091))))) (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (lf 8486285992611741450374) (lf 1794255) (lf 130307497500845)) (node (node (lf 9961593105864873607174) (lf 138548935098396) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040583343) (lf 118761551708356) (lf 8389615707)) (node (node (lf 5838725143) (lf 13893058618) (lf 5838725143) (lf 5838725143)) (lf 11585104751532957843482) (lf 52232909938719) (lf 3326223)) (node (node (lf 14966841503) (lf 126459138850916) (lf 14966841503) (lf 14966841503)) (lf 17248559265) (lf 8781695141208057757862) (lf 3539273))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (lf 1400875) (lf 15906480325) (lf 15638077617)) (node (node (lf 10805715085) (lf 138549740404776) (lf 10805715085) (lf 10805715085)) (lf 11879686289) (lf 9076770979996205891734) (lf 1711436586065690716)) (node (node (lf 32437673631771) (lf 126456722931776) (lf 32437673631771) (lf 32437673631771)) (lf 9224227823600260169882) (lf 1585320401323032608) (lf 3326235)) (node (lf 87046201075363972919820304) (lf 55531042086981) (lf 15638257833) (lf 3539285))) (node (node (node (lf 1237127) (lf 1597575) (lf 1237127) (lf 1237127)) (lf 1053944579064422562) (lf 12396576851988690042896) (lf 679987)) (node (node (lf 10134659219) (lf 12215287860) (lf 10134659219) (lf 10134659219)) (lf 12282388643) (lf 6376087579) (lf 1720439936224313406)) (node (node (lf 51129237069845) (lf 13422420040) (lf 51129237069845) (lf 51129237069845)) (lf 139100905971869) (lf 15772459235) (lf 3244331)) (node (lf 11476967587) (lf 8412670170696942895236) (lf 7449960491) (lf 3408225))) (node (node (node (lf 900812293645844612) (lf 92369446043676) (lf 900812293645844612) (lf 900812293645844612)) (lf 8707709976289488437388) (lf 102157552558725185994768402) (lf 7986798679)) (node (node (lf 46732801122309) (lf 1491011) (lf 46732801122309) (lf 46732801122309)) (lf 12282388631) (lf 53332555767837) (lf 3293443)) (node (node (lf 1302559) (lf 15435874383) (lf 1302559) (lf 1302559)) (lf 105015911309487) (lf 1062977070778040516) (lf 3408193)) (node (lf 125906229436549) (lf 12101532530700077023240) (lf 13429720636300764741676) (lf 3506535)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (lf 57727649128457) (lf 1053962173398220994) (lf 7449960551)) (node (node (lf 1433759) (lf 102265856147496) (lf 1433759) (lf 1433759)) (lf 35737416622121) (lf 118761551593620) (lf 1007675)) (node (node (lf 118209782210711) (lf 125356808634426) (lf 118209782210711) (lf 118209782210711)) (lf 103916399648939) (lf 123710025195679) (lf 3211543)) (node (lf 4362346527) (lf 680003) (lf 57731273498697) (lf 3260747))) (node (node (node (lf 10000375941) (lf 11275395112) (lf 10000375941) (lf 10000375941)) (lf 58827831861283) (lf 1695823) (lf 1153052362329948336)) (node (node (lf 14026940553) (lf 105564659515436) (lf 14026940553) (lf 14026940553)) (lf 7084346957107568115856) (lf 14564384981) (lf 141304224653501)) (node (node (lf 10404368998033204142098) (lf 1695811) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399665325) (lf 1153045214564909264) (lf 3359011)) (node (lf 123705863938193) (lf 117111747322053) (lf 15638241481) (lf 3473751))) (node (node (node (lf 2751537157) (lf 1695879) (lf 2751537157) (lf 2751537157)) (lf 1351139265060642828) (lf 15101206733) (lf 2023635)) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 16846151899) (lf 17249050849)) (node (node (lf 88521223397525) (lf 123158724870216) (lf 88521223397525) (lf 88521223397525)) (lf 9298023808193998979228) (lf 15772442787) (lf 3178801)) (node (lf 8338730055520019054755) (lf 98530627489893313900199942) (lf 16040943843) (lf 3514795))) (node (node (node (lf 24740957888517) (lf 102265050841116) (lf 24740957888517) (lf 24740957888517)) (lf 7449485359) (lf 14698602707) (lf 16577781975)) (node (node (lf 117110136283283) (lf 1695926) (lf 117110136283283) (lf 117110136283283)) (lf 9076653868811560468630) (lf 51132995575837) (lf 3482023)) (node (node (lf 4228112411) (lf 117661971955796) (lf 4228112411) (lf 4228112411)) (lf 1581121) (lf 1062977070777794724) (lf 3522881)) (node (lf 8412526040113757855876) (lf 119311039013061) (lf 15906726061) (lf 3195245)))) (node (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (lf 10920940892388331929608) (lf 7315529805) (lf 16040943847)) (node (node (lf 1187857) (lf 109962437656616) (lf 1187857) (lf 1187857)) (lf 35737416572945) (lf 12618104422856248672278) (lf 16980598971)) (node (node (lf 1543675913) (lf 13087801408) (lf 1543675913) (lf 1543675913)) (lf 105015911211163) (lf 1004422578034032798) (lf 3408153)) (node (lf 4362346525) (lf 1728707) (lf 1621353597059760200) (lf 3211601))) (node (node (node (lf 13221666949) (lf 12080701492) (lf 13221666949) (lf 13221666949)) (lf 102815948431523) (lf 909391) (lf 974947)) (node (node (lf 7674638256168252833928) (lf 11543371820) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187603) (lf 15101272277) (lf 139105000063164)) (node (node (lf 120407194837147) (lf 15033172035) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021037) (lf 1859683) (lf 3309863)) (node (lf 1008911880453079184) (lf 117111478853765) (lf 1908905) (lf 3244381))) (node (node (node (lf 4899086345) (lf 15033171975) (lf 4899086345) (lf 4899086345)) (lf 97318390243469) (lf 15101206673) (lf 2056371)) (node (node (lf 1946329093) (lf 116560312827956) (lf 1946329093) (lf 1946329093)) (lf 169328347856916) (lf 53332555817045) (lf 17248821441)) (node (node (lf 88521223348365) (lf 14227767375) (lf 88521223348365) (lf 88521223348365)) (lf 4362592315) (lf 59930162520133) (lf 3424565)) (node (lf 125905692565667) (lf 8486430125394151096454) (lf 1941613) (lf 3391845))) (node (node (node (lf 9887797121271134789636) (lf 109961632350236) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449600047) (lf 51132995625029) (lf 2023641)) (node (node (lf 117110136283269) (lf 15302312036) (lf 117110136283269) (lf 117110136283269)) (lf 12953493673) (lf 105181121531399715726917660) (lf 3178765)) (node (node (lf 10805829787) (lf 138552693194836) (lf 10805829787) (lf 10805829787)) (lf 175926223028256) (lf 108203214755541699262988326) (lf 3227973)) (node (lf 10846892702916925472774) (lf 8560262142083443769480) (lf 16980484325) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (lf 11879653541) (lf 7315628109) (lf 17248936173)) (node (node (lf 3288604689) (lf 117659019165736) (lf 3288604689) (lf 3288604689)) (lf 11879702697) (lf 119311441748119) (lf 2072701)) (node (node (lf 153933104447496) (lf 116561118134336) (lf 153933104447496) (lf 153933104447496)) (lf 9224227824150620029098) (lf 1585320401457348688) (lf 3522841)) (node (lf 4362346513) (lf 55530505183301) (lf 128108608659625) (lf 3391829))) (node (node (node (lf 188423) (lf 12483354682) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 1958095) (lf 1007699)) (node (node (lf 5570224147) (lf 123156845821996) (lf 5570224147) (lf 5570224147)) (lf 12550840499) (lf 1794139) (lf 1720442135784570974)) (node (node (lf 120409073868947) (lf 15435874371) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472877) (lf 7181492323) (lf 3457321)) (node (lf 3422871587) (lf 125907840311429) (lf 7449976939) (lf 3277151))) (node (node (node (lf 110510650499205) (lf 15435874311) (lf 110510650499205) (lf 110510650499205)) (lf 8707709976289488486564) (lf 6107603027) (lf 1126035161941164210)) (node (node (lf 5704425477) (lf 126455917625396) (lf 5704425477) (lf 5704425477)) (lf 12685058197) (lf 51133398294557) (lf 3195139)) (node (node (lf 846764701413228692) (lf 15033172047) (lf 846764701413228692) (lf 846764701413228692)) (lf 4228341791) (lf 1603340847750594628) (lf 3359035)) (node (lf 125905424130181) (lf 57729796874249) (lf 68726792429645) (lf 3539301))) (node (node (node (lf 95118293049477) (lf 117658213859356) (lf 95118293049477) (lf 95118293049477)) (lf 12819226795) (lf 1531270608053633044) (lf 140753999036632)) (node (node (lf 954862087519248516) (lf 12482797626) (lf 954862087519248516) (lf 954862087519248516)) (lf 105565331554472) (lf 6510338135) (lf 3211535)) (node (node (lf 10671579287) (lf 138552827412566) (lf 10671579287) (lf 10671579287)) (lf 12953575585) (lf 131407143526567) (lf 3408201)) (node (lf 127005338427555) (lf 1695949) (lf 16980484269) (lf 3391859))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 1925327) (lf 139104127393965)) (node (node (lf 1302673) (lf 94569274638376) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 118761551708308) (lf 8389615675)) (node (node (lf 10256777031044682629126) (lf 116560715481146) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11585104749883086422042) (lf 6376054815) (lf 3457297)) (node (node (lf 1318945) (lf 138553766936676) (lf 1318945) (lf 1318945)) (lf 9445602264933595480224) (lf 9076843046387410583718) (lf 3162443))) (node (node (node (lf 10000343173) (lf 10469212167) (lf 10000343173) (lf 10000343173)) (lf 32438747504683) (lf 13758931085) (lf 1153052362330144976)) (node (node (lf 14026940557) (lf 98967589650476) (lf 14026940557) (lf 14026940557)) (lf 12953460905) (lf 9076798002144061472918) (lf 208915598770268)) (node (node (lf 32437539397651) (lf 138551351017536) (lf 32437539397651) (lf 32437539397651)) (lf 106115557187757) (lf 123710025179345) (lf 3391773)) (node (lf 106113677910173) (lf 55531042021381) (lf 1908965) (lf 3359063))) (node (node (node (lf 1368199) (lf 13422362631) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 12396644407632502292496) (lf 13651140118577370775602)) (node (node (lf 10403094675) (lf 102266661453876) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 6107586587) (lf 2105597)) (node (node (lf 10477894764999764770828) (lf 13893173320) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 139100905906333) (lf 15369789603) (lf 3309867)) (node (lf 15235063971) (lf 8412670172895966150788) (lf 109412288176133265261609002) (lf 3440993))) (node (node (node (lf 900812294115631238) (lf 94568469331996) (lf 900812294115631238) (lf 900812294115631238)) (lf 1433647) (lf 14430150867) (lf 2023655)) (node (node (lf 83418980840616371454885892) (lf 1597622) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819292327) (lf 68725987057741) (lf 3326211)) (node (node (lf 2214846487) (lf 15436734566) (lf 2214846487) (lf 2214846487)) (lf 105015911309471) (lf 1062977070778040484) (lf 3440961)) (node (lf 6641602578041397330052) (lf 12101532530700077006856) (lf 13429788191944845393964) (lf 3539303)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (lf 1333091880732508168) (lf 1679437) (lf 7449960495)) (node (node (lf 1695903) (lf 105564391079976) (lf 1695903) (lf 1695903)) (lf 35737416605737) (lf 1761367) (lf 8255135803)) (node (node (lf 819742003734659206) (lf 126456320278586) (lf 819742003734659206) (lf 819742003734659206)) (lf 138001394393259) (lf 123710025162911) (lf 3227927)) (node (lf 6509830175) (lf 811075) (lf 57731273498665) (lf 3293515))) (node (node (node (lf 11074117765) (lf 11543085063) (lf 11074117765) (lf 11074117765)) (lf 10994736874783114616866) (lf 663631) (lf 1153052362061512880)) (node (node (lf 11879587985) (lf 11543273516) (lf 11879587985) (lf 11879587985)) (lf 1466419) (lf 15101272279) (lf 140754468946156)) (node (node (lf 10404369013426501148690) (lf 14227767363) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103916399665309) (lf 1153045214564909216) (lf 3424547)) (node (lf 123708011454621) (lf 125907840344261) (lf 15638241449) (lf 3490135))) (node (node (node (lf 4899020805) (lf 14227767303) (lf 4899020805) (lf 4899020805)) (lf 130304007577771) (lf 14027432081) (lf 2023603)) (node (node (lf 3556941843) (lf 109963242962996) (lf 3556941843) (lf 3556941843)) (lf 169328347856916) (lf 14967070875) (lf 17249050817)) (node (node (lf 88521223397517) (lf 125357748158536) (lf 88521223397517) (lf 88521223397517)) (lf 1564735) (lf 8634112179769926238370) (lf 3195187)) (node (lf 95119098552483) (lf 98531217785703672605851654) (lf 16040943787) (lf 3539297))) (node (node (node (lf 42334217805837) (lf 105563585773596) (lf 42334217805837) (lf 42334217805837)) (lf 7449468971) (lf 14430134419) (lf 16577781943)) (node (node (lf 99516339626117) (lf 14228570196) (lf 99516339626117) (lf 99516339626117)) (lf 1499317) (lf 68725718556701) (lf 3514795)) (node (node (lf 6375596059) (lf 123159530176596) (lf 6375596059) (lf 6375596059)) (lf 35738356162593) (lf 1892455) (lf 3547567)) (node (lf 1368103) (lf 8560262142083443769540) (lf 139104127639781) (lf 3309933)))) (node (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (lf 1333122667527872520) (lf 6241755205) (lf 16040943791)) (node (node (lf 2214731785) (lf 11274936360) (lf 2214731785) (lf 2214731785)) (lf 11215841098488869093392) (lf 12618104419007622332438) (lf 16846250171)) (node (node (lf 2214780937) (lf 109964048269376) (lf 2214780937) (lf 2214780937)) (lf 138001528610971) (lf 1843297) (lf 3424537)) (node (lf 6509830173) (lf 1859779) (lf 15638257893) (lf 3342673))) (node (node (node (lf 13221798021) (lf 1490951) (lf 13221798021) (lf 13221798021)) (lf 129204227498147) (lf 1712335) (lf 974931)) (node (node (lf 1543675923) (lf 13892943916) (lf 1543675923) (lf 1543675923)) (lf 3959840803) (lf 14564368585) (lf 140754468831420)) (node (node (lf 102814874558611) (lf 15033983072) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021021) (lf 6913040483) (lf 3375401)) (node (lf 1008911880453062800) (lf 125907571875973) (lf 15638012073) (lf 3277149))) (node (node (node (lf 40134926016521) (lf 15033491552) (lf 40134926016521) (lf 40134926016521)) (lf 130304812916909) (lf 8265082710607389065360) (lf 1859795)) (node (node (lf 3557007381) (lf 117659824472116) (lf 3557007381) (lf 3557007381)) (lf 169328347856916) (lf 68725987057755) (lf 17248821441)) (node (node (lf 103914654638229) (lf 14228774996) (lf 103914654638229) (lf 103914654638229)) (lf 4362592303) (lf 13134568226422340206660) (lf 3473717)) (node (lf 125906229436579) (lf 8486466157489704943750) (lf 68726792478821) (lf 3424613))) (node (node (node (lf 95117487743109) (lf 10469629980) (lf 95117487743109) (lf 95117487743109)) (lf 12819243183) (lf 46734814781461) (lf 2105577)) (node (node (lf 810733704834072708) (lf 15436529766) (lf 810733704834072708) (lf 810733704834072708)) (lf 1581237) (lf 1826911) (lf 3195149)) (node (node (lf 10805829783) (lf 123159664394326) (lf 10805829783) (lf 10805829783)) (lf 1441187619047604256) (lf 108203214782563847118569510) (lf 3227975)) (node (lf 10847144907794593103878) (lf 8560262142083443753096) (lf 15906676941) (lf 3309935)))) (node (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (lf 11342749833) (lf 14027432133) (lf 16040960209)) (node (node (lf 5436088337) (lf 123156577386536) (lf 5436088337) (lf 5436088337)) (lf 12953460911) (lf 9076798002144061571270) (lf 1711436586065690716)) (node (node (lf 153933775552520) (lf 117660629778496) (lf 153933775552520) (lf 153933775552520)) (lf 9224227824150620029082) (lf 1585320401457348640) (lf 3195163)) (node (lf 6509830161) (lf 55531042054213) (lf 1908967) (lf 3424597))) (node (node (node (lf 319495) (lf 12885426183) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 1712209) (lf 1007667)) (node (node (lf 3422773267) (lf 125355869110316) (lf 3422773267) (lf 3422773267)) (lf 12148170915) (lf 6376104027) (lf 1720442135784570942)) (node (node (lf 981871590655615122) (lf 15436636262) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472861) (lf 6913024035) (lf 3506473)) (node (lf 6644129827) (lf 125908377182341) (lf 7315742819) (lf 3318163))) (node (node (node (lf 110512261111941) (lf 15436144742) (lf 110512261111941) (lf 110512261111941)) (lf 8707655931444491223180) (lf 5704933395) (lf 2023543)) (node (node (lf 5704687637) (lf 138550545711156) (lf 5704687637) (lf 5704687637)) (lf 12148056213) (lf 68725718605853) (lf 3227907)) (node (node (lf 846764701413228684) (lf 15034081376) (lf 846764701413228684) (lf 846764701413228684)) (lf 106115691405495) (lf 1603340847951945796) (lf 3391803)) (node (lf 99517413499013) (lf 12101532530700077023300) (lf 68726792429613) (lf 3359079))) (node (node (node (lf 112710479093893) (lf 123155772080156) (lf 112710479093893) (lf 112710479093893)) (lf 16040452267) (lf 1531274456545656852) (lf 2056315)) (node (node (lf 1237015) (lf 13087752250) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 53332690001951) (lf 3244303)) (node (node (lf 12819095707) (lf 125359358771296) (lf 12819095707) (lf 12819095707)) (lf 17248559295) (lf 131407143297191) (lf 3424585)) (node (lf 127005875298467) (lf 1679555) (lf 15906480301) (lf 3424627))))) (node (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 1794243) (lf 9298226494919463764140)) (node (node (lf 1433745) (lf 98967321215016) (lf 1433745) (lf 1433745)) (lf 26941189365801) (lf 972894631594852500) (lf 1007723)) (node (node (lf 100615985488019) (lf 117660227125306) (lf 100615985488019) (lf 100615985488019)) (lf 105016045559979) (lf 105784551419033653416149022) (lf 3490067)) (node (node (lf 2214846493) (lf 138553901154406) (lf 2214846493) (lf 2214846493)) (lf 565315) (lf 9076870068535266164902) (lf 3195211))) (node (node (node (lf 11074084997) (lf 10470088732) (lf 11074084997) (lf 11074084997)) (lf 32438613270563) (lf 15906480269) (lf 1153052362330144944)) (node (node (lf 10805715081) (lf 12215222316) (lf 10805715081) (lf 10805715081)) (lf 11879653521) (lf 123709622509781) (lf 141304224768237)) (node (node (lf 50031738724379) (lf 13422362691) (lf 50031738724379) (lf 50031738724379)) (lf 106115557187741) (lf 141302345490641) (lf 3490077)) (node (lf 123705863954589) (lf 97926681079912863791333380) (lf 15638241481) (lf 3408215))) (node (node (node (lf 1630343) (lf 13422878792) (lf 1630343) (lf 1630343)) (lf 59926672416811) (lf 123709085556937) (lf 2056439)) (node (node (lf 10403111059) (lf 105565196386356) (lf 10403111059) (lf 10403111059)) (lf 12550824099) (lf 104576584825608357357961242) (lf 17249050849)) (node (node (lf 10478164982626875818004) (lf 116561655005256) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 7084401006900703232156) (lf 15772475619) (lf 3457325)) (node (lf 11476983971) (lf 1630279) (lf 16040960235) (lf 3473761))) (node (node (node (lf 1155085) (lf 98966515908636) (lf 1155085) (lf 1155085)) (lf 3288719403) (lf 14698586323) (lf 2023639)) (node (node (lf 99516339626131) (lf 13423263816) (lf 99516339626131) (lf 99516339626131)) (lf 12819292311) (lf 68725987057693) (lf 3350935)) (node (node (lf 4228128799) (lf 16912449615) (lf 4228128799) (lf 4228128799)) (lf 864796144030826654) (lf 1044961022799544484) (lf 3473729)) (node (lf 8412526040113757855906) (lf 119310502125765) (lf 15906726117) (lf 3228009)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (lf 1333122667527872550) (lf 5436448837) (lf 7449927727)) (node (node (lf 1695919) (lf 11274838056) (lf 1695919) (lf 1695919)) (lf 26941055115281) (lf 52232641372183) (lf 16980599019)) (node (node (lf 963857191810515078) (lf 138550948364346) (lf 963857191810515078) (lf 963857191810515078)) (lf 138001394393243) (lf 1008928926708908190) (lf 3277079)) (node (lf 53330676293663) (lf 1614019) (lf 57731273269289) (lf 3342667))) (node (node (node (lf 13221601413) (lf 11543830572) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609451) (lf 647239) (lf 1153051262549885104)) (node (node (lf 14027071633) (lf 13087637548) (lf 14027071633) (lf 14027071633)) (lf 3959857203) (lf 14564384969) (lf 1153060609606910140)) (node (node (lf 87421711769747) (lf 14228676692) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021045) (lf 1153045214564843680) (lf 3457315)) (node (lf 864779649745649808) (lf 112713432342661) (lf 128108474212521) (lf 3539287))) (node (node (node (lf 40134925950981) (lf 14228185172) (lf 40134925950981) (lf 40134925950981)) (lf 130303739125925) (lf 15101206729) (lf 2056419)) (node (node (lf 5704425491) (lf 12080242740) (lf 5704425491) (lf 5704425491)) (lf 20669964338) (lf 16846119067) (lf 2105569)) (node (node (lf 103914654638235) (lf 126457259802696) (lf 103914654638235) (lf 103914654638235)) (lf 35738356244527) (lf 1876069) (lf 3375413)) (node (lf 125905424130211) (lf 127008023060679) (lf 15772442795) (lf 3342691))) (node (node (node (lf 9887797112474236461060) (lf 10469531676) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4228243495) (lf 14698569875) (lf 16577650871)) (node (node (lf 117108525670533) (lf 14362787926) (lf 117108525670533) (lf 117108525670533)) (lf 1581239) (lf 68725718491165) (lf 3547567)) (node (node (lf 4228112407) (lf 125358553464916) (lf 4228112407) (lf 4228112407)) (lf 1441187619047604256) (lf 108203214782563847118798918) (lf 3178821)) (node (lf 56627600613411) (lf 8560226109437932765320) (lf 130307900350637) (lf 3342701)))) (node (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (lf 11342766245) (lf 7315497029) (lf 16040911023)) (node (node (lf 3288473609) (lf 13892911144) (lf 3288473609) (lf 3288473609)) (lf 106114751783085) (lf 12618104422856248573974) (lf 16846119099)) (node (node (lf 1261025489326342152) (lf 12885549120) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 138001260044443) (lf 53332690051153) (lf 3473689)) (node (lf 35736342732817) (lf 1613893) (lf 15638257893) (lf 3227987))) (node (node (node (lf 7231862348606289805445) (lf 1491079) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129205167038635) (lf 1695943) (lf 974899)) (node (node (lf 3422724115) (lf 116559775957036) (lf 3422724115) (lf 3422724115)) (lf 3959840787) (lf 15101272265) (lf 7986733119)) (node (node (lf 120409073885339) (lf 15301640259) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472885) (lf 7181475939) (lf 3408169)) (node (lf 1335331) (lf 125908377247941) (lf 15638012073) (lf 3342685))) (node (node (node (lf 4899282953) (lf 15301640199) (lf 4899282953) (lf 4899282953)) (lf 130303739076749) (lf 1728595) (lf 1859763)) (node (node (lf 5704491029) (lf 123157382692916) (lf 5704491029) (lf 5704491029)) (lf 20669964308) (lf 53332555816989) (lf 3162371)) (node (node (lf 6936696433977169445004) (lf 14362001487) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362592287) (lf 1603340847951945826) (lf 3506485)) (node (lf 125905692598437) (lf 1646665) (lf 59930565189677) (lf 3457381))) (node (node (node (lf 95118293082253) (lf 13892812828) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 1531274456545771588) (lf 2105561)) (node (node (lf 954862087519248530) (lf 16912924796) (lf 954862087519248530) (lf 954862087519248530)) (lf 1482921) (lf 53332690034775) (lf 3244301)) (node (node (lf 12819112095) (lf 125358687682646) (lf 12819112095) (lf 12819112095)) (lf 175926222913568) (lf 108203214782563297027211302) (lf 3342663)) (node (lf 127004935774371) (lf 876611) (lf 15906676909) (lf 3482023)))) (node (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (lf 15637749925) (lf 15906513101) (lf 15906709713)) (node (node (lf 5436219409) (lf 125355600674856) (lf 5436219409) (lf 5436219409)) (lf 106114751766673) (lf 8191327264458147414166) (lf 208915598884972)) (node (node (lf 153933775536136) (lf 123158187999296) (lf 153933775536136) (lf 153933775536136)) (lf 9224227824150619963546) (lf 12986944728738600452128) (lf 3244315)) (node (lf 6510092321) (lf 46734143692805) (lf 15638257865) (lf 3473749))) (node (node (node (lf 581639) (lf 12886007872) (lf 581639) (lf 581639)) (lf 1053937981860438178) (lf 53331750395977) (lf 811091)) (node (node (lf 5570256915) (lf 126455380754476) (lf 5570256915) (lf 5570256915)) (lf 12148170899) (lf 6241869907) (lf 1720442135784439870)) (node (node (lf 981886983952621714) (lf 16912449603) (lf 981886983952621714) (lf 981886983952621714)) (lf 103915996946589) (lf 106993846205060452603936802) (lf 3522857)) (node (lf 10699552943005631823907) (lf 7822338331541218279556) (lf 7315742763) (lf 3342687))) (node (node (node (lf 110512261177481) (lf 16912449543) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488486540) (lf 6107619411) (lf 974951)) (node (node (lf 29139004465157) (lf 12483739706) (lf 29139004465157) (lf 29139004465157)) (lf 846776247694688404) (lf 53332555767885) (lf 3252619)) (node (node (lf 846763051944411276) (lf 15301640271) (lf 846763051944411276) (lf 846763051944411276)) (lf 106115691405487) (lf 128108474179749) (lf 3350935)) (node (lf 125906229502117) (lf 12101424440460528091144) (lf 59930162339885) (lf 3424615))) (node (node (node (lf 112711552966797) (lf 125354795368476) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 119311307530437) (lf 1024123)) (node (node (lf 2080563219) (lf 109963645616186) (lf 2080563219) (lf 2080563219)) (lf 11585104751532957909034) (lf 6510338079) (lf 3260687)) (node (node (lf 14966579355) (lf 126458870415456) (lf 14966579355) (lf 14966579355)) (lf 12953559217) (lf 9076870068535266394310) (lf 3457353)) (node (lf 127005875364007) (lf 1794253) (lf 139104127590605) (lf 3539315))))))
set_option maxRecDepth 524288 in
private def p1724135 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a1224fc49f0c9612923f9c67f0d411bfe33583cf09490c7e3f986fe86330c7c32983189647242427d8906878b0e3c1e244758c7e11d42ac4b2188b211e23a9c67f0ea52c7e30486bc963b0c9c4344b1b887610d43164b1988b2125258bc5410afd2c562d38562962718dc31a8afc950b0b443a9c753150a1a82588c0fd09ea1282587c5410a8618622e6c5cd047d2c360e6823304b12c2e11981ca89ef117c27b84909613203c34e4b078cfe1afa36bc8050dae00123b9c8010ee5288e0f587788f53147451187a8960b191c2fc86ac9607029c012806096031f744044aff8fba1cd257ec2d11393272423c4afb8ed60dca3c7c78f07f12be61688af7939e045a57ac0dd0599273615d832b05bd1d4606e84e1023e27343a84af383da0baa578c11d15420dda577c64b09052bb622083e295d7121c574c65905bd2b9e31e86410d462b9638d8556945f11641ce847b145e1552571c53b0a7a2662570c4e108f12b7e31d84788f371e6c1f0880d0ef52afe1ce8abe8ea31d443cd8a2b85a6190c23c473b94561cea51bca7508f11f5e1e485728e971d2c041471b946e1f5a38ac8030e291bbe377871a8df71bec0414add855e0b3616689cf023d2b6e20e862e95b31944298841d09052b5e2d0867a95ab01fc13046eb8dd61cea569c44301061e4440286f895a311243174acf9346085239cc8030e712b362ca85649597035c55a4ac9842a2b1e1ba89a393461ce2562c9a30ef91e263c483f89587064c1b94ac1939a1e6a55fc5350aa92af60cf81189577156431f847a95730e745104ab7873a11f255ac195155d2ace25b8ab18b5619ea557c057023d2ab619d86c90d692aae06e847a8f6b0edc2b4478b8f6a1b861fc86e10f152aa603f8262954f1944552c3ab0952120a38cc7cb0e312a8e32786ac9543268c38a46e98ea61d5437486eb101e1f5c35186390aad06d633285a103692a7e2c4855c953b155c31c869e953718f431b89ea93e7067c4f9869e953312cc24547a581ba0b5a0f5c8190f49079e0f3800b03d52a5e2338488866f0cdc3584a958a820ec42cc85669527076c1de85668a13184c2a3857e88d71424235849c952326d45444817902e20643a7429b85360242547c2a9053a02423c2c0ad04ee024236cc6d90f0a0fe2546c2af059d2a2e40386da951319fc34f4a87855e0b544da869e950b200c4074a5f8d6a1ac42f485f914bd06d61e78a470caa16120d8c1b1010a06d2541c17f099a143a540c3e101320f7253fc0dd0d870b44321847a8d831b0c31886c094fb1a2c17f4a7b8c6e18f435f4a798c7218f42ac8a77933e0b3a53ac80f0f3b200c3ce4a738d96289a538c63d0d4129be393809114db04c41b2831c8e4f08c43934a6b8762158a507c135141d29a63c383f88e4f0d8c18d46ed8dda1c9a533c5f312410d86119832086bf0d7c1b04a5b89f61afa0bbc31d064205dc52d41518636054419149ad935a0512532c5b10cf5298e1d8848a94c319542424a5f8d22102a52ec9c908f5296e13d809094b328641bb4a578ab21f5c3758a558eaa0b5a529c5410ac51c96406872494a30ddc527ca1905ad29362f985649497174c35641af8a5614c40bc81ae9493108c35649ad935a0dda523c3cf0cd6128a522c67f1487177434f4a418d0a1a8251fc6650cce0f5251ec6490ac928ee323831c94731f0c2904a29849628a434f4a378fee204251ac3b10acd28ce00c838f07220fc2518c2d3133e15621b0c361012128be3eb87f70f3d28b613a8177012128ae3758754945320443a3c7f70e8d1f4e40687d2944f17ec3574a2588ce1212511c6e90f89288622c847a943f1c2c38ec8070e3928761b78a1b859a28664c887628e83201c3a0450b8a16134250bc6550acd26b64d68724925f24bc00c4a15889e0fca509c84f12aa0242508c44f0a61283e23480c88fab200c3ea48fd91fa20ec00c49eb93d60dc2506c6650b2e19ea505c9e70f8128262a28566940f020c1fc86fb100e1e1a502c2ed11cd280e3b58376940311944ffc397090d27f632a847f0acd27ee2d2867a93f3108c35a49f7896612124fac6930d6127ce4d483768f931f2c3e449f18a3a202e405880d0f8527be3b1837693db119425149eb8d7a27564ea88168fbf200c3ef49e98b5a15924f3c819102d27963ef88031039278e349865a93c305ec063810c93bf13ec28e49dd8a8216024edc81d13b3200c3d449d788ce196a4eac8190ec11d66377875893a7119424e49d18236273e3a889cd901a1c4a4e5c5d30d3d1fe632286a10ff2206440449c98f421d5a4e3c4690909271627686a08de31fe432240598106016437c88050de1270e07882de938301dc13147038eee1b9e04186e70e0526fe03b8090937b139c28e49b98b4a26e24ddc5f703be15924dcc5f70ac926de15786a305a226d64cb880e8f431bb43d049b3855e0b424d8c4ad08f211644a449ab833e26aa4d7c9a906e526b6406876293570dcc35089a98ec6269e406880a934b114c29747dd90321f724d1c8030ec9268600280830db6201c37d46df800a1b7636f86dc933f1d544cec7f70fad1dae377876a933720343cd4999800a0fe436e88010f11265e3748752932b1a1434f499388a60a9c3164991901a1d423a5c6f9100a1d2a4c7c3310626097a4c6c1ab034e02424c5c4d709ee14724c4c3b10905) (q (ReplayFast.packedGroup 6 0x10741b986250c5e1d84304828504a209dc3ad89e715361b0445282ab05fe13fc27c8093044a08a45034913922624ba5ccc3e10ab22ade3e9877a92270bb448949298e26266c55b491391be2e5c1a08343114e21a414689290326035c1bb87610eca279c38a8aaf11ce2994333891311dd2e5e35a8b958d6217a42fc869117092e4e17788c6925f0bb449788c2972317fc2f68b42971f23545c6c68b06a6296a5a1c8d116852e2e07e811a9713067c0c9887c970f12b42984b8591d6005c00680150fc12e0e3338a6e9703237c5bfc2ed11892df60f587108217042c287849c96f7035c271847896f3015c48a4acd8a822b325bbc64f0ca2161417484a296eb0bb44664b7385da235a5b8ca5b11dd2dbe1cb855893b71aec4ed849096db0e742ac4b6b89a6137c3c74b6993221d8c5b3c35306e12d963b1899115192d8e27a8b61887a14ba52dc66114b51dd6371877507992d7e29a857296bb12bc5584b5b8b220e7455d4b598bee16943134b578efa207249ec00d12792d5619d8b538bf61ad25a8c4f909fe281a5a7c051033a047a51dc28f00d2092a49aca3b12692d3645a85f90f1b00343c64b4b802a1eb25a4c45d08f12d1e40b86bc968b234435a86b10bd217e43488b43802e005400687ca968312bc48a4b3f802e005400687ce8ffb1ac434886b50c0a17c448c8a3b002e1ff259ec4ad0cf5250648189409677270459cc76313220b3a593c36b05960bea543c0dd05a129be2d08a69895e19ea4a0ca3b128128fe39583e094771ac435a868f0d22181400649df8cca2b5a3c6c015002e1e324e0c28d06e1250635886b50d1e1a44302893d802e005447e4939802e00543d849358d621ad434786910c0a201600b88049253035c146819306ee1d943b487150f92047c02b88e7096e12bc478892911dd24be17a88e092270d4c489492989c6277a489ca650cba1a2c35f84f509f614b447848e58b2e15042b3856508460efa465c6650d8a22be2ce867a84b30cc403b82589123194424248718662270242ec2330e3e005a427c2c9164e0052425c4690905134634b84d08cd7127c250866b07a5101e16482c7080d210e15882b30dbd20be21284888a17108c244413b8d2e04ec18e429f82620d9418c413988ce1a5c09c850a852f0c9414b829f1019209e29b86f09033193451d480d86be02440988318900f0b1c19045878cb212222c1c5830c92161a09dc13b080d201600a87ea90070e3c244480184be09642f585f7002e00340f447ff923208dc0068919046608dc3fec0150f9d1fee1988a6e8fef1a14543401990aa00623f3c8610fcd1f8641b87e08f9f20fc3e747cb90661f2a3f5c84f125d1ef642e87bc8f63209c3d847ad90b21eb23cbc82b0f2d1e36417878c8ebf211c3af440b9096102a1c8c04707211fa621b8a3e87ab10dc1ea43d1886e0f421e9c43707a50f3621783cc879710bc1e543cd87120f321e5c3890795102e421840a802f005c205400d801a102a00ac0150815006649a80188fcf250400c47e191ca00623e7c91300311f2e46580188f7b24f400c47b190e200623d6c93900311e5e44880188f1b22bc00c475f92520062203c40700310e461c8801887270e4c00c43fd87fa00621c7c38f00310e561ca80188dcb1d7c37247238ebe1c8a1fcc7bd07f1020e3de8082800b1ef400244639002118a3c0c8010fcd1cc640087308e1b2004386470990021c223bac8010ee90ae640382b88eff201c53446db900e1b6a3b8c8070fd51db640387708deb201c37a46f9900a1be239fc76d0e7d1d263b687488e0f200c383470190061c023bec8030ef91c1640687048ebb20343ae40c18f9603023a6c7cb0f591cbe3e587808dfb1fdc37e40a18fee0282396c7f70fc11cae3fb877e8b8b20642e244c79032131a0dfc819037d19163ff86448e0f1ff432247058ff619122e2c7e90b8914fe3e7853e898f1ec426344638f2e118a1fcc78d07f10ae63a682b8837f1cac0df47018e5a06fa37ec72f037d030638380c081431c1405040838e02020a37cc6f901051b8e37e8082800b1b8c00246e58dca0012537c2c114dd26c625b89b08f0f10cc3c34ae3871a2b8a52fc38f14bd016601c8058836b12bc0da472785821c9a0fac03d03e907ce01e81f288c70e2c231453f871a14fa221c42d08850e9e1c383a68c2310cc30845078862141a1d4c38707510f3601f83cc879700fc1e54445885a1112082c03b02092c3e21d8b0e8f0b10ec3c24a3f872228fa1dfc38f077d0186020806080cb01040324455886a1152087c043021d0436021810c840701141014201808a0802287c4390a1d0f061c783c087870e3c1e1454d872a1532289c4390a25144621c851087ab0e441ea43d187220f4230cc43b0c310f4e1c883d280c7010403145cd84fa1732581c04116052a0e21c8a8293c3010c4f04a8b95be1a8218fc31f01051c2e0028a8b0e15129627684a48db71b6c0024b37933a157259ac301059e1d3c3adc8190eb528b60568a2c96671a5c18e46f190321bc2598c2a3053202423f8c23306351c7e34a831a8dbb04ac00286dd0e3d1e1e1fc86110f0e201c3f84b2f936a0b5a51bca370d412cb632a86510ba12cae1608331164d2ca61608b278d2a08dc18d4b258a0a1404503472981061be44028728950b18243134369810e02141b444a581c2) (ReplayFast.packedGroup 6 0x226c24e84f506a61afa3b6c89901ba0e6400e889313661d5c3d0876d113a12b444d845908f60e5c1ce889f0b4a1e362f98aa30ac51db63b688988dfb003400b80150f2d007606e89b313221d8c3ab87a10e320abc44a83d70b6219ec25784b71136227422c819f157a11ec52c8af506e6040c00e8097069e01621ccc6c717362272036c06d11ee25cc48783990a7f0bb446e43998cd2259c42f80dd055e0bbc49289b30e9e1d5c3aa89910e321e844ce87630f1a1bf44a88057155e1ff408d819f0316066c4c289810b4a19ec256897b08b2040423d847907320e7c4f3875b0d160d4c33086bd05fe0c041b886f104d6170c0de84c115c61b9c29f46fd81ba1e3437e876d142226023b6c0dd17351bf61eb80dd13661d5c3d087190eaa0abc4b3893f10be12bc25b897b130211640cf86f3157a2d3c23d847914b2047c081810109be0a2c02582070df61db436d877f074e14e411586fc8ffb03745ad478d8d9e2e6c4c046f388b6134c23c43ad86b61afa104c3ad162901b603688ed05da1b1410482ef1235082648288d3055e2ce410488b70db30d4c4e046c3801a2012104c955126a0d1443c806f86a62b0a036c9130d8a1e34036806f0412154617788de867715643ed87d90eb21e8436142098b620abc54387570eaa16944ce87a101ba2ab45ad80c185de23ca037c0dd11f22a342d885a50eae1d5448a8bb9124101b619d80dd05962e8c3d2874f0eae1d543ad87a10e8e267456d806f05de238c41a88e911be23cc5cb8b5b067a2cfc43482090aa2174c51d806d0db2155c2ae86390a6e14e41d18789074a0abc36f80c1024a0c1236cc58d041623d446584b715ba0654478455185de2e5c356868f0ffa0dfc568406d8f4a1d543a387571476092c124806d00d60302104c45b09b611e2037c7a50eaa26743a387570f421c643ac80dd11c220f4488891711f2248433482af16b619ec59f84b7095e247c48e8b4f08b22dec5558479074a0e8c26986d900de0a1c10485570a6e14e43c4878f0dbe1b9c080818d023108261438b4f055e082c104855115ba046c0c681010dc61b7c11386fc8db3174c2a986ad0cfa1984322406f8496092403782290db21bca56dcbbb05de2e5c2f986ad0c9e1a3c2b187fd06fe2b6a5ddc5f30d6a1ab41a3864f0d1e1a442b285630ffa00d4212841d03ca1894317801304ee0aac07c8085027e056219dc0dd067616945aa88f912420abc2d882d3122a1d5c3aa8bb98f4226745ad4bb78aae168429a890c976b0bbc47a4bb393220b5a5d8c1ed01fa0baa5d7c2ef11f1030606e82af044e089411487890f1e1b7c373845d024a03fc0604ba391560bbc4534b3f922a2ab617788e68ffb1a445c282ef0f63246459f433b81ba1ec43fe83450676238447c892110da19a4157867b150e1d5c3aa87a1133a2d6c48a84b7095e247c5d1891c8ffb1ad43fe86b10be2181434882ef17091ec606e86010d6a1ab455683450c9e191c47c886d0ac619ec1578397150e1d5c3d0847d1556138c22c891f095a24723c6c6c501ba1e343d885a50f4a1d5c3aa87a1133a2ebc14688bd0b622d6c4584baf8f4a26443b187550dd6162410a837100ae0d4c5d6c5b111fd1ec606e85a50f622ea42d888ff12731e944e78aae8f63162406e81930bf61ad41a2887f0b621e9443987570eaa0e743d0899d15751e3636280dd0f1a1ec4142828d127222a445388bd136619a43a787570eaa19ec4f387a1133a2d6c45884b7095e22ec5c688b89273037449c8bab120617ec356862f0f4a1a3c3488757127a1c642248aaf11fd2eae06e8ba9936626443b18ba786a60dca5d1c45916f524e60c985fb0d6a1ab41a2868f0d222e2443b862f089624a600689388f631b143c680dd14a2067c49488df12162424334867b096e1e9447f875500ae164437582148f1b2e8c142828d0f1a1804356864f0d1e1a442b187a513221d8c3d8890315b624f23c6c8b50be618bc356864f0d1e1a442b1841d0f191ec630086b50d5a0d14327868f0d2215941a981e103a60dcc56187b1171221dc00a8ba5889618ba5d1c0dd14a2067c49488df121219a42f9867b154612b42b18907072e1e9422c8ba18eae1e845554b9f807600e408d4941868a2502494c0dd12512e7608086de94b329644d94b9b86a626cc0cf8a1906e5042e08584a297270f1c304857e96d3067c528492f86aa0d5c371492996d226ca489c6c5122623144618b930cd224a446a892f0b1216c42d2859d119a236446d8057073a14d454dc3c9173127ae3e98558925f2354334867b125e23644f588a5051a2a6c25b88d7033e0ddc5c3c76116cf279c5c64acb8a6a16342ab4a9b91aa11644648831119a12e402b8591073a145410a87370e7a1bac4cd87d30e5e1d9c23d84770ab20f941bb80cf01b6104429c809d088a1b943ca49eb968a0d14433819301ae0d4c1b987610eca279c38a8b8d155e235c25b88cc925f17cc356864f0cfa1a3c3488563168619841a9841d0c4a18bc304828513d524a65a2892f0b1216c42d288cd11b2015c54d88a50bf60d1435688670d1e1a444948b4311ae112c5c3492f968a19ec25684af11ae23340cf8057125e23642c8892910ce0d144528a9b851a2b3c5b3492981ae138c4948aca925f0dac5a288cf119220c42f986ad0c9e19f434786910ac615945a18353081a))) (q (ReplayFast.packedGroup 6 0x2ede5db888a98b316c42af4c118c5e189413b8b0e976f154447c81131212067c5c083770ec61f4c5dd86ad1216174c5654b818aa223e414688a90bf61ab259bc75905ad2b5e01a83be8fb3162c29a87d8953f199425a8ad694d3266c23c4a2f81aa0b5a501c0dd14a1273e16b89cf15691f664f587a681f715bc3f187df0e9a2074248863b181103de07b800901f5157e3338a68822715443638a03022624142598c588227280c3638113121a199433d84b711fe237c17882ed111623142af890b0fa31644631455f8be6157a089c7d1096e23fc2af86c70ba6280c59e8907022617cc48541138b16044a3e8ca030d8e3162089c3c90cc6116429a839d145e15543e887d903d61cbc24a811307c1280e2af85f314062414485855f0ba62a7c3ed87590f4a2e0254fc589153e0e745db88fe94071ed4363855f0cf22cdc3588c1114052cde48186510d221a3c24184231279280e445890b118a19e42c4855f0ba6240c50186050be20d1449e886b08ce035424182d7072e2cdc3aa4a03921619e42c4855f11f21b1c4548347051a280c62bc61f0a61280e2af85d311f206140aa8a99072e157450187da8abf1b1c481855f0d6a315c48284b30d5a194432386910d1e2244241867b127a0b6c1dc8425083a2b640aa81af01ea0d1c04380ad0026090c12e821f03d1315e2af890b11f2315c5c0858918c224342d088ff18c70e7419dc0dd0675318629a85890b6223fc62fc39d0ab21f6c3ec87590f4229fa62ec52b18b705e42894c5792161b1c35a8c5711fe12dc62cc67b0cd2237a62bc6c7167a2e844834c558de21d3a5d0c39d08b22e8443580d714421e8c3778bfb18a92e861a18ba098970b645d0455f8abe312c4824c5591161ed617888de8abf1b1c55184b30d5a194432387b50906157c33d4c4b8d8e2a8c2d285650ac62cf41cb890708b2312c5d0c8c517421e92625c6c705b2312a629c6910d1e24f2628c3bd006215aa627c4b70cf5311e3638b3c8f6b240c348868f188e1ed449e4a5f8be61abc52f864f0ac531363a687e298971ac43488c470d69312636386b08f8f1cac3e34c47920617b42ff893c988b15042c24c4381fa310627a866a959f2b3c1bb4c3f921212ac591851c949b16a45264c3d91be1a1447b4c3b831e0dca61cc19f15e9274e33384ab13a530de2248428986b036452842a784f20a9a619cc310fce1fc616387f098630b2409a831c854f071c11f429b854e0a6a617c6cf0cf616742d883d2985b197c1e484fb0ade14843e487e29857228c614c2f111ed309e4c8899b14fd0cee19d86410c7e297416946f5830a14b2038c147029205ac03886f50df5309646e8b1185da23da1e5c5710ade07c41e547038e321f2408c8b110a390f2e38183ca9847113c1fa4c218906121460fc03307813076225853081a7012c069811e88c3117c23089988a07125424b84610dbe140a60dc21507c60a1421e862898330b0c162838e8a071e2428186e2982f040c08089a0982b19542434c138a5a14c427a843d0922288c1f14c1185da237a607c58f0792198c1f083e3072e10f42b186250a6618242b74c0d85420ce41c24c0b98061774408c99d10221a7a604c66109f61aea603c69f180b26d41674b938cc207ac4f3849117261aea601c5dd0aad300633285850afe0a061408200967b199c59e4bff88f62b0408d4bfd8d9e113c25b85308e470bfc18085bf02561c8c3c74bfb81ae064c5574bf988b613645f786a097e7138434e8809101e204c0f5879d0f922fca5fbc86901da1f825fac10908da291a16fc33f01ce0b7a3cdc38907160e1c464879b1555061e0918187028d2fce27084590cc213ec5708493022214724d5c4e113552fc6304862497df203c3ce8476979b256c5e64bed92960f3c4ba4beb851a27ca5efcbcb17bd09c627a8b0684d709c4135820e97d309ac3c34be783ea08425f2c63f0ae52f8e3c485390dbd2f862a1856897bf2f74503818b06ae0dca5eec28b06aa0dc25edc7410df5167e2cf8bd98cda15240fe858097af1f4c4cd83a515752f561498a0697a716ec5034bd1820a04725e7c5e30fdb0fe43f6460d8c1a1af25e6c8531266281a5e5c29303360dda3c5c78b09e12f262a085990ac92f1e5cf8a3b140d2f160cd86e28427084c08e4bc38b8608b25e0c3a30bc92ec603f842884272ec41094bbf92d2005c00680150fcd2ef60cf83728d8725543614bbb8be61ab25dcc68f0d221ec25a5c5f316952e8e2fc87b0832301440c8811e969725842fc8017001a2d2a5cdc5f311792dee347869116852cfe1a68af2962b1b7c4974add80a2066c08f4adb83320dca269c4d30a3900e601d803902392b46208840f08f92b0e3e48520955b0e4c1ca865a94b310b42188520926b012c10a441588f2105423d44db88b6049c26d8935098d28ee1c5838708f50d460c5835106e505c60c58171023124d622d84bd08f1244e06e89b2900b13ec082470b88b2117438581048e531be437d876f0db6117423c847b082a0e9a0d1c72903451db621984310d7511d61c5838d0de101b615a806c875b1a2c27f83ac80db14e423a86f0803b01b400e88a28dfb225c37e401d9112222c00e839985da221a00ec669113220ac06e82ef111a26cc3a7875713ce1e841cc801d11261db4465867b07a6169444f839d1556115c31a863b08b2) (q (ReplayFast.packedGroup 6 0x1d5c3aa89970fba1c6439786eb0eca2abc56e818b14e2174c2fb869f11521a041468a07041a09bc1b84a71981e158c2a0890c939303744e48815101e1d643ce8a2a9393037453886a1150e18ec4e4429b8ffa037414d88ff073a2eb65d68b370f452eb6089890f144211f448384e1095a24223fec5b30ff91e161e68669175a19ea14dc113121e1384276890910d61e1414d4bad85e21ff644587fd0b4a242a3fec7a50eae1d543d0899d0ffa2eb2641c7d51903203c5444a798aba29e44084c7f8ec631f64c887a498f32054636c7590f492f4e2a08563072e297652e82d6879b0f345e94baf81960b5a1e6cbaf079a288a47ec77f11fa1d941b9893d86aa0d5c50348fd8cc227643ef8491092e18fc08185770c1e1bea2e0c39709110f3663686610a2a12345918c7d0226243c63c84d5079a067c47e81ed107223ec48087c10a4217045ef87610eca279c39c8b0706aa0d5c5038293013208322e0c43d0cc2044c487867f03da20e44808701151227cc404880f050a0a2c149828d13ce1f544548b0718120d5c304860b0b821b9c48687950b3a110c31485f7121616442ab47018226243c33f819f107223ec48085bb0b7a16fc6048823103a0bb43b588c506e62f2c06680d9125e1b7c42187008f8319fc3e087cd0f86279c3b589a7127a302263ec113121e139463c43cd879a288e178888a879b2ebc63684fb0cc2044c487867f0a2a123441c88fb1202067c63d811f00ae23fc17688c505ae1d3c4cb89e7079a1d9435d890d0c162f7a47ec51518da12343348113121e20e447d890105e2222c17782ed0cee19d447c88c518f22c8c27284d509c219fc330890511fa0b5c3a7899713ce1d944078a2298f719fc38887130e2a279c4d3876514471aec49eca890b762f7a47ec48d1076032c06680d909162984242839708ae11a423388fd11fe0f4402b8585121a163c1e4849114460f8247ec903107223ec48083b3075623f449e81b70b72266263cc51518da1234089890f0da223e4591819f0cfe27c64f886a098ef279c5834c758eb20b3a639c3731542047261fc113121e19fc61f880b90161a824dec195137931b663688ff0da223e43678909033e044c48789070cd20bc417686771116231402b8c691767047c5d9871298d324240cf867f18d224142328c7098db044c487867f0da223e43678909033e241c33484af05da2314178888b18d224142328c6d18e3032c2424c6d833e19fc634890508ca20e447d890118da139426a898912160b5c4cb8765101e2f7c637c5d5151131b63508c6b8e06204a634c4e101ba1a8440788130f3a1c0c22b8ae094d329a43e149e593ca15d2580cb01151130d61e0848297a71b3c4844777925e0dca249c373179624ba1e6c2ed118a2424089890f0cfe279c4838b2314b630245e98113121e19fc4f38a5b181209cc33081eb0b420f5c332856d107223ec480849309222e4c0b783cd0a661ddc37882f105de1b9c15882b3111623e4149819d186a1b925e9c2730226243c33f883911f62404321845f05e20bbc44588f906ae0b3c0cf8757132e1f243b2880f0a3a14845e5869f08222f4a60dc0f1090913f602b858f0792198c41c88fb1202067c08e87110e261c5c0f587dd134e1cac27b8495092e0f8c31d863f09fa145c21f84410ade281c08985bb0d3a243a49ac8df03de07c42c78441079220e447d8901033e015c60b893507c21e0c377811f01b22dfa49ac1ef03e20f642c78441087e0f24331883911f624040cf8103182e008c1d0811f12161c4438b81eb0fba1bac39584f7126a281c146853b115216942b785f70c12306a633c4e70fe5313e25982ed118a084439b89910fa60b5c2ac80cb072e122a626c5b1189d28262d28a0898970b0c33681fd05d52c0e6268496853720ec25b844f17fa14ac0bc84f5053621ac27689050abe19ec54f83d50c960fcc24280a716060be40d7429b920620ec4c68c4b0c5a0a6c598888b1152318c4868c658b1a19fc6294c638cca19ea629c5351815312e3048617121a19fc32f86bb1036269c54447859076174c22785b117fa189431781a70f090606251849d0302030c0864a1b94362ef2089c6c5022530b61ea84af07a52b5e56b8562976f24242558b23033e14825d0c03307fe0f02344c6870d112e0622c849094df119424146898d12281a3dac0fd093d044e3da8112928318fc2ad45518fba15ba089c8df05da2314334888b0aa223e40898909033e240c41d8941121a16744658a6f121617cc52f8541159a158c1cb803518322e0447f8939120a0edc23f8c530cb524e606e893897032d7425a8907120a11646254a6f919616742a888f9022624240cf8ba111fe12d45378905120e2c8c06e87a508b229443a78b810c9e19f45c94ba1919616742a888f9022624240cf80570b221f445678905050a0a3425588a9120e2c8c2fd8b810c5e189c33e843d0c1214845058c089283154447c81131212237c17688c50cd2222c0cf8903107615b45db864f0ca21a44347893d0bf21ad4630890b0a6a163461686790b6223fc1e9805702162b3c483828d174222a44828941112221ac06589ce985b17e42b6855111f2044c484888b033e1a6c33d8277087a112447f8057159e0a141468627115218244a08c2d0362241c255801c98c316942b1841d04ef18bc31282770c31) (ReplayFast.packedGroup 6 0x19fc6378a890d42176c26a8a0699bb015c08e4c799322269c16b82cf18f232ea66cc3730ec21d8c4f389910d7a18dc1674b0b8bea179c5df4ae3858e15240e68b0a94cb164410a4a5594aa30920c0c4650301295647b82ef19b216cc45185a5130a0b2c2ce89870b6225442c48a650cce0bec3e882e312e6119466e8ae314aa032c4484ae38a6a2b8a66ec9850fa225cc23289870a6a196c66e8a5515c72674571855899bb032c5304cd98cce19ea532c66714ca199c4a88cd913da25cc33d85a50b66261445187d11849336e3ed855899b3199c45783d299af17f42f58bbe99ab04dc0af4cd3846e17ac30985d099a3138c070845915f9333e09b84d0997319542b14c61982a158a617c5f518c11c2e1c5870a97a71fa461744a788ca129a51dc4370876160a394ca3b0e5116662cc8bd2996f0e1c65c4c178cc232da592c03b182d1a362188b2489b71a3426d49db8cc2276a5a8c43116a1330e32a8cc298670cc4619446187161182385c03b0e153136102801c821719bc0854b778cde2dda406c32710192176163885c814f16c40534c2f808e30ba5fcc68317f104ee203813a957f162c55f4ab785422ada16fc6cf18990afe15f82de841317d41044b4d8bf62d3264cc6cf193131a62f98c68973717ec5cd4b5d8cce2d725aac6cd16a9322e34a8c8a985b011c61647e9808e1fa21eac04707a90f4e02383d2999b1b14513473b8e760b3a665c7e50e7e083a609c1e31826158a664c6490b5628d24ffc0cb13fd193611b832082a3191c3268150998f174c3524c4587421562127c5350b16155a03ac075006a093c214459b8b3631125d0c669095611945db810b1742120a662c19510ed090e121825c87a3011c1e84cc38906121401980c30729330619e86b4997f192c5714b5f8b162d7a65ec331026a057a3ebc58b0a6a1f5a65dcc6f0f8132e61cd83a1133132de27d8a5b0c76124265ac5d3150902be313862d083e02bc22a4c978c5e325c3164cb390d20ce44534cb1877a2a4c0778655091132be23480c3091132b61cb899b155517162e9856285ab0abc16a417b818e05ea16ac0dd09c20b520f9c5350cbe1f7433f8a070dc6175430585c50e6215dc0dc81f29957197c1aa860f0d7932a62378014878b0f14211862e94d306642718a68994f035c2768a36994b1b144c04ca38d8a25ca545c6d10d8a249216aca8b05a9328636887ce993f121424180eb071d32764078a449937103c2ad4a6994d2147264cc6d1123d325e2e38618992b067c557417b82f6043a649c0d9009a047a253c4a70909324601483c495171d5c4cb87a1101e2a2a647c4ed164124a6004801303d121de27389f08fc7266c3e98aba8fbf21dc49446398fbe20743f1874d0cc2124431d86ba81f70f2433084fb01f618e431f89da984311942538c20991b0abc3428b3499171a4c34b8bbe84ff09ec13f81ca9423005400680f4896312c450849c3867e270a3fec2b30ff9322623d863f0aa9135e26b84f90a392f8e29b8be295cb2b94522483989ba20e252bc4850906032c1cb8a5698f70b3c320855898d316545294c3f835230fa627c6130a8e160261fc1a501212f965f2849098270efc2008c60976f1194255848496ff1a042ec869e96b3067c1bb427193ce09c2591c6a1160e1af425e841b0b761e2a580c60b140d27564ea8bbc95ef31c41684ae9854217dc2b185650c5e078420e83be95c70e5c2414ab78da22d62538c6cf0cf5288e0cf893589c21472053c4b7089e0fb41f9802900c2029c5fe490d833e296c08e86ef1045242e35f8a0b0a39241e23284ab0cce06060c0848492031b3c59e48ff819e036c36d48fd89b2281a47dc0f115d21212435c0cb022d044e08988de9077269c39b43dd8aaa2adc1ee429b8d0613dc14d86a090731a0c35047c18d421a7c20d84d50f1113f633288ae879b0a4c0d083768537269c3d3411396fe288c089890f05de23e433f83cd05362414334883911f6240427e859d0cf612ac25989071212067c61f84d509ca1f045db843d1076174c3178625050a18241bb89d5181120ee33f89f315120a14404862d13ce1c063048c0889fb0f3414d89050cd22eb447f80570226243c17788f9107223ec480890d0b1e197c41d8909033e13f42558c3f120e2c8c26a84e507921f0463d8bb7023a047c49a84410202036447e8ae30e022c042b944fd8cd20f3414d8905175a23fc41d890905de23e40cf890d0b1e015c089890f107223ec480867b0b4a29c4485828b052614d45d980d918d2241c1e484fd1912305c15882ce9077243432f8669079a0a6c4828bad11fe163c41d83d300ae0bbc47c84b30cf616944858535189e07bc0f88af7120e0f24645818510d6115c6094c8b80ae169448583c9096620e447d890114e22ecc14980cb01b2305c242848b08ae0e5c3ec849495ef11944f680fd10d631c457b82d690d706140c98c1d10d6121424180ef07813226331874f0eae1d543ee87190dd615bc2b9811d042a09ac0f78293182d321e06a81931765321616b82cf18f303644214bad896a2992538c589159d22a637d86e30db6210c3fec0cd05a11e1627089c885371e141e68113121e037417788f91392138414d8909121612b425b890711fe0bc444587fd072e2eb23fecc7900ae044c48789c909d213643fe80dd107223ec48087a50e9e)))) (q (q (ReplayFast.packedGroup 6 0x189a033c59d0b0618b405783e918c501962d285f50c4d00de031883711d630fc0d28a8f00fa04dc01b83830d6a23dc33f82f900ca189c2d2859d00cd019633f861504fa185c5c288f50d0623cc617864f0cae0c6a01bc063029a04d409b814b106e23ac61f81a5151e01f40d688f1035206140e18b850bea17e421188f711e60bd417c88c303ce086403280370fc208e418d864f0cfa072c0fd868311e9019602480650ea223b425a848a84330b1c2c387e111da00dc02487508387174c2e485e9055a0aec47b88c3180a2a2203ec231063204dc0a681c304bd018e031821900fa018c150883711d60d7c03b815d131e04dc0e1c5fd0bd62e1203ec07d02b6018c46f8b5505ea230c61e81c304331b4460641c382420abc1a68b34814b265c167407d80c62d5447b88df187a0bd446182af019626cc03e82a10da20e143a7875b069a0bfc180807f0056265c40789e7048a0be444480a511e22ff4473814111d2238c34f87f3083616fc260878b0fa22f3a052c8e911c6296c34f87f311de106c2df84e109aa199c5e788ed175a153c2558465186901f64cb880f0e9e1d6c150815d02420c1411189cb04bd019e47a868311e5018e033806302c201e40ad82a900fa23dc3668cef070a2e1409b836880fb019c0318161014a056c042807d0daa269429884cd02c712b4289407d8cfe019c031816100f2056c15488a711d220d447188f10da20e141a6836906260c5418882f5026e230c5c285b900fa208c40d81c30eb2269c06c82cf10861f0203ec67f14b608644778815176e1d643d288ec80c70bd4368807d11ee230c45380cb00ce0aa41c2834d06d2058c0ae80c5026e0c4c18a831100c611342298b8511e2070c59782198cfe296c4778a450d3e1fcc47985d309c2150c2e888ed0c12119435e865d0cb5070e59b882280c7230c06582a90166323401288f301f21f840e18063096a2eb43258988838715140e782190395058e4618067055201f447b88a70196029464688f302c6174c54841638b4a18ba099c997193901f63668b9680cf2a9c0e188df00ce1a2c1bc834d00fa1b4406582af13661d3c3ad83010242057401580810802109c210862b0c5e0df42ce861880cf229c03e81c311be1b44065883711d60e1414282a5151e22240338013001604cc47b82f51186092c16b88f30eaa1bac0b180f90962239c2598057141a08542c788f482c7229c03e81c311be1b441c2806711d620dc547800b026623dc61e82f51186092c479854502c605740408425084e16942b1416391e2032c16b8997101e1d5c38c874f0eb60abc4758837151e058c152888911d220d44718121060a08a411287f309aa13945a78a068497032c2ee87f682671ad467785f9170a0204099815c80cf0a9444488eb106e2a3c14288a700fa070c46f86d101960bd4461829d05ae23cc3ab87550f421d1c4ce80670fc203bc01588ed02ba2d6c09988e717fa23c412588f70d6a33bc267c5f91709092e27089b680cf01f44538009018a057403380810496109c2ee8be111ed0a762d2829d0fc20794062815d01021094213856a853b00c4019802b0ad605742f385f502662e120e1c07d114e20dc475835f120a23dc66088f3099e2a3c14e8131101a0574015808108021094213823f0a8a070c2b44cc181962a9c646c5dd15232a4416b43378b4a30442b1407d82b620dc475807d06be04c454784ce80fb0cdc0b0842717c201f447b4be18d9a330203ec8df02c20cdc210842700fa1094033815b114e2f84097817d0fc21b441c2828505ea230c54687550e8e092c2ee88f30b4a15142b14be1906e23ac547809106fa133e368838486fb0df4141862a866f056c0908161106e23ac040800917c22a3c3688385069a0d7c46f813f0d16133c19b88f705ea32344614337866e230c1578b3497c30584017802d02b6019c098813302fa2e1436888df114e0e141428cef11ee0bd446182af059e1d543a3824b0ba617745f088f299df17a435a42738d7e09cc35d4ced833a014408e4ceb8fa223ca674c73f042908ee1af823b0631339e2d885b311ce2abc4444ce58c56189c2d8845499c72cbc3f94ce1933628aa4dbc5dd136d201e34a8806936f1a144db4c778d2e1c7e09b831c8b93172438f4aa785ea230a482c6930fd71b3435843378d9a0cda387c5e9170910361a988df0d2623dc34a8697170a194420684e111da0eac25a8482881b0d4c46f869311ee103427d819f0cfa27c2206c35311be1a5434b8b850c9e103410488f2881b23bc257835311be1a4c47b86950d2e2e14387819f081a23a441a88e306ae0d5433e86470ca21a844f88809102a204c27a84f90d6e1ae43ee876b0f92127429183c7079e23d429a856f0b1a07cc04f8b588e1f138455388ec8d4b0c7c38781048d0714d444488a70b1a302a340cbbd18ee1d820e4c2c10cde11944f689d30216010c541869713ae0c8c0e48cc280eb24b44a9884d00ea31e43b1835506ae2f2c3718cdf102a05ae3ac8c8480eb153c102819f125a254c426863d0cfa1a143408683059e24143ab89970dda1d944078b5917960a14145828d116e01d450385db09ca1a9203ac2cb069a058c0b588ed0582338443c833116560c6c18e81370d8601d42fe8aa880eb08cc49480750fd5338627380d5028d01d61188a13046e1b0c226807499bf) (q (ReplayFast.packedGroup 6 0x2f3a014c02900c1031e0ef89cc803f0d842e98403080a031c4b08b4b0bee2c2c47585a50492259445a8205011e022433f82ef12320aac58d86cf12ba0bb4146892b109210ac4688a891452202440a89e70ed61d64655837106ee0b3c16b835703420ac4159801f1341031e1b081f90ba610141fd854f040222d430382550b3a23ac176866912ca08144688acb0fb61dac3ac8a8d0226031c1a6835d13822462063c2c10d26100c047808d06360c8c19a813d018e004c10182ea84ab153c20283fb0c0e1b14102808f011210d421d862d06ce0aaa100c361040a07e42e984370806023c21d85fb19ae09541bd89650b3a19942bf8a3b0c9e195c2a4820105da23441728a8906362054481875915190dee2e9835e84ab100c66b85d304aa10d421d837b12ba1b3c316859d06be25921bdc92b109210ac201840507f62a2440a880f0ed61d643ea837b16361b4448c837d11a22a3408983310fbe06640a6437d880610141fd833f06561f7c4818199174d0dee2ce8acb12c90de61488a06849310dc21d82238cca2c5a0fcc403080a088c0fc85fb169a2d2c119824906ce023c044843508760aac362862c8493225c2e9859d12ca2b2c3ed824906ce2462124c74904910da617688d083f325a40fc836704460da218ac31511a10da645a89190ba62a2440a874906c20926146824886cf0bbc47541f983f217dc4b089690ba62a2440787d511d62b2c1788896849b204456541f992d225941b38961080a0fec303824d0ba610dc21d859d0cca28ec58d857f0d9e14cc4ae836903f223aa1b4c67f086e10d444b869f101e1f542ab855b0b220e5c4a283ed095e12d44ac8bf312a90d9e20285f70b2a0a9c51d43618466225a18ccacb133e2a3218ac2ed11d5098653b8aca84af0bc417c88e083a315140e84233880610141fd82f1170907460e789e8839712dc25683d082fb0dc44d48a44815f2cc40e5401184660cc400880af02fa0c640988b30815f02bc198823304ae072e2fe825e82fb02bc198823304ae05f42fe826082fb0044516833104ae07440be831502b902be1988011001602bc1198257002e201c09881cb0022002c05785eb002d0d7e6418aca86231d544cb899d101e2a72152c01305490aa63e888e6854b043c625429d8cc2235214bc80f0c8209fe3ea855684fb1f4448a42578022002c057833100fe095c42e41cd83ee2b8a0bec2c704660cc418d832102fa095c008800b015e2cc40e64259858e08a41198011001602bc198825910ba0c6403f813116622c3411d42598022095c12c8a2d04fa05f4598427d8662057212cc257058e08a41198011001602bc19881cd839a08ea12bc2330022002c0578331058e01fc03b801706be152c403869502fa1fec1b3827f0506095c2e841cd8466004400580af06620b1c0e68b0d04b201fc00b854b100e09fc0be809084eb13ec340424b8c0a17c400b423b84be17f4400422983a2270a10cc9e716e223c20e2c2330022002c0578331058e08640e281d30a8a09fc24183b7002e17bc403826102fa26fa0e2c219090608cc19882c70022002c1e08423084a2b5412f81c5145a09d414b815d062a05f432d866906cd08661198011001602bc198885d063201fc09884830846072e598825e83870ecc0778486835319dc2cb854105e20bb446b81cb008a07f40d482190ac629ac01a838f12da2fd406e81c312e908662b085f70c4207ee0f2802707e906a633b81cb05c207f4022859705da235c332854112ba2f2451a85670352174c4b68397076a0e3c4c080dd17ea25d4510879d1901072e2cb86650a82160430d85970cca15041eb858517da0bb446b8a6b12da03740e1c4590b3106a62a08bc90ace1a9c2ff85ed076a196c654838e834b03540c98a5082a70154576414d86ee0dcc16b82cf052624bc06fc0df108504ee06a89ce815f0cc409b8697080e0d8203ec4b51311019e06d8bd680c7033c5a4403780c60dec0318185035a20dc4758c3f034a2a3c01b838300ce229c46f8b55187a0bd446182af11ee0b3c4cb880f0eae1c643a789e711e206a416a869f11da174c03e860904fa302412f88ef02a62eda03ec62b0c4e19e42d88ce708aa032c20e848a80cf018c0d6883711d630fc0d28a8f006e019c122838311be099447888eb11d220d447182f505f2230c44481e7055e169403e8a5f0c4e23dc61e86090c2e0b3c47a874f0eae265c32f89e70e32203c16a869f16fe29041d68c0911da178426a8a0711de2d3c040c0cb176d019e0318383006e237c0d688eb106e069454781a905ea230c1578067114e01f435a88f7187a0b3c4cb880f148623cc2d2856b147a18bc33d841d07d6115203ec8df055e0e0c2e98b9511ee30f46034067806e237c17a88c3055e2d5461e8b5511ee018c1c181ad11e223ac41b81a5151e06a461f82f91112019c47982cf0eaa265c4ce880f00fa174c56586a311ea1384332859d0c2e23b45d680ae80fb096c554827d19c9019e55b85f704fa096a032c02f010100de031883711d630fc0d282f5118600dc18c8239035208ec0d688f1030a01945c28697027605dc48282ad0cb223dc1678ccf0eae13d428887c9126a23b40778bb680cb018c0d688eb106e06945478c3f00fa06a401b823b06320a9c11c85cd0706019c47a82f900ca23cc48288f70cfe1a0a0a5c62d083e) (ReplayFast.packedGroup 6 0x281c4078b7f11090b0e1ae82c305e207e4449435d85e22282161c5a30b42224a100c89b05e223ba052c2c306ba029432f83fb176a198410084ab0cba1b4445743fb8cc2197c32e892311c2247449084ab0b3a07e448a859107f5107e3a982ce880f151c34a8cd287f712ac23286330c6e2edc24180cb072e28c20fcc1f9079e0fea202c8f505de248a1f5c4a913110b0e1ae80a50cc2197c32e83eb1246238448e85410b2e12ac1fd83cf014a197c1f5892306ba198448e84ab141a165c232854111c21974202865b05860b141708ca10b020ef430d8562880b0fac052891506ba198448e84ab0cba197c49188e10a82165c1fd8bd3123e283454588cb00ae011c23282050c62194c202866b09ea2a0c2658cc50a1e21b40458085030605e41758c4b0afa101c20085e708aa2b342b18629006a0aac12882530f9e03a40ab44078956072434c44058c6e03f45db82cf019627421fdc9ed05d216121f5c2ef0cbe19841ae88f511de12ac3688a0c87d30bbc476436785de23c21aec0a50cc2197c31a863706ba248c48e891b06ce12b4257891f122a1f4449083eb124a31a41cb83e887d703741f5436781ba232c49283671242283464c83eb89c22c4a1b3c0dd040a18d431b87d105a624543ab83eb0f422b8448f435d8cbe2ed432f866106ba0bbc1b34369929225ac3e8897686cf23dc47788ed01ba167448088f109c2338a1aecbb506ba08041b382ef067a239c434859d120204ec4784367803e1b241ae82ef11ce23b42ce8a5f19d50d763648b8304030bbc47741a9817204ac50f8104814b007c1b482010cc2197c31b865d03520f5c02b836708e202944b1885b12f223d44bf83d3095a119423589ed01fa010c08484050a9e0fec1ae8a6f05a22be401983b7071e265c0cd818b1832151400b8765101e196c2dc869517ba2a243f981130dce106c36c87ef0bc51016330865f12f211943198405130502962ce83670cba02942598a70814b0d9c0d482010cc218cc4ba8465095602944be84058b22295a052c637014a007c2a0836906ce1974330820112ea12ac23288f112b624cc42981a907ae1d944078a890fe6174c20d8acd0ac62edc01883b7080a2f7c2dc85d91176074c00c800f058a042400a865b099619aa202c01f08ca197425d8839021621f402380e9071e07f4627801686cf06a41b48201080e0d9c4b687d1083e25f21b3c40706d219841b3840512ee25ac20fc5410b2e107a1b3c4070352015c1b486370fa21644167831112a621344968367132e174c2ea85db0d9e1674142876517be189c31784bb0c26112c3614405880a101a20fc6350c6e03745438757132e1e84407847b15120e5c2e2440783520804330865f12f225fc4b887d1130606d62d289008353080432f81a912fe253c32e82de83530804330865d080e06a40da82df12910ebe2e98c80836b1984100840703520dac10282cb0cba12b417d805b129a1b3c506405b8b422cf42568bf5036a168402d41b5803e12b41e7846b0b42160c0da85850b96010c2a48395001a0ebc22383ec80b7007c1e78b7717ea01140fe82e103fe0ba455686ff0a1a149c048805b07e506a64ba88f1129625f425781a91419101e1b482010cc218dc16789970eca203c54487f318de176c203897510a624cc4ad88f112962fb45ef84af09761364085846512d9101e3f986610cba1014498885112ae25245ef86cf175a13644b544058d9e100e2ce8b3c87d70f3c0534369840219841b4898106fb25ec1be837a86d30804330865f07d625e44bf86c7167a0da42d2898286d3197c33083eb07f608044bf89790d8e2cf42c484ad0c6618dc32e82d30eaa26742ac839714de25c43e8836887f7032c06e835c87d70fac330820111960fec4ba84b3096e25ac4a487d118d225da1fdc4ad095612bc4b6894b0fa231a44be43eb840218d431b839711960fac25684ab07d225b21f5c6610c6a18dc4ba84b312d60fa655583838f461d64543437d930212b44bd437b8d9e29521b4c8cb05be253a1b3c6370e7608520e4cbb701d203bc3f0839103910d865cd85f711810d764bc8bb712e1095631889f10d421adc4d74201833e080412a43159946289c45b42558c6e2ce41bb4249896a298a100c201033e18dc1678757132e1f243b28bbd0d6e08ce28e84110a410806149828b033e198431b82cf0eae265c38c87c90eca00e452c8bbd06ae1adc49786f90a421c343c88443155e015c0668bd083f3152432a84a9148e010c66141e3873a2aaa0eac3c9092104f62088a0681bf037c16b408d83aa078c23483928113116427d8a68803f0c541b38919011a1b3c4ae819f003e10d421d86750c520a1436289690cfe02244b0892b109210ac63c89ee811b02244b0801f109210ac21a843b0c4a18ac2c485b30b3a16c4142889712ca251429a8057011a256433183c911d60bb446882150e6a1cdc39e81eb0fba26443e9872f0ae615bc3fe8acb0ab231141f181ef0b76104c2308cb7021b1404248408d8b6225142d988970cf219c40448961086e023421c89d3093a127c4aa846d0fa20da4086408f81fa125a044c3150112007c21a843b0b4a18a404786250da208cc15582450d8a25a433f89190d9e2574142824912ca153c4958437085610e45ac878513e61d843b1895513ce269c4e986a112b213542728c090c16))) (q (q (ReplayFast.packedGroup 6 0x1cb42c783c917c9096612c83310cb21944233846907260c6c21a82370019086610c8760952314d42c68a568333066427389ae8fdb104c3f64a8f8d8a27ea542ca6914ef1b145a24a6b9196236a534c343068a2292531c3d11479193616481350c9a005252fc6c50d61297622e8afc88ab1b1422a40998132148a3f6c7ed0bc9050e0a1847694ab1a6c65284558b4a115248cc67f123126be4d787f2948f00bc1e04a43851a05f251ec6650b2e28f2140c95d117507062c2857f03820a0251ec5411802161400581c111c9027e04d809e9477170c5a84a3586a6237a518c68512c1213e433884f11b916be1d885af07e127be2da89ee945b13b424988150fe525861578960945326144af8857126e053443f4a278fae0f245814a1f86662292495c92b06e528464218cba93df11441f949c38eb21dac4e1887a89271dac3ac849293d3293c4e049cb90860b3a4dbc987136e272a4e7cb8f118926fe4b989bf1397205463349c392ae21444988492937f1d643b58953109a24b424949b78eb21dac42d893b12c6124e06f818997ba062424949a38466262c50349a18a6a163460145a78762169c1f6499f912210e20a6c19918ce20543b5814c931b14d42c68558834323ac5ee867f0fe61a7c27284d5179e281c0d0890e813f027c2904989850a2a120a6c7590299071e16081c692d3293c1b944d389f2134a4b2c9e703d62c1c4a8897b0792305a401c3931005038627680e092c33154546495d868a1b145a9451b91a623641ce87d8831f19fc27d87f313e20a6c409818f03421f24503843f0a35256602a8ace92ab2ea408949459322338249ac28d06e224ae3b0876313ce264453d82ce892f0e241c5893104f313ec24841c7838e080a01fc03b007e125a0e3c2eb038e0c6a101c2eb063609e4101491989f621de0cc8876921f0a341bb434f8eb61bc418083050a6e0d3c5ed822c920b0a4c49741898312065c37149038f2a110a475c3571875234627d8b808eeb10bc3ba48b593ce07ac1c48c171261037e06f82ce86eb1b8c497828b06e909ce1398a06915f25ec5c6890e912f063c28e488b8e36157242ec39d14b9213e0cc875090931e1c5ee89a304d5204613987870d752036411881b0eb21f4c63d4807806a0792400c353170e2b6a3a8c67f10ed038e22c8750816f0a343a78761059e0b5c1b880b70562038c58a47fb855e2e3463a88228fbf16443d6cc0b0bba19042f144a5851a2942070c0e10cfe12943218a368ebf0cc4089475389fe2c1a35bca8d14321b62318c2af06a62cd21f7c19f0c6213844d586b713e107f62a481fc804f009c01a83ee853b016c14e475181c229a2215c40b08551d2632f89868e8f19844ba473b8cc225ea312c00d002a005c3d640b18c4a02c431341fd83fa1612315c5d30c5518d631a839d08ed1bfe32f88f48dab198447746cd86e22cfc10646338c6616445b646a798de2fa2351c65f0cc225e234cc5ef14a51a0e6678b84801f003c00387bc8cd71e1443041a982d206a232ecc310fc10f9e24283e70911028e0ad815f02ea028c0d94657866a0c72316c465154918ae1cb8a528c2b005400680170031181e00b81e48be300340f245ef877a0edc2058015002e0e3a2f6c5450cb5178e18882ce8ba310f41f145cd8766122a2e5c0170ebd171607784888b33333c37e45958bd22e8a2c3c043008e128a2c0c581095e29522c0c8a30afb25442b0c9850fa225ca2a3c951144e22c20b7c16f0239149e48e866312450d9e1b3891e899b12c4449858b114112c62c8858d129d127e23386fc87d70ec465c807c803f11941f54011803e0042057c01f015d092e00f824a8477007c11d4259803e0962230c01f1421115600f8a5e801b007c0064015803e0052223c01f109d005e00f80168877007c5984177803e05da21cc01f0ff5024600f8090886f007c4c6443581de0ee424543bb83c20eec2b5442b803e2ca4427800d15590fee06e8abc8707009424542c3822608065b28ba6839b0cd44fa41c5890600cc24240a5890612145248c1e80b7071402d80a511ed016e0e2805b0cc223bc25588ed01ba12b447886350c620b0a052c1c500b6198447784ab11da12bc47384ad11e2029444486350c6e0be433b88e1033e2eac08986931776073447941c580b6029433081c5095a078e178889a838b0bc40e2805b014a198431a86311136227445184ab1132037416141c585e2016c05286610c6a18dc44d889d095612bc44c88930d8a0bbc446819f1756222c3498bbb03c5016e05286610cbe016c47a88ef1112168c48081c500b623b406e86350c6223c410088f70587138451b420180b6197c46588f480b7029432f835d05e20b0c32e8661014a08040e286350c6e226402d86cf112628340f142c3814a07141788899113a232c3c288a283c7227c0e6c38303c5071605286610cbe18dc1008465038a23a4471883511ea22242d18901119623c448382f911ee0f3c47088e7033e095427384e509aa2edc2418869019600cc0748ba9059a286c16887e10226014c1aa8357132e0734503880f16fe229a0e2c0a50cbe0d7400f865d0cbe0294330820105860f5c232863705e2225444788290b3a240446582ef113a228c446819f04aa139c27284d5176e120c43180cb006603a45d482cd14360b443cb888b00a60d541ab8997038a) (ReplayFast.packedGroup 6 0x1c4c38a872513361d940a4847d06ee0dcc5ee8bcb00421064146807081771b1419a8a6902260a34345835313821d843b289e70e721af44e786090cce31644668057042a299410685890b1e23640f689dd11b5022604488d4805b000c53b4027805a009c0af816108a205cc0d9405580aa0852001c003123e246c05d878512490346178888c8177000c06880ba81c7073443640d18006038c34d891f1236037441e891704c221b40de88f9055e0d641ad82d30eae1c643d087c9169e1b9c3718a8b0f2a1c3406884df15162d3c6268185155e24542218c590a4213ec48e40d181ba03445908105123a046c62c8b7884c31a6c06e84e3128a1c4c55a8915151631643d2891d0eae1e8459041bd8d36000c54581cc81c7000c48f891b0d361e943a787570eb6279c54580bb0e32037441e8911169e038c27184df10da073447c868b055e29f435f86bd04da28ea071c0dd0e322d3c3d086f3107a245c23c80631642115c321863b123a1afc35e84ff037a21b407188f9060229f4095826d0e3a1bea071c693066a038a0dec6670e32065455a8b410e05038e22a86af1242174c13087d112462e0c48a40bb911a01d617888e08007038c00180748087010c0e3407592da25cc1ba88ed00ea06f2050cb7f06f101d61ab89730cfe067c4a9892d109a26fc03a80730e9e1d5c4cb89e70e321d9440783cd15121fcc0d0892f09aa16f42dd870d1812028408c810501760acc37840a181b2033442184630de101ce33f819f190a0b5c37b892f01b22f2c14980510ec21d8c3b389f313ce269c3f987c109ca2dfc2dd80730d76145c05043758cfe254c496884d177a1a043b0876309f2279c4c889a70d7a2a243f985bb083632143c4400381c6000c4c0837511e21e944cb876507462f2c2d143a3932e203c3f984ed10fa1364544841b0ba61d5c3d0874f13ce0d4c089835506ae0d3433f88531266256c06e892f0dce2f343df8b7f18de16f42dd88bb12fa1aec00883310b4a141c22c8a210de20e5c42185630036193c618801886eb2504429893312b60cee10187a4845f13b44d7420f88720a8c43842038cfe1d3c4cb89e70eca203c35e837317ba2f2c54487f303161bec20d85bb09b21dfa001c0e30f0a19ac54e88f712120d5c3c2896710be0374001888309c625143b1871303122a9c1fd40038f0a03740cf84a511820d541ab834d1756044c4b3885f127e0cc41018293125e1b9c3b9870d041e30e4168804b00ae082c3a78757132e1c643d087c90eca0fec001833b06ea0e8c2398b6b0d12209a001c7290006041427d8a2104660e9a101c78511ee067c5d5811301ba080c0498b4f00a210e438987170c9e322c4c8899b0dd617f403f82d3042a190c2c48aab072e158c61b857c84071e1447b866906aa0d5c1a6819f1756044c008896710be24fc06e892f0e1a1e0410782d31432080a107c85f127e037432183a5108626141b0801b00961694619811f0c9e1c4c656856284071b9c10282c1033e2eac06e82d30e9e1d5c3aa81eb0e321e843e486eb07f6325408f80fd00960bac0f6820f040616341ba877509be2dac46886890a6e11740824203858203f417581ed13ce1bec3a087290b26000c29e856d020a06fc10184fb045e170c33e86ba94ab012c08f445d88ba1bc21d2c0dd0c86210c02583a5023e2b04555490985e2228a071c69b01c625b40cf8ca3058625b40cf81cd10f2035452a8333121129560e6887901aa1a4c0cf8ccd121322dc252874b9132099e17888ec837b0bc444c40e38d36038c3a58ca514aa2574199887d17122424489868b06a60abc3a789970eb61d9453e836f1282099c48987570e320374499895b05262abc4a585b10abe25d408c80d308b22c940de896094ab037445d8ae114a9293e1468a4f06dd2b8606e8141066a2424489868b06a60abc3a78757132e1d6c38c87a10eca29f4180822511e21a6c429895b05e222741468add06de062c373831f0f6e1c8455b8ae108f12ade22d845d025529565c484a512811d2e071869b194a1d2c5a988ba8e97295434d8ca50e962e2455b835313ea044a55bc0dd05ae265c3b2836f051a25023a5c69b194a050455b890906a60abc34580dd12fa0b5c3a7875b060229f4112874b113a037416b89970eca1d5c3d0871910a6256c34d828d0fa22b741b7894b031616c4373855f0f6e25d422c8b2115c3105426084f2956f1a6c65281cc85030a0443e4941913a1d2e17888f08b470bc444e40e381ba067c5d58113153a0d5c4a08333066a31f43b187130f860ddc2d18abd023e296404b892f0e1a038c4348865094a1d2a553c70d01c525060cf8bab14ba044a071c0e309c62502552cccd10c929763498a5e88571a4c52e80110cd20b045958657026e10aa54ec19f18fe0dca3a5c2f110c50a563a5829494f70bc44144a5d8c0a1aca515c76113ce29ea4a0c1050566034244bc4bd0d7d05c60b885068a3b0e2c1c38aab12590dd606e819f0e5a14741ba84fb0e1a225c3d18063145604143ab871907f5225e3ac86ef0ffa04141fd45a380760fec426408d8762023454a454987622bac046c08d090d07de2d1854903ed04ce09982ce903f203c23bc7d50f3a250423b472d89fe225a068c0d114b91b0621984310d81073e0ed81ce81c713ec07141f783ee16120e7c1cf0fc11966410881f0e9a)) (q (ReplayFast.packedGroup 6 0x6ac0bb423b8cfe0fd20efc28d02fa23ca073c67f069a28d447988e9106a239c1fa82bb065a16441ce802118ee0fec0ab402f805a00bc053c4b717a6029a06dc58d0a6a27ac3b140c786e606145fe40b38d9e0d341a98113066231dc239402f8166039c461802d0b4a240436788ef018e23d433f8459194e00b4367847110d2239c2d28057019e1dac4e08371114e0a140ef833f005d031e33f8459194e28d447a883711ce21a42c78057018e033c06d88a681cf0bb446685a5005a1b3c17688db120223541e480570b1e233c418867f0042219c067876b01ce27041b888a5050a17dc3178627087a18241f18b570d79039e36785a505da0d341a981130582036c45285f706622cac13b8c7708962d0a06dc28d19d1033e3c187e5102a303c2e98a8881670dac05982fb005a039c06d89010b12033c479415782ae21a2067c3d311ce23d41ce83fb0cce00b4256846b091a04bc43488e9106a238c0ab80cf0225055e19688a7002208bc0ee82dd0fc232f403f82be81b723cc26688e711ea015c06d40e787a60d3451a88f311ea23a441a88e7099a106402b88a701b6199c256846b00420cac073886881b7239c1ce8535153623ba059c3d308de0bb446688d911b61064452812f10ce233c41888c90cd200b4367847711aa12b406780b30225033e1ce8bf900ae10642c6813d13ce2c1c27a87b50b1a14d406780db00ce1c4c08d413d80ae1d843bc880917960d445ee83e50fe631bc09e40cf97f219fc01685150eb6279c58386bd195613d4305849d08ae2ffc37880cf056a1b6c00287b90e8a141c116816d060502ce23588330662004423982e706c60d94251843708760244236839308a601dc059802504760c4c0ab447791b20e7402b858d0a6a233c464867f08e211641e4851b07c22c643bc87830ef61f744f386f10ed6019c3eb8cab03762f2c592446f8cd20f4c01686cf069a0d4c08982ed11b620c446788d9119a015c20c88a508de2354256846b08e60084433447390662cac1988b43089601fc29585310a1a10dc11880ae88df23641ce858d0a6a11c41e4851b07c207543bc86b90aa10fd647988e711de21a41ce83f4882b062c5e241058f5e1e8c22c8491082a14040824021832613b40108bfa8777004441982c103fe0b9421b8c7716562d0c03f86030776116c0ae80c50f95118e46c844785da23ca073c011045e07743f080e7088e01fc65e445d886e057222dc01102c2056c03d81350f950e9e645871f177d04162798b210a0d02f619d8669005a14541a9835506ae044c16089c909d2136405e829306da24bc49e86e70ee6182c3df80dd0cfe0b5c49c874f0eae279c38c87a10d76141c5108105074d02f64e484d909d20d5c1aa80bd1406066c497893d0dce14ec3df80dd0cfe00b428a82d70e9e1d5c3aa89970eb2279c38c86eb0eca1aec28384590c8a210c025812997161b3205ec9c909d2182c35c835706aa0d4c06e8a2d0cfe29440cd893d0df6136422d871d0d42202440a84c70eb204a405e8a86857f193434a8014845f21a415f8bf7139904be0c9822e820f041c09780c88287155464486410c7e050c18043a38d960e8a1fac45907e9106652285dd101e1f5455f44138d9616a43c6440f88960efa1fdca450bba222a1fac4ed17de27121dac5b51429075622c81d4874717cc5518a4c848f19fc3ae89a714fa091c34f439583361bea051c135014632f4064807f0ca211bc326402d86d611c4001802d0176235a0a4c2f1110d03b63e48a58805f17dc2d2856b1552098c01783be805b0dac238802d0729026601d86a4805b0dac2388099000600b403184e10746138433f80ed0d4226a45ac40ed89c2067c291843d05da23a4471883505ee22241a9811306ae0d541428293051a229c0a4832b11e616940ef80ec872b000c0168b1100c503b62fb89bb0c52096c1188b0e818f004406389bb01da039c1ca410581b62952031c3fb11860414178806311ba13841d1c67f1015018e46e8a2309f623540cf84e10a46221c1aa8357119e232441887f3102a203c3b586ef0f3a0f3403181490746236421f8b5d119904161fd88c305e2230c33488dd09c219fc33b86751016221c46188dd09c2288c27a84fb11aa0e943f98815101e1bbc3ce8063020a1dac5e54105833e1384291843d144613ec1aa8357119e23244188833125e052437d870d11b204141d18abd023a10fc47f8049119a06dc1fa83b514650fee04c88dc874b11b408484a082931b9c3ca84e10cfe134c2918149140e110c2ea839d103e1a720a4c5db02922c221d1c35506ae24bc373870d0f2a041466e8442813319fc4d5402d813202ec016437996322df408d40bb85da23c204cc02d01760cbc089837909c6035c1a9809886f30d0c1ad4099833e026205dc3750059026656d809901750dd617682d394be1a4434784cf05a50986176888881771da43e4819f04c202ea1adc2ed10d102663b287690e2a1f2404c811e85a71b1435a426189fe1cb448587c313362b7a05dc52309a61d843b1876513ce266c38a80390d82047c23e8ad1070e02ea0decccd114d02ee1ec80ba8293103c20984768177110c3c987910efe1be4343860c81130a34532402d800600b4443807185e2230a016c00311ae00b40cf88cf10621b1405d886701ae138c0108bfb119a3164044402181ae) (ReplayFast.packedGroup 6 0x77c08983530d16233c41888c90d3601b454288a510ce050c539815716f501b61a9868b073a164402b802d0a2a0a3453287350e6e1cf439c899b0fa61cbc3b28b5b0aba0f941b7806d11fe177c0cd87930889050e1ce859100ae0dac0a080d717f60d1c38887130e2e09143ad899b0fa61cac23d84db02860f9432187ed0b7e0bfa0efc39d0b221a4c0e6886701ae2fec389899b0fa6292c64441bb888e0dd41a1835b073a164406b8bfb0fc61c4a0bbca051199055e30286b4827b2fec550806e81cf27d451a40e1830a2b3a017c6c708aa16942f981b515460f442b28563006a0efc200844b185e2c143178a6304a207f40f240218b4a17cc0da82ed1546298c6098564801f00b405380e1001e228c47b847112a215842d280570fa200b4010848d07a20374334802f0a8216140f687a50eae1d543d086eb144208341cb828d06c2294a017c987005a0084238856112ce24fc42f86cf005e11c42b085a500ae1f4406e89e901cd04463a787570fba1cbc607402f8cd2169401686cf06a6044c16080570fa200bc073cc6d06c21e0c3f28c0e81c3003c61240218a2a0df2007c02d0042003c593866905be037401680e70b4a06d444d8111005a039c0da889b0d9e169444989c909d2223c414867f1142038409e8a890ba61e943a7899713ce1d9435e898906e104f6404881503d6279c3b581d519561af41b9860b03361a32070c8a1005a039c0da889b0d9e19a42d2867b11260384431847106a6044c160813d1512174c0ab85650ac600d41df8171880230ba0abc6550a86304422585250b3104f61a683c9101220540f587dd0eb2075458c8a870d7203f43208af30aed039e44989c909b213a406e8895111e19fc0168515113e0e7461387131036039c2b6812f157229fc4cb880f18de1b8440887bb02e104be63687a281cf224c44f839d184e206c3bd87a70ec619a44e484d909d2038443180dd112a223c414867f005a11c445083d3099a1064655888501ce226c256846b025e0dcc1b8818b03360a52097c6cf069a0d4c089833116561bf42fe844b00fe10a429883c3034e001c01a843b1551039e1ce8a21079207543cc8a810a0a07ca05ec76b018d003e010800f005a0b2c1b582fb0cd20b7a007c021005a0374007859d017a250c493884501ce25340da8949022331b43d18815144218ac54440e78f4a265c1018765101e0d541ab89c9179631bc27488fc817b003c165867f005a0dac3e880e7022202f417d411180ae1f442ce866501ba1b3c238838907160e1c49b851d184e15040da87990e261dec4988b93155e0f7c27a818516c1039e4af81b5022102f6007859d005a2404007859d0cca037433f83d101ce15042bf85850c120b8405e86bd1046206c3b587590dde309c1b98bdd150e2e7c1cf8843082902f633280bc81cf1f44007866510ae039c19d4129901220544f3876b160e2f2c5ee85050dc5039e1a98113058202f602b80dd0f4a24e43ab8755132e0db438c86eb0eca04a2007c00f1286249c422894f01ce249c4228943017a239a073c9c909b213a406e84cd0f4a1d5c10183110e321e841aa83570baa2b745e3400f805a1b3c3e88057001e23cc2d281b511de23d463680ce801f0b2c09787d1005a003c0da895f01cd003e165812f0cfe0444007412f80ae24ec2c7879a8223255c22c8066801f1f4401680e70222216c4bc84590676038444086cf0cd2169433d82cb06a631b408987a3102a2aac54483970ba6158c65c83370ad6193c2a1854508a6112c292800f0872333c2f841118b4a1f4406e802d0d9e02f402b8851173e1bbc06740e79306215c05e40b78cfe107c3508641101e1f542ac4067885e10cc21889da80ab04d40ae402f8b1e0a3401787af03d61cfc02a80b6805f0d341e4858f08b2075424a86b901fa0bac0f68ccb0ae900860108261110d0086016802f0cca0b7c01780e706d60bec2ce802d1202167433283d103fa039c466867f005a1b3c23880670a8215fc2c2860900421af4411881b0ed6269c4e083711512229414285d3137218bc52981e1081d00862ce866505d20b840f68831119e008443383530226044445283310775044602b867f048a0a34088812f102a2a242e98807159904be146876b0e7e1b32088ca530ba61a7c41d820c80cf235422c83d11062233c466802110ce015c464859d0cca15b433f802d08e223642c8839d07f62fe4452812f0222231409e875b13ce2c1c35e85050c12160c2bf81ed0a66055c15b82b502ee019c39b821082ef1b7c36e8743060609b45e141118b220e741fd88a517f2116441888cf0042219c02b88c90cfe0bf40bb81030202077c3b581bb17960dcc5ee8157022214dc51b84e9140d077e3c1882307c2123c58341bb8ed61cfc5e58bdd0df60ae40dd821082ef0cc45ff80cb03be1d9438a81770239077e198837302ef061422d41578cfe1c143fc87070ec6206c274880f06e21a9c35e412f90661b3c1a6835302260b041988b2b18ee2d0c2fe844b00fe18bc214843b078604c40d3803302b5039e2ce8665005a0bb416f890108e2298c47980e70b22239a073c47114c6039c11d81df07a2239c453839d17f2015c09786650cfe00b4474883511c6055c089813d13ce1af430485830afe07b42998cdb0e7e08420abc837067e0aec008822f02ae0b7434b813702b6))))) (q (q (q (ReplayFast.packedGroup 6 0x20543ee876b0dde08a40c4811d03de2e720cbc39f00b6003c4b981970e9509962ed83c4832f016c1b58003001e25bc36789470b22015c4968953109a09944b8859d000a0dbc0cb831486df0ebc33f87df116e24b44a9805b06d6000c28a836f0b72101c3c58113098218c21b7c05b06d6000c28a8953125a16441d783c50cfe1f7c45b83f514f220342e985d50f1612ec25e86c306de1aea1fac879125a254c4268515072e0e841fa83fb09761b0a1fdc78b09e214dc1f287b287eb112c05bc5fd176100162c8841f016e1fcc15882b307422054002876b0e7e1ccc5ee8be684cb016c007884d12a624b44a3896f005e0d7c2ea8535075e0dac00186cf0b22015c33f8515190e0f140868369095a1e2c25e8265190a0f943aa899d188909964a9884d00b60dac00183eb030a1054298852d04ca114c2868a1287d72b3c482892a87cb016c642884318a900be2c8867f083e02dc3f982b105660e8440488150db61b7c4f3876b19562f2c0178776821b16441d78057190e0f141af85d500b60f24086878b097a12443d789d90ed61d6440e8bcb190a24bc583410d8b2202dc02d841f0fe60ac41598809196e07ac08643c58c86178c20f85d5097e1e2a1d7c5910736176c53c439f873e01c417b839f875e0e7c1e288d311b22374466888711ae138431a879f133a18ca1e2c37d16220bb41e1c3ef11e10eee2ee8bea876b177457243af8d9e0e7c32f83a5053a100c46d43a58d9e0bb437f84030da90e7e007839591a60df617688ec86f7192c52b40df8cfe016c249881510462a2435088390d7a106c2dd878901be265c3b289c1179d065e2c8835506ae124c26e84ef102a31bc5ea8839032e281a1b7c44b17e10ade34582b686b71b1c1ad43618ca21a5434b85ef09050d6e17e864717750cee4f286bc866f0adc22b8a56863f17e438743158cfe016c249881510462a2441c86bd0bb631bc42443138d9e13f2124cbaf0491065e0cb89588607174c10d42fd8d9e27ea021c3310ca2010c12c42e988ca295a0c7c3550b1e0f2407d82e90c1613940c742e9879203ec14d860b127a054c56283cc85cf106c39142e18b1a14d42ac871b0d410b362c68c5282d305a405c8098858b061462642bf866a0ccc43240a1851202820fcc66d03f10af602d8a30831f19840c742b994b2268a0e4c4ab039107e625481f88537135414d402d866200b215bc05b12c10ad618a897284ef0cd452e425b8cc6196211dc38d17c508c63318a26845f0cd42154107858a041a0eac66303a908ae1608a6c80bf017c4f742298cc61f5a112c331057d08863498656843716ac1f54217895a0dea101c66f074907de33281f683fb19b40fe41f58bf6335a0f9c5f31615076e15e822882af072c5e9412f884a291a093c32f143d01763ac80de805b096c5548231046e102c21b400f805a11c4007805d0b5a055c36782f1024e0e8c2f9841303b604bc1eb83bf0896078610d862e824f00b4007805d0d9e0bc40da85ad024e07843328541141a072c2cd821711ee23bc22c81f283c3003c17888f502af0174007802d08e215b436781b507aa055c1d185f30826076c55181e082af003c093802d00ba06d4178856d07aa16b447b88ef08b2055c47384b7076a0b7c10e864903e5055e093800f005a1b3c02e82f1036a23bc22c867f194e21a42b685ad07ae080c29986490cf607d40ab420381ba16b4238817103e6076c16b83bf132e0ebc2b141f5801e00b4367805d05e206d447785ad0caa150c0fa8c110ba617d45448b851012333c0f584f503a907d622585250d0507ce2b285670ba60e5c5448a75155507860b883bf096e08741da41438b661b1c0a1412f805a1b1c47384b7025d050e25b844f076a0b7c1f6864714923242091c343189101b617b807080bb003c036800f0b6600b4093805d120200b400782f10246239c25b86cf025f277c47a4123873a0374477812f1441017600785b3005a2404091856d001e16cc01686cf08e20f540a184b700b9050e0a188e701ba04bc55c415782260abc62a8912828714d44a4858b18bd049e091800f024b0bdc461405d889e0fb41da822100ba0f12091c2f1001d01b617888f2805f062c1ca400f805a11c4007806d014e0086010802e80db01b4016800f113e048c44380dd0f4a1d5c3aa87a1133a029c449839d1572226c62385891575048e130806d805a029c03641058a6a07d2036c02d001e11c403682cb005e055c016800f00da1b1c0f98113024621cc08288b1068a050a082c02d129a1e943a7875b0d160d4c15782ff06021d64422894301ba1a6c28a8471149e08940c5819b0dce0c7c3df87b70e422adc4b08535129e1dd44658105095a0da2091c02d001e01b40ab894d0f4a1d3c3ad81f302261a2c1a982af05fe0c043aa899d0eae1e8438c8845124e250c06e869b03260494093812303c2287414582930dce1bec3f78203119626c406984eb0db608ac5e34203929e133429a83190ab216fc5e041f382ae00b400786c70d361a4c0e68873032607842a383331161078603680dd0949055e016800f00da037402b86c70fa211c4165802f02ae044c15782cd030a06ee34d801c82af0734643887e80db00b4007847100da00bc23880218d8e0082036c06d02ed050e34d854711621a3c3488157002a00342e5406d801e06ec46c802d0d8e) (q (ReplayFast.packedGroup 6 0x264464286e287170d341a98355022612cc02b885912be24dc42b8c8710fe09fc45e828d05161624538428b959e085420a87371322321213fc25907f5001e1e880b30cfe016c0cb800704fe250c49388451292252c63c84fb029a1d8c3408bcb17ba23ac20c427f8cfe016c02b838b04fe067c5de868118e61d843b18431007622d463c427f8716015c6438591075e19a433f847110a624cc4ad897504fe04341e280050b3a07f41458113056e2a3429985370e9e1e2c25e8b92851721f41cf8853126619fc3ef88bb10aa16441d7836b0582057419880a306ca0d8c00c809100f6024c0b0818505150e7e07480ef00310a2e1b98acf12561d8c145868d134e31ba1c5c057190e16441d7867f00b611c41a6835306ae0d5408982310ada05740cf8acf0526109427d89f109aa0e7c01f82e301060e241c583f70fea18444ed403f80722df401f439f885a10bc18942e380b610ec49e415d8582164433f87df040a0b2c42a88bb10fa2cac198801118ee185403f85fd01c303840f4803505c610a4328844d087103862fe807f0662083c1318ad5062e0a14070815c85c707a401a85c48463015c64385910cfe016c13f819f159e0a4c21284fb13e21354118839f05c6258a118c387046224ea1cfc59100ae067c567829306aa0d5c1d7805b073e216c503843b80e61754188439f89f600f41cf442586aa0d5c02d89571262214420cc073069f26d466f427f90a624cc4ad8975021a25fa003c0b30cd219fc0cb84710a2a12cc00388471286249c06986cf0962253c3d6853506be22c42ed802f088e21cc1e282bd14ae044c3288467066209fa017c94f06be17542ed867f09621eb44588845124e250c102834d06a6044c0168873008610aa016c1a509260a4c40a88391279001e0cb80b30832034c22385910cfe1f7c1d784b30a2a19a402d8471005e1094367867b000e044c1578201066e2a3420f818b033618fc1c685370a7214d43a780670f16216c260834e800f11c428a85910cfe1f7c10282cb0856115c328846700ce10ec198801104561c9c289852d0a5610dc30f8623000e07a4016443b8cfe1f7c21d402f888e164433f87df075e12cc28a847112ae24c442888b910f625e401783c50d9e14d41af82bd14ae1754089865108ce1e2c198822b097a144c37a892a888f064c06a8968883312cc33483530226034c1a685910cfe1f7c28a820508e2104420c84250856115c0218067087722b4416810d117d10ae2428a57038a03a429a87bd002222fa212c82510de21d40868880883322e443d89790086104e29a8a568823015c643440f80ae1c543be8c9513fe0f82059c0b311ee02cc29f4403851a2b3a059c0b308c50fee00880fe87eb071464f43dd8956004433484650b0e03fa1cfc05709f6067c330867f0b1a0f2407d860b0c1e0c4c21f8441067e24f4503810312190cfe27b84d50f510c4e29087c707c509fe1158727087205de2898437134903fe2428483038a03a41c740b381fe02cc092888882930bc444940ff81660bb40a440b382ee02cc102819706d603fc13f84ab08ca199c483858702ae0bec19f831286df067c3408c4318e50cfe02b867f11d2238c41a88f106de21da189cc1b10d109fe1e883130726238c02b85910daa23d42ce88ef067e081433f88e9106a23c4434819f077613ec56788a70d0227c4145829303b60d5c27284d519be3004503880f0a66175413f439381a623d2189c8f501a623bc48c88f081ff02cc0cb831307260bb446d8867119e2324418859100ae19fc23880d31742235c1e3819f07762b3c452828b05260e7c5de8c730ec61d944d387150efa337c65d8c9507c203fc38483a101c90e7e069834d06a6044c0e4c01103910e4e255866908ca161c02b814105da20c446488cf11b6034c46b884f06df310c1b743138166065c189818905da236c19fc8cf106219842c880570cfe034c46b819f09f62b3c34089f105160a4c1ab84e509aa337c49e880f0baa14dc13f431385da23220eec8db01a6235c27d884e81a712cc18940b3832e15b41e980b3120e239c33f82cd11d2238c06988ef118620d441b88a710d2063c078833f03b623c4259848511f611a40ee839281a723a4471883501a623ba059c0b3032d0dbe0c9867f18e62bc408e82930e26269c1b7869e816715b41e980b317422dd402b867f0b1a197c171818907922dcc0cf84fb01f60a6c567868113e2182c272803d052624f41c382318fb2125a01ec03b007a08c20c7c65f031e09d2171c43312ae03ec4ad418985da2352059c6690ada0f4c32f858d0cfe0b3429a84b305da233445286cf031227b44e982e3021213d41cf8867016629bc583839713d6206a1cfc46502822edc0e280f485c319fc17087f3072e205424386ef10d50dbe63788390bb624f20c4c057119e232441885150b1a14d423888d50792034c433818906de0e7c3bc880907c631bc21e878b0a6214ac25d81a70a250e7e32f81eb0fba0c542b7860b0f150dbe1cd85db08220f7218ac4bd08be12420c4c3c90b1a14d432f867f05c21fcc1cb839b1012205424181eb13ce1dac22b8cab17961244280831481a70f2402b858d0a6a064c567828b0526062426e84ef062a1c4439a80d3023a08440f78b24862b197c3ee89e70ade182c346893d160d06260c980570cfe0b843f983a11012) (ReplayFast.packedGroup 6 0x37c4b885410afe18240cbcb471519037e02b8111151900d603b805b001e099c01a40cf80b601560078266806b016c00785151132015401a88ec80ab016c007892d12a6213433f854f01be015440a882316462a2202ac05b001e24b44a9884d0ed61d645ee8373008b321420a40358cd2016c00789471132015c4968953109a0b2c36781570b4a06d44b58c8710f2057440a80cf151225c42e9854103fa2b345298585006a0efc02281ff03ca0ff403f8437066201520aec76b0eb22f2c642892e80ef01dc0da80e18daa02ce00788ec80ef19a417e84ad05da001e469829d001d00160028c2b016600144c289510596065c1b5820500ae001c4c0819f0402321c089815d05f6220c4c289510b222184070834d06ca0d8c5648091050a0a344608011066201dc07f846908ce1f9c0fa80ef131e057a070c98512a2164416580e082bb23dc4c084ab12f613ec0cf892b00ae2614643819f0b220b2c1a680e18582220c1028861159e0a34460801106622cac63b83a703ea01fc07040078966164402b820505960dac6438883000e07240ae82fa839312cc089868b01a6261c0b5c535066d0576430827f00220cc41b2836301fe10dc048846900ee1f9c0778160805f0d341a9827f0225001e2c888c1051a299439b89910fa60b5c16780cb0c822dbc2454005800e23cc14a80b3032e00142558007129a257c49b88570cce11942c3848d00b6015c017897d029a05741ab8355013301cc0cf80570eae265c38c8765192a04745e580cd013100be0598197000a12ac003895f126e215c33384650b0e00bc06f887f01fe121453781c501960f044f488bd0022044c5d486cf0077061460e402f86a6044c0698355069a253402b895f126e215c255866708ca161c4c183d30b1e27b44e9828b01fa13d4146836d07d622f4642827f0eae21fc38c80d5022d001e0cb80050956199c2328587016619fc003890711ce23a4471883502ae23c40cf803b10d200bc0ae81e306e500be478883511c623a433f834d06ae0d5451a81c9114e17740a489f2800f065c00284ab0cce11942c3867f0166001c0b5802f05e22254414888f112622745de815d03c71d8c0268991134e284457b402f832e02cc0028007005d05ae003834d06a60d5c1aa8113005e0bc42d184ab08ca199c0cf803b10c6223c41488950cfe31e43b18b59029207244424149948a0a4440a816b0dc500ee06a84e718d6319a017c1490956119413285350b16295a003c67f005e001c01d8943124e21140f1894a807700bc0038ba107a6111c52184ab0cce11942c3867f00b6015c0ae887d007616740898a8d176e1d3c1cf89e7163e2f620aec05b06dd00ee45d887d00220e7c242400788ca12ac00380d30962104c4a7400788ca12ac33f805b0b22001c3b6880d072e29ba003c59106220ebc28a84470cfe016c2388007078a044c15782b7083e178c29b85530f16203444b402f8956199c23285870cfe016c1a9835706aa044c0178ba1078e00ec4a18927108a252c63c814d0ec601cc5e5834e8077016c033805706aa0d5c1a68c87095611942c8831100ae19fc3ef815d033e103c567880f0526337c41681c9104900be1a981130076034c017403b869a19fc02d87df0b220c4401d876d1166208c13f8759145e21d2188c38d14ad00ee2c88057075e001c0c980d505ae1d5c18887190baa045c01d802c800f164433f87df01a610ac2098880800b001400388f3052b0bc444f40a196b2028401ec09f0529001e00280b3032e001c01e88e700b6019c1ae838b052f24c414b435d80b6019c471883511de23c41c9835d010500f601e88e681db17f4317403d8966222406986cf0b6623d433d85350b160dea003c0050166001c01e814880cf19fc3b6895b1042067c076403d807a019c49882311265019e33f8067052e08c42d142978cfe21444ba81e398f21d8c5de403d8cfe019c14b803c80cf016c3b6895700ce208c3218c74807b016c0f1803d0b46067c27d803f01060e4e0cd867f18f213ec2208a38807b078c1c9885309f600f21c9c1e30b460d762c583c90cfe016c0cf8c7909f603ec14d87c3046614843058177888224f2003c0050166065c0a484b30cfe099429a858b076a001c2238177066e044a0bbc2650ada12cc36782f110562214431827f08560d941b1846702ee0242003c29706a6001c089429785e2223a003c05b03c629ec13285350792162c0038433086218e42b7426581a60d72041c35506ae19fc02d892f010632143fa874f132e279c4078a8918de176c308868d0d75043654482970bc5001e1a684b30a2a11c429a858b076a001c64382f11056221413f8862800f162c29a83b506aa0d5c33f804d00a60a5449781a5190a0f941328310800b02cc0cb800711e611c4473810d000a23bc1c5c8f10463016c13a400580ae321c47183af00b623a4118883511de23c42b68073000a1354214410d91de238c28a88e908e220d40868392800f02cc33f805b032e19a40038857126e257c4a68977071625f40cf814d031e13ec34089f109ca1354216c073085313ec33f805b0e9e265c4f3880f0833302440885bb15110e2e4a6838b0966253420c80d31305106602b895f126e215c02d858f07921b3c1fb81850a5a14c427a843d160e2d5c1f143f78cfe0dcc4958cd9159e1d8c282860f0526))) (q (q (ReplayFast.packedGroup 6 0x15fc3f0861308d20b240748135019205dc657403d8cfe067c27d89f109aa13941e480530c1600f460440998bea158a011c069006a001404c802302260d4c05a819708ca23c45de87650e2a22244738c71192902d60118669024211942c380b507a61504176846506a6042402d806703ea05b45de8371113a0a340c7416d83ea0abc02d867f0ec211d40b6418f90fa22ec4dc81d301fd042624683530cfe221c46688d700ae067c5de836f18e61d8431b82550eb6066418084d5035102d633484650b0e27b44e9810b0212132c53781c5071e30642f6402386d6008c05a84650cce241c1e985970a820bec15d865b0d2a1a5c2f7848705ba159a05ac02307a202d433285970a8228342bf81c10c362b3205ac0b511e21b540c740b58daa019c1ab83551112239c471883511de23c447a8057033e02d2011c6690582008c232811d0b2e1504176865b0d2a1a5c2f78a53090e159c2fa85f70062181a08ec66908ca161c16083d3176e27b408580c30d2e29bc0e2865b0a8a0e3a011c47107a2068401182ed110e047409c41a1858219a42cb8541141a15fc30d861314a606262f780a18d2e275a011c4710046047405040238d4619fc5b9819f00ce06840c482ed09f6296c46488cd11b6208c41080570792163c12d86ef0e5e24341f0815303e207bc5578023164906861aa835716e6067c3518067031213ec01f82ed1192233446d8057016902660348035000a12ac04c81130242065e36a835311e2063e34084fb11dd04861a9812102720e62090c66906a60f4433f81210b2e15042bf8609031e016c0cb418f86a62dcc5de876113ce0bb44e7412186a61a8c05081210d0213ec0c4412186a602845b9409989560f4404c86d500ce063c0d08889014223bc478812111cd063e33285970a8215fc0e08c010aca159c4fe82c7031d068604c81a109561b5447882750956026447741a189561b5403383d106ae0d5444488c311ce238c41a88ef11e20aec02b819f016a23d433285970a8215fc0e08acd13fa159c0c7c5c702ef196c0a8c6970bdd02d627d83c90b1e0cfc18980fb087e1104580409989560f4433f8669016a016c0338099027202842cb85410afe182435e88230ed61d645de8bdd06e6214c499804482732274118889a8143016c033867f014208c45de897912622144072c7610ec6279c4c889a70d7a321430587c08143016c033867f10a624cc4a5897512fe0f242c780a101ca183c0f8833a81cb066c0c58057082a1be43c88c850eae265c397880f07c20f8c5448417088902862c7805707ed026625580e500b6019c33483d108e219fc1ab8355023a165c2a0857f0c120264414888f113a226c0cf84fb181227c4411881b1042139426a876b134e1f2405040998cd212ac1e885970a8215fc309860900b6019c33f8139033e026427d803f1812208c410815d0e9a125a09cc05b00ce19fc429893310fa057440a882315121aec2e984f514a611fc66785ee823b0d541ab805b00ce19fc2a7811d1052223c449889d113622840cf84fb079227c414d84e500a6182c35d803d9046206c410876b134e1f245ac8b7f0079014e3c48a070ee6014c22085210f9a1f14377877d19260ea41ef411d80b60394033867f0a9e04740cf809909f600fc0908927129e057440a88231812182c0d08a1900e5048633f819f09f627c426a84e500b600fc02b812107120e1c24b893b0f56163c51f412189f6016c33f815d031e2054411841881330d541ab805b129224c44288098823b016c03388531266252c4ba897f02ba015c2c783c90f061ebc3f2881507c22a243f98417062a1e2c2dd853b0add03960a080e51232319c44d89c3102903964a58411113902d633484ab07a204e42cb854103fa15fc30480b516e60bb414e8150816b0b0425584710cfe05dc5b9819f02420bb441888cf119a221c46a805709f6302441188210dde1f2464a811d0a42032c05a80fd088224bc38480e50036283c3e5417796e6062433f84fb1812282c4de413989561a8c09c82ed16e6054613a88d4827312ac351806716e6067c17688311192233444388d511b6015c2c784fb079203ec19f83130c1610fc0bb412185da219a034c03501a601a2036c2c9058e0e42034c005006a12cc0f182f100da04840898a3503ea0abc178805b11d2238c0b686cf05fa0dcc1b88649030a01a429688a709ea091c40d8b0682430bc402e844710d212cc178805b106e1b3c17e86490c9605c407f81d10ba6179c5448b85101209c4667405d896616b4178834d106e1b3c17e86490c9601a402e80ff090a120c0e881510bce08e42f786190272264c048405d90d2064c06a805c80d3075c4dc405d90d220d447188e9069a0b2c1b588a706962064090805d052201a44d6405d86aa0d5c497805d102a2a245bf88390bc2281a0fac19301aa2ea20b6c2af06a6016c33f87610ec61d6c4f38991134e0c0458389b3151229040b684c3019a0b9a03bc07705f501b603681e3806a00140f1836b05f612cc06985a505fa192432589bb18362224453828d11ce23d443480570b1e064c56741e3806a07260028077896619a417e403586d600d403b80df80b6000a03bc035072a003c1e1800f07de2dca01ac005006a044c03b805b001e251c3a5805b001e0d4c33f86b7116e17dc36781570b4a06d44b588ed0cd2) (ReplayFast.packedGroup 6 0x120c16d89f880df008c0028089019e044c037889b0cc2003c44c811f034101be1e8836b02460a740078121038205ac0938bbd00de1d845b3894882d71b142d2866518d214242f786911775049e2f986c50d5a1b14327868f0d2205c430a406f853a049c0be80570be61b142d2868b00de1d843b287dd13ce1df460786bd12fe1824111406f80de2704140412780ae0a7434588d512ea0abc0cf8bbd18e61d843b2875b13ce1c5418086bf192a130c06a81a88247048422a82ed06862e24345821906e50486010811f89660d6a044c023000a0224089868b02460a74007811f119a25344a489470ff6252c25980d3129e13340b5411f82460a74007811f113622640d086c50a2a12cc090868f0d22049c37e411f8246047c0de819f1712235c4ae86b7117506f610088d511ae200407dc0fb0379070600188d2824f112c62e8ad8823f015c3628123053a003c3458089024e12cc08f8185032614b427a86bf10461dac3ac86d9151a06f65428866824f1a6c46982c50401048e5028123024e226c0d0c89d02fb067c5c68afb1045049e093834306e9049e02b8b8905da049c434880111e1049e362812702f9065e33b8484831f23cc0a488a682fb25dc0a488b8824f0d045a94123824e048c17686d51112015c4348193023f1a2c1b984b30d8e1d843b289e70e2a1afc08f84f5019614ac54c8a251122112c1e086ad0bd20032091c4b30246194460d4127824e12e40be418b8e8e003c4b6417d91961a8c0844149851a2b1c5324127874a0426007837c8113052436281cd02fa04240a481770d8a07345c48693024e022444d812110c6060627d80d515b628ac50d40898d8a073434986b100ae0dcc3b284470e7221fc04482be824f1a4c09386b082fb23342238872824f03ec09341778d261b1c25981cd0d5a039c23484670bf217a42058461001a005c40141498d260cbc62482ed11e6222447388f10b22015c0cf8403037904261b58125053a003c469894700061b1c084412585da0382080c3d3120d008e00283530226008c067c69301931b145dd404d81aa1292011c02305ee0134333805509560bc40c0806d91960f4a02ac0cf00e10136011804d05e2239a026c34d009a0cd406482d2809b008c17b805500e21b140368b8905e223cc474883511de23c443484fb01aa2ecc16b804d0eae1d5438c87c9133a046411984d70a42040411d83db07b21562036c6930966039c32585b30cf5015617b829d00a9008e1b5802300da0524466805b001e04944a34149804601b4047836b024b1b1434984ab08ca039c333867b05f60b045d089e30af20f4a073c6c70149023e349836b011e016c001800f0d8e0734623889910f2162402b81930806049445b408f8d26023c0734121913a12cc35680a50bf217a424f41099132015c0e68c8710f1008e349806d0046042409288b08213042413b869302422214092c333199904863498411057e2a92064c669045e0322084c69301cf22940938ccc804701b4349802311e6222447388c30b22015c2018c87033e21a447883351891008e122806d069a19a40118893119a0a3406481a510e5023e073819f01f5008e1a682450cd201b414e808f01920d541ab8023033e13ec01f80fb0212227c44a888f10c603540d28c8705ae0a4402687570eaa1c643e4899d023208cc29084d70572040411d83d90bae156a084c057051a321c567859110fd03ee44388d90b22015c2014023869a0914334806d0192039c011897d113a164402b8b89080503261608693066a0884359831b02f6172415382ea804701b414e808f01920b0433486930d8e12cc0e686ad0cf61624011886300ae100c0c28c56804719a40c980d5094a0b5c44f874f00460992073c88711b2235c2c880570d8e100c0e6819310cd0326007836b1132234c02b8c87000621e436381cc811f25dc44d88d50b22015c14681a5080621ec0cf81cd0d8e25d2036c2ed065e1b14073406993822cec49a89e90ec60ac4159850101b2269c3728a890bc217643c74053948a05f440a828902921dac0c58372808b0d541ab8a45102a05243b58759008a0dda01ecbdd008900d637c87910889008e1a683c90a6a07ac3ee82290ade07b435c808f05d500160118c29004600d400288a3007a014c08988f70d160d4c4a880571302067c430836b06e631cc3b080fd13ce0bb446e805b00061afc25584651881014e47b86670582014c2cb854100d225cc232865b0d2a1a5c0f9869880d3003c02d853e80a71d2400789730956047201ec023006a2604002803d022622bc1a989d4807b1cec007897313020f4401e898711ee15042cb866503420b040298a53014207ca029c3b708fe322c32d403d92f613ec39d895100ae067c42f893f12ce0f242c7831301f623dc21e843f0882182430585a50cd20b0401e89650ec22ef201ec19f069a24f425d84f703e61ebc31486ef0e7e0a141094035804623dc0118035039225ca01ac00f042e1cea011c005006a01a4011803d02260d4c17882f711e22ef446188e902d900f62d682f1007a12ac2328667120e0f4c2a08a9306c201b432d403d85e21b5403388f1024a0814238854f016a0d5c1aa805311ce238c41a88ef0cca00f447a40b5846223ba029c3d10b5a0814238854f06ae0d5447388e3106a23bc48c8869196200f447a854103ee)) (q (ReplayFast.packedGroup 6 0x2f425a806f00b600e44b3893f10be26044c288a3033e16c410088f7022619a4024848d08ca07e44c385350b1a036c46083311106111c24981a506ae0d543ed87e505261bec565855907961dc420b860b0bc9036e252890f0196121c1cb80da8093067c100811310be24fc4b3800507ae25ec27d892b06ae0d54024806911820cc444180e5990e124c02887cd0dce1484119890280d313ec252890f01961d843b18991059e18f43218a61172501264c282010226217c49f8967000a0f544c385350b1a039446083311106321c24980490fb601a2072c90f08061d8c02487d300d32dbc1f8403980de0b2c002805d017a0dac034803905f601ce2d081f88073017405e806f00d211c40398039112a20a4447889f01ca2ef4223805302da218c3af888481cb223c414889506a6011408988850662020604788628073067c232867f00b6001425a803910ae24dc4af8a29130602040728bbc81030d4c0898331117a02042524039833e19fc1dd82010226023c0aa813d02722ef43b1876518f21c5401c413d91660cc443a413986aa0d5c33f83bb011e05540918331105a31e40ae8763102a2f2c66f412395222202047cc6701aa2cba039c67f113a24cc4ad897d12fe023c29a835f0b1a0b3422385db117621f41e28331057a044a034c06900e62254414888f113e226c09c8055008a044c48c88850662218a039c069033e016c0918857126e257c4bb8a29029a01541188113066222f40398a19121d048e0cf867f00b60eec1008113024613ec0338919007e27c427284d502aa08c40a4856d0279055643783311159052633f819f09f627c426a84e500b600fc48c842c827b19fc1dd8143066222b409e88be828719fc440886f027b163463c82e302531d8c1e6412392ae24c442888b9029a0cc443d40698cfe22744ba88531266256c4be808f00d2111c45d887d0662044c1578a8d02da107c3a7899717962f741a8875b101e0c045448c6f0982176c5e6408f92b624cc4298353008a057408988bb102a0cc45448c6f011e21f2037cc2506d602f409188d9110e0bec02e88d70cfe0eec09488d508ca232441888cf000a16c425a866903f2236c32f806f177a1a043b087630eca13d427f89e7134e1c542508cab19be03f4676406f8b1a14d432f867f077604a40cf800507ae0d4c1ab8355022601bc63384e71012205440788130fba1dac3ea87c917960f2c37386b90f2a147c22185db193504a602a8113123201ba091c05d05da048c00280bd120e119416d83e68247222447888f30246044c093c05511dd048e19580c78cfe0eec45340bd80ba0dac06f805d00c60bb447b808991da01c61e1800e80c7234c03188d680bb001402e86c700e216ac22780a70be607841d14071800a12dc02e86c713be02fc2db8c470cf60f54325807113ee02240aa8bfc811300141b5805f889e017c0d74071896e1b1c4ef85b7188e0f540a1405d80ba30a405f405d8112001406780bf05e201c407388150ed6031c51a80d300b9022605f82f111ee001405f82f100e2016c33f8089022628d4090876d017a208a090c00502da031a044c12100e2001405f82f111e6022452280bd1029048600280bf05e201c425b836b11e623a441a88e3008a113c3678157114e017c19881ae8113229c1988088823f21a419888a68213321409440fb908221bc13f88ac81cf0c0c54440cf80e2016c0078267017f029c002408f8bb600b2038c06d000a01c4053406d80da0012037c06f10ce0cc4452406f865a0cac432406d85ee029a02ac35302f9008e5928502800b00140378055004612ac178806d120d02262238868804701bc01180050112023c06780e6811f022402a811f00090226044806f0046001404780bf01cf044c178868b11e208645de40bf8d8a0bc40e680bb918623bc478818110d1023e02a806f000a1b1c25985b30cf6192c32380e680ab01bc02a808985ee01be002806f0cce022404780bf0176226205fc00f04c2016c443408f80de199c0448005011e02ee2558a8e811f0224037848d004600141b5808f019e042408981b502021a2c02b800f0c6e016c46b819f177a31cc09e87610ed21d6c3e4830109a606a2059c127001d023e04480050be6115417682d9159a1bfc059408980de00141b58089011e02ec443805b017e000a05dc08904c1023e1b586c7095a0984443805b001e048444c408980de00141b580890176023c05fc4ab11960bec1e98ba0811f02ec044806f000a0dac08480bf033e023c08980fb0203234c02d81c081f704f45d580fa811f023c08440bf92fa25b43e888d68177001403780bb0956232c1768100817702240118005140a02ec0898a0506fa04f417682d3068621a205dc0570d260cbc66680bb033e0bb40c74089800a1b14037836b095a311c46585890112049c00780bf024305dc09040bf8046001408480570246044c345896f11a621344a98971151a0abc29a8319056e1d3c3aa875b0dd6267453e8301042215642df80bf098a06e465b412780b6197c535412380ae1a6c34981cd0246016c007896f10f2064c0a488b706660ad2091c8d903be234a084c8cd128e016c0074089800a01bc25686c5074a0224084412188ca129c61080a5038a120c2008ad9084604bc20e86b502aa03d40d78347002624a404380ad0485022623284a71842) (ReplayFast.packedGroup 6 0x196c2a58aac807f0b0463b8465077600fc2c6853514ae0f744524041869a214c499895b11ae25f430a8045165222ea01cc027017e010401c889d0102221a020c0bf004e001400c801f005900e605f8b8906d6009c0028019005a0bec23284af009200e40918866807300b42328005095e199c000804103320d341a98113058200e41e38042809325f451488d88087010463384e7101220543ee876b16b2010c4db88da8087197c2c685350ae607b410382eb01fa0b82020c8d7152225fa01cc2c108ca274c0858a83166500b61b58101001e016c0314027800a00641768027120e00e4016403f917e004411287bc807b229c00882250fc100e61d88bb701e603ac16e8a09072100b60028019017e0bb40138907079e11943338001007200b444440398032009c0788bb6805b21a4479802d033223c2016c005069a28d447882bb018e10343f8865b063608dc2a64027817e0bb40444019817e00644c088a3007223741b58005000e009c4c2897b0ff6044c27d819f10be24fc4b38861096a0a74000892b11ee0d341ab83550cd200b42d08069118200f413f8882807b067c00283d701c900b6451897b0ff6044c47b84fb033e24ac1a6885f127e259c4c3858d0a6a00b4441804314ad00b61aa835709f6067c64381a50926014410387cd0fca15c430582b880330dac0028039017e001c00c8027896a16ac1d880410fd20f545588a9514a60bec30d85f70c42167c0fd401980720dac17d8039017e001c00080050032009c44a8829111e227444d8887113e067c118805509f60d3402281130ea22214160840710c631dc37e83ab089202da013c0bf0072001c00280190ada12d414e800f005a009c49b895f12fa25dc0a48230804f00fc013844710a624cc4ad80db151231bc3f985db0f1612f4583892b10461dac3ac803c807f19fc1a6835300b2044c01f83bb011e019c07d8148807f0164429893312b62154041804501260a4c0cd88bb14a20694065899f10f900b600380050ada19fc25a829d11aa20cc46b88d90776015427d88a5022607743408011069a096407f40198cd200e400280bf000e12d40008019112a20a4447882b113a226c443889f033e015427d823102261d441a6804510c6221402183fa803319a401c8005017e001c25a829d001e00042d88049003225f44bb8859033e28a402a823102260d34021848501fe032c00884a5117900660168a43088e0064013c23112ae0a5a00cc3d5000a0dac499895b10aa25fc45d887d06be163429a85d30bb60f1415e8a57022619442348011041e0e7c0138018805b19fc1a6835302260164016819f09f6023c033803f13e2139426a8143008612140658b6917660a4c105831105c5010e3288469038e08ac087402d869a214c499895b12fe036c022835f0b1a14d463788bb0bb600b452b804310f9016633f8957126221444ba814d18f204a421240498cfe0a7446a883311ae23641dd805509f622940898681109e00441a6804301fd011e2d5804187620fc41f680ab0706018201cc005024a12d403682ed0072168454f8047152a01c416e80408073001409284b500da0bb400083d50072011e47b888911e619fc36a88f1106e23bc27d83bb00aa246434088a7022621a41a681db04b20fd2020c047011900e62d583b107e20fb402080ab0a9203cc0304001800a0dac02e80390002199c25780490b6e0bc417b855f01661aa4355810104362edc5378465120e032c1d983cf11e2067c4618955066a03d400982c9018a030c32d84a10a9a10242e7850f03060c8a024c00500720004333804906d6017425780b3009a0402024c0050002199c01c8049009b1b145d6404986d6017401c834303620cbc0dd40018072017400283d7009a081402486d500de230c478819f11de015427d8113007e23a41998335114e02ec434835706aa035464381a505ae025c3ab80590df61bb43e4800100d61c744c5812d028901be17b804d8072012403788c3013e22240cf82c3033e0ccc19a88a7009a21a204fc05d11e101be01c805d065e044c09388f08093001402484b50cd200e42d886c50cf5012602e8049000f0dac14e8003000d012602e818b00720cbc17681130daa0154007896a807300e46148005007201bc024801f00ba0bc417b88f1033e230c47988e9013e044c0b68ba6813f238c41a88e9013e111c029811e813f238c41a88e9008a229c198808f10d10126002803900de0bc433f805d07ae1b5402480e711e2202440a8813033e279c3b587c90eda0dcc1bb88eb06aa20d447784fb0a4208cc04f8ad2809300e417886d500ba012446188f1033e23cc47784fb0462019c01f875111c6011443488a7066228d2024c2f7007301740028039017a2604024801f000a0ec425a85ab12f6015408988f70cd20b04558807107aa1504529820903e6322c4eb404980ba25cc007805b009223da05ec005007201bc00f806f0072001405e80e7102a1d6412440db80b619fc40489e70eda20543ac889d12ea214c499815d021102f6002806f096a00e42d580bd1186036c038804707aa0b6c04640db975a0b6466440bd876212d42d5866905da2ac403883d50a82294c10485e71686119c03e40718762169c1f884510c4201846288c6080df01741b5806f06fa0402037c00f00e2016c024c2ed00c500e602e800507ae)))) (q (q (ReplayFast.packedGroup 6 0x24740fc800f9246007c6328920800b12d4178888d0b6219a433f848d09f6003c49085dd148a00144048815101e0e5c3ac87d5059e0b5c56586430196248c60a8b92801f0bc433482c1001e0ec403683d480e71b3c03182c11932037c4558a8b0cfe2454037891d07a213ec03489210166248c1e4806b0c9e1514051886d00361f3c09a80730641028e0ca875080d7169433482c1014601ac2b140a38cd20b041de80a30cb6275c22b84690bde276c3e785e7047a182459640b38b4a19a4160806d0a8214240c4406f922a037c03780ab924201a65228815101e0bc43ac87d5111a0b3c320806880df119425586690582047403685410146196a031c8e10d8a23e44558a8b0cfe326441e891712220bc444680ab05da231c02d8a8d055e107c3a787570eaa265c27284d50eb6279c38c86eb101e0eb4046806300de2dfc3868a07033a0a3c0738051042a24542c78aaf102233b4066880481571b3c053c0df05da231a051c69502a1028617688e0800b17745228815101e1d643ea8005059d027e008806701de1f3a04bc057176502063f287830a9e299c2d28c0f02d6248a010c20501321d6416b80cb176e2eec1e8864f177205ac0b8400388e2016c00186c71566008203ec6c701bd01de040892100ea169404b8a8b00ee01f448a409780ea02044908099122a01dc49280c9012e1a3c34885ef18d1026625a800f0fd22ac204bc0c90c9e1a3c34881710f61020603a82dd0062153c0f4808103ce24a4044c8c701ea0d1404b408185ba231c0448921006201d40f381e91252020407a8097924a06dc122888d019620f448b89110282004447c89b30e9e265c3ad89e7101e025c3f98c6f0fee106c049409780b6247c25980d3014e248c266853514ae115c003409380b619fc157808d075a135437083f90f1e1c843a2822d0dce0c14028819d025602e457c408d86b20bfc13686bc81031a6c5458080811301d422a89250112245403bc88d05ba023403b891e811b032c16e88c705ae1d5c38c805b006220f448b8911155e2ad45a7818d10da03a43e781d31156265c407874f13ce19fc54487f316fe106c26a851904e502262d2807d80fa0ec432a8467197208242f387b0810703a443640818d621ad4348824a80e7193c2a18241047e09ec18e40718cd2238202fc4b30d5a1944241401b81de2a2c00d8815148a2a2449085d30b4a0ef465c8488803701d4446867f01de006c41e891712221d644e5806f00be245425a85cc80df2dfc3e0405f80ae1d644708669059e0ac432082ad0e7e1bbc00d805b107a245c4888809101e279c3ea806912420ef403689230b1e084410a81f1051e22a402f875280db16942a08a5300d7179c2fa80a10f6101a62c88c0280cf03a402e40639242249445588f90bba2652030c173027d017e0b3816e80bb0cc416480a280b317bc04c4055948226d44d9402f84a200ba029c4c90a25013606b8c8e80930abc46f40478c3a10dc29740438e9e1d5c0f5872f0085001e3428006808b0f2422c81850f4e1dec0ea849509ea04542e8852e808706141e481d516c60f8a020c2af15f900fe22682a301d900f61b4889a8073112c01c81630a5d00e63678c1c805f094c14c845c805b2e94013cad70ac9001e1578c5513650016320855a800300140138667005a0134013802d08ca001425780010762121c065800705e20bdc47b88c3165e039a000c005000e009c257802d05e200bc48383cf0dfe119433382f711ee230c474883511c623cc47880010d02014c2238bbd09ea21a40b684a10c5a070c08989e109a200f2000c005000e009c257802d05e2238c41a88e905ee230c2328001069a28d42068045114e1fc4047886903861972017c005000e16dc4808026805b001c0138005095e0bdc2db836b005a02cc6238100805b033c00382f70059009e002802f0cca00e4026802f000a00e400384b505ee009c01f804107622a5442581ce807f00bc0698038805f0004017802705a500be0028039096a0f5401380070b6e00bc01f88f1033e23dc477804109f60ec407383ed102610f4561404191e223dc41b88ef118623a441a88e311e602d40228919069a28d4453827f10d100be0028039096a0f54003802f0b5e0ec42db821d142e01f2017c02700720f54479802f007e001425a88f7106e230c474883511c6111c02982df10d2229c325812101fe0044089402f807e001425a800706d623dc41b88c311d220d447180450d9e229c017805e807f0bdc003403981c2009e1788006801f12d40234007800e003c00080050d8a013432386b0800f0014007800700331b1462c4007817e0494003400f804e001400c803911ba016c007897306d60bec039898708ca228c2578a91003e261201ccb11004f001400c836b017e009c01682fb00e60dac0138005003202fc01682fb08ca12bc00080390c5a070c00f803f112a20a4447889d110e227c02d8041177a014c340816d110a13d4089801104061e5a020c88f105222541a68353008a044c44282c1165231dc37e403f800a12bc232867f007e01045de87610ec6279c4c887d3134e1b045db8a6f01960e5c0218857126e23644c18c8500b61f0430586bc80870b5c4c688da8083235c4bf8a9112f900fe2328005095e070c31686670b0e19fc000834d06a6044c1608c77008200fc31286951862) (q (ReplayFast.packedGroup 6 0x1234022403980122384200806300ea223433c800f124619a441f803f00ce024403c8011122a22ac1ff82c10caa01a40fe823f0636053c01c80df00b202aa034c49907a10046160883f0646056411f843700220a92033c83f007e1004160836502620c8c03782a7047e0bac0fe849b07a100fe01f843880c70b2c03a82fb00ea2234004806300da22442d285b1123609f44904063907e0024031865107fe01d44468679001e248c0358309061e01bc033803900d20562037c08b010a0aac0378159084e1084317406f820e069c0ba80df189612241dc87ce80d720fc00480630c8e194c200806b06ca04c414f815b054e05d4175406b8ca20ffc004806700720584034c82f01bd019e03a888d0cf2003c4918651001220fc03380ad089a06ac317850b01bd019e323864f012206cc30b81cb0afd018e198807f02be0c5c09880ae80c3163c1148aff0421017e1ce855d0b22034202ac4710a2a029a007c00f007500ae25a80de801f01b4002802d122a011400784b312360374015400f923e00b448a806d008a12340048005107a245c48884b900aa248401187fd059e0b5c02e863d05620364492800f09ca13544cc85d50499008e29a80570792163c02d874f0eae1d540f587dd0e5e26745af856f02a60f8c1278c4503de07c42dd843f0045017616782d7055e035407188f8801f247c48a858f107a245c488805d059e0b5c1578ae701aa23e42ee886d11560cc4007405d8a6a0f242c7805b0e9e1d5c3aa86e903d61f74397899d0baa176c5af8153188a07bc0f8802280ab15b4016891500da01142388057185a0024002883d1222153c010892500aa01744cb8111101e331a02ec0570792163c16782d70c860ac415980d90dae1dbc02e83e307c210fc1d4405d80b6017202ac0570a9e11c41e4858f00b620f448884e500aa0b3c16b864305620acc06c86d70ede0ea41f0805d8ef207ac13c40558792163c3ab81110e5e179c2fa83e10f620e5c54b402180ae00140108080808b2474021c4ad002312ac06f400f8022017447087cf00f63354007803f02c2057c09881b2805b01b425a84b701bd0026004803a803f02a40438451192d00260028009122a00b400f80de805b002448a802580e20b7a00fc07117590026016891f000a007c49085a5001201ac03b8921004a12ac240891d1412018427d87cf124a028c041403585da231c033891a803f007c004c8e105da00b4004401f91c219a41eb80cb000a0bc44468057003e12ac23284fd05da0f4c46384a301fa274416b401f91c20bc444680570b2200b448f8025019620f448b8911123a0284463801f05ae06340ca819d0eae1d5443687190dd62674074811b042a08443e78269036e1b8c5928731020a3112019c907095613f41e9402d814200cc48d802d124201a44634033805a248428a80cb107a245c25980d3124614d42c588e105da0bc4463888d005e0ba448e402f8792015c02d858b0a6a2ecc16b874f0eae1d543ee87190e5e1bac2b7811b07c20f8c081839b013a09ac01a402d805a246c259807105f900b603a80a1118e11c42d283d7004a001441f80f901ee004c062803311ca15040f285f7005e00b2019c005111a06d448e80cb124600ae2c7805705ae010c49c40258196001401880250066015448f8063122a00ac49085a50ace06d43248541123a0bf449185270966246c03a888d0b1e015c47082ed118e2ecc16b8991008900ae015803b8142231a015c2cb00be24942a780250066015448f8063122a00ac018800b01960014034891b096603bc06989230b1601bc33885b3111a0bec02b82d70eae1d5438c86eb133a084410a8acb134207b414285d31156098c12e834906160c1c186823705d6153407e89d7022e00ec3ff406f896601b6002806b80e219ea031c4b700c501a6470806785e21f44446405f80aa247c01980310196018405088c700be2382031c5b11845017e002866905e20b7c44689150fa20b5c48d875500be034c4ce85d31596248a030c92114ce16942b540558196006c48d80f301de231c436819511c2007e002866905e22eb444680971229006e05084710a2a002606f88c6800b238464c8a8b000a21b4176808f118d001633b8a8b0d9e32640028009003e0bb446380df003623e4157805b048a19fc48b891105e2107c16784e509aa1d3c4cb875b13ce203c04680551512115c23286f1123a16f46048bcf0a6a1e1a02ac83f032e01dc07780ff01120184490401f85da231c06f846900d9002600282ed118e1b3c06f801b19322a2c004867705da231c47c82af0282091441e89171222007c065807701d2015416887cf09ca1d3c4cb81b70eb6279c4078061124231bc04980d080c315144dc401f85da231c47c82af003e01fc4e387cf00c228943d840618cfe08d42f582cf0e9e2edc24289e7123a1c04596401f938e007a004c00505da231c36780df00360024077807b0cee007e242816102be119c030401b80220cc4033809f0f9e01ec66a800f0cee10d2007c83f0f621ffc34a85eb04be0a8c21c400591c20bb447086cf118e037c64c86c51516018c455867f003e0d2c00d800f123a13ec002891507a201a449080b312460f2403586550a8a1f3c036c0e9032d003e06f806f0b620bc40fc800f1119007e36780df1932018c4558a8b00e616c4178888d000a) (ReplayFast.packedGroup 6 0x23ca002c01305de0094444801305de239c00982ef007200cc479800100ea0054016853500ae011400982ef00b6009401c8a5708ae001443480d505ae238c477874f0eae01841e481eb0e3207c40f7804f092a064400e4005808600dc03c818300a5000600980010022009401c82f5002a001401185b1002e1fa4010805500321602011c2ef11ce003401182f5002a0bbc008803911e623bc01987d107d10036012800c80470094177888905de001400088f70022239c17a801505de00e42c7805711e60f2429a87d117320fa41cb804500ba120c18f86510d590016002804705ea005401680030022009401e802d07d20bd400a801100060374177845911e62174473400580720012001c039005d00060118075002a0044016800100060fa43d28997101e0bbc52288f2805b00e40228004804700940118068804b0be4009402380460bbc00940238022008c2c4802d11e5008e01c806b05960bec0088021002e008c1f48055008a00e402c40238f4a1d544ce8023112600ec44f4023934223ca008c0390b4a000400182ef05f2007c00582f511ee004400a400b8072002a00fc02300aa0092008c00100060be417788890b4a00e40358021040a005c177801111cd005e01c801e80230bbc1b5805b00721694035858f00ae23bc41a83c900c60fa43d280dd12720de43ab875502ca1cbc3d086eb0022013410881f1002d018e17780390b4a01ac4778057008a015403182d701960354032886880c70f242c787570e5e32fc1f0401f807e007a02cc64b15de07141e083ff00b2019c62d806280d301d400a404f87422e640278888805300a4034407b95d201a203ccc0d00d101de5aa806880eb0bd4009406d8bee01a2014c2a1064a0e12012c0290049015602a806c80e723dc00082ef1249019602a8045008600dc031848b144a1074289808502fe056c0ac833900c901c61578cd080230274008406b8cce01aa037c2a100d301a4453406d808a19ea034c2ef00d101763488467014900be01f802e807714d42c58b6c8017002c5dd402d8bba0432014c03b007e00b200fc05d07da0fcc00f802880d7011c33d403b807e011c1e8400b8002095c000800b01420bd4005c00b002b000446382ef1185003617788888017004c2f9800b001a1a4c34d80150d6900c601d8168803b00ec59240178076068a00ac38100390036364807c80171694005868f0d2217bc328864f0ace01ac16e848880171a3c34885ef0ca2193c00685630ace07642448b910002002c03b400d8d1e1a442f7864f043e15a42ff8015002e003400087cf05e62e44005c68f0d2217bc327854f1696158c2d480090d1e1a442f786510c9e0b2c2f9856909122d54018800b03c901ae348868f0c9e158c2b385ff0c02005c2f84069800222aa033c05900cd001e02d8006806f14b401b40678a5600da031c531006d017e294803680bb113c01b4059889600da02ac6d3006d011e2568036808b12cc01b4043835a00da01fc4b7006d00ee000891705de23a2009c0010005002e009800b01e900e60008c98806f00041b3403591c200dc434401b8ada006a00fc56d003d001627e8004805f277c002402d947a0012015c56d0999009e54f8004804b283400240238cca0012010c56d07a9006e1418618802302541f1400f8d260ca43f540098be62f82002c0010809000e002803b00ea223400888f9055e002449085a500da003c33989230a82000c48d8bad096612ac48a891f123a0f44010857f124a182434282cf102e3022001c009124201d444685a5001e248c2a0806d0ce6004447c82af107a245c16787570eaa1c643d086eb0036037448f84b702ae06d448a8585123a000c02b893903da2c8451089250236059410684ed072e026c52981a30bee0a1c455400980ea2234470800912361f4402a8915004a247a004c075111a004447c82af059e1d544ce86eb11c219a40048bad122a015c2c8821103da008c33c84ab001e0f4449185850a6619542e08558804723843348bad122a01d4446801111f20abc1678755133a1644013891f001220f448b891109fa248c29a80230069009e00480d3124614d42ac83971531004603a888d001220f448b801110da00ac49288e10cd2035416b80270eae1d5448a87190f42267455a891f005a24842c887d1123612cc06989230a6a00bc01ac55914022472016c1b505fa2474259804d123500ae03a888d0d262eec35689210ba616544708669058201743aa899d1596248c27e802b122a164402f8557123614cc4eb40278b6200b2008c011039a2492008c075111a002441f88e10cd20b0400880350cf2003c491804300560f4428487b10d2e00e42a080b30cb615fc06f80270992185c0234039826e245402189210fa2246c25984670912333c097851102f2056201ac075111a002401a401180ea22340048011006b01b42c485a50b3a16c44908923122a1f4429a805712362edc245891d072e2a6a008c06311c219a403a888d001220fc33c800f124600fc021802b07a22454008857f0b06052c32a854103fe0aac49080b10a1600d2015c2df0055004603a888d0cf2003c49188e10cd2010c41f8063007e22ac48a801105ca0f442c285410155004603a888d0cf2003c4918617107e0024470866900c6019c0488079007e100416080110072196c2bd82eb02f6))) (q (q (ReplayFast.packedGroup 3 0x1617a801501aa0fa4000800f022601c4000819509c6003417a801505de044c024891300822bd44a2874f0eae18ec31f804b00a21c4c3768119028e061c38580770eb6089c17f81bf04de00c2001c667095627ea000c039004a00042d8803f000a000c0004005802e1fa433d40018022000403a801500260bbc0128039000a169400f806b001623dc037806d0c4e18bc1f4807b01ba14cc324854313f6006c02f80290226001c22c88ee802300142d28013002200e41778025003e01d400a806311cd00460068012800b004c1778025111201d400a801305de00141f482a90182004a002c01305de009401680050056) (ReplayFast.packedGroup 2 0x2e17788690da2001400582f90132003a005c00b0da2001400784b505de009c5d6864b001a0bd400a8a9111e5003e177800d05ea0054000813b11cd002e1778868800b0bd400a82ef00020fa4002836b006a21a4193833d02260b5447b400786d6012458e8034800b0fa417a801505de0004002878511ed)) (q (ReplayFast.packedGroup 1 0xcf4099807280030bbc17a80150016050400380050da20dac00085a50006002401a88ef11ee0dfc193867f02260b3c3a7899713ce203c6048cb51329) (ReplayFast.packedGroup 0 0x4c17782f5002a002c0008141000e0dac01a88f31966))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724135 : (runProg 6 (evenMask 217) (s1724135,get4 s1724135 0) p1724135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h12 h18 h27 h30 h44 h56 h58 h60 h63 h64 h92 h110 h120 h122 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724135 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,Z964,(R u101 Z1892 101),Z2797⟩,⟨⟨(R Z296 u69 69),Z3975,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1174 71),Z2158,(R u57 Z3110 57)⟩,⟨⟨(R u12 Z497 12),Z4054,(R u12 Z497 12),(R u12 Z497 12)⟩,(R Z1470 u30 30),(R u63 Z2394 63),Z3388⟩,⟨⟨(R u71 Z749 71),Z4151,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u92 Z1644 92),Z2642,Z3658⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u92 Z1013 92),(R u101 Z1935 101),(R u120 Z2899 120)⟩,⟨⟨Z360,Z3994,Z360,Z360⟩,(R u120 Z1223 120),Z2219,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z599,Z4073,Z599,Z599⟩,Z1498,(R (R Z2460 u44 44) u64 64),Z3446⟩,⟨Z778,Z1728,(R u124 Z2681 124),Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3913,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1074 u69 69),Z2029,(R u57 Z2927 57)⟩,⟨⟨Z410,Z4015,Z410,Z410⟩,(R u121 Z1274 121),(R u37 Z2285 37),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z652,Z4100,Z652,Z652⟩,Z1544,(R u121 Z2516 121),Z3519⟩,⟨(R u65 Z840 65),Z1761,(R u37 Z2712 37),Z3758⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3936,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1127,(R u57 Z2080 57),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z459,(R Z4035 u27 27),Z459,Z459⟩,(R u92 Z1369 92),Z2341,Z3324⟩,⟨⟨(R Z704 u110 110),Z4121,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1582,Z2586,Z3614⟩,⟨Z909,(R Z1842 u44 44),Z2773,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,Z977,(R u101 Z1901 101),Z2806⟩,⟨⟨(R u71 Z322 71),(R Z3982 u27 27),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1184,(R (R Z2168 u110 110) u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z535,Z4058,Z535,Z535⟩,Z1477,Z2409,Z3415⟩,⟨Z761,(R u37 (R u1 Z1672 1) 37),Z2647,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3899,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1032,(R Z1957 u110 110),(R u120 Z2908 120)⟩,⟨⟨(R u71 Z366 71),Z4001,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u120 Z1228 120),Z2251,Z3188⟩,⟨⟨(R Z620 u5 5),Z4080,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1530,Z2479,Z3469⟩,⟨Z798,Z1737,(R u120 Z2686 120),Z3719⟩⟩,⟨⟨⟨Z141,Z3918,Z141,Z141⟩,(R (R Z1098 u18 18) u30 30),(R u120 Z2049 120),(R u121 Z2936 121)⟩,⟨⟨Z436,Z4020,Z436,Z436⟩,(R u121 Z1280 121),(R u101 Z2313 101),(R u124 Z3303 124)⟩,⟨⟨(R Z678 u30 30),Z4106,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1549,(R u121 Z2529 121),Z3534⟩,⟨(R u65 Z856 65),Z1773,(R u101 Z2736 101),Z3762⟩⟩,⟨⟨⟨Z261,(R Z3963 u27 27),Z261,Z261⟩,(R u7 Z1135 7),(R u121 Z2100 121),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z473,(R Z4039 u27 27),Z473,Z473⟩,(R u92 Z1375 92),Z2346,Z3333⟩,⟨⟨(R u7 Z716 7),Z4129,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1605 u127 127),(R Z2592 u122 122),Z3618⟩,⟨Z914,Z1849,(R u120 Z2781 120),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z994 u18 18) u28 28),(R u37 Z1907 37),(R Z2829 u56 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3986,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1196,(R Z2191 u44 44),(R u121 Z3137 121)⟩,⟨⟨(R u12 Z547 12),Z4065,(R u12 Z547 12),(R u12 Z547 12)⟩,Z1485,(R Z2433 u127 127),Z3432⟩,⟨(R u12 Z769 12),(R u101 (R u65 Z1698 65) 101),Z2663,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3903,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1051,(R u37 (R u7 Z1973 7) 37),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z370 71),Z4005,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1244 57),Z2260,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z628,Z4087,Z628,Z628⟩,Z1534,(R Z2487 u110 110),Z3501⟩,⟨(R Z807 u76 76),Z1752,(R u124 (R u120 Z2690 120) 124),Z3733⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3923,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1113,(R u120 Z2056 120),(R u121 Z2940 121)⟩,⟨⟨Z450,Z4024,Z450,Z450⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2325 u110 110),(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z684,Z4112,Z684,Z684⟩,Z1556,Z2544,Z3564⟩,⟨Z895,Z1813,Z2748,Z3775⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3967,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1148 7),Z2117,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨Z485,(R Z4043 u27 27),Z485,Z485⟩,(R u124 (R u92 Z1429 92) 124),Z2351,Z3351⟩,⟨⟨(R u7 Z723 7),Z4135,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2616,Z3633⟩,⟨Z924,Z1868,Z2788,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3881,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 Z1004 92),(R u37 Z1912 37),(R Z2858 u127 127)⟩,⟨⟨(R u7 Z341 7),Z3990,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u120 Z1212 120),Z2198,(R Z3155 u127 127)⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4069,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,Z1494,Z2439,Z3437⟩,⟨Z774,Z1723,Z2676,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3907,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1060,(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z398 1),Z4009,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1256 u27 27),(R Z2271 u76 76),(R u63 Z3231 63)⟩,⟨⟨Z641,Z4092,Z641,Z641⟩,Z1540,(R u57 Z2497 57),Z3510⟩,⟨(R u1 Z823 1),Z1756,Z2700,Z3752⟩⟩,⟨⟨⟨Z164,Z3928,Z164,Z164⟩,Z1123,(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨⟨(R u12 Z454 12),Z4028,(R u12 Z454 12),(R u12 Z454 12)⟩,(R u92 Z1325 92),Z2335,Z3318⟩,⟨⟨(R Z700 u110 110),Z4117,(R Z700 u110 110),(R Z700 u110 110)⟩,(R u63 Z1568 63),(R (R Z2565 u18 18) u58 58),Z3570⟩,⟨Z905,Z1831,Z2762,Z3782⟩⟩,⟨⟨⟨Z288,Z3971,Z288,Z288⟩,(R u71 Z1167 71),(R (R Z2140 u44 44) u58 58),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R Z490 u76 76),Z4050,(R Z490 u76 76),(R Z490 u76 76)⟩,(R u124 (R u92 Z1438 92) 124),(R u63 Z2385 63),Z3382⟩,⟨⟨(R u71 Z740 71),Z4142,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u92 Z1637 92),Z2623,Z3652⟩,⟨Z952,(R u37 (R Z1888 u5 5) 37),(R u120 Z2793 120),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,Z966,(R u101 Z1895 101),Z2798⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3978,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1175 71),(R (R Z2164 u110 110) u122 122),(R u57 Z3111 57)⟩,⟨⟨(R u12 Z500 12),Z4055,(R u12 Z500 12),(R u12 Z500 12)⟩,(R Z1471 u30 30),Z2395,Z3390⟩,⟨⟨(R u71 Z751 71),Z4153,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u92 Z1651 92),Z2643,Z3660⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1023,(R u101 Z1937 101),(R u120 Z2904 120)⟩,⟨⟨(R u71 Z362 71),Z3997,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u120 Z1224 120),Z2220,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z602,Z4074,Z602,Z602⟩,Z1499,(R (R Z2461 u44 44) u64 64),Z3449⟩,⟨Z782,Z1729,(R u124 Z2682 124),Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3914,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1075 u69 69),(R Z2034 u56 56),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z415 65),(R Z4017 u27 27),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1276 121),(R u37 Z2291 37),(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z659,Z4103,Z659,Z659⟩,Z1545,(R u121 Z2519 121),Z3521⟩,⟨(R u65 Z843 65),Z1762,(R u37 Z2716 37),Z3759⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3960,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1128,Z2086,(R u57 Z3013 57)⟩,⟨⟨Z460,(R Z4036 u27 27),Z460,Z460⟩,(R u92 Z1370 92),Z2342,Z3325⟩,⟨⟨Z705,Z4122,Z705,Z705⟩,Z1590,(R Z2588 u122 122),Z3615⟩,⟨Z910,(R Z1843 u44 44),(R Z2776 u56 56),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,Z989,(R u101 (R Z1904 u69 69) 101),(R u63 Z2817 63)⟩,⟨⟨(R u71 Z330 71),Z3983,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1187,(R (R Z2169 u110 110) u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z538,Z4059,Z538,Z538⟩,Z1478,Z2412,Z3424⟩,⟨(R u12 Z764 12),(R u37 (R u1 Z1677 1) 37),Z2650,Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3900,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1041,Z1958,(R u120 Z2909 120)⟩,⟨⟨(R u71 Z367 71),Z4002,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1229,(R u124 Z2252 124),Z3199⟩,⟨⟨(R Z621 u5 5),Z4082,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1531,(R Z2482 u110 110),Z3477⟩,⟨Z799,Z1749,(R u124 Z2687 124),Z3721⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3920,(R u12 Z155 12),(R u12 Z155 12)⟩,(R (R Z1102 u18 18) u30 30),(R u120 Z2051 120),(R u121 Z2937 121)⟩,⟨⟨Z440,Z4021,Z440,Z440⟩,Z1288,(R u101 Z2316 101),(R u120 Z3304 120)⟩,⟨⟨Z679,Z4107,Z679,Z679⟩,Z1552,(R u121 Z2532 121),Z3545⟩,⟨Z859,Z1787,(R u101 Z2738 101),Z3763⟩⟩,⟨⟨⟨Z264,Z3964,Z264,Z264⟩,(R u7 Z1139 7),(R u121 Z2102 121),(R u121 Z3039 121)⟩,⟨⟨Z476,(R Z4040 u27 27),Z476,Z476⟩,Z1393,Z2347,Z3335⟩,⟨⟨(R u7 Z719 7),Z4132,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1606,(R Z2593 u122 122),Z3619⟩,⟨Z916,Z1855,(R u120 Z2783 120),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z995 u28 28),(R u37 Z1908 37),(R u120 Z2833 120)⟩,⟨⟨Z334,Z3987,Z334,Z334⟩,Z1199,(R Z2193 u44 44),(R u121 Z3138 121)⟩,⟨⟨(R u12 Z548 12),Z4066,(R u12 Z548 12),(R u12 Z548 12)⟩,Z1487,(R Z2434 u127 127),Z3433⟩,⟨(R u12 Z770 12),(R u101 (R u65 Z1703 65) 101),(R (R Z2668 u56 56) u60 60),Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3904,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1054,(R u37 (R u7 Z1974 7) 37),(R u57 Z2920 57)⟩,⟨⟨Z386,Z4006,Z386,Z386⟩,(R u57 Z1245 57),(R u124 Z2261 124),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z629,Z4089,Z629,Z629⟩,Z1535,Z2488,Z3505⟩,⟨(R Z809 u76 76),Z1753,(R u124 (R u120 Z2691 120) 124),Z3745⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3925,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1114,(R u120 Z2057 120),(R u121 Z2941 121)⟩,⟨⟨(R u12 Z451 12),Z4025,(R u12 Z451 12),(R u12 Z451 12)⟩,(R (R (R Z1312 u18 18) u28 28) u58 58),Z2330,(R u124 Z3309 124)⟩,⟨⟨Z689,Z4114,Z689,Z689⟩,(R u63 Z1557 63),Z2547,Z3566⟩,⟨Z897,Z1814,Z2753,Z3776⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3968,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u7 Z1149 7),Z2122,(R u124 (R u92 Z3088 92) 124)⟩,⟨⟨Z486,(R Z4044 u27 27),Z486,Z486⟩,(R u92 Z1431 92),Z2353,Z3372⟩,⟨⟨(R u71 Z733 71),Z4138,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2618,Z3635⟩,⟨(R Z938 u27 27),Z1869,(R u120 Z2790 120),Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3882,Z35,Z35⟩,(R u92 Z1007 92),(R u37 Z1913 37),(R u120 Z2887 120)⟩,⟨⟨(R u7 Z342 7),Z3991,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u120 Z1215 120),Z2200,Z3158⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z4070,(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,Z1495,(R (R Z2456 u44 44) u64 64),Z3439⟩,⟨(R u12 Z775 12),Z1724,Z2677,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3908,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1064,(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z402 1),Z4010,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u121 Z1268 121),Z2276,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z644,Z4093,Z644,Z644⟩,Z1541,(R u57 Z2499 57),Z3512⟩,⟨(R u1 Z825 1),Z1757,(R u37 Z2703 37),Z3754⟩⟩,⟨⟨⟨Z180,Z3929,Z180,Z180⟩,Z1124,(R u57 Z2070 57),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z455 12),Z4029,(R u12 Z455 12),(R u12 Z455 12)⟩,(R u92 Z1326 92),Z2336,Z3319⟩,⟨⟨(R Z701 u110 110),Z4118,(R Z701 u110 110),(R Z701 u110 110)⟩,(R u63 Z1569 63),(R (R Z2566 u18 18) u58 58),Z3589⟩,⟨Z906,Z1837,Z2770,Z3783⟩⟩,⟨⟨⟨Z290,Z3972,Z290,Z290⟩,(R u71 Z1169 71),(R (R Z2141 u44 44) u58 58),(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨(R Z492 u76 76),Z4051,(R Z492 u76 76),(R Z492 u76 76)⟩,(R u92 (R Z1441 u76 76) 92),(R u63 Z2388 63),Z3384⟩,⟨⟨(R u71 Z742 71),Z4145,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u92 Z1638 92),Z2633,Z3653⟩,⟨Z956,(R u101 Z1889 101),(R u120 Z2794 120),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,(R u101 Z1896 101),Z2799⟩,⟨⟨(R u71 Z320 71),Z3980,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1182,(R (R Z2166 u110 110) u122 122),(R u57 Z3112 57)⟩,⟨⟨(R Z519 u27 27),Z4056,(R Z519 u27 27),(R Z519 u27 27)⟩,(R Z1472 u30 30),(R u63 Z2401 63),Z3395⟩,⟨⟨Z758,Z4156,Z758,Z758⟩,Z1656,Z2644,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3897,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1025,(R u101 Z1938 101),(R u120 Z2906 120)⟩,⟨⟨(R u71 Z364 71),Z3999,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u120 Z1226 120),Z2221,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z605,Z4077,Z605,Z605⟩,Z1528,Z2466,Z3452⟩,⟨Z787,Z1732,(R u124 (R u120 Z2684 120) 124),Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3915,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1076,(R Z2035 u56 56),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z418 65),Z4018,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1277 121),(R u37 Z2294 37),(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R Z673 u30 30),Z4104,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1546,(R u121 Z2523 121),Z3524⟩,⟨(R u65 Z847 65),Z1763,Z2722,Z3760⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3961,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1129,(R u121 Z2093 121),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z465,(R Z4037 u27 27),Z465,Z465⟩,(R u92 Z1372 92),Z2343,Z3327⟩,⟨⟨(R u7 Z710 7),Z4123,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1591,(R Z2589 u122 122),Z3616⟩,⟨Z911,(R Z1844 u44 44),(R Z2777 u56 56),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z991 u18 18) u28 28),Z1905,(R u63 Z2821 63)⟩,⟨⟨(R u71 Z331 71),Z3984,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1193,Z2170,(R u57 Z3124 57)⟩,⟨⟨(R Z540 u76 76),Z4060,(R Z540 u76 76),(R Z540 u76 76)⟩,Z1482,Z2415,Z3425⟩,⟨(R u12 Z765 12),(R u37 (R u1 Z1678 1) 37),Z2651,Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3901,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1962 7) 37),(R u120 Z2910 120)⟩,⟨⟨(R u71 Z368 71),Z4003,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1235,(R u124 Z2255 124),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R Z625 u5 5),Z4085,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1532,(R Z2484 u110 110),Z3481⟩,⟨Z800,Z1750,(R u124 Z2688 124),Z3722⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3921,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1106,(R u120 Z2053 120),(R u121 Z2938 121)⟩,⟨⟨(R u12 Z443 12),Z4022,(R u12 Z443 12),(R u12 Z443 12)⟩,(R (R (R Z1309 u18 18) u28 28) u30 30),(R u101 Z2317 101),(R u120 Z3305 120)⟩,⟨⟨Z680,Z4108,Z680,Z680⟩,Z1553,Z2537,Z3555⟩,⟨Z891,Z1788,(R u101 Z2742 101),Z3764⟩⟩,⟨⟨⟨Z267,Z3965,Z267,Z267⟩,(R u7 Z1145 7),(R u121 Z2106 121),(R u121 Z3040 121)⟩,⟨⟨Z483,(R Z4041 u27 27),Z483,Z483⟩,(R u124 (R u92 Z1424 92) 124),Z2348,Z3337⟩,⟨⟨(R u7 Z720 7),Z4133,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1614,Z2594,Z3620⟩,⟨Z917,Z1865,Z2784,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z996 u18 18) u28 28),(R u37 Z1910 37),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z339 7),Z3988,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1205 u56 56),(R Z2194 u44 44),(R u121 Z3149 121)⟩,⟨⟨(R u12 Z551 12),Z4067,(R u12 Z551 12),(R u12 Z551 12)⟩,Z1489,Z2435,Z3434⟩,⟨(R u12 Z771 12),(R u101 (R u65 Z1704 65) 101),(R u120 Z2674 120),Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3905 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1056,(R u101 (R u71 Z1988 71) 101),(R u57 Z2921 57)⟩,⟨⟨(R u1 Z389 1),Z4007,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1253 57),(R u124 Z2263 124),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z631,Z4090,Z631,Z631⟩,Z1536,(R u57 Z2490 57),Z3508⟩,⟨(R Z810 u76 76),Z1754,(R u120 Z2692 120),Z3746⟩⟩,⟨⟨⟨Z160,Z3926,Z160,Z160⟩,Z1117,Z2059,(R u121 Z2942 121)⟩,⟨⟨(R u12 Z452 12),Z4026,(R u12 Z452 12),(R u12 Z452 12)⟩,(R (R (R Z1313 u18 18) u30 30) u58 58),Z2332,(R u120 Z3310 120)⟩,⟨⟨Z690,Z4115,Z690,Z690⟩,(R u63 Z1562 63),(R Z2562 u58 58),Z3568⟩,⟨Z899,Z1817,Z2758,Z3778⟩⟩,⟨⟨⟨Z285,Z3969,Z285,Z285⟩,(R u71 Z1163 71),Z2126,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨(R Z487 u76 76),(R Z4045 u27 27),(R Z487 u76 76),(R Z487 u76 76)⟩,(R u124 (R u92 Z1433 92) 124),Z2382,Z3373⟩,⟨⟨(R u71 Z736 71),Z4140,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1631 u28 28) u64 64),Z2619,Z3645⟩,⟨(R Z943 u27 27),Z1870,(R u120 Z2791 120),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1010 92),(R u101 Z1932 101),(R u120 Z2888 120)⟩,⟨⟨(R u7 Z343 7),Z3992,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u120 Z1217 120),Z2217,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z4071,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,Z1496,(R (R Z2458 u44 44) u64 64),Z3443⟩,⟨(R u12 Z776 12),Z1726,(R u124 (R u120 Z2678 120) 124),Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3909,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1067,Z2011,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z404 1),Z4011,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u121 Z1270 121),(R u37 Z2278 37),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R Z647 u69 69),Z4094,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1542,(R u57 Z2503 57),Z3514⟩,⟨(R u1 Z830 1),Z1758,(R u37 Z2706 37),Z3756⟩⟩,⟨⟨⟨Z183,Z3930,Z183,Z183⟩,Z1125,(R u57 Z2074 57),Z2999⟩,⟨⟨(R u12 Z456 12),Z4032,(R u12 Z456 12),(R u12 Z456 12)⟩,(R u92 Z1328 92),Z2339,Z3321⟩,⟨⟨(R Z702 u110 110),Z4119,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1580,(R (R Z2567 u18 18) u58 58),Z3591⟩,⟨Z907,(R Z1839 u44 44),Z2771,Z3784⟩⟩,⟨⟨⟨Z291,Z3973,Z291,Z291⟩,(R u71 Z1171 71),(R (R Z2143 u44 44) u58 58),Z3105⟩,⟨⟨Z493,Z4052,Z493,Z493⟩,Z1447,Z2389,Z3385⟩,⟨⟨(R u71 Z745 71),Z4147,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u92 Z1639 92),Z2639,Z3654⟩,⟨Z958,(R u101 Z1890 101),(R u120 Z2795 120),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,Z976,(R u101 Z1898 101),Z2804⟩,⟨⟨(R u71 Z321 71),Z3981,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1183,(R Z2167 u122 122),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z531,Z4057,Z531,Z531⟩,Z1475,Z2404,Z3408⟩,⟨⟨(R u12 Z759 12),Z4160,(R u12 Z759 12),(R u12 Z759 12)⟩,(R u37 (R u1 Z1666 1) 37),Z2645,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3898,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1028,(R u101 Z1941 101),(R u120 Z2907 120)⟩,⟨⟨(R u71 Z365 71),(R Z4000 u27 27),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u120 Z1227 120),Z2250,Z3186⟩,⟨⟨Z609,Z4079,Z609,Z609⟩,Z1529,Z2469,Z3456⟩,⟨Z788,Z1735,(R u120 Z2685 120),Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3916,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1080,Z2048,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z424 65),Z4019,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1279 121),Z2299,(R u124 Z3302 124)⟩,⟨⟨(R Z675 u30 30),Z4105,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1547,(R u121 Z2525 121),Z3531⟩,⟨(R u65 Z849 65),Z1765,(R u101 Z2729 101),Z3761⟩⟩,⟨⟨⟨Z247,Z3962,Z247,Z247⟩,(R u7 Z1132 7),(R u121 Z2096 121),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z472,(R Z4038 u27 27),Z472,Z472⟩,(R u92 Z1373 92),Z2345,Z3328⟩,⟨⟨(R u7 Z713 7),Z4128,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1604 u127 127),(R Z2591 u122 122),Z3617⟩,⟨Z912,Z1846,(R u120 Z2780 120),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z992 u18 18) u28 28),(R u37 Z1906 37),(R u63 Z2824 63)⟩,⟨⟨(R u71 Z332 71),Z3985,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1194,Z2188,(R u121 Z3136 121)⟩,⟨⟨(R Z541 u76 76),Z4063,(R Z541 u76 76),(R Z541 u76 76)⟩,Z1483,(R Z2432 u127 127),Z3427⟩,⟨Z768,(R u101 (R u65 Z1692 65) 101),Z2657,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3902,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1047 u5 5),(R u37 (R u7 Z1971 7) 37),(R u120 Z2911 120)⟩,⟨⟨(R u71 Z369 71),Z4004,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1242 57),(R u124 Z2257 124),(R Z3206 u122 122)⟩,⟨⟨Z626,Z4086,Z626,Z626⟩,Z1533,(R Z2485 u110 110),Z3483⟩,⟨(R Z805 u76 76),Z1751,Z2689,Z3724⟩⟩,⟨⟨⟨Z157,Z3922,Z157,Z157⟩,Z1109,(R u120 Z2054 120),(R u121 Z2939 121)⟩,⟨⟨(R u12 Z444 12),Z4023,(R u12 Z444 12),(R u12 Z444 12)⟩,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R u101 Z2322 101),(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z681,Z4109,Z681,Z681⟩,Z1555,Z2541,Z3563⟩,⟨Z894,Z1799,(R u101 Z2745 101),Z3774⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3966,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1146 7),(R u121 Z2109 121),(R u121 Z3041 121)⟩,⟨⟨Z484,(R Z4042 u27 27),Z484,Z484⟩,(R u124 (R u92 Z1427 92) 124),Z2349,Z3339⟩,⟨⟨(R u7 Z722 7),Z4134,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1627 u28 28) u30 30),Z2615,Z3632⟩,⟨Z921,Z1867,Z2786,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u92 Z998 92),(R u37 Z1911 37),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z340 7),Z3989,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1210,(R Z2195 u44 44),(R u121 Z3150 121)⟩,⟨⟨(R (R u12 Z567 12) u28 28),Z4068,(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,Z1493,Z2437,Z3436⟩,⟨Z772,Z1712,(R u124 Z2675 124),Z3701⟩⟩,⟨⟨⟨Z87,(R Z3906 u27 27),Z87,Z87⟩,Z1058,(R u101 (R u71 Z1997 71) 101),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z395 1),Z4008,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u57 Z1254 57),(R u124 Z2266 124),(R u63 Z3230 63)⟩,⟨⟨Z635,Z4091,Z635,Z635⟩,Z1539,(R u57 Z2493 57),Z3509⟩,⟨Z811,Z1755,(R u124 Z2693 124),Z3749⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3927,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1121,Z2064,(R u121 Z2943 121)⟩,⟨⟨(R u12 Z453 12),Z4027,(R u12 Z453 12),(R u12 Z453 12)⟩,(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),Z2333,Z3317⟩,⟨⟨Z699,Z4116,Z699,Z699⟩,(R u63 Z1563 63),(R (R Z2563 u18 18) u58 58),Z3569⟩,⟨Z903,Z1818,Z2760,Z3780⟩⟩,⟨⟨⟨Z287,Z3970,Z287,Z287⟩,(R u71 Z1165 71),(R (R Z2138 u44 44) u58 58),(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨(R Z489 u76 76),(R Z4048 u27 27),(R Z489 u76 76),(R Z489 u76 76)⟩,(R u124 (R u92 Z1435 92) 124),Z2383,Z3375⟩,⟨⟨(R u71 Z739 71),Z4141,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2620,Z3651⟩,⟨Z947,(R u37 Z1883 37),(R u120 Z2792 120),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u92 Z1011 92),(R u101 Z1934 101),(R u120 Z2897 120)⟩,⟨⟨(R u7 Z344 7),Z3993,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1222,Z2218,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4072,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,Z1497,(R Z2459 u64 64),Z3445⟩,⟨(R u12 Z777 12),Z1727,(R u120 Z2679 120),Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3910,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1072 u69 69),Z2022,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z405 1),Z4012,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u121 Z1271 121),(R u37 Z2281 37),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R Z651 u69 69),Z4099,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1543,Z2511,Z3515⟩,⟨(R Z833 u18 18),Z1760,(R u37 Z2710 37),Z3757⟩⟩,⟨⟨⟨Z186,Z3935,Z186,Z186⟩,Z1126,(R u57 Z2076 57),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z457,(R Z4034 u27 27),Z457,Z457⟩,(R Z1339 u122 122),Z2340,Z3322⟩,⟨⟨(R Z703 u110 110),Z4120,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1581,Z2583,Z3613⟩,⟨Z908,(R Z1840 u44 44),Z2772,Z3787⟩⟩,⟨⟨⟨Z293,Z3974,Z293,Z293⟩,(R u71 Z1172 71),Z2145,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u12 Z494 12),Z4053,(R u12 Z494 12),(R u12 Z494 12)⟩,(R Z1469 u30 30),(R u63 Z2392 63),Z3386⟩,⟨⟨(R u71 Z746 71),Z4148,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u92 Z1643 92),Z2641,Z3656⟩,⟨Z961,(R u101 Z1891 101),Z2796,Z3841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724135 ok1724135)
