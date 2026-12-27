import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2480078 : Store4 := (node (node (node (node (node (lf 155653) (lf 95119232770189) (lf 141302345490653) (lf 11275305000)) (node (lf 1187857) (lf 531454995955236886) (lf 62129722712165) (lf 14362001475)) (node (lf 88521223397517) (lf 565315) (lf 3162383) (lf 88521223397517)) (node (lf 10773348927598900822020) (lf 1695943) (lf 10470088732) (lf 10773348927598900822020))) (node (node (lf 1089541) (lf 11879702695) (lf 486445941139456068) (lf 1409150)) (node (lf 5570207763) (lf 12416622761) (lf 110620845065368920025317422) (lf 117661166649416)) (node (lf 6375858207) (lf 56630687899719) (lf 3195173) (lf 6375858207)) (node (lf 125906229436549) (lf 6241820741) (lf 688135) (lf 125906229436549))) (node (node (lf 1122439) (lf 11216124826914795094032) (lf 1071984270166769830) (lf 105565330604086)) (node (lf 12147990677) (lf 69823350956079) (lf 974903) (lf 1015887)) (node (lf 10625756967207516225564) (lf 1044949476249747652) (lf 3309887) (lf 10625756967207516225564)) (node (lf 127005875298467) (lf 794709) (lf 11544002588) (lf 127005875298467))) (node (node (lf 13490266249) (lf 33538661720085) (lf 7047258153) (lf 13893107776)) (node (lf 12416458903) (lf 35738356260913) (lf 3162371) (lf 125359358771296)) (node (lf 2617548835) (lf 14027432133) (lf 3342673) (lf 2617548835)) (node (lf 128104447402149) (lf 123709890863261) (lf 10470015004) (lf 128104447402149)))) (node (node (node (lf 548883) (lf 792728653582860428) (lf 1013431976714698912) (lf 12886310976)) (node (lf 3288604689) (lf 104465954168998) (lf 62129722662989) (lf 15301640259)) (node (lf 121506840682645) (lf 1614019) (lf 3293455) (lf 121506840682645)) (node (lf 99517413499043) (lf 62128917192781) (lf 1409159) (lf 99517413499043))) (node (node (lf 4630683653) (lf 12819226791) (lf 129757943210148) (lf 13087703092)) (node (lf 84672462880915) (lf 1400987) (lf 62129856716849) (lf 13422805064)) (node (lf 10671579287) (lf 8486430125394151096454) (lf 3309863) (lf 10671579287)) (node (lf 30239724216359) (lf 52232641372183) (lf 15033491552) (lf 30239724216359))) (node (node (lf 1122313) (lf 106114751766697) (lf 62129454243941) (lf 13893025846)) (node (lf 1237015) (lf 11732417495893667069982) (lf 7986798647) (lf 14362001492)) (node (lf 15100813471) (lf 1044949476249731208) (lf 3227975) (lf 15100813471)) (node (lf 8486322021408760414342) (lf 6376087635) (lf 10469531676) (lf 8486322021408760414342))) (node (node (lf 112711552868493) (lf 32988905898004) (lf 7047028777) (lf 125357211287616)) (node (lf 87970997764232) (lf 35738154827808) (lf 3252619) (lf 15033417824)) (node (lf 11476983971) (lf 15906480325) (lf 3318163) (lf 11476983971)) (node (lf 6789194545579406164104) (lf 1826911) (lf 105564391079976) (lf 6789194545579406164104)))) (node (node (node (lf 1335429) (lf 1062946280693858444) (lf 1153045214430625952) (lf 1695916)) (node (lf 10805715085) (lf 106115288719541) (lf 15906668748) (lf 917571)) (node (lf 990879889489084556) (lf 55530236715013) (lf 3227927) (lf 990879889489084556)) (node (lf 95119098552453) (lf 101553310987325458780586000) (lf 12885426183) (lf 95119098552453))) (node (node (lf 11074183301) (lf 35737416622121) (lf 1062977070777794724) (lf 12080283700)) (node (lf 29139004465157) (lf 68723839311901) (lf 508966138500743216) (lf 15033172047)) (node (lf 8191210140627843104918) (lf 44535120453641) (lf 3178801) (lf 8191210140627843104918)) (node (lf 88859811120685952352403462) (lf 14899929238) (lf 15436144742) (lf 88859811120685952352403462))) (node (node (lf 9740205138888510980100) (lf 797232803100295312) (lf 7584161895) (lf 125356540198966)) (node (lf 12282159251) (lf 12953575599) (lf 8389361724) (lf 917588)) (node (lf 15100813469) (lf 1679555) (lf 3195211) (lf 15100813469)) (node (lf 26940786663461) (lf 68725718605853) (lf 13892812828) (lf 26940786663461))) (node (node (lf 385041) (lf 101167217803412) (lf 128108474212521) (lf 12885934144)) (node (lf 101165808386184) (lf 141300197695665) (lf 3318163) (lf 15301853284)) (node (lf 55528088969251) (lf 15906480269) (lf 3309923) (lf 55528088969251)) (node (lf 8560118009301034107016) (lf 69825364418591) (lf 11274936360) (lf 8560118009301034107016)))) (node (node (node (lf 1335443) (lf 7449485359) (lf 7181492323) (lf 15302230116)) (node (lf 14027071633) (lf 12953526455) (lf 69826572574823) (lf 1032259)) (node (lf 4228128799) (lf 125907571875973) (lf 3178785) (lf 4228128799)) (node (lf 125905424130181) (lf 1008921229322190992) (lf 13422362631) (lf 125905424130181))) (node (node (lf 73735) (lf 62126769446953) (lf 4353900032388126785574) (lf 126455917625396)) (node (lf 10537312403) (lf 1564735) (lf 64877763379250) (lf 15435874383)) (node (lf 35736342732817) (lf 3837283095438648967176) (lf 3277117) (lf 35736342732817)) (node (lf 127005338443943) (lf 712789) (lf 1106044) (lf 127005338443943))) (node (node (lf 13490004101) (lf 3557187603) (lf 57731273269289) (lf 12214845494)) (node (lf 14429905047) (lf 12819292335) (lf 69826908110910) (lf 126458199326806)) (node (lf 15100813457) (lf 6241787981) (lf 3342667) (lf 15100813457)) (node (lf 468400752277372936) (lf 68725987057693) (lf 125354795368476) (lf 468400752277372936))) (node (node (lf 1433759) (lf 30239992635415) (lf 128108407095464) (lf 1597519)) (node (lf 1286173) (lf 1153027620231053472) (lf 3211529) (lf 1015920)) (node (lf 55528088969221) (lf 647239) (lf 3252619) (lf 55528088969221)) (node (lf 11611234467) (lf 1843297) (lf 123156577386536) (lf 11611234467))))) (node (node (node (node (lf 286725) (lf 130303739125901) (lf 141302345490641) (lf 11275321384)) (node (lf 2214731785) (lf 531458844581478422) (lf 68727060930667) (lf 14362894422)) (node (lf 121506840682651) (lf 581699) (lf 3211535) (lf 121506840682651)) (node (lf 95119098552483) (lf 1827023) (lf 11274616839) (lf 95119098552483))) (node (node (lf 1409359877) (lf 12819243183) (lf 486445941139456036) (lf 100067638165556)) (node (lf 10134659219) (lf 12953526441) (lf 16040902862) (lf 123158724870216)) (node (lf 10805829787) (lf 98530627489893313900199942) (lf 3227941) (lf 10805829787)) (node (lf 8412526037914533249156) (lf 6241820693) (lf 1106004) (lf 8412526037914533249156))) (node (node (lf 1237127) (lf 97318524526761) (lf 127558852591782) (lf 12214362166)) (node (lf 12147925125) (lf 69823350956063) (lf 8523800679) (lf 1695868)) (node (lf 10805829789) (lf 936859236700815496) (lf 3350935) (lf 10805829789)) (node (lf 127005875364007) (lf 696393) (lf 98966515908636) (lf 127005875364007))) (node (node (lf 7379454313395251101828) (lf 32988906012708) (lf 7584161865) (lf 12885590080)) (node (lf 12416376969) (lf 35738289143856) (lf 3187075) (lf 126458870415456)) (node (lf 2885984291) (lf 14832771277) (lf 3211615) (lf 2885984291)) (node (lf 101716705222823) (lf 15034196172) (lf 11544100904) (lf 101716705222823)))) (node (node (node (lf 9518817198302440767492) (lf 1062946280693907620) (lf 1153045214564941984) (lf 1409091)) (node (lf 5436088337) (lf 104465954168982) (lf 68727060930637) (lf 15302418532)) (node (lf 121506572181645) (lf 1630403) (lf 3326223) (lf 121506572181645)) (node (lf 125905692565667) (lf 62128917192777) (lf 12080701492) (lf 125905692565667))) (node (node (lf 4630814725) (lf 16040452263) (lf 1062977070777794724) (lf 109963242962996)) (node (lf 1220629) (lf 12752076954) (lf 508967238281003088) (lf 688207)) (node (lf 14966579355) (lf 8486466157489704943750) (lf 3326247) (lf 14966579355)) (node (lf 56628540153895) (lf 4353854987594686316566) (lf 15301640199) (lf 56628540153895))) (node (node (lf 22541129293829) (lf 97318390276241) (lf 7047274597) (lf 12214501430)) (node (lf 47832446984211) (lf 11732696719620923834398) (lf 68726792364093) (lf 15033172052)) (node (lf 123708011454623) (lf 876635) (lf 3293511) (lf 123708011454623)) (node (lf 8486322024707362447494) (lf 1810525) (lf 13087506460) (lf 8486322024707362447494))) (node (node (lf 95118293049477) (lf 101716973625493) (lf 128108608659657) (lf 126456722931776)) (node (lf 101165808402580) (lf 106115691389105) (lf 3260675) (lf 126459138850916)) (node (lf 93469629776035) (lf 13758931085) (lf 3342687) (lf 93469629776035)) (node (lf 8560118009301034123428) (lf 69825498701915) (lf 11274838056) (lf 8560118009301034123428)))) (node (node (node (lf 1597573) (lf 1433647) (lf 6913040483) (lf 1409108)) (node (lf 10805715081) (lf 101717107974313) (lf 1957999) (lf 1597552)) (node (lf 990878240020267148) (lf 55531042021381) (lf 3277079) (lf 990878240020267148)) (node (lf 125905692598437) (lf 123709085556937) (lf 12886007872) (lf 125905692598437))) (node (node (lf 13221666949) (lf 62125695688745) (lf 1892455) (lf 117659824472116)) (node (lf 46732801187861) (lf 68723570810909) (lf 974947) (lf 15034081376)) (node (lf 1318945) (lf 4899528713) (lf 3260721) (lf 1318945)) (node (lf 100616656707747) (lf 14430027926) (lf 917511) (lf 100616656707747))) (node (node (lf 9731907717) (lf 864788446912512144) (lf 62129454243913) (lf 126456051843126)) (node (lf 14429642899) (lf 12953575583) (lf 68726725247036) (lf 1015892)) (node (lf 106113677893777) (lf 13826097346) (lf 3244363) (lf 106113677893777)) (node (lf 26940786647049) (lf 68725987057749) (lf 10469670940) (lf 26940786647049))) (node (node (lf 9961593105864873607174) (lf 12148048020) (lf 128108541542600) (lf 13422362691)) (node (lf 10671595675) (lf 869299194036617376) (lf 3326211) (lf 15435956326)) (node (lf 55528894275619) (lf 8707854109071898083468) (lf 3342691) (lf 55528894275619)) (node (lf 163830319898658) (lf 105784551419033653416149022) (lf 13892911144) (lf 163830319898658)))) (node (node (node (lf 1597587) (lf 4228243495) (lf 6913024035) (lf 15436447846)) (node (lf 7674638256168252833928) (lf 12416639145) (lf 62129856897071) (lf 1597566)) (node (lf 6375612447) (lf 918844288368394372) (lf 3244321) (lf 6375612447)) (node (lf 99517413499013) (lf 6107603027) (lf 13422878792) (lf 99517413499013))) (node (node (lf 188423) (lf 62125695639569) (lf 4353927054535982366758) (lf 12080513076)) (node (lf 12147925139) (lf 35738356211759) (lf 1040503) (lf 15436734566)) (node (lf 53330676293661) (lf 128106595147973) (lf 3309885) (lf 53330676293661)) (node (lf 127005875314855) (lf 794711) (lf 1032199) (lf 127005875314855))) (node (node (lf 110512261111941) (lf 3691405347) (lf 7584161893) (lf 12885450816)) (node (lf 118209782145171) (lf 12819292319) (lf 69826907979838) (lf 14362214486)) (node (lf 15101075617) (lf 7315529805) (lf 3178833) (lf 15101075617)) (node (lf 468400752277356552) (lf 68725718556749) (lf 126454307012636) (lf 468400752277356552))) (node (node (lf 1695903) (lf 279253416822489110) (lf 7449976939) (lf 1695939)) (node (lf 33537319477269) (lf 9445602264933327044768) (lf 3227913) (lf 1032304)) (node (lf 55528894275589) (lf 778319) (lf 3187075) (lf 55528894275589)) (node (lf 97318390292645) (lf 53332690051105) (lf 125355600674856) (lf 97318390292645))))) (node (node (node (node (lf 548869) (lf 130304007577765) (lf 141302345490593) (lf 12081004596)) (node (lf 3288473609) (lf 105015642742935) (lf 68726792478821) (lf 15033172035)) (node (lf 86322065875085) (lf 680003) (lf 3244303) (lf 86322065875085)) (node (lf 99517145063587) (lf 1958095) (lf 11275395112) (lf 99517145063587))) (node (node (lf 2483101701) (lf 16040468655) (lf 468429893160960036) (lf 105565196386356)) (node (lf 10403094675) (lf 12819194011) (lf 16040706222) (lf 13422690376)) (node (lf 12819112095) (lf 98531217821735768159698950) (lf 3211559) (lf 12819112095)) (node (lf 1368103) (lf 51132995510293) (lf 14362402902) (lf 1368103))) (node (node (lf 1368199) (lf 106114751783085) (lf 130857387475110) (lf 13087719478)) (node (lf 99516339626117) (lf 69823216672815) (lf 8523800663) (lf 1032271)) (node (lf 106113677910173) (lf 1044945627757707400) (lf 3227973) (lf 106113677910173)) (node (lf 6715398561535624495238) (lf 794697) (lf 100066027552796) (lf 6715398561535624495238))) (node (node (lf 1207006483456303108) (lf 32988906012692) (lf 7584161833) (lf 117660629778496)) (node (lf 12416360585) (lf 35738289143840) (lf 3195139) (lf 15033303136)) (node (lf 3615787041520735256611) (lf 15906513101) (lf 3244383) (lf 3615787041520735256611)) (node (lf 97318121824393) (lf 15034196124) (lf 98967321215016) (lf 97318121824393)))) (node (node (node (lf 1106053) (lf 1062946280693907596) (lf 9445746397716005126304) (lf 1597612)) (node (lf 5436219409) (lf 101167352037526) (lf 68726792429645) (lf 15435874371)) (node (lf 720662262378037388) (lf 55530505183301) (lf 3227925) (lf 720662262378037388)) (node (lf 125906229436579) (lf 62127843385361) (lf 12214255623) (lf 125906229436579))) (node (node (lf 10000343173) (lf 8781505959783715651750) (lf 127558718357668) (lf 12080242740)) (node (lf 29139004465171) (lf 35738221977629) (lf 508967238281003056) (lf 1695828)) (node (lf 12819095703) (lf 1646665) (lf 3195179) (lf 12819095703)) (node (lf 56628540137507) (lf 14899929286) (lf 15301927012) (lf 56628540137507))) (node (node (lf 40134925950981) (lf 106114751766673) (lf 57731273498697) (lf 117659958689846)) (node (lf 10256632915856606773254) (lf 11732696719070564040734) (lf 8389492828) (lf 15301640276)) (node (lf 10805813393) (lf 12175328519692063703106) (lf 3342663) (lf 10805813393)) (node (lf 8486322024707295297670) (lf 68725987057755) (lf 109961632350236) (lf 8486322024707295297670))) (node (node (lf 112711552966797) (lf 12349513892) (lf 128108608659625) (lf 12885819456)) (node (lf 101165137297544) (lf 141300197744825) (lf 3285391) (lf 15301738596)) (node (lf 1351717) (lf 15906611405) (lf 3195235) (lf 1351717)) (node (lf 8560118005452542083208) (lf 69825498701855) (lf 13087604776) (lf 8560118005452542083208)))) (node (node (node (lf 1204359) (lf 3288719399) (lf 7181475939) (lf 14362706006)) (node (lf 11879456905) (lf 12416639157) (lf 62129856929895) (lf 1015875)) (node (lf 990879889489035404) (lf 97926090784102505085681668) (lf 3293463) (lf 990879889489035404)) (node (lf 99517145063557) (lf 123709085524113) (lf 1597447) (lf 99517145063557))) (node (node (lf 13221798021) (lf 62126769446959) (lf 4353927054535982596166) (lf 123157382692916)) (node (lf 46732801122309) (lf 1423172670715232284) (lf 974899) (lf 15301640271)) (node (lf 35736342749213) (lf 44535120437257) (lf 3326257) (lf 35736342749213)) (node (lf 127004935774371) (lf 122060220711062) (lf 1106032) (lf 127004935774371))) (node (node (lf 92918464454789) (lf 3691421747) (lf 62129454243881) (lf 12214730806)) (node (lf 12282224791) (lf 106115691372719) (lf 69826438225983) (lf 1032276)) (node (lf 123708011454621) (lf 1679437) (lf 3260747) (lf 123708011454621)) (node (lf 468400752277372964) (lf 53332555767837) (lf 117658213859356) (lf 468400752277372964))) (node (node (lf 1433745) (lf 101167217803412) (lf 128108541542568) (lf 13423370312)) (node (lf 10537361555) (lf 1153027620231119024) (lf 3350935) (lf 15436054630)) (node (lf 29139809902597) (lf 1695823) (lf 3211631) (lf 29139809902597)) (node (lf 163834346455083) (lf 123710025162911) (lf 11274977320) (lf 163834346455083)))) (node (node (node (lf 1597603) (lf 7449468967) (lf 106993846205060452603936802) (lf 1409136)) (node (lf 1204243) (lf 106115288703145) (lf 69826572574767) (lf 13893173320)) (node (lf 4228112407) (lf 1026932878448541828) (lf 3277089) (lf 4228112407)) (node (lf 125906229502117) (lf 5704933395) (lf 1695751) (lf 125906229502117))) (node (node (lf 319495) (lf 62126769446929) (lf 130857454854342) (lf 12080611380)) (node (lf 99516339626131) (lf 35738356211743) (lf 974951) (lf 917583)) (node (lf 53330676293649) (lf 128107132035271) (lf 3211583) (lf 53330676293649)) (node (lf 100617059360931) (lf 712777) (lf 1106046) (lf 100617059360931))) (node (node (lf 11342585993) (lf 3691405331) (lf 62129454227529) (lf 13087801408)) (node (lf 12416376981) (lf 864796144030826654) (lf 2105568) (lf 14362312790)) (node (lf 123708011454609) (lf 6241755205) (lf 3211601) (lf 123708011454609)) (node (lf 97318121824421) (lf 68725718556701) (lf 10469900316) (lf 97318121824421))) (node (node (lf 1695919) (lf 531458844581576742) (lf 495455339820105770) (lf 688195)) (node (lf 51131384569877) (lf 1153027619828400288) (lf 3326217) (lf 1032316)) (node (lf 10773132748219717271556) (lf 909391) (lf 3219847) (lf 10773132748219717271556)) (node (lf 97318390292621) (lf 53332689952801) (lf 126455112319016) (lf 97318390292621))))) (node (node (node (node (lf 286739) (lf 130304007577741) (lf 141302345474257) (lf 12215222326)) (node (lf 5435957257) (lf 855785096552431766) (lf 68727060930661) (lf 15033983072)) (node (lf 121506572230805) (lf 811075) (lf 3260687) (lf 121506572230805)) (node (lf 125905424130211) (lf 1712209) (lf 1409031) (lf 125905424130211))) (node (node (lf 2483200005) (lf 11745452199) (lf 486445941139210276) (lf 12080144436)) (node (lf 10403111059) (lf 1564827) (lf 62129856946225) (lf 13422788680)) (node (lf 14966595743) (lf 127008023060679) (lf 3227943) (lf 14966595743)) (node (lf 30239321546787) (lf 1761367) (lf 15033171975) (lf 30239321546787))) (node (node (lf 1630343) (lf 106114751783081) (lf 1908841) (lf 109963377180726)) (node (lf 810733704834072708) (lf 69823216672799) (lf 8523800631) (lf 1695870)) (node (lf 12953329823) (lf 1044949476249747592) (lf 3211591) (lf 12953329823)) (node (lf 8486285992611741450374) (lf 6376104027) (lf 105563585773596) (lf 8486285992611741450374))) (node (node (lf 95118293082253) (lf 29140413874196) (lf 62129453998121) (lf 123158187999296)) (node (lf 828750302433935496) (lf 35738289045536) (lf 3227907) (lf 15033401440)) (node (lf 11208532131) (lf 14832738501) (lf 3277151) (lf 11208532131)) (node (lf 97318121808009) (lf 14832730268) (lf 100066832859176) (lf 97318121808009)))) (node (node (node (lf 1204357) (lf 1062944631225090188) (lf 1153045214564843680) (lf 13423181896)) (node (lf 2951695242168969035784) (lf 104465886920854) (lf 130307497500845) (lf 15436636262)) (node (lf 990879889489084564) (lf 55531042054213) (lf 3211543) (lf 990879889489084564)) (node (lf 99517413531813) (lf 62128917192721) (lf 12214919222) (lf 99517413531813))) (node (node (lf 13221601413) (lf 1450033) (lf 129757741613220) (lf 13893009460)) (node (lf 46732801122323) (lf 68723839311925) (lf 508967238012370992) (lf 14362992726)) (node (lf 14966841503) (lf 40136939708425) (lf 3260715) (lf 14966841503)) (node (lf 56628540203047) (lf 122060220711062) (lf 15435874311) (lf 56628540203047))) (node (node (lf 40134926016521) (lf 106114751733905) (lf 57731273498665) (lf 123157516910646)) (node (lf 10256777031044682629126) (lf 12953575607) (lf 8389492796) (lf 15435874388)) (node (lf 12953329821) (lf 1695949) (lf 3162443) (lf 12953329821)) (node (lf 1384489) (lf 68725718605909) (lf 10469629980) (lf 1384489))) (node (node (lf 918828891648401540) (lf 12349513876) (lf 128108608430249) (lf 12885917760)) (node (lf 101165808402568) (lf 141300197744817) (lf 3293443) (lf 15301836900)) (node (lf 29139809902627) (lf 14832738445) (lf 3228003) (lf 29139809902627)) (node (lf 8560118009301034123400) (lf 69825364451415) (lf 109962437656616) (lf 8560118009301034123400)))) (node (node (node (lf 1335431) (lf 4228259887) (lf 6778806307) (lf 15033794656)) (node (lf 11879587985) (lf 106115288719529) (lf 69826572574827) (lf 1597564)) (node (lf 2214846487) (lf 97926681115943859833552900) (lf 3326231) (lf 2214846487)) (node (lf 125906229469349) (lf 941365585509941392) (lf 1597575) (lf 125906229469349))) (node (node (lf 7231862348606289805445) (lf 35737416572945) (lf 4353927054535982596134) (lf 125356405981236)) (node (lf 10182981046450943836164) (lf 1423205656265465884) (lf 811059) (lf 15302516836)) (node (lf 53330676293663) (lf 5436416009) (lf 3244349) (lf 53330676293663)) (node (lf 100617059377319) (lf 122060220711062) (lf 1015815) (lf 100617059377319))) (node (node (lf 11342520453) (lf 3557187619) (lf 7047274537) (lf 12214829110)) (node (lf 14429708439) (lf 106115691372703) (lf 69826908110942) (lf 123159664394326)) (node (lf 12953329809) (lf 5436448837) (lf 3293515) (lf 12953329809)) (node (lf 468396903785332744) (lf 68725987057741) (lf 123155772080156) (lf 468396903785332744))) (node (node (lf 1695889) (lf 1499191) (lf 128108541313192) (lf 1695811)) (node (lf 86871888846994) (lf 1153027620231119008) (lf 3178761) (lf 15436071014)) (node (lf 55528894308389) (lf 663631) (lf 3285391) (lf 55528894308389)) (node (lf 11745468587) (lf 123160269275294) (lf 117659019165736) (lf 11745468587)))) (node (node (node (lf 873787397950718084) (lf 7449600047) (lf 1876069) (lf 1409148)) (node (lf 1543675923) (lf 12953526453) (lf 69826438291503) (lf 13422461000)) (node (lf 6375596055) (lf 1630279) (lf 3178789) (lf 6375596055)) (node (lf 125905692565637) (lf 6107586579) (lf 1695879) (lf 125905692565637))) (node (node (lf 581639) (lf 11215908654132681310224) (lf 130857454854310) (lf 12080627764)) (node (lf 10537312389) (lf 69823350956087) (lf 974935) (lf 1695856)) (node (lf 10625756950164884652048) (lf 128106595147913) (lf 3277119) (lf 10625756950164884652048)) (node (lf 127005338427555) (lf 6510256201) (lf 92369446043676) (lf 127005338427555))) (node (node (lf 13490069641) (lf 1482805) (lf 62129454227497) (lf 109964048269376)) (node (lf 10805764233) (lf 1581121) (lf 2105536) (lf 14362329174)) (node (lf 1335331) (lf 7315628109) (lf 3260753) (lf 1335331)) (node (lf 92919941079177) (lf 68725718491165) (lf 10469998620) (lf 92919941079177))) (node (node (lf 927837191354318982) (lf 531458844581576726) (lf 1941613) (lf 1597524)) (node (lf 88521223397525) (lf 1597507) (lf 3244301) (lf 88521223397525)) (node (lf 10773348921001831055364) (lf 1712335) (lf 10469212167) (lf 10773348921001831055364)) (node (lf 130304007577771) (lf 436900847076114464) (lf 11275206696) (lf 130304007577771))))))
set_option maxRecDepth 524288 in
private def p2480078 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1462085c7f902160f920ffc81d0419042e085860704aa201c308860d0e51042e3d7810b049a07fc1e5824905d609143f382550772202440b87090b2e160403f45978baa0fe41fa85bf0372175406b8767075d07fe1e5810b049207fc175c6bf0c9217cc12a84cd090e1adc17583b90d5d0bae1c08383075e032414081a503561e6435d41ff8216091412682eb0fda0f2c0ff85970e5107fe03f87c701e61a4c15581fb03fe133424384078ef61a2a175c7ed05de0bac1a3874707060dfc20743478086010439a410b82161c0c3f683cb05e60be4151840708020d1c3f3c5210b890d1e1dc881504aa202440b825507f20f2c26884cd0566121c0dc87e70baa0d1c2ec48178e121782404c7090bb90d1e3b383af0192038c1408347035611ac2ed4767863e0c9c2ed873f8356126421d47038fda042c381840705e60a8c20083cb07721d9c39483810d7e19242f986af04aa133424386b7075e038c06e873e8ecf0c2418586830686038c1d7473f8ece1cfc064846b050206ac35d410b8fda097c404810b102e0054021800d0082031c0744817902a1d1a290c2b309a1042e1f0810b0b2e167c1a943b58afa1482176c3270769042e40487ed07961d1c324825505da1334055810b08fe205c1334815869e0f9a176c2b907060dfc324840f04aa09fc17680c901d520263f6839500be20221f2c3e510311dbe0d281ab0f32186a1f2c7f90fda2054411876f048a20343f083e5078216a403f87c781e60aac0fc81fd0f8e04323b7c8210ff21fb440a88230edd0b2e119823b059614fe29f80728a0f15dc2834825875210e2411c8150fda093440fc4dd05f1205640f881510430f042d4481f87ca1fb4126805f00ce026c1b183e290230f9440688110206051403f81f70555207623f84cc903705b438847af89761eba40cc3c10c2d1dbe3f083e5102202e408380bf0ede007a408c81106da0f8a40bc16d0421205640687469027095438f46d787820ee436b4811901a0f941f1836f021a203e3b4820c901b0d3c1f1480b84aa09f2404c09b06de019c1f348078e121702402c1770ef9200e2f0880185661ffe05987128ffb095438d47fb8cc219741a947f98796134415985c70fe61fde330865d0e511fd606983b08fe70f0433347f18b8e1c2615987088857064c21547ef879613423afc28b051203543af47ed829e056c1f247eb8062031a3d2c4bb0f491fa6193843d076a124c39642d585ae0b5403f47e78bda1ca42df451586120c2c1a0424f849e14523f2c0d901dd1f8e02e809a8fc30d441f147df871612c23eec0c907d20ec23edc18303f208223ecc1f902d51f5e07a810e8fab019c0a681148a8b15e42a244fb8af213ea3a1c2970e851f4e1ec84d08fa30a7413a47cf855e19c229ec55906990b3600584e50afa14f416647cd84aa0a023e5c6e90f930f0436a4745851a0a2c11487448f8f02fc05c801e8f8b01841a247c382ee1c423e0c24d048a01fa298c23f0a6201ca281c50300e51efe20984348f7b01b410747bb80e6156c2bd85008f7304ec17447b7831218823dac19d04e51ece1b5842e8f63036c14647af898219622a9c55306991eb606c83b28f570c3c22e84268f53036414547a785720a223d2c4bd0ded1e8e06c829b05151e8603681148f3f0ae411782f28aab037c0f444ed869a13b42aa479d80da08423cdc0d905191e66193846b08851c7e264871e8f2f00ec01e82808f2b113c0d581d482530aac09480f688b306ac22c81d68f27029407b4791853e09b23c7c073059a14fe28385770a7d1e3624384ce8f17025c03f4783833e062c00f41b98bae1e0c3c285d50bba0c9c22385d10b0211942df8443037201841a3839500fe0fd41d6478981aa01fa3c3c2bf05c51e0e3c185da8f0b0ee42e9478388a217723c0c2af09a1153e1e185cc89c7138c2a7834c8eff03643a8477d8826108a24dc4c7057e126422a849a8ef70c242174779810a020c173477782560fda3bac4b509b51dce0a781510ccd1da60fb87688ee31264255476f83f20aaa3b6c55106991dae0c7826c8ed303cc03f476782a203a23a3c2d10e8d1d96121807e87270e4c208476383de059c0f84761859e0a2a3afc1b700fd1d7615782e88eb707e41054759855e187a3abc7110bcd1d560c482728ea706241364751864e0eca3a7c1b305191d36209844b08491d2e00f874986120c2c1a2474785a601fa3a1c1b70e85088e1118745824a01fa3a1c2d5050d1d0612381b703dd1cfe1bf8381068d1456123807e89e30614136436189e2145218ec347068a0d8418e473d817609ba39dc61d049219b2296c57d0a591ce60c786188cff19fc00f47378b461ab403f452f8aee14ba39ac15b01dd1cce09580f68e6301cc1a685030afa1542397c49909591cb61f484d68e5706ac21b472987c20d4a393c19704d91c961ee84d08e47132421b84b705011c861e584cc8a17153427ac07309ea142a38fc1ab04f91c76264849a8e3705dc1314719818209ba38bc06704211c56005807309ca15f428144e9801613a4273471384aa0992388c25504cd1c3e005834d09ce1c362bc85528e170a8c17e470981660992383c073048214c6280857b0a611c16152820c8e07055417c449b835610dc25b827c835f06bc24d84368e031c041dd83c50d411c0636b83bd0d451bfe36483bb0d95) (q (ReplayFast.packedGroup 6 0x4e00983528037006c1a9401f8d26007a2bcc687003d15de34b801e8aeb191400f45718cba007a2b7c629003d15b6347801e8ad3172c00f455f8d16007a2acc69b003d155e2f6801e8a97183400f45498cea007a2a1c67b003d0c2e185801e86130c2400f45358a8614d2295c5430a55145e2a1851689fb150c27e434d8ad20d32039c56900e5002e2b4800a8a7f15a42a544eb8aee13aa293c5770abd14162bc85048a4715e429345158af2148a288c5790a2114362bc850c8a1315e42a445018afa1402283c57d0ed907262be81c889e715ec279441d8ae21072282c56f083914062b6841c869b155c1a640738a1201ca279c50100e513be2828072801713bc00544eb89d6002a273c46b0fd10b2e11c82ca89c30a6c3af44a186fa128218ec749063906be26481ae885711b421544a588961df2251c2970e8106c601e81b0819b00ec066441d860e10721f9c37b07e50c5e1808316862b0c0418a405180720142192c03f06490c8e01f832287230ddc1c840cf8076033a18dc3090635018e0208062872f0dfc1cb439986fe0e620e5c0450395071e02281c6838b01140e241cd808a0732203c6d70dfd0fde1c183f688070e14251439d870a1292195c30b06550ca61858328820f041c3c9439b87061dda101c49901c7104c21b406981c601a43f885d083730c9c21e406989c2156407184e10212101c20180690fe217120d1c3270f8901a61dc83c107860954384857f0b92173c2e685d70baa06e42ee81a309e616fc2cb8069016a02bc1d184cd09a2122c241848704c20e6c2ec82c509ce06940d587990bb501a612a87090346172c388826502da080c266847f0422082c0fb807f00d20d4a101c2550b9e17242bf83cf07b6132c1ce82c50f7a0e1c28384970932080a283c4d707d210221cec25509b21c7c24b8203873a1c3410144f384aa0a8c17982b90e8e09f413f805d034a03240f4851d01cd139e14081d503ae033c042851309cb141c0394407896a130438485c48807038c201439b84fa1c7c0d3839a8807200c32c43e584b2095c0ba84e88427136425682330425080e1e78202873b15bc273826702ea05bc0bb800b083a0d461ce84b88427135c2568121047614fc16441c989ca002a02ac05503d1038e08480e306fe0e0c20481c884070f6c1a641c987821aca071c4e10ab2038a098c49909b1038e270810902620be417982a301c61ca20d1c2c704fe047c26d40e384be080c2798013003a19142f68213080e1c44055810f01e601fc0fb820b03460f0c1dc86750d0607243a8846b01c61d220e4c1c9094608b217fc1f507c9084e03387d50a3a0842101c3c307721dcc10186450c8e19342ba811501ca03741d883530f8e1d44201836908ea0d22101c3c308fe1ebc12a878306a20bfc2ca86790d261a6c2f686750922119426683cf07b60e8c388816d0ed2080c15580f300fe084c38282c70f7a0e1c204851507d211ac26b84990d1d1f8e23084650dd91dce3b98365072a19d41a947bd895612c424b823b0e611e0e2ba87ed0a3a04523b9c0670faa039404d475787a61332394c4e10262207a382c27d09b20694249822c880f05b42034131821204c42704533899a0e9421341318e8e019c3ea8131022202ac05c870508fe1ca403381310eae019c098816d0a66099c3228655096e1e0c23284230ca11d5e0b687568e531f8c0c983650921138627087f28447025c11144e18ee6138404b87290b2619840a1807f05b21dee110828901c20a3a270c4e10fe5147e1e984d089c319842c98773021219742ba81110cda0d4c07a822f0552137c1e086670726197c2318411070e0d9425887bd090e1dea0bfc00b02fe13842bd851e8ee7201c3f985930cc219743b9814d02860f4c03f81f706a601b40ff48078fe6164c330865d02120f0433384f306a60d9426f84108ff3108c25b82668fe7171c3f8c2b30e491ca632082550fe2190432e86610aea1ca4330865d0212045408880ab0552137c1a987f30e2205b4107836508211fde06481a5050113ce2798575101e0442279c0670faa083405c80bf09e51fb62ba876982221da410447c7891e0d4a2bac06d06a515461f484da89430d3425085510afa15d2394c3c10ee514ce03387d502621476055881a826304441528208821714cc2bb851c82130f2c08581090c1204c429085c082631844306872909ba0b3c3f6829905ed0426085810902621fdc1268245102a097c3f682990f8e0b3c03f80d505320a2a1b7c36d06de08323fbc7ed0ab11f1e00a8043001a010406380e6826304241e585210b8d042608581090f8e04c41c0838307721abc3f0c0d9075d04c614c81550fc2091412682cf05ee1004098807f0fcf010c022828682630354098810701d51f860aa8559859e1562203c177080d1f1e3fb81088ef71e0c334470380c203c2084c10b0fe604244108245049a203403f814505aa1f843e341098fe6042c084804500860b3c14741098fe60424085457382ee1bb2084c2cf0212156614c82f289e707e400f439b801613cc2a185590ae60d3420e839b0971042e381810b07961f9c32486450e51042e381810b078609543bd87090b991dee1e1869d0cea1ca23b3c3f107de1cc239ac3c30cbd1c0e08586a28213054c084881085d70bac03946a387860f0435143e5834e0592175c5010af6) (ReplayFast.packedGroup 6 0x9142f485898b12230a466c2450bd217fc465c2af0f191d9600b87db04961d92464c20d041211fc0b684228ae717fc2b9863a8bfb17ec2ff887f0bf9231e45e866c918b18ec3888654918319ec46048c3855e133a460c6710f6618fa45fc5fb0c0217fc44085fc917b22f433548558df618ec42a866c917b1894402866890ab1bcc42a8654917717fc301867b0bf922ce0c588b3041d22e631d82390bc922de15782e2916b01b400e48b3891e0072458c63b0cf618e2457c6370ca21bac42a86688893112445786eb08aa1bb2457c44f08be1bca224c5fb0bfe11242fe4091890e109a037c10f0226024403748ad8162165a455c53905691e7e24c867b0f3e12b2451c26d04de0314451860691530b4415548a780d2192a452c3c10c95228e05e81890ae922860fb82088faf02ec0a887d6913f1bc415f8650913b05d40b784e885d70bac09f489b8312066c2bb48998eea1c7a420c1830fb120fe12a84c903560a0210ec03d043911061c083850881084e3af82128ecf08f4420421d8a760872186c301061918a61be883e86ef0ddc31441a9807a06a21bdc37b0ecd201622a88048e8b223c3a2487188da21c242dc46b10b50156125805480b711c402d4379807e0de2195c04706550ca60238328912f0454087806b01ea155a341c6c70026225a226c413089a1a0a138c0c3032a09c244bc6c7003a006c2ab4895859e0a2202ac19100a9224e2368442912306dc16c8288862303d4089430d861a0c44387412d851a04b414448858bb20314442488f80860114146488d817a09c2445c19103e1130e26182c1093e136202dc05b111306640f84887830a06542ab48858ab202f42ec488385e608b442e4881890e21fe2098449084521f624384cc90f7130c1014879890e1d5a43bc1c10519018e03180ee90eb03ac01680ee812b07ac04a81ec90e70acc156866e90e306640c3830b088515f62e8857c8f670abc3c5c23905c5048e091878a86e30dc43d9418d831a09b2437c29f0e7921b624284ce90d706940f44437893210da434c48709a5219e1e884d0909b0acc1348263015a02c412b84d109d2133c1e883df109914861ec8520864b0ce41de832490cb12dc38d485f82e605ec2cb885e90c702b4132486182e613a242fc265015a072242ec153028a01fa42dc799045606e2385c14f0e15216612a82628bdb08f424585ec835306a40d3871490af121c25648558356214e15f84c71015214612a82e304fa0744131484f827a1cc2402c487100921362428552909705dc213484988be05dc0ea4847815609a2422c2c105861cc2421c483099d21062f684ce907f127424b873087cb09a41f282648ee300b401881ec88a70e2c22987708f7f112426184990f7d080e2248202907b07041474321864210ea3a0c4810e8120ee06483ae8c530e3c314469782ee1a5a233c38b08ce12ba41cc2bf0cf520de0cb87d089d70a0413e84eb023a144c067483581de03b40a680c69067131c12a82bf04fd1e2614c82d505120a2c0e187889063096c12e81c8905f0afc26384da845708ac0e2482d879e1342322c5c10c8a1522411c5db018a208a415c5c5018a15d2414c0bd04e5209e03780bd0229208e2ed80bd0ad11c5e12687169043031405e856c89430864250481f882a108240ec1d5034a0a2240dc4e90a6e0ad240cc4150dfe125c11981f308f908c611882c105c5205e0e0843e902b08bc2564811892e1362407c5d7017a03142bc480d87b6202624584cc900f1e5c2c64171882e05c2401c46b08511fe635a86890b561cc23f9c2b905c900de03580368fdb076c0b081d88fd309b40ce861e8f7706c40ec421d895a12c410e87bb07211f1e361801d0026006c2bb450b8d5a142a3e2c6bf003a004c00d801e8f7b13043114793847218223c1c2c7058a140a3bec1770ff105c60b884228eef0a44136402583aa00940ec4773852209ba29dc37706fa12ba005c00b0a751db615c867a8d1711ac34547698232046c26d475f86fa0dec26b47298be61ca23a4c19b04e91d0624485528e53004c00e801b0a95148e29181b08e1b126426184d68e0b120420a84228dff125c24084ac8a17004c28546d7888a1aea2bec0130af91a6e16082c309dd1a5e209844f08451976317865c8d2708a40e3468f833a09b2343c43d0d0e110a345c3270f3210f4343c22b07391a0e18784248cff0e1c206467b898604c233cc4c90356113c20984388ceb0e1c258465d803a006c009856e8c8b02f4137462987121cc2306c3e9063e0eba2bec01d0036157a285c01d0af910b62b383f286f30de4285832486d310b42148369063517b611a84830e61173e26d82e505c6134408d83c707e6022427a856a836707e40c181b302d51736167829905e61f0406a828a8b97092415182f28b471acc1dd86ae8b2f095c12c84e88b2b03cc16d82aa848b091412685808b1317ec24385fe8b031d1c03f80f3055515fe12a827e8afb006c2b6457b83ee07e41a9807e803f16d400f45798b5215e22bbc5b90aed15d62c785748ae3164c2b8456f8b1615ba2b6c5a30cfd15a62d8856c8abf16042b445598b5a157a2abc5bd0ab1152e2c285568a9316242a545438b361522185c04706150cae1c0832a86530e0419443538b3e150a192c37906490c8e1bc8322864b0c0c192432386060c8a00ec01d06a5))) (q (q (ReplayFast.packedGroup 6 0x7e445a801d0c7608b60c48209041e0db419f8097096503761b980dd0312039614a826c81bb002c0fc8373002e22d400e85950806039406e845f05720aac45987650a66148c11683cb06da0d9c1b1820f02ce0a3c463847501b20cac1a087810ab9148e00b81f9116a22cc00583730b2a1d9422480dd0a6608bc29185728a6717ec46685e48a4705b4107847f0f56148c26784ad055e126431f422d845e22fc2c088c7045a0abc15c8017024614ca116c22d0c6d048e3bd81228b03231c31d82af0eba04cc299c847022908b6440863881bb005c0fc88b5003a0dcc2ca845f0572100c104836f02ce0a24147822d00fe03743ea445f916a07e41b985950eca007400580171166100c072845f03120824107822f06da160417381330967030408a445f8a6622fc259847f041a08bc22f85818cd619c433d866c88bf117c45b45338ae622ec2c487aa896722fc259845f0dda1bcc34b863a81cb0b3c07244b38cd623043364373803a002c00b81f9116a22cc1b982450fb60834104836f08fe05b40c4840301ca1d1c0a98115015612cc32a87790ca112ce2fe84b30e2218da259c7c30c7621fc31c40e583f222d400b82450412059c00e820d06ca0dbc441822d0b02217404d80e502290dce00e801703f222d41b985330fba088c31381830eca083c07984b28c4f14cc1b986268fbb1f6c313453386e607e445a82ab01e61d942f485e70c060afc45d437383f2073c1b985330ff205ac0c488548a670dcc00581f9116a22cc104816d031219b4299863a86e70dcc3ee47f98442072a3eec01703f222d445987dd0f56148c3fc81770c4620e431f47f9915e1bc23eec1f9116a22cc00587f9041a11fc45e823911861f723fcc1f9116a22cc005822f0fba1fe433488050cd51fe600588b503f222cc11785330fbb18dc31c87950c451eae0b68209048a19a40bb86248ef322043294721818209d2313c2b91175162629187b30cf618fa291c6eb02ee18e222fc2df11821ecc31c443f87821ba2141c45f02f20c4c048427b850612d413d408183fe210445a81f901020cfc00e8365040b062400581ff047207e445a88b311a20f2c102433f841205ac1108252840b002c23c848704720cf40ff81890c62137c17387570266104431a408183f222d40058479090e08e419e833b00ea00741ce835506da0d94040820902da059c0c4843f088a148c19f82e70266026a040c081040a025c0b58115034a162406086228b13162406086308b13162426386268b130cd4243845f0506189c2c483010841189e060863e8b1300ec11c84d90b1218a41e784cc8b13045c1734479867a07e445a88b30c6e0dce0c480c104e50cf619d81ff001607e445a88b306e611e40b681770cd20abc44f833c88f307e445a88b300160cec23c8533855e216432a88cb0ca111e60fc88b5116607fc33483730cda002c19d86410cc6117c24385330e210e4e084866286e707fc42081f9116a22cc00585e91082162219ec209045e0b8a19dc8410016005c0fc88b51166189c1c988cf072607e4313822f116a22cc0e0816b02da07fc005833b0dda1b3433486f1055e1194267848309161ecc174823103b613441618083079e1fe219dc39303f207040b588b5116605b40ff800b06761b4433682af0fc621941348425074a134219dc00b03f222d40e0816b0c4e081423c8487003a087440b844506760cf439083728c5b0abc28f439388f207e445a88b3038205ac0c481ff001618dc31d8631090e137c2668757003a0f2c31a8151072511e60fc8627116a22cc4208479043a205a2aec6370aba18ea313c62703f2165400b862d05b2053403f462d838220f407082888c4f07e4313836f0039189e45a8111022a0a9c0e0883d01ba0a220ffc017029e17340fc88b5002e002c4208245041206240a782df03fe17d403485e483ff1de40ff81f9116a005c459800b048a08240c4814f02da083423f82df01f21eac313862d0c6e18c422f84cd099e0f3c1ed82b50a721c1427647ab802e1c44453477983fe005c0fc8245116a08240c4816d118907fe0fc88b5002e002c122814f015604541e581fe8a47148c318455d8c62121c291c7ab0c5512ce1b68110866b12dc259827c844b1f7426d421d844a0e72005c6f903f222d4459815f00160cd43ed820d041211fc0b681890b6e1b0431e86ef0dfa180422d84bb0472076c0ea887f109612c4256821d010e127415f85230d350cd636983350df90d5e0e4855d07210cd6005822f066a059c1ab82b9057e195c147853b81b20ff61dc86dc86af0d5c232822f066a05b4005818903b600e429d81d50976057c173877907fa127424c86950c7a21240d887110afe02d4057811703512126294876900e50ff625d84d886af08bc19a81830c010cd600581f9116a22cc107847f0dde1bf425d83350c021d9442080f30dea0aac24c82b909b10cd625d845b0d2a1b042db84b1095a127424c86f502d606940e081d9004a195c04382bf04fa0a0c1738831022e140a005c66f002e07e445a88b302be03e416f82450fb608240c4820902da083423f86d30b6e1a5431e86ef0c021184464884b096e21941898267056e02bc005421d89b608e4173884903b612c40458769066a0d5c1fe821c91a3234445b887d0f6618da45bc8b70c752346334887d0cd921060da8840919f) (ReplayFast.packedGroup 6 0xdbc018811483c71d6430441cb90e6177c15785c6827b1f3c37e407d805e0dc418d407b810e12ba007c00f0d8501de0a785ca801f1b1c03d866106fe0e0c03e84dd02b6003c31786ad02121022007c07b0cc2003c08286bf00fa137403d8661001e167c35b848700ee18bc26782b30c22174412481550a450276124806880ef1adc03d8661001e0a7435f848700fa137426686ad07960f742e8815500ee09d405e80c509e20d4a03bc00f00ee0d3c0c2818f032a209c1a9407d80f61984007813d0c5e0a7435686bf039601f435988790d6e065c0c6809d106d01f609e862f00f619840e5800f053a055403e82fc83971ab409e862f0ba20f7403d8661001e0a7435f84cd090e184434786b6827b04f425d807b0cc2003c35f81cb096e095432482cf051206940dd86bb08a210da0e5c6ad0e12174403d8661001e1844124870a827b01ec33082a3001d041614e872680fb0924308407b80fa04f41a7849105be0abc158862f0c221744007818f0b3e01ec03b882904e603142bd8341020a083a09ec2df001e167c03d807700fa0abc158862f0c2217440cb87b50ed602f4062857b06a60d04082816b03c6082203ec00f00fa1844150876a801f003c2f9409d911a07fa03ec62f0d8e027415f82c3058219240e586bb11861b1c35f848b090601f435f86770b3a0dd438682e909a20f1c2f6407d85be19dc2ce8375026601f4359813d0e620f34268409d8c5e1b1c35f800f0be619ec35d81cb0c92131c267880b090e069404e86b683971afc00785f3070206ec449878d0d6d0276236844080fb0dfc1c184df0fde1032038c1610e2901be24584d2801f1afc361806f0c9202743308239001e18bc1578204801f184403b81cf00fa0274129866100de003c03886c300f60d3c25981cb056215f43b082dd0555072e35f809d03961982102c7870d8d0276308809d0c5e003c259809d0f2218ba04ec06f0c92095435f84c100e211940e7838100fa0e0c1c285330502202c36380c905720edc15586af02d2111435d84990e1a0ea421d406f8d860d3c04e857d00de082c317409d813a1984167800f00e2167c03d8077055601bc31786110af601ac102815508bd081603886c304260442037c09d00de198204ec09d0d7e072e11c82df0d8619dc2ce837506fe0e0c36384df099e122c24182e305d208c426882c302660f2c20686b3079a213a04ec6c3069e0ac4157857d0ae618ba037c00f0c2212cc3bb400f80de0d3c3618205001e01c41578661056615f43568109029e043a037c6c3069e081400782b3017215f2007c62f0176003c31787650d6e1afc43e86c2801f18bc10286c30d7e0274007807108ca19dc2ce8375069e0f2c26580bb039615f403787b50d6e05c435683cf07b60a0c27485530742207a0e5c1cb0d85081636186bf069e0b2424386b70c2213441a6862f0f6a02f410286ac869b1b0c35f82c9091613441b9809d0cee167444e834c86e71afc36188430cee0dd42d18552869b01c4131826904aa02ac32480d101510b2626786c284a3122c1ef84d280e301ec03880f7014a094431782c90eca1ada164c6c300e20944317807b01ee0d3c2be82c9056221bc33042c98d7e1e343614251869e15f4361820b85661b0c26881cb87ba1ab2038c2510c5e03d410586110d8e053c16f82510c5e1b0c2cf8071045e148a038c6c3029e094431780710c92095435f80f508ca072c26684b107961a5c1b986bf08ca19dc2ce838106ea0e0c0af8533050200940ec827d0192021c1db834c8397094431780710c9209541b986c30d7e03d423281cf0cee167c2ce838106ea01f403d8077070611fc24386b70c4e0b242bd835302be05ac29981cb050200940ec827d1006032434e83b7009e0d36357878301960722164c14f05be1b0c03580bf022a084e08486ac80e3094431780f504160b3c038420b8d861afc0e7859f00fa01ec03b866104a6230c23f84870d6e1844313820a80e31b1c361827706e61afc07a84650cee16741ba82df029e0a6417b82f309ba08bc1fc828b01b21abc3bc86bb093219ec3868213095e04841f7848b09060d3427185410ab60b24038821b06420e423bcc6bf08ca0a240d281c103b20d4c02480bf01e10dce25d86c684a303040e7807d00ee0a9c3bc814f053e0bcc13a837304a11de635f86610472030435f846504e615cc0b686490a6607523b2c7b50c211d862cf807b00ee0d3c2bd806b018a08443da84908ebb0a640a782f28ddb22b413446d7815e099234bc35300d602fc08a41c5818609d20b2c41702c905a60b481c48ceb03441464627833e062c1a9420b84160844035857a8bfb014427d84ee8b470f3c35645958b2e098a2c4c29504dd16060d5827a86e707ec0c4819b06e60aaa2b9c2950e3115760c787d08a670e041c281a503561b5a291c0690d5912ce0c4819b06a511d614c80d90ec1117e1c083830fc2168a201c17703ad0dce07a8352868301f403d82ab05ba0a4c3b5433d853a09b2116c09f050108161ee857c83ff03141a9412d825a224403f408181ba0cf40ff8841003a07e445a88b3010208b4102433f8fc617fa102c63708c21792040c0dd03fe210400e88b503f20cfc11680dd067a0cec0ff884103f222d4459800b0c4618dc2f286250c7e121c15f88b90102083c33a8204867f037419e81ff1082)) (q (ReplayFast.packedGroup 6 0x13c439e82710ae10a3e150871881c30a8439340a98486228203cc0790cce17e400c864f0d961b9c14786350b3e175c060861704de0204139819b0af203d405480e1021a043c03683e280a70afc22b811300a50896112857e87ab0afc26883fb105d0ec618c8430870718a426c437d81861d221b9c1890abd0a3e15f828e80f301e40de43458356115c21d872306770c7c41d40e38356038a18ec1890eb50c4e1dd86c880f3101c03c84a086170c7c21c4179863a00d41a240db82f2036a03cc3a706160afc1e0807909b60fa402c844080f301e4367427b804a014202cc32705da032413d81a509b2124c222403780b200da185c0191149067e05c819e85b308dc09c82e6851f0abc428422b817e02e42a54205817e0e0a0cfc0d30965050e1af84268277110c21e81670455022e04582ea822706ac22b88990b020cd44124053857e06ac38f88990b021c7412d825d023e127c067850f0a26014c0e440ed833609ca06dc313084901e622b82bf03561c7c2c0871d066a10e412e877500760df424f830307da033c28785131062014e27282370049006600c86d5003210fa01bc319033e00da00cc0190536014c020805d00f206ec00740798032014c03080da80a7006414d807901da101c14d80d901261eb43a7805281db02ec06880ec80f3044c31a8667003201e42eb82ad05361b2c20386a301b2018407781330d3901e600c8079080d044e089866f0c4a04ec14785c68277006403c813a8227101c00c80790c1a150203cc29b012602e403c40db86521eb438040798536036404987ad0e9e02fc18540198032198400c86670c6a1b9c36582af0e4a175c30b80810d5e044a029c0c3061500660de84a100a6006403c829501760304061814301b6101a0a1c5db0d9e0f5437a40db81b20ecc43b830a80f3014c03c80db017e02e40a186310ade02041d84143828612d40408612828702e431686770016187a091c3c10d9d014e250858900a601e603c83c10c6101e61e086ab0b4219f42be40538776014c03c40db8d26174a03cc3c10ba5014e00c80790c7218cc06c80db0c7a014c28f863080a70814265833b0ade00340294079803201e434b86c880f3036406d8079040a0b64091862d09a20f2c309833b0faa15b439b806b02860452091c2050b72187c19d812285b3081426582af067616e4091c57700a701ac029807f01e6174203cc0d900f2186a00cc0190cce048c2fc82d90c6a0a5432442d98b4e1a1435884330afa175c35780dd0c2d048e2fc81230b1218d2091c5a70d0a1ac42be85d70c2e1b9c089c5a9055e230c268847f07960dcc0368113022a0aa4153812304190a362ad857a837b0f04331413b8776199200cc4330276101c06c83b3111e189c146828b0652006400881bd02ce0b6c03f83ef04da20d2049c0d901da03ac049825282770f0409d8662851f072c3e9413b87820a5431883c10bea0f04147843305b202ac248813b0ba5124621982d909c504ee09d82e504d2115c13284b704b21d7c3dc823703a210e401f8303113a1a6a16cc4b501ba184a147c28f01b2101a147c3c10a420f0420384330c2601e606e86b305b201e414742d985b2011c1d943b18c7a132c28f41c78772199203cc1c700f20fdc1d842d985b60b6403f83ef09211ace19487ac8d5f02fc05c85788d5b06140ca856c8d3b0b9415c87a2829b01740a680e68d2f18cc31686dc8d27170c31685de8cef12fc05f862d0add0f5615883d509a10dd63f38375050d198614a85890c9302ec06185790ea6185a1fdc3fb05c918be14a85890176030c2b687530c25189e14686930515184617182e5046e0baa306c3c10a43174c29086d28be70ee433145d1828604322bec2ad0ab615ec118857c8b9b020c17543ef80820fba2d1c0bb018615c22cfc2b10e49167605f856e83df0a6c0dd806108de07bc11787a705c515f62be82e905ca08dc34d457d826a04e4277457b913a148a2adc25910c5150631e85c30a670f6415884d08a471bb413144e3855a174a270c06b0ad9132e3ac8604838703cc447807f054e070c14444bf817202fc2bb44b5817202fc2b6420583860b6414740db81b608140544437886e1e92259c0f5015112861e085f480a702fc0298491829a03a2220c3c50d3d10de21b84bb097e1b7c23a87ae886f12ec37d8437057212ec25f86df0f5e03642208603053606ec1464441897619c409e878a886f12ec25f86df0f5e036422084370c05110614d81bb050d10de25d86710d8a1a642dd84b5027a1bf421b86d504ca02bc44e844088f3055c0a3807e806f02fc01b444189a20f3c220445f857608d417140138026006c00e85588883210c4068552886f0abc25a826287df017c03f43b78472119a1cdc05710ea03b4111803103d10e1623d84a0870702e42b843818cc60abc369437f819218321bac1b700fd0dce00d8013003a15e21b8c01b003a004c2b4436f88fe10a2096c23905d1003e007812c8103003c04040dd801e0372091c00f02450d4e00784788677003c19d424f801e093a005c00f00150d3e007885c869b003c3c44013801e004a00dc00f00350d0600787c0848b003c122401d801e007216ec00f0b990b5600782d48447003c11142c9801e1382129c00f0e89084e007874680ff003c03f420b8dea0abc335420587360ec20ffc06d0412) (ReplayFast.packedGroup 6 0x7e00f86c10d2a16dc045865710660b94389859d10b1022e00f81310dea07bc1a94053800a002437c801f0cf61bd430f818f0542210413a80c3017615da00fc2b9057e195c3d183fc8013002400f863b055e1af42d98005039e014c004800501160ee436d408b85720afc3d1865480a7136429983f900a60b8c10c85ce80a7136c26c82e305ca0fc418d401f8362002600f82af00720b0c15f801f055e001400488c300a611fc24386070ca6227c0c9805988da10a2004c2af05860ae4004805389a20f3c421880d0a660fe424c84510a961d7c38685070ac60ee41f9401f800a007c029403980721362029c5330b3e014c2e1860502a20204135405389b200e40e782a10a4500e634e84ce803f001415f859f0a66007c0e7829b0072170c3028151036609aa01cc57b04d9007e31182a10ac100261dc829b0f460a240dd86d8800b001400486010a6616dc36086950afa177c0a8861f001612fc0294009800a002435e86910bfe16cc2be85dd0a6605442ee82af09a218741e58081032a02fc05c801e801300243d985830bd617c415784d1101a0f3c17182e50ed21d9a004c0090be217ac2c182c3055e00e4267882d0bd900e600482af0bc60ba42cf84d1026616fc1e580810e5201b41158114801308e416182c1057e0abc29983f908ca133c3af848309160ba42cf84d100720f3c0ec803d011612bc24c84d50d5a1494294850706c214fc181830500120c04321868d019a0c941d586730efe1a02029c7c707c21e82002c0050c021be431e80530dea0b7c26f82030c7a119411c82e70d8214cc1fc84d909b61da424e83e905d6177c01c80c103b605b413a82950cae01641a9c3c30d4d016602c83fc85d70fa409980f90816103c1b183e684070ae415f8657052a14ec1454005800a18ec0d8c59f0bba080c299419581021a8a08dc11b09b5001629980050bca167c0ca400580a60b7c26f853307f208e4175841f08ca1d7c2cf800509b2136c173849d07d204cc3b480390a42076c0b681b10c7218142e1835304d506c623f862d100609cc060854e800b167c20f83f9057e00140d886390c0a170c1a9815104d7156c224856e83631abc1358606800b0b0c16082bf101a167c11c82e909a2210c1e7803903b2076c3f681b10a4a0ed42838005030100e601c85cc85d708e402982df09be14cc3f1875f0b3e203424d82eb0c6e170c24386ff02a2143c2a8852085d720342cf82390fc61d7c16f84df0a660bac26d82e707d204cc29084870d25148626684b1079619fa175c23905d61bfc28742eb913e0a54136816d05d5143e16082bf0472121c266867702e212c41e7853d0a5606c40ec8039010e192224dc4cf0f0e134417484870ca20f2c09986370dd6176430c82950182070a101c50f0c39014e10180530c021be431e849b0cae0a543f4405384060b7c26f85210bfe16cc35e86910c76014c30886548a4314842b988390bcd15ce299849b0c46181c2cf826b84d61a3a290c5210bca0a5434785e28a43126429983f908aa08e4322875f0cf61c34261859f095e0b0c1f4838701160ba435785c302a21034224c3e10cb90b861ed85208407080c17086010b4e1be2170c433089215cc17085ff0b661af434880530ca90b8624c878d0b560b8426c45ab890e1cba2b9c5fb0b561a2435a80530ca1080e2b986ef0df218f414a8203034a0ee43cd86dc8ae7174421984490d2e12642b986af10ae18da357c29506e515ce170867a86e70ac42c485730e7a09b406183730b81174634b85d1099e167c24385730bb11a5e31d86118b3e15cc2ee45d18f1a18da271c48f0cb9037606e84bf02a203c402b86610aed10f617182e5047a08d421e41958b7e178c34b84e30c220652135c5c50c0e02042e8819b04d618442ba462d8bb618b430d46ad8fda1eea287c0810a1d1a8e087811501ea01ac00f469d894e0b8a34bc4e304e51a4e2ec861901022214139819b0c22156233bc301060e10822b7c081022a043c03580f50add198607a860d021d192611c86ff1089143e28782730336184400f4645807200f40ec462d81ba208c1398627833615a4308c60d06230c44036801a8c1b0f8400d45d18b8a20a441582728b4f126c32b459d822e01c208dc23105ca046c308457b8e7a06522b0c607031e1c842cf85c483871f540e1810e8ab702e42ce454b86060c1c21a41958a96063c0c281950a91152e2f1819b0312152a18dc08904321c1a017c02f063515060b6826c8a670b7c00c4523856209bc13684e300621dac27886448a431234266451f832a061400f450f817a031400f44e3818216fa250c4fd0ac1127e20a847c8923096436b43d587d6136a0a1c35d02850bae15c82e1103901c6013857f013e01c210ac0c3034209d20e2c2a109e21cf444381c50aad01e605d80c30aad01c617182e51016022410a807080331f2c1ea86670032193c03c82eb0d9510fe15086e7056210fc06085d685d71b9c2d386b10b3e175c17586350542030421fc4270c2d0bae15f8255055e15fc1758852887b04d421e42eb85c60b9413282150112045c05982ea87c70a841f1443d8a0613bc42f852287ab01e400c83c10c96198c36985330ba60f5415784318c62101c3094427831e09d2203c2a1031e1c82147c2a10e7a13c414782710abd0fee15084f10e7a15b435681c487c7)))) (q (q (q (ReplayFast.packedGroup 6 0xb740fe80f306b50d860cd836081a70b94069411b8186046a11ac23505760b9a201c34f01dd0e06064816884fb0a8c177824f00e303541434017802e01c2042c1ab04aa10dc1408813023a1e542018217010a17f20a3c2f704fa051c16e400d801a0e0207fc00d01fd0bde00682f6870b00341c2435b801a0d6a00cc00d00310ab600682ac806b003401a427d801a09f204ec00d01390d3e0068478849f0034127434d801a0d3a1a0c00d06990b76006834085ab00343a54245801a0912164c00d05b901a600680688553003416a4223801a088a120c00d0591084e006821280ff003403f410384821b4202cc00d01e6040c1a082a903fd00e602c8038827704ec01c41a3834600e2213c4330ff10bb61768038884b10cc4584419908200e21f8c871007106e60dc8038879b1a1c01c439b90b600e21a6c34d00710dce401803886e31a2c01c4347885600e2195c4e700710ca63cc8038864f1d4401c41bf837e00e20dac1b500710b961938038837706ec01c429388da00e2138c46f0071082e2358038839b10cc0e64123888a00e208bc4430071011e219832a808b10cc239404388660ca2020c43308ed005e08b82e4802b0a7c137400d8246130402380450082005c0068043002a15b41dc83c1078616942d4859b075e0fa42de84db057e164c1a3815b053e0a8c074858b0b0a02ac06387c30b5a15242da879905260dca091c58f04160b3c2de8017002a0034091420b8b1e1f9c2de8017001a005414c81238ae209842b640398d9e1bd409186e3041619ac0ad82710c7216c4084861b05ba00e432988010bb500e609186e3041619ac0ad803907360452105c61b02461b8c105815100720204330856900d604541f083708417176c37a82710c720b7c10587250d9d0ed61c7823b09610ece0a782a30e0502a60c880a88763018415181f081ff03fc15642f785fa0bdc1268212807302e405f803887570b3c3ae43a180ae22221cdc06d06e10e161a782ad03ee04041064361818609ca138c6f50de60d8433581230dc609c432986b90d1a16bc3168135856204d21bfc3cd09990966162825886c30a7c1b0436b87ba21f21b0c61b10de1d4c1b0836a84e30dfc14882cf04da1dcc14582710062028c2b4438185fa0bdc16b824e86ff1bdc33582610d9d0dce0cf803886d709d4061856886c3066c0c4856886bf047c13f435b855a04421a2c48708ba108218dc295012505962488164840b078c040820501020454087806b01ea15c2184c47107610bd6119823b09c9034e06983b284fb0bf417a81570425018e43a8062819f0a0413e811d019d04d622f825100120af409a40099086219c12887310ece0022182c48f0ff50c0e41085d285d712ec26d84d905c6133c253831a85b31254184413590ce0b8c17281350ecd0ab61a781f71151024622d8090852712640d5845505261c341bf843a8527126422a81ab0e450a2615882eb10ce0c0c267427182ce0a2200cc15908f20062120c4870d99089e0bd886084330a4c21341f5818a02f42ab41a1860a09d20b2c82d0e1d03b606280ec82370684139410b891a134a066c1f502c901be1ed806e81130ac4085402f86d600ba01cc0810ad10016130811b0bea08642e982df000a0e04218400584c21b4c08d8219000a03341fc80390976022208dc2610976033410c85d302a21684355800507f20b7c08d8613070218c406080810cc203b42b6421984c2001410c85f50d9a19f42d086ab07f618c411386d0807312ec01c421984c21b3433e85a10d56001436982d90562133c43682e50462219c24681350e6106c6115863a82170ab431e408989b20b8c172821901121da4120810b027d001606682df000a0f2c13086d3036218c41c084d083630afc130864b0da6033400283cb052a0dcc26840cd897614ca002c4bb000a0b7c0d88271019a132c15781cb02a202043e384bf0f4109c613086d3099e121c3684005800a1b32066c63d056203320e0c3bd0d91033630285c302a2020406641b1857e06c432586570c0e167c2e2815101821f5c0408270836318bc1dc82b9052a0d140d886dd052a07021a2c2950f510c6e26784d106be0f1c1c24309883210d2183c08110421ed2182c89b0c3d0c0e246884485d708dc0044035806a0c220e0c59f097614cc175826f018202ec06185c10abe07040c487d885d7186c2ed87210102030431341b185d606c41b9830483630ac40d842eb85d60c0c34787190b810c0e175859f0fd10bae17583030e321762181c303060b1c642ef430389a203940b683a10e990bae2cf81b18c3e03940d8889a84e30454035857484d70c04183868908b61092130c4bb0009096624e84d884570a840cac1950ed61cf4278854880e309840384227855a10f2112c4c90689038e26480e2834711bc0d14203886e0892089c4c5022507be006839a801f223c00741c38102225a071c44f01c506ce21b87cc83630a5439e4195854209c20b4c4370afd04e621b880a826303042ad40dd844e05a2066c55b0add022e1e1862a80ab0964132405388ca076200fc3b90c65002e25684af06b60e42004c13905d1001600486f9000a14cc16f80530c7a007c3ac81cb0016015432b83fd097e05440cf857700ae20cc06480e880ab002c25f81510b720a6c04586f50376070c007860d00aa15da045c43301b9) (ReplayFast.packedGroup 6 0x1fc223809906160d0a049c047001a01c431284370536024c03081468127011c14d87b10376010c3d640898536024a038c29b01b21d3c00685a30125006614d80d90e9e003403880190b460864304401980e20364006829b0c4a10dc3d1889105b601fc02e801880e301c40708005038901c6044829b01b21e8c16d889100fe01743a78071086e0062038c5c302620532023c00d0cca1b7c13086c880330064077403580ae222a006c00d006a079c14d81cd01be090a01ac03501b2070201ac167078200d40c1829b00e2093c006815b01e20704068818507561faa01ac00d0536056c07880310382034404d8047030601c4127816702da00d40c88559089a150c1a1839505110646006803101a209f20c1c2cf001a06dc1a781dc82cf0a6c0c184a3069e059c0c8856d01a20b3c143800d03bb07741104191832200320b3c00d0536059c3b1824f00e30b5c03841c1853607920c1c18308e21b44366800d02da026c44086d2832306443094183801a078434f8297030600c40ef80d90381060e006856d0306184a14bc29b01a20b3c143427d832615220f2c7430805077e14d8743069e039a0e6c00d0536077c02e82a9050d01d603080ee801b079400681cd00e9090e02e828883cb090c0db834f053609f4077805d03ca0a2615482f284fb090c0db834f05360354142824f05e5090e14d827d03d20174154824284f30174435424787721b42121c07505e5088614d82f284031b440dac2610df5045e0da811683ff03240d941f58bba10a430e41f38c26020418841cd848e0d3a00bc2bf002d067e26d84d904fe125c08f815d887210b207fc6231146171204dc29703762252033c2b3005b188401685e080b30ee436a402d80b210a403380ff0d060204036811101ea03cc2ab803103fe00b410881f706ca026c03f406780b2053c0e1405980b20db4341405980b20ab416f80670e2e084c0cf82ab03fa0572033c2df00ce016415582010399016602c8682839b07cc1c282df02b9016604080f500b2155a0cfc79d0d05066e39e837d0ea6155a0c7c15107e9019e04086710426019c168834d05a60b740ae82a501ea155c0ff868282bb0204338810d06b607d431f86fd02121b520a5c2210399044e0608112828f1f9406c801904a504ae0cf8556824f070c310404b8476012c0ed411382a203c2083c1a502450296052861281ef0d9c1f3407d86e601f421740ed90de15b2052c0a50cc60a7c0a340a58da6029436a80050b4219f418385d30da20ac417582c105860022052c6d5014a0fec07b80ed0bea0a6425d864b02261c7c2c086c9067609e207bc2bf0c9603b61218004814b029433183e90daa03b4347800481db198c25d84db057e0a5432540a5814a0fdc09380f6814b029407682ab03ee03dc0a5815d00fd03de14f82f681db1b54167864b098e0ae41f484db0da9029609580a5031e09ca052c107014a03b407b418f8da60cd40cd8189031e15b407a85d30bea1b5436683e90b4219f425d84db051221bc3314335860e1ed4052873282370a7c39e811b031a15b2188c4b5066903b60408821062203b219ac081021e045407a84e082870d741ac8143084212c40e8833485130ac4436828885331194368405f81b20a640ad80ef00be0aa43d44315862a09662a2840e81db03b42b6424b84b2092a00bc259002d021612c8084826b096409a416584b2059217ac25905e9117612c874080130964004428984b20a2222cc2590e1d113e12c857c88930964298430d84b20c32222c259109906a612c81a88887096434d443f84b21e0a21ec2590e6110e612c84ec88670964283443184b213d2215c2590a0501ce12c807288230964279440f84b2154a206c25909dd0b2e12c82ca881709643c74279896e09e421c4409872a0d0a0cbc1970e710b6612c85650ac61424283832305b1096612c84bb0d8909663af86c4813b0b7c04e4157898e096203ac2a302ad003614b800c803301d400c43f987f213721ccc3f907310fde1fc83f68153103c0544407881202a2202c40d0151100620580a887eb1044054415982b202a20aec15d015105260a480a88297052c054415b82b602a21cac39501510f861fa80a8867b1014054432f880202a2150c3e1015105460a880a882ab0554054411785ca045a01cc19300710a463a68459065e19e2125c177109909161f2889d016a1652121c2950d1d02a605486e883f70a7c1be41f383f60912054c6cb04c2199c37386170496175c0548635021210a40a780688153185c12585d70102090c37386e50d9602a42fc880d0976119413086670d621a1412f8291101e1ed432786e104b2121c3c684cd02e20ad41e785390a5e13b40f98497093d092e12186e70d96098433383dd09a20acc14f863484871b2c26e861704c2051c33342418496090c03f4157869e06dc2aa874281530a843338617015218d40c7833c81530a84333840701520b3c12082a102ae199a054c64f0dce02a42eb82b30ffe1b2a203c6e70542101a054c6170542199c07c8081015210c421586348863185c407855c8153185c040834d055a03d408080a90af110ae37384078c2e199c124842a85430a8431a84370a650a8637386e50c2e101c150843f0d96175c34783dd10d21b8200bc255086e2164132801704fd0d060ab8340885701a43654429848a)) (q (ReplayFast.packedGroup 6 0x1c4438682f3053e18fa043c07b095a12bc245833107221284029407b847601ea000c041004a056c22b81ab02c605a4260843b0e4604740b3803f016e106c25b80e303ae0764117823b05ea08cc023840d0a26145404380cf0002060403486c8810f130422b81ab02c610ec01f81d9046605a4391811d047610340eb80250a96038c06583a9113a135c1dc81590de1009622b81ab02c605a4260843b0e4604740b3803f016e106c2a580410cca0c8406583a909ae009416581d8804b0b2c25684af004a122c043835682cf00fc15d8239095e0764043833102ce014a0b1c2470db5037e12a82630e2605d406f4123891e1f12052c1230db9027e0528630810b05dc011808480830f0407186cd0782058c331811b016e13040d584570e460eec25b83c508760c8c2a68517019e027c0b4811d007e0f04318871102da0104368416988ae1c720b1c4570e3a06ac22b84c102c610ea0b3c4fb0819058e1e283bb0646153415e803f057610c411b83bb0356115c0b182008083115c0e78163042e08ec218854d06460cb41c5804106de12aa0b1c467095e0c8c1c7854d09fa014a0acc11b0c6104a60948046829b1a3c02340df81be13aa0a4c72d0449051e2098499098e1efc0d7809906461534284853508ba12ac256838f047d050e26182c105d504de3a98046825f11c40c983b0825304243ab842908fe0e140344017855e005a092c19d008d048e1dc86d28037054410280810542006c2b841198316011a08bc193008d03861eb880881bb0fa41c3840481b3058c0be40d181920ae42c040a78492011a04dc30104b20c5a04cc3eb09ad02561dd863280eb0e34258404781c2026408b83a7008e181c26085870c3e188430e8075088e025417282710416178c30c8487099a026c24980d109b60ae40918047034a037415581370c12011c30383270192029c09481b3025d03462c380470c0e13041d38487099a026c06881370c160fa41e384d505da050c0648613033e05a41ee828304ba036204dc4d709b212b409083c705ea159c0494095808e181c24c81250932111c09b80470c0e161c2f184710c32121c33d82c7058a026a03ac0d50c3a188408c831f008e181c04485e308a2126409b860909821efc21a84d70c3212dc1f4815b0fea051c04a8074811313040444147826e1824023860709820a8c04485e2823303541d6861d0c420fa438640d585ca0f32068c0470c0e034430287130c3e011c30380d10c0a184c40085c10786183c09b86090156046406a85e2823303443028613026e182405580b307661702068c6210c3a187c30983b90c2a0f0c30780470c0e051c243861906e21264068870d0232178a0a3c4cf0c3d026604c8614826f184c1308620826304dc15e82e6819b09540d98139023a10ac206852d0392089c066405384f6014a04ac187012904be30280c10261035602386070c26130406a861d0c3e188426683b9090e185430c876f03660324096832a81ab184c06a83d30c3d035630981470c320cb402386070c3a187c31083db079e0e8c1dc812f0c2a0b1c3b781ff01a9051e023860702ee0e8c38840e78702039a098c0150c090386070860e825f011c30383b90786185430783b30bc604bc0988618827f07a402ec05d042504c63b78138825f011c3e18606825b1264092c70d02330fa411241178782184a072c30d068903861e186128047008c01381d681bf097411640d9808e181c305858704b6206a04dc4ad013612aa06ac61501aa011c30384c10c16183c195870d05b20fca06ac0470c0e1304231845108b6183c195861880eb11c403080750fee07b2068c0470c0e182c2c381970f22182409a828e816f130422b872a814309741a8409389ae136416383f2808f184c02383c10125026e046844881070acc039c2510566219c1468843081d011e30e804703c6011c04d86090f26119403981db02ea1e2c0ec821b0fda09dc3c5812d0232182c2c3861304c2124416640738c12011c21b809b0f1604b408c879308ca034430585870106035422782610462110c208807309f614341f28519004604fc2cb80b700a2001c05083b70fbe11ec24c841d09710356023860901361e4c232878b025a020c08c82770b0e102c10d81d502de009430580d900a213e406a81c881b3026c304879308ca1e2c0968083023209dc2c3840b043e0cdc25740d58922184a068c609083e0014310409583321522007c29b052606ec33a800f07e2025204dc5e3003202661dc8612808f011c309409784e2045a023c60507820a541dc83c30c2a183c019c7a90f3600cc023409387720f0c30a805f0c1d022622a873e80b70744256404380860392023c285045201fc1f7805a808716243db807880670a5406a82db051500c60cd8620803300cc0218047026600c400c87f2808700cc02380d9053603bc030805d0f3606dc0dd804300fd01c6019804701b20a6c3cd81b7037601c4129807f00ea010e09780430fc101c602e805b82b203ba019c7a3008d00c60068047053603643a780930ae200c432f866300ae03bc3d181ef024a06dc03f83bf02b100c604480330062015c06c800d05361f94038866900b611c41848223012e0d241ba836507320522038c29b00ae1f940448033034600340388625006210dc06c84130f52015c14d81ef044604940d281b703e2) (ReplayFast.packedGroup 6 0x232060c0c1011903ce079808c8203040404640f581ea0232049c4c70125006e00d81ca826708140e5412b86020c5203bc077067d00261308008807b0024331403b816202b422c4019807600f40d9858c802f0f04004c02505be021c369867d0b420b7c26f809f055e133c00b81430c9613441e5801905c60ba41618133001207cc04640198da6122c24184bb0cfa168411c823d094e17d426b837b0031015e02b808c81930b7c0644115822a0232087c10f011904a614f8136824f01a43f881f481d30eec36e40c98fe204a4046406d80da0232040c62b0102191c12a869f0e120f0402cc0590119020623a86a10776032a039c0050cd101060198201008101660a8805785be04240b38068808318ec37c81090da100de31283930cdd00b621b87bc802f098400b86d2804f054404640258dfa009431f80270c06010401687fd0de21b543ff808d078600dc3544027804a18fc37e8041039e0564013878d0de1009e37e841f00b2015c36a80250c7e00b4020825504ca098c01380ab039e1a642dd80b3015e02340bf815f02c2155c0d980c9096501660e7815900b2107c37e80250c7e010401682550d3216ec13280ab01d2098c0648027036605840bf80af0da901c618c81a280b31bf43e4802d0d3216ec0a8815b011a04d4338404380ba0bca016c7c9005a180c32c805900e100b601680430df6009431f86990b761bf403786d480870b7c012813d0c7d00de01b86d50772020409586de805b00b437e80250c7e1a642dd82b300e61bea012c02500861962012c1270dfa009433886990b7604d437d4127811a030401f8127004a19c2098c1550119049e0e286030de2118416f86d50086196437d82390302023406086fd09be121c2588127079621f2093c3870d3216ec243818f024e060c098837f026608d41bb41818df6010c32c86990b7604d437e412f886215aa046c08d0ba50416053812e811b06042ee85e104c2171c2e185df0b92041404685d9024a1e42046c80d090e1e3443c84cd056a0f3c29c85270872207c24b86ff061e12ac0468390820b06042e185dd08b611942ec81050b7d025e1388061012e034c16a41818bbe178413085c7078206142ef83c10bc2098408485c70302056c0348785022601242ea83e101ae1004176806385e2018a0c2c15b0139060e241875680df1244416806f1086091420741818302171c13085e0830306042e1829f030a177c2f081810b86060c2ec844b0eae056c3cf85dc830b06042e185df0bba121c0a685d88307063443782150abd06060c085df030602720c0c181016e060e1e0815a830317842df85c500a217720bec341016d00b6016867082df0064326415980ee17fa083c107002a05642b84123878215b2023c123008d04be09780468037006c0234035806a011a0b4c4e3008d059e214804682b30d84023414983f6011a09fc241008d00e601c8046825b1064023411d860a011a01bc037008d020604080468237172c023411385ba011a034c069008d041e3aa804681ef081c02340f183fa011a035c06b008d03be0fc804681d7083c02340e7841a011a036c06d008d038e247804681bf084402340d18312011a024c24d008d00ce36880770bfe0f041e183b90d4a1b6c01986550982037c100866d053e056c02483710df61f8c06880e3043a0bca071c2e502b60a7c06882f3045e041c0ea40d182b60a7c15c82d104260b4c26d83ef072a0fa408980e3080d01260ad829f00ee17fc22b81ab03aa075c117804905e6034407740e385ca03dc2044033852a00ca06fc16d036a1e4433640cb82b602de164804680ef1be40d882010cda003432a80770bba200436840a9853a0652051c31d008d02261a3804680ef01dc1518087840219b203bc077018218ec100866d001a195412a80ab04ce05b404382b90272069409f82010e75021e10080890cd901de100866d001a1954043814f008e01dc02ec2b900ba039a043c0870c75027604e8046811301dc02340878e7a147c13a4085815210041b1839680f707dc023404583d207ac030804480f3095421b8797035602143e140678412011a029c641003217a2028c49900010106033813c807f1ed4023403190de15da012c29f0061008e02382dd05f1000600084b7016d0006012804100020cf41f480e302d2008c0d584c10502032402884d70de200fc0298671053e063403c80ea80a7009426083e909ae010419e832f0046167c2f080470182070a028c00107d2130426b86fc807f1b5436682bf0236198a000c2250001009600084c10292009433881ab08ae13040b482bd0876059c37d402580460a7c020815b0356115c0b482b905f608bc0ec804901de032439140238046000431d812d0c7d008e0118001098208941f484d70df5008e0d584570982008c0b482bd02ce10ea011c25500020e9c0d58457098209dc403812d0a9602dc20d80df0ce2019c37e400b81de028c07840018002058c22b81ab0016008c0ec400b82c601040d584570982009421d807b095e0cc402984a1001500960008163004708e436e85f30082056c00081630dba08bc0b482b905e60a7c37e863d011220fc1d4870c8003058c0d58457098210ec0128001066605a40d5845709821c8c08e807b087600fc02080870466104427b84310a9a074c117815b0572014419180230752))) (q (q (ReplayFast.packedGroup 6 0x12022c3290009010e08e8004807f0da4002403b80261402015c0130a0900660718004802f11c40024015807e0012009c41f000b0064002867d00250016002802480270064009864b002a01ac3694015803218bc31840138032168401e8015004a12ec009802b0776019c00b844b00ee05642fa887b0932051c05382a3034a06b404c8453008a1204244816d00761c4200bc01900ce0954012801507761b242d084bb002600ac368801700da05dc38d81570f861c1405880ad01f603f402e869f05ca010c1ff8389071e03340d381a902160b1c1ea4043802a00941f483eb07da0ebc02181fe80db006400a83bb0d9217d42208019007a018403c82e504e205e2035c0190b4200ac00a801307b20acc125809680cf006401e8631053e052409b80ec8057006401e80190cfa00aa02ac143027a044c109807f00f60284073402b8056015202ec3c50029015602a8019002a17d41fc80a480ab00642d080190da6006432580150032015402dc3f9013d01560098015003205dc368810301c20dfc1e280908047144401184e88087069c00a8013035213a422e83b4805704d405b4023834e096c0674021853e0304137401d8c460a7c07f401987820056009801d002a006401e81310196192c3698103099a0f2c01081770e2202ac08a806d0a15008631880210606006a010c09f0c6200f406880ef0a1609b403682f100cd007600c85f5002a00f4098801300aa0a3c31886d10da6121c26683cb00861474095401b822a043c03580f50ad90066012805b002a009c00c80130056001400d84cd0796017431280c1022a01b400e80208037016c012801300560b8400a8027000a00642c8865b090a008c0bb81090266006c38d825702c9008e00c8013004a12ec01580050b22196c23080150c4a03041e183b90cbe1994072808d0826036c011408d81a6041a02dc019004a00143374021817a008200cc01502620094002801900b601040938033806618ea02dc019004a004c015846105c2005400284870f1a133433b8171079e017402d88aa80bb118442583a50ef9016e01280130a5e206421c40198df20054098801300561184012800500b605dc1358705016e006432b801302ee00943e187fd02ae095405780b5056e14dc29c84e90a5e105c17f405b802a04c431e805b053e030404680f50341016e03687c680570094059805b000a00ac31285e9002a017439d802700d10176009805b004a0014015862501661e34084805d026502ce0128005005619ba054c0b90041017600a802680570564012805d002a04c402d80050026121c26683cb0056179404ec0690092044c079821301e100ae009805d090e116c01284cd07b60f3c3c680150262001404e802a80bb180400680150262016c31e865700ba05b4095405b804a016c00a8005051e17a202dc159004a001412f803100261e3400a845b090e13341e783db00570ad40098677004a14dc29c851508721054382881f092e11f401580d8802b004c05985a10cfa005402d863104961b4a02dc0250166043436981030da2004c00a84610cfa168425d84cd07be0f4402d817102b60a7c0be864b0152150404840a9804a01d405482b9058e0bcc31488148153009400984db10220e0c08f827f096e030a00ac0b30da619f42d080130152005431840a98166043405485f4816702cc01980bb021a00c4059c0b301761fc431d40b38c7a004c094810d02b602cc3e18139816e195a094c12901760562094c63d021a04a432b80b302b61c440b6860102570a8c053811b0572084c13c8138825300343004079814e01e2086c025000a00f408681290c4a19bc029c8010772014a094c3e30bd1043601280050b22196c009810d0c4a092c337410d807a00940028033017619ba085c025002611640e488110dfe08ec21f40bb86d6004a048c01308c200940ab8487097602443828423086604ac25b804b085610fc1af80ba82030e34192405b802611840128499094a016c43d4075847601d2010c115021e01ac01040f9804e04ca072c64106361992061c25d01c902ee263843f09b5028608082aa80ef05dc2308076812f21a40ac403182920a7c09b803080f309c41d84077852201e2039c3c10da501562fa800d0c95008e20981ab0cf2028404b40178026116c03b401585660054222817302f6219c43684590076015200ac3df0215004e00a86370dde004c3f886cc8027008c00b8012804719a400986cd0dde00540648636802701cc36686690262004c37780150c6e0424034811305de03cc078401380e619a4098801300da051408882a701e6008a021c2a3026a043c079824f0085029605380f8802b005406180bb0ab201cc0948668802b01cc00a866880e70b7c0398024812f0c8c2a3854d1062145c067401180221dc40a583a080e3180435380a50dde01c404b405d821a04d408d800d0cae1c4405582a300b9043600686570e2202cc36940bf817e17a2000c6010002195a07cc2a3026a0bf2078c11101e20aaa05fc0bf0cd903161e0803c817f196c2c8866f00de00f2010c0f50ae1006e01080b5003609a205ec0c5017a15c205cc0bf017215c2063c0f9018d0236086808c822304440464145854202320a1c145011901ae035808c817f02fc04640c5818a023209ec153011904d60a7808c817302e404640bd817a) (ReplayFast.packedGroup 5 0x3c37c813100a204e2008c00f026202dc007813105be004400e80390c9500460078011004a000c028863b008e1b42008c13105be02442f280390be9003e1e08135016e000c04885f50c961b4402880248007000c007829500f9003e0128003001e004c0088067001201c2008c003001e004c0338009006e00440de8026802705f4001400b8016031a001c0250006004c369803100b5004e0018013004600f41ee8009011a133423f827300ee03ac07785a28047000c00cc08d0f21004e02a8003804a00640018013003e1b4c1a9801f0da6027c1fe401f8fe2006e33e85a10bea020c368401380361b4c1a981cf065a004a00dc0190012000c00d803d1002190200dc091014e025c03682a3006a00fa00cc025000618c431e8019011618c41ee84cd08fe026400f4019800618f400486250c620f7404884cd08fe026a008c133017d000e012801b000600f400487348007004400d802f000601641a9400787c2035c0318084800700bc00882df00360064016864b0da617d434f86d1077a11a40ab82550b4219f4364805d0006080c16380290056001c011402b8a1211a42d0867d005613a425c839f008a01e421e804f020100a627f851b081a0504027838d047601d4047848b00c9000e0ab846904aa000c026817503b61c44025802904060b1c21f8379086200ec19c856b097212a426b83c907e501761a58483092e204403a8093058e04ba022c3550a1500be050801b8032006c01e8009008a071a00dc019002200bc00d86d3008a0ff200dc13105be006c01cc1090139006e325801b028a142a00dc095026201ac0b6807f0e2202ac00d402f8c620ee402286328033009401c80110032009c01e82610cde189401b8069027e03cc088802f01ee022200cc011007204c416f80a70136006403d805d010100e601280110072002401b8027025a02a2033c03d04c2189201cc011065a04c416f81cf0072029c00c801300f60176034850a808b019c02e81b9008a06fc1ce405581820052023c2df021207d4034804700a9025600c850a80230044062405b84c219ba008c3c10022097c02d4011815a0254052801100e502b623f8019010213341e9850a8137025c053809b0111029601c8098812b025418980c901d102860458630813f019c06a409b805e037a04cc06705ca04ec035408180321f1a038c873017d00461e28080800b00440024013802601c204bc117000902460828004811b049400240898112001201cc0390009011e023800480ff0464002407d829a001203dc1690009003e007800480f3004c04d407780fa0012036c293000901ae1b9800480cf082c002405d8736)) (q (ReplayFast.packedGroup 4 0x10a001c42700050016002800704c20092003c001000a001c00785e90c4a164432d800d006e19bc005806e801f00940008007001a19bc01b81cf0c4a137c0008005000612642288053004e01a4117870d01ba12ba006c001010d002e000887301f1001e1e08005807a000600c8025001a001400380030df212640e78000800f001400680030022014424c8457039e12f4005854b000e0acc00783bd0025001e0ad80cb000d002e00881cf0196002a008c15b05be18ec3688041024d001e02b864a800b0034003815b02b2001400d83bd0bdd001e006801102b2056c00385f702de025c09540138006126425e84d90e1a219c42182510025001e001815b000e005c300400782b6001416f801b0bea01a402480070225006e00180178eda046a009c12102b90046001800d0bca056c21282b90235003e00286a70ce6166404185ee801b0f0400284408017006c0014005804a002c01880030016004437c8499000a00060658000800b0034002400b8032002c0124005800600440ad800f002e0a8c002400b8022056c007801d002500160308703000a002a00ec091016e000c00f801b8bca0144311401382c60044007805f0da200cc4008654802301cc008829f10de04dc0a481228023003c04883c1003618c2007c0210022009400180910c02) (ReplayFast.packedGroup 1 0x240058005000e023400a826d00020a5405180ef000605aa005c22b000900260048024800300042d140078002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480078 : (runProg 6 (evenMask 217) (s2480078,get4 s2480078 0) p2480078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  intro h22 h28 h44 h58 h60 h64 h76 h93 h94 h106 h120 h122 h125 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u93 Z3138 93) 121) 125)
  have u127 := (R u125 (R u121 (R u93 Z3144 93) 121) 125)
  have u117 := (R u125 (R u121 (R u93 Z3149 93) 121) 125)
  have u109 := (R u125 (R u121 (R u93 Z3150 93) 121) 125)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480078 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1108,Z2464,(R Z3997 u126 126)⟩,⟨Z334,(R (R Z1365 u28 28) u155 155),Z2754,Z4087⟩,⟨Z680,(R u37 (R u1 Z1666 1) 37),Z3382,Z680⟩,⟨(R Z889 u22 22),(R u101 (R u71 Z1997 71) 101),Z3898,(R Z889 u22 22)⟩⟩,⟨⟨Z35,(R u71 Z1161 71),(R (R Z2562 u58 58) u178 178),(R (R Z4016 u22 22) u127 127)⟩,⟨(R u1 Z396 1),(R u76 Z1434 76),Z2829,Z4106⟩,⟨(R u7 Z725 7),Z1773,Z3489,(R u7 Z725 7)⟩,⟨Z910,(R u44 Z2128 44),(R Z3921 u106 106),Z910⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1205 u22 22),(R Z2643 u113 113),Z4035⟩,⟨(R u76 Z478 76),Z1562,(R u60 (R u57 Z3003 57) 60),(R Z4128 u126 126)⟩,⟨(R Z781 u12 12),(R Z1865 u108 108),Z3611,(R Z781 u12 12)⟩,⟨Z958,(R u60 (R u44 Z2235 44) 60),(R Z3961 u22 22),Z958⟩⟩,⟨⟨(R u76 Z187 76),Z1305,(R u60 Z2662 60),Z4069⟩,⟨(R u76 Z578 76),Z1608,Z3317,Z4147⟩,⟨(R u1 Z814 1),(R u101 Z1932 101),Z3696,(R u1 Z814 1)⟩,⟨Z1000,Z2370,(R Z3979 u127 127),Z1000⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R Z1123 u94 94),(R Z2483 u108 108),(R Z4002 u22 22)⟩,⟨(R u7 Z342 7),(R (R Z1389 u89 89) u123 123),Z2765,Z4091⟩,⟨Z691,(R u101 (R u65 Z1692 65) 101),Z3388,Z691⟩,⟨Z895,Z2025,(R Z3902 u22 22),Z895⟩⟩,⟨⟨(R u1 Z44 1),(R u71 Z1172 71),(R (R Z2589 u113 113) u122 122),Z4021⟩,⟨(R (R Z436 u89 89) u105 105),(R u125 (R u93 Z1493 93) 125),Z2869,(R Z4113 u127 127)⟩,⟨(R u71 Z742 71),Z1814,Z3505,(R u71 Z742 71)⟩,⟨Z922,Z2188,Z3926,Z922⟩⟩,⟨⟨Z141,Z1219,Z2648,Z4040⟩,⟨Z493,(R Z1574 u29 29),(R u57 Z3014 57),(R Z4132 u106 106)⟩,⟨(R u76 Z791 76),(R Z1870 u108 108),Z3645,(R u76 Z791 76)⟩,⟨Z967,(R u37 Z2287 37),Z3966,Z967⟩⟩,⟨⟨Z289,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u60 Z2667 60),Z4073⟩,⟨(R (R u76 Z594 76) u108 108),(R (R (R Z1632 u28 28) u64 64) u160 160),Z3322,(R Z4152 u127 127)⟩,⟨(R u65 Z849 65),(R u101 Z1937 101),Z3756,(R u65 Z849 65)⟩,⟨Z1017,Z2382,Z3984,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1128 u94 94),(R Z2487 u108 108),(R Z4007 u22 22)⟩,⟨(R u71 Z362 71),Z1421,(R (R (R Z2800 u117 117) u120 120) u126 126),(R Z4095 u120 120)⟩,⟨(R Z702 u94 94),Z1728,Z3425,(R Z702 u94 94)⟩,⟨Z902,Z2033,Z3909,Z902⟩⟩,⟨⟨(R u65 Z69 65),Z1187,(R Z2593 u122 122),(R Z4025 u106 106)⟩,⟨Z457,Z1516,(R (R Z2885 u64 64) u184 184),Z4118⟩,⟨Z754,Z1825,Z3545,Z754⟩,⟨Z943,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3930,Z943⟩⟩,⟨⟨(R Z163 u12 12),(R Z1231 u120 120),(R u60 Z2652 60),Z4044⟩,⟨(R u76 Z522 76),(R u93 Z1581 93),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R (R Z4136 u106 106) u120 120)⟩,⟨(R u76 Z797 76),(R u101 Z1890 101),Z3663,(R u76 Z797 76)⟩,⟨Z971,Z2339,Z3970,Z971⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1338 u89 89) u122 122),Z2689,(R Z4078 u127 127)⟩,⟨(R (R u76 Z598 76) u108 108),Z1650,Z3326,(R Z4157 u127 127)⟩,⟨Z868,(R u101 Z1941 101),Z3773,Z868⟩,⟨Z1022,Z2401,Z3988,Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1139 7),(R u57 Z2499 57),(R Z4011 u22 22)⟩,⟨(R u71 Z369 71),(R u76 Z1426 76),Z2811,(R Z4101 u127 127)⟩,⟨(R u7 Z713 7),Z1754,Z3469,(R u7 Z713 7)⟩,⟨Z906,(R Z2061 u120 120),Z3915,Z906⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1200,(R Z2618 u179 179),Z4029⟩,⟨(R u76 Z467 76),Z1553,(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185),Z4122⟩,⟨Z772,(R Z1841 u164 164),Z3602,Z772⟩,⟨Z950,(R u60 (R u44 Z2226 44) 60),(R Z3936 u126 126),Z950⟩⟩,⟨⟨(R u76 Z182 76),(R u57 Z1245 57),Z2657,(R Z4049 u127 127)⟩,⟨(R u76 Z529 76),(R u93 Z1590 93),(R (R (R Z3233 u61 61) u64 64) u191 191),Z4142⟩,⟨(R u76 Z802 76),(R u37 Z1907 37),Z3670,(R u76 Z802 76)⟩,⟨(R (R Z995 u28 28) u148 148),Z2345,Z3974,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z330 71),Z1355,(R (R Z2699 u120 120) u124 124),Z4083⟩,⟨Z652,(R Z1656 u94 94),Z3352,(R (R Z4163 u120 120) u126 126)⟩,⟨Z880,(R u37 (R u7 Z1971 7) 37),Z3854,Z880⟩,⟨(R u93 Z1054 93),Z2435,Z3992,(R u93 Z1054 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1112,Z2469,(R Z3998 u127 127)⟩,⟨(R u7 Z339 7),(R (R Z1366 u28 28) u155 155),Z2755,Z4088⟩,⟨Z682,(R u37 (R u1 Z1672 1) 37),Z3384,Z682⟩,⟨Z891,(R u101 (R u71 Z1999 71) 101),Z3899,Z891⟩⟩,⟨⟨(R u1 Z37 1),(R u71 Z1163 71),(R (R Z2563 u58 58) u178 178),Z4017⟩,⟨(R u65 Z415 65),(R u76 Z1437 76),(R (R (R Z2853 u117 117) u120 120) u127 127),Z4107⟩,⟨(R u71 Z733 71),Z1787,Z3491,(R u71 Z733 71)⟩,⟨Z914,(R u44 Z2130 44),(R Z3922 u106 106),Z914⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1209,(R (R Z2644 u113 113) u123 123),Z4036⟩,⟨(R u76 Z480 76),Z1563,(R u57 Z3010 57),(R Z4129 u126 126)⟩,⟨(R u76 Z785 76),(R Z1866 u108 108),Z3613,(R u76 Z785 76)⟩,⟨Z961,(R u60 (R u44 Z2237 44) 60),Z3962,Z961⟩⟩,⟨⟨Z190,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u60 Z2664 60),(R Z4070 u106 106)⟩,⟨(R u76 Z580 76),(R (R (R Z1628 u28 28) u64 64) u160 160),Z3318,Z4148⟩,⟨(R u1 Z817 1),(R u101 Z1933 101),Z3752,(R u1 Z817 1)⟩,⟨Z1001,(R (R (R Z2376 u106 106) u109 109) u126 126),(R Z3980 u22 22),Z1001⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1124 u94 94),(R Z2484 u108 108),(R Z4003 u22 22)⟩,⟨(R u7 Z343 7),(R (R Z1390 u89 89) u123 123),Z2767,Z4092⟩,⟨Z696,(R u101 (R u65 Z1698 65) 101),Z3390,Z696⟩,⟨Z897,Z2028,Z3904,Z897⟩⟩,⟨⟨(R u1 Z45 1),(R u71 Z1174 71),(R Z2590 u113 113),Z4022⟩,⟨Z440,(R (R u93 (R Z1494 u89 89) 93) u94 94),(R (R Z2880 u64 64) u184 184),(R Z4114 u106 106)⟩,⟨(R u71 Z746 71),Z1817,Z3506,(R u71 Z746 71)⟩,⟨Z926,(R Z2196 u171 171),Z3927,Z926⟩⟩,⟨⟨Z153,Z1220,(R u60 Z2649 60),(R Z4041 u106 106)⟩,⟨Z509,(R Z1577 u29 29),Z3178,(R Z4133 u106 106)⟩,⟨Z794,(R u37 Z1885 37),Z3649,Z794⟩,⟨Z968,Z2329,Z3967,Z968⟩⟩,⟨⟨Z290,Z1328,Z2676,Z4074⟩,⟨(R (R u76 Z595 76) u108 108),Z1637,Z3323,Z4153⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1938 101),Z3757,(R (R Z859 u89 89) u113 113)⟩,⟨Z1018,Z2385,Z3985,Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1129,(R u57 Z2490 57),(R (R Z4008 u22 22) u106 106)⟩,⟨(R u71 Z365 71),Z1422,Z2806,(R Z4096 u120 120)⟩,⟨(R Z703 u94 94),Z1732,Z3427,(R Z703 u94 94)⟩,⟨Z903,Z2048,Z3910,Z903⟩⟩,⟨⟨(R u65 Z70 65),Z1189,Z2594,Z4026⟩,⟨Z459,Z1519,(R u57 Z2920 57),Z4119⟩,⟨Z758,(R u44 Z1827 44),Z3548,Z758⟩,⟨Z945,(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z3931 u120 120),Z945⟩⟩,⟨⟨(R u76 Z178 76),(R Z1233 u120 120),Z2653,Z4045⟩,⟨(R u76 Z523 76),(R u93 Z1582 93),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z4138 u106 106) u126 126)⟩,⟨Z798,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3665,Z798⟩,⟨Z982,Z2341,(R Z3971 u106 106),Z982⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R Z2694 u120 120) u124 124),Z4079⟩,⟨(R u93 Z628 93),(R Z1653 u94 94),Z3327,(R Z4158 u120 120)⟩,⟨Z873,Z1957,Z3774,Z873⟩,⟨(R (R (R Z1044 u5 5) u22 22) u29 29),Z2404,Z3989,(R (R (R Z1044 u5 5) u22 22) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1146 7),(R u57 Z2503 57),(R Z4012 u22 22)⟩,⟨Z386,(R u76 Z1428 76),Z2813,(R Z4102 u127 127)⟩,⟨(R u7 Z714 7),(R Z1760 u106 106),Z3471,(R u7 Z714 7)⟩,⟨Z907,(R u57 Z2070 57),Z3916,Z907⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1201,(R Z2619 u179 179),(R Z4030 u120 120)⟩,⟨(R u76 Z469 76),Z1558,(R u60 (R u57 Z3000 57) 60),Z4123⟩,⟨Z774,Z1847,Z3603,Z774⟩,⟨Z952,(R u60 (R u44 Z2229 44) 60),(R Z3937 u127 127),Z952⟩⟩,⟨⟨Z183,(R u57 Z1250 57),(R u60 Z2658 60),Z4065⟩,⟨Z535,(R u93 Z1591 93),(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z4143 u120 120)⟩,⟨(R u76 Z803 76),(R u37 Z1908 37),Z3689,(R u76 Z803 76)⟩,⟨(R (R Z996 u28 28) u148 148),Z2346,Z3975,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1362 u28 28) u155 155),(R u37 Z2703 37),Z4084⟩,⟨Z664,Z1657,Z3353,(R (R Z4164 u120 120) u127 127)⟩,⟨Z884,(R u37 (R u7 Z1973 7) 37),Z3866,Z884⟩,⟨Z1103,Z2439,Z3993,Z1103⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1115,Z2471,(R Z3999 u22 22)⟩,⟨(R u7 Z340 7),Z1384,Z2758,Z4089⟩,⟨Z683,(R u37 (R u1 Z1677 1) 37),Z3385,Z683⟩,⟨Z892,(R u101 (R u71 Z2000 71) 101),Z3900,Z892⟩⟩,⟨⟨(R u1 Z38 1),(R u71 Z1165 71),(R (R Z2565 u58 58) u178 178),Z4019⟩,⟨(R u65 Z418 65),(R u93 Z1487 93),(R (R (R Z2856 u117 117) u120 120) u127 127),(R Z4110 u120 120)⟩,⟨(R u71 Z739 71),Z1791,Z3500,(R u71 Z739 71)⟩,⟨Z917,Z2135,Z3924,Z917⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1210,(R (R Z2646 u113 113) u123 123),Z4037⟩,⟨Z483,Z1571,(R u57 Z3011 57),(R Z4130 u127 127)⟩,⟨Z787,(R Z1868 u108 108),Z3635,Z787⟩,⟨Z964,(R u60 (R u44 Z2240 44) 60),Z3963,Z964⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u60 Z2665 60),Z4071⟩,⟨(R u76 Z586 76),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3319,(R Z4149 u120 120)⟩,⟨(R Z833 u145 145),(R u101 Z1934 101),Z3753,(R Z833 u145 145)⟩,⟨Z1002,(R (R (R Z2378 u106 106) u109 109) u126 126),Z3981,Z1002⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1126 u94 94),Z2485,(R Z4004 u22 22)⟩,⟨(R u7 Z344 7),(R (R Z1391 u89 89) u123 123),Z2770,Z4093⟩,⟨(R Z699 u94 94),Z1724,Z3415,(R Z699 u94 94)⟩,⟨Z899,Z2030,Z3905,Z899⟩⟩,⟨⟨(R u65 Z63 65),Z1177,(R (R Z2591 u113 113) u122 122),Z4023⟩,⟨Z446,Z1512,(R (R Z2881 u64 64) u184 184),(R Z4115 u106 106)⟩,⟨(R u71 Z748 71),Z1818,Z3519,(R u71 Z748 71)⟩,⟨Z932,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3928,Z932⟩⟩,⟨⟨Z157,Z1222,Z2650,Z4042⟩,⟨(R Z514 u12 12),(R Z1579 u29 29),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z4134 u106 106)⟩,⟨(R u76 Z795 76),(R u37 (R Z1888 u5 5) 37),Z3651,(R u76 Z795 76)⟩,⟨Z969,Z2332,Z3968,Z969⟩⟩,⟨⟨Z293,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2677,(R Z4075 u120 120)⟩,⟨(R (R u76 Z596 76) u108 108),Z1639,Z3324,(R Z4154 u120 120)⟩,⟨Z864,(R u101 Z1939 101),Z3767,Z864⟩,⟨Z1020,Z2392,Z3986,Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1135 7),(R u57 Z2493 57),(R Z4009 u22 22)⟩,⟨(R u71 Z366 71),(R u76 Z1423 76),Z2807,(R Z4099 u126 126)⟩,⟨(R Z704 u94 94),Z1734,Z3428,(R Z704 u94 94)⟩,⟨Z904,Z2055,Z3912,Z904⟩⟩,⟨⟨(R u65 Z71 65),Z1191,(R Z2615 u179 179),Z4027⟩,⟨Z460,(R (R Z1521 u22 22) u29 29),(R u57 Z2922 57),Z4120⟩,⟨Z761,Z1831,Z3551,Z761⟩,⟨Z947,(R (R Z2221 u108 108) u123 123),(R Z3932 u120 120),Z947⟩⟩,⟨⟨Z179,(R u57 Z1239 57),Z2654,(R Z4046 u120 120)⟩,⟨(R u76 Z525 76),Z1584,Z3231,(R (R Z4139 u106 106) u127 127)⟩,⟨Z800,Z1905,Z3666,Z800⟩,⟨(R (R Z992 u28 28) u148 148),Z2342,Z3972,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1340 u94 94) u122 122),(R (R Z2695 u120 120) u124 124),Z4080⟩,⟨(R u93 Z631 93),(R Z1654 u94 94),Z3328,(R Z4160 u126 126)⟩,⟨Z878,Z1958,Z3820,Z878⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),Z2415,(R Z3990 u106 106),(R (R (R Z1047 u5 5) u22 22) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1148 7),Z2511,(R (R Z4013 u22 22) u120 120)⟩,⟨Z387,Z1431,Z2815,Z4104⟩,⟨(R u7 Z722 7),(R Z1763 u106 106),Z3472,(R u7 Z722 7)⟩,⟨Z908,(R u57 Z2074 57),Z3918,Z908⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1202,(R (R Z2641 u113 113) u123 123),(R Z4032 u126 126)⟩,⟨Z472,Z1559,(R u60 (R u57 Z3001 57) 60),(R Z4124 u120 120)⟩,⟨Z778,Z1850,Z3608,Z778⟩,⟨Z954,(R u60 (R u44 Z2231 44) 60),(R Z3938 u127 127),Z954⟩⟩,⟨⟨(R u76 Z184 76),(R u57 Z1251 57),Z2659,Z4066⟩,⟨(R u76 Z575 76),(R Z1604 u127 127),(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),(R Z4145 u126 126)⟩,⟨Z804,(R u37 Z1910 37),Z3690,Z804⟩,⟨Z997,Z2348,(R Z3976 u120 120),Z997⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1363 u28 28) u155 155),(R (R Z2722 u61 61) u181 181),(R Z4085 u106 106)⟩,⟨Z671,(R Z1658 u94 94),Z3359,(R (R Z4167 u126 126) u127 127)⟩,⟨(R Z885 u22 22),(R u37 (R u7 Z1974 7) 37),Z3868,(R Z885 u22 22)⟩,⟨Z1105,Z2444,Z3994,Z1105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1118,Z2475,(R Z4000 u22 22)⟩,⟨(R u7 Z341 7),(R Z1388 u89 89),Z2764,Z4090⟩,⟨Z685,(R u37 (R u1 Z1678 1) 37),Z3386,Z685⟩,⟨Z894,Z2011,(R Z3901 u22 22),Z894⟩⟩,⟨⟨(R u1 Z43 1),(R u71 Z1167 71),(R (R Z2567 u58 58) u178 178),Z4020⟩,⟨(R u65 Z424 65),(R u125 (R u93 Z1489 93) 125),Z2863,(R Z4112 u126 126)⟩,⟨(R u71 Z740 71),Z1799,Z3501,(R u71 Z740 71)⟩,⟨Z919,Z2170,Z3925,Z919⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1213,Z2647,Z4038⟩,⟨(R Z491 u106 106),Z1572,(R u57 Z3012 57),(R Z4131 u127 127)⟩,⟨(R u76 Z790 76),(R Z1869 u108 108),Z3644,(R u76 Z790 76)⟩,⟨Z966,(R u37 Z2278 37),Z3965,Z966⟩⟩,⟨⟨Z287,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2666,Z4072⟩,⟨(R u76 Z593 76),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3321,(R Z4151 u126 126)⟩,⟨(R u65 Z840 65),(R u101 Z1936 101),Z3754,(R u65 Z840 65)⟩,⟨Z1008,(R (R (R Z2380 u106 106) u109 109) u126 126),Z3982,Z1008⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1127 u94 94),(R Z2486 u108 108),(R Z4005 u22 22)⟩,⟨(R Z360 u136 136),(R (R Z1393 u89 89) u123 123),Z2798,Z4094⟩,⟨(R Z701 u94 94),Z1726,Z3424,(R Z701 u94 94)⟩,⟨Z901,Z2031,Z3906,Z901⟩⟩,⟨⟨(R u65 Z68 65),Z1182,(R (R Z2592 u113 113) u122 122),Z4024⟩,⟨Z450,Z1513,(R (R Z2884 u64 64) u184 184),Z4117⟩,⟨(R u71 Z751 71),Z1822,Z3522,(R u71 Z751 71)⟩,⟨Z935,(R (R Z2218 u105 105) u108 108),Z3929,Z935⟩⟩,⟨⟨Z160,Z1225,Z2651,Z4043⟩,⟨(R Z515 u12 12),(R u93 Z1580 93),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z4135 u106 106)⟩,⟨(R u76 Z796 76),(R u101 Z1889 101),Z3661,(R u76 Z796 76)⟩,⟨Z970,Z2335,Z3969,Z970⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1337 u89 89) u94 94) u122 122),Z2683,(R Z4077 u126 126)⟩,⟨(R (R u76 Z597 76) u108 108),Z1641,Z3325,(R Z4156 u126 126)⟩,⟨Z866,(R u101 Z1940 101),Z3769,Z866⟩,⟨Z1021,Z2394,Z3987,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1137 7),(R u57 Z2497 57),(R Z4010 u22 22)⟩,⟨(R u71 Z368 71),Z1425,Z2808,(R Z4100 u126 126)⟩,⟨(R u7 Z710 7),Z1737,Z3430,(R u7 Z710 7)⟩,⟨Z905,(R Z2060 u120 120),Z3914,Z905⟩⟩,⟨⟨Z87,Z1199,(R Z2616 u179 179),Z4028⟩,⟨(R Z462 u12 12),(R (R Z1524 u22 22) u29 29),(R u57 Z2927 57),Z4121⟩,⟨Z768,(R u44 Z1836 44),Z3601,Z768⟩,⟨Z948,(R (R Z2222 u105 105) u123 123),(R Z3935 u126 126),Z948⟩⟩,⟨⟨(R u76 Z181 76),(R u57 Z1244 57),(R u60 Z2656 60),(R Z4048 u126 126)⟩,⟨(R u76 Z526 76),Z1585,(R (R (R Z3232 u61 61) u64 64) u191 191),Z4140⟩,⟨(R u76 Z801 76),(R u37 Z1906 37),Z3668,(R u76 Z801 76)⟩,⟨(R (R Z994 u28 28) u148 148),Z2343,Z3973,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z322 71),Z1341,(R (R Z2698 u120 120) u124 124),Z4082⟩,⟨(R (R Z647 u69 69) u109 109),(R Z1655 u94 94),Z3351,(R Z4161 u127 127)⟩,⟨Z879,(R u37 (R u7 Z1962 7) 37),Z3823,Z879⟩,⟨(R u93 Z1051 93),(R (R Z2432 u109 109) u127 127),Z3991,(R u93 Z1051 93)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1149 7),Z2541,(R (R Z4015 u22 22) u126 126)⟩,⟨(R u1 Z389 1),(R u76 Z1432 76),Z2824,(R Z4105 u106 106)⟩,⟨(R u7 Z723 7),Z1765,Z3488,(R u7 Z723 7)⟩,⟨Z909,(R u57 Z2083 57),Z3920,Z909⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1203 u22 22),(R (R Z2642 u113 113) u123 123),(R Z4033 u127 127)⟩,⟨(R u76 Z477 76),Z1560,(R u60 (R u57 Z3002 57) 60),(R Z4125 u120 120)⟩,⟨(R Z780 u12 12),Z1854,Z3610,(R Z780 u12 12)⟩,⟨Z956,(R u44 Z2234 44),Z3960,Z956⟩⟩,⟨⟨(R u76 Z185 76),Z1288,Z2660,Z4067⟩,⟨(R u76 Z577 76),Z1606,(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127),(R Z4146 u127 127)⟩,⟨Z811,(R u37 Z1913 37),Z3692,Z811⟩,⟨Z999,Z2349,(R Z3978 u126 126),Z999⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1364 u28 28) u155 155),Z2753,(R Z4086 u106 106)⟩,⟨Z679,Z1659,Z3375,Z679⟩,⟨(R Z887 u22 22),(R u101 (R u71 Z1988 71) 101),Z3897,(R Z887 u22 22)⟩,⟨Z1106,(R (R Z2459 u64 64) u176 176),(R Z3995 u120 120),Z1106⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480078 ok2480078)
