import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12885450816) (lf 155653) (lf 155653)) (lf 127004935774371) (lf 13826097346) (lf 9445818463007429755056)) (node (node (lf 918828891648401540) (lf 16107044948) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702695) (lf 531476438915366934) (lf 3227941)) (node (lf 10256777044239291965458) (lf 34638307581975) (lf 6778806307) (lf 3342701)) (node (lf 15101075613) (lf 1597507) (lf 132506789404841) (lf 1278076))) (node (node (node (lf 1409359877) (lf 1597519) (lf 1409359877) (lf 1409359877)) (lf 26940786647049) (lf 14832738445) (lf 7986798647)) (node (node (lf 5435957257) (lf 15301836900) (lf 5435957257) (lf 5435957257)) (lf 62125695639569) (lf 123159866572952) (lf 3309875)) (node (lf 1677885448) (lf 106115288719529) (lf 486445941139210276) (lf 1105987)) (node (lf 11208532131) (lf 97926681079912863791333380) (lf 62129722712165) (lf 131952670539816))) (node (node (node (lf 1122439) (lf 1032259) (lf 1122439) (lf 1122439)) (lf 8560118005452542083208) (lf 62128917192777) (lf 3162371)) (node (lf 10403111059) (lf 132503030833297) (lf 15034196172) (lf 3227975)) (node (lf 10537361557) (lf 173727132655668) (lf 128108608413863) (lf 98966247473176)) (node (lf 99517145063587) (lf 7896134315035445444742) (lf 1957999) (lf 16107536496))) (node (node (node (lf 110512261111941) (lf 15033172047) (lf 110512261111941) (lf 110512261111941)) (lf 97318390243469) (lf 5704933395) (lf 3244303)) (node (lf 99516339658901) (lf 29140480991253) (lf 123160269275294) (lf 3178845)) (node (lf 1302683) (lf 12953575583) (lf 7047274537) (lf 11275567144)) (node (lf 8412490009117514285188) (lf 114912455614601) (lf 62129856946257) (lf 12080611380)))) (node (node (node (node (lf 1161964990027153412) (lf 13893107776) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 100617059360931) (lf 7315529805) (lf 811091)) (node (node (lf 1216014783430770704) (lf 125358687682646) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 12819226795) (lf 999917878962077846) (lf 3227943)) (node (lf 118209782161559) (lf 531454995955236886) (lf 106993846205060452603936802) (lf 3309935)) (node (lf 15101075601) (lf 811075) (lf 128108474212521) (lf 100066832859176))) (node (node (node (lf 4630683653) (lf 14362001475) (lf 4630683653) (lf 4630683653)) (lf 468396903785332744) (lf 663631) (lf 8389492796)) (node (node (lf 1187977) (lf 15436071014) (lf 1187977) (lf 1187977)) (lf 11216124835161333678096) (lf 423388948615282714) (lf 3277117)) (node (lf 14563877015) (lf 106115288703129) (lf 127558718357668) (lf 1695879)) (node (lf 1351717) (lf 125907571875973) (lf 62129722662989) (lf 12215222326))) (node (node (node (lf 1122313) (lf 13422461000) (lf 1122313) (lf 1122313)) (lf 163834346455083) (lf 101553310987325458780586000) (lf 3252619)) (node (lf 46730922074131) (lf 132504104607889) (lf 53332690034775) (lf 3195211)) (node (lf 121506572230797) (lf 35738356211759) (lf 127558852591782) (lf 13087473688)) (node (lf 125906229436579) (lf 44535120453701) (lf 69826572574823) (lf 105565196386356))) (node (node (node (lf 110512261243017) (lf 15435874383) (lf 110512261243017) (lf 110512261243017)) (lf 1062946280693907620) (lf 51132995625029) (lf 3178773)) (node (lf 810731505810817156) (lf 29140413874196) (lf 6510329948) (lf 3211615)) (node (lf 14966579355) (lf 12819292319) (lf 62129454227497) (lf 12886179904)) (node (lf 30239321546787) (lf 8560262142083443769540) (lf 508967238281003088) (lf 13087719478)))) (node (node (node (node (lf 1597573) (lf 125357211287616) (lf 1597573) (lf 1597573)) (lf 6715398561535624495238) (lf 14027432133) (lf 1040503)) (node (node (lf 1302663) (lf 14362329174) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 122060220711062) (lf 3260715)) (node (lf 118209782210711) (lf 855785096552431766) (lf 55531981545509) (lf 3219847)) (node (lf 2617548835) (lf 46734412161093) (lf 1080992019110232232) (lf 109962437656616))) (node (node (node (lf 13221568645) (lf 15301640259) (lf 13221568645) (lf 13221568645)) (lf 101716705222823) (lf 1712335) (lf 69826438225983)) (node (lf 1204243) (lf 106114751783081) (lf 68725718605909) (lf 3277119)) (node (lf 7969822186296669536392) (lf 864792845495992472) (lf 61029942616135) (lf 15301927012)) (node (lf 29139809902597) (lf 1026930679425286276) (lf 13429788193594314408012) (lf 13423181896))) (node (node (node (lf 40133852274697) (lf 126457259802696) (lf 40133852274697) (lf 40133852274697)) (lf 11745452195) (lf 132505178579145) (lf 3326211)) (node (lf 46732801155093) (lf 3557187619) (lf 53332690001951) (lf 3342667)) (node (lf 990878240020267148) (lf 69823350956063) (lf 62129454243941) (lf 10201235480)) (node (lf 99517145063557) (lf 57729796874249) (lf 69826438324271) (lf 12080242740))) (node (node (node (lf 86321394720901) (lf 1015887) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 50583239802948) (lf 3211543)) (node (lf 47830433718291) (lf 12349513876) (lf 141302345474265) (lf 3342687)) (node (lf 15100797085) (lf 35738289143856) (lf 7584161865) (lf 1278031)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 132507192107185) (lf 12214501430)))) (node (node (node (node (lf 1597587) (lf 12885934144) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 14832738501) (lf 8523800679)) (node (node (lf 1695919) (lf 15033401440) (lf 1695919) (lf 1695919)) (lf 62125695688745) (lf 123709622395033) (lf 3309873)) (node (lf 13745439023113) (lf 104465886920854) (lf 486445941139456068) (lf 1409159)) (node (lf 3422871587) (lf 55530236715013) (lf 7315742763) (lf 117659019165736))) (node (node (node (lf 11074183301) (lf 16107044931) (lf 11074183301) (lf 11074183301)) (lf 128105521225897) (lf 1712209) (lf 69826371108926)) (node (lf 3422740499) (lf 97318390276241) (lf 68725718556749) (lf 3195205)) (node (lf 10671595675) (lf 1564827) (lf 4353927054535982596134) (lf 1106046)) (node (lf 10773132748219717271556) (lf 12027664488512367419458) (lf 132507057627309) (lf 14362706006))) (node (node (node (lf 9740205152083120300036) (lf 688207) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 130304007577771) (lf 132506252353681) (lf 3227913)) (node (lf 86321931657363) (lf 11289650596080848748562) (lf 69825364418591) (lf 3260753)) (node (lf 4228112407) (lf 11732696719620923834398) (lf 7584161895) (lf 126454038577176)) (node (lf 125906229502117) (lf 468418346611146760) (lf 131957436235982) (lf 123157382692916))) (node (node (node (lf 95118293049477) (lf 14362001492) (lf 95118293049477) (lf 95118293049477)) (lf 4228243499) (lf 1761367) (lf 3244315)) (node (lf 47832446984211) (lf 1499191) (lf 17248821465) (lf 3195245)) (node (lf 12953297049) (lf 12953575609) (lf 132506789404901) (lf 15033663584)) (node (lf 10847144907794660253730) (lf 876635) (lf 9445818464107210014896) (lf 126456051843126))))) (node (node (node (node (node (lf 286739) (lf 13087801408) (lf 286739) (lf 286739)) (lf 100617059377319) (lf 1679437) (lf 974947)) (node (node (lf 253969) (lf 1015892) (lf 253969) (lf 253969)) (lf 12819243183) (lf 531472590289027094) (lf 3309861)) (node (lf 100615582834835) (lf 279253416822489110) (lf 7181492323) (lf 3211631)) (node (lf 12953264273) (lf 565315) (lf 128108608430249) (lf 1278078))) (node (node (node (lf 2483101701) (lf 1695939) (lf 2483101701) (lf 2483101701)) (lf 57727649128457) (lf 15906480269) (lf 7986667575)) (node (node (lf 5436219409) (lf 15301853284) (lf 5436219409) (lf 5436219409)) (lf 62126769446929) (lf 6376104027) (lf 3178813)) (node (lf 84122774184073) (lf 106115288719513) (lf 129757943210180) (lf 1597575)) (node (lf 11476967587) (lf 97926681115943859833552900) (lf 68727060930667) (lf 11275305000))) (node (node (node (lf 1237127) (lf 1597566) (lf 1237127) (lf 1237127)) (lf 8560118009301034123400) (lf 53331750363153) (lf 3187075)) (node (lf 84672462880915) (lf 106114751733905) (lf 15034196124) (lf 3260743)) (node (lf 10537361549) (lf 173731159212093) (lf 130857454854342) (lf 100065759117336)) (node (lf 125905424130211) (lf 8486430125394151096454) (lf 62129856929895) (lf 1409148))) (node (node (node (lf 92919001391241) (lf 15034081376) (lf 92919001391241) (lf 92919001391241)) (lf 130304007577765) (lf 6107619411) (lf 3260687)) (node (lf 99516071190661) (lf 33538661720085) (lf 1843297) (lf 3244381)) (node (lf 1302679) (lf 106115691372719) (lf 57731273269289) (lf 1409180)) (node (lf 8412526037914533249156) (lf 128107668906183) (lf 62129856946225) (lf 12080627764)))) (node (node (node (node (lf 1106053) (lf 12885590080) (lf 1106053) (lf 1106053)) (lf 127005338427555) (lf 6241755205) (lf 811059)) (node (node (lf 1187975) (lf 126458199326806) (lf 1187975) (lf 1187975)) (lf 16040452267) (lf 122060287959190) (lf 3260711)) (node (lf 100615985488019) (lf 531458844581478422) (lf 1876069) (lf 3342703)) (node (lf 864778000343957648) (lf 1614019) (lf 132506789159081) (lf 105564391079976))) (node (node (node (lf 4630814725) (lf 14362894422) (lf 4630814725) (lf 4630814725)) (lf 468400752277372936) (lf 647239) (lf 8389361724)) (node (node (lf 11879456905) (lf 16107143280) (lf 11879456905) (lf 11879456905)) (lf 97318524526761) (lf 1810525) (lf 3309885)) (node (lf 119307280507017) (lf 101716973658265) (lf 129757741613220) (lf 1106004)) (node (lf 29139809902627) (lf 125907840311429) (lf 68727060930637) (lf 12886310976))) (node (node (node (lf 22541666164741) (lf 117661166649416) (lf 22541666164741) (lf 22541666164741)) (lf 96218878664867) (lf 101553901283135817486237712) (lf 3260675)) (node (lf 46732801122323) (lf 7084346957107568115856) (lf 69825498701915) (lf 3244363)) (node (lf 10537312397) (lf 35738356211743) (lf 1071984270166769830) (lf 109961363914776)) (node (lf 99517413531813) (lf 40136939708425) (lf 62129856897071) (lf 12080144436))) (node (node (node (lf 6198790635083801870468) (lf 15436734566) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1062946280693907596) (lf 51132995624981) (lf 3227925)) (node (lf 810733704834072708) (lf 32988905898004) (lf 6510329936) (lf 3244383)) (node (lf 12819095703) (lf 864796144030826654) (lf 7047258185) (lf 1278019)) (node (lf 56627600613411) (lf 7969930299079227113608) (lf 508967238281003056) (lf 109963377180726)))) (node (node (node (node (lf 1204359) (lf 126456722931776) (lf 1204359) (lf 1204359)) (lf 8486285992611741450374) (lf 14832771277) (lf 974951)) (node (node (lf 1433735) (lf 125359358771296) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 123709622509769) (lf 3309867)) (node (lf 6715326495144419672198) (lf 104465954168998) (lf 59930430971973) (lf 10201653272)) (node (lf 2885984291) (lf 55530505183301) (lf 1080992018976014504) (lf 11274936360))) (node (node (node (lf 10000375941) (lf 15302418532) (lf 10000375941) (lf 10000375941)) (lf 101716168335497) (lf 1695943) (lf 69826908110942)) (node (lf 1543675923) (lf 132503030849705) (lf 53332555767885) (lf 3326271)) (node (lf 1269787) (lf 833265998702641304) (lf 61029808365639) (lf 15436144742)) (node (lf 55528894308389) (lf 1026932878448541828) (lf 13429788191944845590604) (lf 1409103))) (node (node (node (lf 40134926016521) (lf 131954818023496) (lf 40134926016521) (lf 40134926016521)) (lf 95669055742114) (lf 132506252353741) (lf 3350935)) (node (lf 46732801122309) (lf 3557187603) (lf 69825498701855) (lf 3178833)) (node (lf 1302559) (lf 69823216672815) (lf 7047274597) (lf 117657945423896)) (node (lf 125906229469349) (lf 468418346611163204) (lf 69826438291503) (lf 13893009460))) (node (node (node (lf 95118293082253) (lf 1695868) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 50583239802900) (lf 3227927)) (node (lf 30238650343447) (lf 101167217803412) (lf 15101305049) (lf 3228003)) (node (lf 12953313433) (lf 4362584124) (lf 7584161833) (lf 1695900)) (node (lf 56628540137507) (lf 8560262142083443753096) (lf 132507192074417) (lf 117659958689846)))) (node (node (node (node (lf 1597603) (lf 13422362691) (lf 1597603) (lf 1597603)) (lf 26940786663461) (lf 15906480325) (lf 8523800663)) (node (node (lf 927837191354318982) (lf 15033417824) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446959) (lf 123159866687688) (lf 3195187)) (node (lf 1677901844) (lf 106115288719541) (lf 486445941139456036) (lf 12080701492)) (node (lf 6644097059) (lf 55531042086981) (lf 7449960547) (lf 123156577386536))) (node (node (node (lf 13221666949) (lf 16107724912) (lf 13221666949) (lf 13221666949)) (lf 6789194545579406164104) (lf 53331750395977) (lf 141303419248833)) (node (lf 5570224147) (lf 132503030833321) (lf 12839366271999406669900) (lf 3227973)) (node (lf 10537361555) (lf 1400987) (lf 4353900032388126785574) (lf 10470227992)) (node (lf 10773348921001831055364) (lf 12027736546106405347394) (lf 130307497500845) (lf 15033794656))) (node (node (node (lf 92918464454789) (lf 1695828) (lf 92918464454789) (lf 92918464454789)) (lf 95119232770189) (lf 8855446076609906966672) (lf 3326217)) (node (lf 99516071190675) (lf 1482805) (lf 105784551419033653416149022) (lf 3342673)) (node (lf 6375596055) (lf 11732696719070564040734) (lf 62129454243913) (lf 131951596797976)) (node (lf 125905692565637) (lf 128106595147973) (lf 131957436039342) (lf 125356405981236))) (node (node (node (lf 112711552835717) (lf 15033172052) (lf 112711552835717) (lf 112711552835717)) (lf 4228243495) (lf 47834326425623) (lf 3326235)) (node (lf 47832447049751) (lf 34638307680295) (lf 9445746397716005191888) (lf 3244397)) (node (lf 15100780697) (lf 17248559295) (lf 128108608659657) (lf 15302099044)) (node (lf 10847144912193109426215) (lf 12175328519692063703106) (lf 8892402629997261095088) (lf 131953610063926))))) (node (node (node (node (node (lf 548883) (lf 109964048269376) (lf 548883) (lf 548883)) (lf 127005338443943) (lf 5436448837) (lf 974931)) (node (node (lf 385041) (lf 1032276) (lf 385041) (lf 385041)) (lf 16040468655) (lf 531476438915268630) (lf 3326245)) (node (lf 118207768879251) (lf 531458844581576742) (lf 6913024035) (lf 3244399)) (node (lf 15100747921) (lf 581699) (lf 132506789388489) (lf 11544100904))) (node (node (node (lf 4630585349) (lf 688195) (lf 4630585349) (lf 4630585349)) (lf 216195324652584968) (lf 8707854109071898083468) (lf 68726792364093)) (node (node (lf 9731940489) (lf 131956831289446) (lf 9731940489) (lf 9731940489)) (lf 11215908654132681310224) (lf 6241869907) (lf 3195197)) (node (lf 119307280507029) (lf 101717107875993) (lf 129757943210148) (lf 13422878792)) (node (lf 11476983971) (lf 125907840344261) (lf 68726792478821) (lf 11275321384))) (node (node (node (lf 1368199) (lf 13422420040) (lf 1368199) (lf 1368199)) (lf 8560118009301034107016) (lf 62127843385361) (lf 3195139)) (node (lf 1220629) (lf 132504104607913) (lf 14832730268) (lf 3342663)) (node (lf 14832345243) (lf 173731159187508) (lf 130857454854310) (lf 105563317338136)) (node (lf 99517413499043) (lf 8486466157489704943750) (lf 69826572574827) (lf 1409150))) (node (node (node (lf 110511187435657) (lf 15301640271) (lf 110511187435657) (lf 110511187435657)) (lf 130303739076749) (lf 5839151123) (lf 3293455)) (node (lf 99516339626117) (lf 32988906012708) (lf 53332690051153) (lf 3277149)) (node (lf 1564831) (lf 106115691372703) (lf 7584161893) (lf 12080873524)) (node (lf 8412526040113757855876) (lf 128106595147913) (lf 62129856716849) (lf 105565330604086)))) (node (node (node (node (lf 1204357) (lf 117660629778496) (lf 1204357) (lf 1204357)) (lf 127005875298467) (lf 7315497029) (lf 679987)) (node (node (lf 1433745) (lf 131955757547606) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 118761685827734) (lf 3309863)) (node (lf 118208171532435) (lf 105015777091735) (lf 59930162520133) (lf 3252619)) (node (lf 1008911880251703440) (lf 1630403) (lf 1080992019110461608) (lf 11274838056))) (node (node (node (lf 9463472261) (lf 15033172035) (lf 9463472261) (lf 9463472261)) (lf 468400752277356552) (lf 778319) (lf 68726725247036)) (node (node (lf 1450129) (lf 16107159664) (lf 1450129) (lf 1450129)) (lf 106114751783085) (lf 53332555817045) (lf 3326269)) (node (lf 10268876937) (lf 106115288604825) (lf 1062977070777794724) (lf 14362402902)) (node (lf 55528088969251) (lf 1026932878649893058) (lf 68726792429645) (lf 1409091))) (node (node (node (lf 40134925950981) (lf 123158724870216) (lf 40134925950981) (lf 40134925950981)) (lf 11745468587) (lf 101553901350691461298487312) (lf 3285391)) (node (lf 29138736029701) (lf 8855301943827497287824) (lf 53332690034719) (lf 3260747)) (node (lf 14832345229) (lf 69823350956087) (lf 130857387475110) (lf 10201194520)) (node (lf 95119098552453) (lf 44535120453641) (lf 69826572574767) (lf 13087703092))) (node (node (node (lf 7379382255801213173892) (lf 16107044943) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1062944631225090188) (lf 46734814781461) (lf 3277077)) (node (lf 1237015) (lf 101716973625493) (lf 6510313552) (lf 3277151)) (node (lf 10671595673) (lf 1581121) (lf 7047258153) (lf 1597596)) (node (lf 30239724216359) (lf 8560226109437932765320) (lf 508967238012370992) (lf 12214460470)))) (node (node (node (node (lf 1335431) (lf 131954281152576) (lf 1335431) (lf 1335431)) (lf 8486322024707362447494) (lf 15906513101) (lf 974935)) (node (node (lf 1433759) (lf 126458870415456) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 123709622509721) (lf 3178801)) (node (lf 7895918115861830975622) (lf 104465954168982) (lf 57731139018789) (lf 1278087)) (node (lf 3422855203) (lf 55531042054213) (lf 7449976939) (lf 13892911144))) (node (node (node (lf 11074117765) (lf 15435874371) (lf 11074117765) (lf 11074117765)) (lf 101716705222821) (lf 1827023) (lf 69826908110910)) (node (lf 3422724115) (lf 132504104607919) (lf 68725987057749) (lf 3350935)) (node (lf 155033153003538) (lf 864792845495894168) (lf 61029808136231) (lf 16107233392)) (node (lf 55528088969221) (lf 1630279) (lf 132507057823949) (lf 1695916))) (node (node (node (lf 40134926082057) (lf 13422788680) (lf 40134926082057) (lf 40134926082057)) (lf 97318390292645) (lf 132505178579089) (lf 3178761)) (node (lf 10182836929063844724740) (lf 3691405347) (lf 69825364451415) (lf 3211601)) (node (lf 2080595991) (lf 69823216672799) (lf 57731273498697) (lf 123155503644696)) (node (lf 125905424130181) (lf 468414498119122952) (lf 110620845065368920025317422) (lf 12080283700))) (node (node (node (lf 112710479126669) (lf 1032271) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 46734747664404) (lf 3277079)) (node (lf 47830836387863) (lf 12148048020) (lf 141302345474257) (lf 3309923)) (node (lf 15101075615) (lf 4362584112) (lf 62129453998121) (lf 1278036)) (node (lf 56628540203047) (lf 745549) (lf 141303419347177) (lf 123157516910646)))) (node (node (node (node (lf 873787397950718084) (lf 13423370312) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542605918217) (lf 13758931085) (lf 8523800631)) (node (node (lf 1187857) (lf 126459138850916) (lf 1187857) (lf 1187857)) (lf 35737416572945) (lf 123159866687640) (lf 3227955)) (node (lf 13745371906056) (lf 101717107974313) (lf 468429893160960036) (lf 12214919222)) (node (lf 3422904355) (lf 55531042021381) (lf 495455339820105770) (lf 125355600674856))) (node (node (node (lf 13221798021) (lf 1015875) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034123428) (lf 62128917192781) (lf 17248944352)) (node (lf 3025491222364862709779) (lf 106114751766673) (lf 12839492374438441861196) (lf 3342661)) (node (lf 10671579283) (lf 12752076954) (lf 4353927054535982366758) (lf 92369177608216)) (node (lf 10773348927598900822020) (lf 12027736550504854511682) (lf 131957302001868) (lf 15302230116))) (node (node (node (lf 92919001325701) (lf 14362001487) (lf 92919001325701) (lf 92919001325701)) (lf 130303739125925) (lf 5839167571) (lf 3162383)) (node (lf 99516339626131) (lf 33538661834789) (lf 105785658223678075989245982) (lf 3227987)) (node (lf 6375858207) (lf 12953575607) (lf 62129454243881) (lf 10201563160)) (node (lf 125906229436549) (lf 119311039013063) (lf 131407076245678) (lf 126455917625396))) (node (node (node (lf 112711552966797) (lf 15301640276) (lf 112711552966797) (lf 112711552966797)) (lf 7449468967) (lf 52232641372183) (lf 3178789)) (node (lf 10256632915856673923090) (lf 34638307680279) (lf 6913040483) (lf 3260781)) (node (lf 12953297041) (lf 17248559289) (lf 128108608659625) (lf 15436316774)) (node (lf 10847144912193109418018) (lf 1695949) (lf 9445818464107209818288) (lf 12214829110))))) (node (node (node (node (node (lf 548899) (lf 12885549120) (lf 548899) (lf 548899)) (lf 127005875314855) (lf 6241787981) (lf 974899)) (node (node (lf 385055) (lf 123159664394326) (lf 385055) (lf 385055)) (lf 11745452199) (lf 122060287959238) (lf 3211559)) (node (lf 100615985504407) (lf 531458844581576726) (lf 7181459491) (lf 3285391)) (node (lf 15101075609) (lf 680003) (lf 132506789388457) (lf 98967321215016))) (node (node (node (lf 2483200005) (lf 1597524) (lf 2483200005) (lf 2483200005)) (lf 468400752277372964) (lf 1695823) (lf 8389492828)) (node (node (lf 1187981) (lf 15436054630) (lf 1187981) (lf 1187981)) (lf 11216124826914795094032) (lf 6376087635) (lf 3244349)) (node (lf 12416393367) (lf 106115288703145) (lf 1062977070777794724) (lf 1105999)) (node (lf 93469629776035) (lf 112713432342661) (lf 68727060930661) (lf 12081004596))) (node (node (node (lf 1630343) (lf 13893173320) (lf 1630343) (lf 1630343)) (lf 163830319898658) (lf 62128917192721) (lf 3227907)) (node (lf 29138736029715) (lf 132503030800529) (lf 1826911) (lf 3162443)) (node (lf 86322065875085) (lf 1564735) (lf 1071984270166769830) (lf 10201096216)) (node (lf 125905692565667) (lf 1646665) (lf 62129856929839) (lf 100067638165556))) (node (node (node (lf 110512261177481) (lf 15302516836) (lf 110512261177481) (lf 110512261177481)) (lf 792728653582860428) (lf 102157552558725185994768402) (lf 3326223)) (node (lf 702645114753925252) (lf 32988906012692) (lf 53332622934096) (lf 3162463)) (node (lf 10671579287) (lf 12819292335) (lf 62129454227529) (lf 12215091254)) (node (lf 1368103) (lf 128107668906181) (lf 62129722499121) (lf 12214362166)))) (node (node (node (node (lf 1335429) (lf 123158187999296) (lf 1335429) (lf 1335429)) (lf 127005875364007) (lf 7315628109) (lf 64877763379250)) (node (node (lf 1695889) (lf 14362312790) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 999917878962077846) (lf 3326247)) (node (lf 118209782145171) (lf 101717107859607) (lf 59930162520101) (lf 3187075)) (node (lf 1335331) (lf 1613893) (lf 1049465172316979368) (lf 13087604776))) (node (node (node (lf 10000343173) (lf 15033983072) (lf 10000343173) (lf 10000343173)) (lf 101716168335525) (lf 909391) (lf 68726725247036)) (node (node (lf 1712273) (lf 1032316) (lf 1712273) (lf 1712273)) (lf 132503030849709) (lf 68725987057755) (lf 3211583)) (node (lf 14564139161) (lf 864792845495992488) (lf 1892455) (lf 15033491552)) (node (lf 55528894275619) (lf 918844288368394372) (lf 13429734148749317144652) (lf 1597612))) (node (node (node (lf 22541666230281) (lf 125357748158536) (lf 22541666230281) (lf 22541666230281)) (lf 11611234467) (lf 123709085556937) (lf 3293443)) (node (lf 46730922074117) (lf 3691421747) (lf 69825498701911) (lf 3293515)) (node (lf 121506572181645) (lf 69823350956079) (lf 1908841) (lf 13892780056)) (node (lf 125905692598437) (lf 44535120437257) (lf 69826438324327) (lf 109963242962996))) (node (node (node (lf 7379454317793767399558) (lf 16107823216) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1062946280693858444) (lf 51132995510293) (lf 3162391)) (node (lf 30238247673875) (lf 12349513892) (lf 141302345490641) (lf 3318163)) (node (lf 12953313437) (lf 35738356260913) (lf 57731139051561) (lf 13423050824)) (node (lf 56628003282983) (lf 8560262138234951729288) (lf 508966138500743216) (lf 13893025846)))) (node (node (node (node (lf 1335443) (lf 12885917760) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 14027432077) (lf 974903)) (node (node (lf 1695903) (lf 131956428636256) (lf 1695903) (lf 1695903)) (lf 35737416622121) (lf 119311441666201) (lf 3211569)) (node (lf 1253401) (lf 101167352037526) (lf 59930162274341) (lf 11275395112)) (node (lf 6644080675) (lf 46734143692805) (lf 7315742819) (lf 11274977320))) (node (node (node (lf 13221601413) (lf 15436636262) (lf 13221601413) (lf 13221601413)) (lf 128105521160357) (lf 1958095) (lf 69826907979838)) (node (lf 5570207763) (lf 106114751766697) (lf 68725987057741) (lf 3178821)) (node (lf 155037179559963) (lf 864792845361676440) (lf 4353927054535982596166) (lf 1106044)) (node (lf 55528894275589) (lf 56630687899719) (lf 132507057823917) (lf 1409108))) (node (node (node (lf 9740205143287027277828) (lf 13422805064) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 97318390292621) (lf 132506252353737) (lf 3211529)) (node (lf 10182981044251920580612) (lf 3691405331) (lf 69825364451359) (lf 3244369)) (node (lf 6375596059) (lf 11732417495893667069982) (lf 57731273498665) (lf 125354526933016)) (node (lf 99517413499013) (lf 468418346611163144) (lf 132507192058031) (lf 117659824472116))) (node (node (node (lf 112711552868493) (lf 1695870) (lf 112711552868493) (lf 112711552868493)) (lf 7449485359) (lf 50583239688212) (lf 3326231)) (node (lf 47832447000599) (lf 101167217803412) (lf 17248821469) (lf 3178861)) (node (lf 10537345169) (lf 4362567728) (lf 7047028777) (lf 14362574934)) (node (lf 10846928735012546469922) (lf 876621) (lf 9445818464107210014928) (lf 125356540198966)))) (node (node (node (node (lf 1089541) (lf 1695811) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 15906611405) (lf 7986798679)) (node (node (lf 3288473609) (lf 131956697071716) (lf 3288473609) (lf 3288473609)) (lf 62126769446953) (lf 119311374549144) (lf 3277107)) (node (lf 1677901832) (lf 101717107974297) (lf 486444291670442020) (lf 12886007872)) (node (lf 3615787041520735256611) (lf 97926090784102505085681668) (lf 1941613) (lf 126455112319016))) (node (node (node (lf 7231862348606289805445) (lf 1597564) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560081976655523119240) (lf 53331750395921) (lf 17248813248)) (node (lf 10134659219) (lf 132504104607917) (lf 123709890863261) (lf 3211591)) (node (lf 86871888846994) (lf 68723839311925) (lf 4353927053985891008550) (lf 11543969816)) (node (lf 95119098552483) (lf 127008023060679) (lf 130307430383788) (lf 15436447846))) (node (node (node (lf 110511187370117) (lf 14362992726) (lf 110511187370117) (lf 110511187370117)) (lf 130303739125901) (lf 6107603027) (lf 3211535)) (node (lf 86321931657349) (lf 33538661834773) (lf 123710025162911) (lf 3277139)) (node (lf 423372451913875478) (lf 12953575599) (lf 7047274569) (lf 10201579544)) (node (lf 8412526040113757855906) (lf 128107132035271) (lf 1974385) (lf 131953475846196))) (node (node (node (lf 918820095555379332) (lf 15435874388) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449600047) (lf 531476438915366982) (lf 3195173)) (node (lf 10256777031044749778962) (lf 30239992635415) (lf 7181475939) (lf 3309933)) (node (lf 15100780689) (lf 1153027620231119024) (lf 132506789404873) (lf 16107405424)) (node (lf 100616656707747) (lf 1679555) (lf 9445818464106941382832) (lf 12214845494))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x117440684971482079c0f8898b10252906184822901da012409846bb88da103430783a10b2e1ae435b86bb0e221c3c38686570c821bec00485af03d2089c11482a100ad28fe171862a94770024206865107421ad435e45158a2a28ea51ec8091006100251dc809100623040d481b3102214ac20c84009473169c3134a3791c6203a51ac38f0a59144e3f284ab0a261da428a87ab1466203c5188811039e268a519c8091006238a518c617059e18ac51788c108ee145c3134a2f85c6289409684710a1a183a512c60908da14724c2c1050915145640488031309144e3f2854f0956144c3a280d1118211dc0d48515071e204431385278b3e14b2289c0690a9e1eac40488030956189c2cf8a2f144a203422e8471071e144c40881cf0a4d28be3d5871f102615642a989031022073c4808269049a235a49ec3150626041c49e4a278b0e14b2512ca27144928b64c28600945705e40c384c2944b125c1df8a250981269630889a4945303b42404a2789320efc2008a258832104c1f44365877e150c24785c111cd0d8e1b283630135288e02280470a9528863c788e30ec117ce2f985770abe1e7a486c38b071a0fa22f9c5f30f210b0e161890c943f10dc21885fe943b11742414a1b87fe130250cc5850a45285e263848a942b06fc12782669427093c0d34a118afe1512507c463099211fa506c70f0c820022505c70d0d75282607b811c940f01a41214a05888217b2488c0ef023919663868658825b12d4313406d86422442017c0a9005e04b40364a038d2a0a9a4f0c9e105cd280619382f693ff0cfc40c49fd8da20fea4fdc1e7063127e6167830893ef110c1eb4913862e0c54146891293eb031409049f381a204824f8c9911221156e2ad839713de14ec29b81f30b8622f24f7c5030a0a22f24f6c4b508e527ae1df854293d303cc077864893cf06cc46049b5872a26d24f2c44107b1278e17489e18c1a11ca4efc1eb0a75277607b8623060d276e1b089d982720cf24ebc3b70a7522e615e82ad01350a9615288b90111197e32f808893ab0edc4e9c4fd0a6d274603e826c939f0224369870f0cb9273610383129397117423949c983a6271e19382ee938b076417a49c38af214924e0c055045926fe22084ec937b0ed42a149bb821e0c5a4dcc6170ffd1b2e36583fa936f117423849b589fa14624d9c1090919159e1ca85670a4126c628e860908e926be1ca8908935b0e5423b49ab868e0c4a4d4c38f08ed269e02a8120934b184c45449a38b1214924d0c109064a0c524cfc0d108e9267606882e89337162c300499983fe0c4a366c6e50c9b0fec32686cc932f01f4137499580aa04724c9c3a90a512646076811a931f15d422083d6931b042418b498b877e15ec2a448d38c42234a4a4c61b129126262ab81f1044d261e19e8167027d079606882ea83bf077c00781e4930b107c200498386520bba4c0c08906b625fe33187070d6125f62d3862892f702b404d40d78012035c320870f0cd125e6083809a92ef0d341b84975867e18aa164c2b301350ad616482b5013525ce056828501351b1e1d086c70e1e1ada321c6430d8e0fea493c109124d25c62e484cf0c7125be27e851a92db1c44322496b878a160c1e045cb8c3a0d342e4855d0b9525a61c5852a92cf027c1ba49658b2a166c28c496382d213824b0c45d0901257e1ea80a107a52576068895b85ce25663068474814b08f411f8325005a029403649578c0e18da4aac17902f6203a491c3271245254e1df849092a3093404d494f8d920fea337c66f0c861a8c1a2494d896a11da4a5c34d115d194e1fd86530da1245e1af89169293133c31b49478556026a4a2c20306ce0c424a1c243034209124a0c4b509d924fe1ae8314927b080c04d493b867e1d7249cc33f06ed24de1278268926b0cfc3e149338576073c12241c383860902498c1c505e924be0e282ee925b072c15d82449257081c12049298cea1b0e38386c2924f0efc246492583960bba491c2b703960912490c1ff062d247e27e85530a39247600e891b87160e341f7491984ce09a4211807e922f0d8404d49118406244248ac1ff06210a0e141891382ca026a488c3630621243e218843307e12436158809a92170704177441187e20fbc20883b29213117423a490781b60bc2482c2b703960c9c11d490392060adc15d881492071eac16287c09203073c2c4823e91ff072c3de48fd86560cb43e44827904e007247dc45707e123e6395885b01351a46383869091ef1f6c2c287de91eb0ca4195878a8d171c1c34548f381120fec32f87110d9123c607680c291df15f42a248ed853e23ae2e485ea91d3133c27448e7898e18ca472c1f10a71238e25f840091c3074c17745f38ac221422f8c2950be617c411381a90a49237e04480590cba1c3c32a48dd8c4214e4305830891b712ac31348d98d8a199e04486530ccd235e0d2821691ab05d40c4809a91a707c418248d1871e11d2467c5b703b21492466c6210b95232e0d982e49193117430748c781c20bc2462c07304dd192600480890c8a1c4432f46478012192432348c3859e0b9a460c2cf05d122fe06282f4917b00241fd86470e1a1b2a45dc089054e22e632e870f0d2922de0e581d90b1d22d60bf8171013522ce2c08207048522c61ca84708b9707c429c860b060907d60fa85cb0a71) (ReplayFast.packedGroup 6 0x1ed438c87af14561cfc068814d0f0a238c255873f11aa06cc3de81a901a21ed438c87af0f661eb426084030832107c29689cb0f72295423986050c4e168c2ca87c10b0a15e43e284a1078618cc261c4c7090d0536190817d02de27c404d4145828a053450d411182220c520a6ca5914560afc15b84c508061b1c26184ab0ed61dc43bf8a210e7603440a64a5d86460c52210c41f084209aa52cca2b0956131420f842104de06a446a873a94371da40a2c1450302286a519c09b145f010c0228310943728cc0a244f58bf213d42fd414d9436189a0a2c145021a0534022804306ba0c620a6c145029a0432516c0d105cd286e2d18a54931f104c20f85fc92d3034408d48d581a2278a1e4c1b3113d05361ae8a58828b043438f88190c220f2440788071002291425586270b3e169c2d585a31022053446a84c10832051419e82550a5523561a3836706d218dc31a809b09a6132c2e6809d11e50f2608688190c2218fc40a880f0e3e2914255862b0c4e167c1e4880511aa240c16082af0f16026c1b4813909820cf420c82550a5620442b681b313c60b7c51748d5948a286c2608413084228b42fe826b0afe0a2c2ee43c9901e2064308810d102a1c7c52284ab05b60f24406814d12060b04157809b02220da418a816d066d053625586270b3e1c7c52284c1132e06a44f1814d01a21d12279c5b70a590436279876309e61ed43d788e30219156e22f860e89e7043448084ab14ba13cc086898f12d21b1c39d876f0e2a03444f181a90c4e167c2ad877f057e09a412688d48ab712ac06889e3035211dc1c783950ef6167c296839108e6117c23087710ed61b1c30b85a314aa28842be877d0ab60f2c4f9496992d2211c40e88e292d312ac4b4843508661d3c06889e308e611dc0d4845d08c2117c1c783950c4e217c433859f0a5a2984531c0ed092129861ca88670722207c2138617132a04743ca83cb0b0e15f4437855b10d525a625588e30e920344460847703520e5431388330b3e25a2480c9010ecd2976515898e94ab278c23981b10356118422f88bc94a7136426a88f29463079c0f8854d10d5263e08688031012238c3b446d1944a11c2086c4f30956043452987bb0f521cfc0688477071e185c46081a90f6228c43de89ed0c4e167c296845d0f72117c230860909421f1452a878500aa265436880ed0f82263c1da848c94ab153c1c887b30f5a161c2be87c10f7e156c2e48539079618d4180811c94a728ac3d543c988ba26dc26783c88da315dc2cf8a310f7a185c3d987ad118227b423b81a9036206ac304846108be0e3c1c880090a5a19442bc86b50f7e1b440f885390b2a0fea1e4c4e7079211fa518c56b146105260b7809a821b13cc0868a530942052402180470e5e1c4c06889ed08ba123439641498986052452c4a5394560432528c1e9033d144e31a85c10a9905265228a55122d043627984ab0e3e1f94402880f0a261d1406888c113da06a422e8627101a167c08681490f16254602a89f2829326fc481410d8986291450d8a5104de09a4039814900f20934127801d013604340614513901e12ac28989bf10291456230860e8a27130c38f8a450a260b04157816d0135144e261871f148a12ac313859f029b05340bb816d12a209aa279c51309e6145451584ab0302294c39d877f0ed61dc43b080d10ca7278c23981b10356118422f80090c4e19442d185ab0ca5294e39d877f01a2278c23b81a9071e189c2cf85a70ef616242964a3b8f6a1ebc47149018fd21fbc47147238e461ca4200467f8d0e1c4433f448f877e123a363c3fd0989145628984f3078e12ac52e85150f5a1ecc3d487c10e7e0344460847308ee117c01586270a2e168c2d586c707f5145625589010c0a185c28a87429203291426183c7095629540b78901056e0ab451d809a920329541e384ab14a6240451d4a5394c2294a51dc7210e5e1cd4389871701a215cc4f1847308ee00ac0d584610e3a28c451d812c92030104022872f0e6a1c7448087310aca28c2530ca4509560d1c52a89170e5e1cd439c86350c4e297e2f0894094bb28ac2894a5b83ce07c44c587be94af15ec2914a4f85320a841ac897f92fe0222331c7070cc528d623e853a89e712ac27984c31456293c51a804114ae29660be8a5294af12ac2798a2b149e28d40208a45122e13cc52ac17d0985293e3d4873f01a223040d48477071e189c2cf85170f7a16142964a3589e628ac52284c309560afc0be8a35029a294c38e871301a2293c4604a53898629140a2816f0136093419e4a51895603140a789e3149f06a41378a4d8b3e189a51ac2bf149a245c38e87130e2e034446081a903661cc423b85b70b0a28d2526c58b122e011438e8713047e03440d488c0937318444dc4a4b83661ef2524ca3508ed291e16788d2948b0ff42604a41859e0c12279ca410d7613cc51582bf0c760b6c199818903020dfc38a8916921b16e42fe44f38d760afc2c584570c7613cc4868a2c9487034439d43b387160eca520c7b50f5e238c3b14a3f8e2a05ec3894a37836625ba35dc1810ee5145606884728a27202440184010a261e2c3f282db065e14542b688110f5615cc40a85b70a9e106429145159012200c25587690a2a28c451b45158956189c408851501a21d1406580d3018a0b3c30b8801078e12ac51f86bb08e2)) (q (ReplayFast.packedGroup 6 0x146a585c31b05dd2c260ac811a960f0b4416981b10c8e2ac2582c37716071a941a246e595a611cc57086e49603089c011822a95ff0374072872495fb1914323865f0b8e1b2a57dc2770c692be602a822895ef12b42744af58a0a14ea579c31b05e12bc6214842f0bd92bbe203840508ed2bb6025812095d70a6413d827f044e145c2f54ae980121aaa573c429085a13aa572c40d08ed2b8e025802b04592b86239840b08e91b9632686e509791b86569865d0cc61b8437684db08ba2424239840b09792b7e01586450d0d2b7656984da95b70e1c1c18474953f15ec54f4ad98dd2136a56bc29d06e92b560ad811a95a7117c251847295a3133c0804acf88ba11844b6c96d02012b3632e865f0d6e1914230847308ea102c1d04acb885e10b43194a61870e2982564c5cd0c692b0e3ca8ac2958f075c17b4ac58b521b2a561c0110036006437a4ac18d1207f255fc5c90c3218ca55ec4eb0bca18e255dc5a109fe146a55cc45f095a11ca55bc5c50b4217aa50cc3a51431295e1d28a568f9b00443e64ab583ce03b418c49d980222762559c4d302012ac61a783510c9d2abe27e85570a352ab632186d294fb1f4c53e4aab81da0472554c7ef0036004400c8718954f0a340d08212954b0a341094aa383b20bba550c543153a152254fc3bf1316150c54ec28f0bb52a6e06580d311792a661ca851c952f110c21d8a8a94cf18645334a958c9e1b041dd4a938c4207c42ab8a9189fa14ea547c56f151b0e544d84a8b8996134c4794a89809e0482543c0550aea08b2542c1210236013c4f44a83809608a2540c46101de02f2527c011149d29fe230847294fb006c00c80110e2129ee06e82f094f310f44794a71876a1222527c01900361bca519c29f06e9276600d80190e0d1f3600d87cc929f07b44a7496b8dda136a4a7c1e913d1236621588d90779235e294852508360eba421c8930ada1e6a41fc07304cd20ee14d85a311e51ad61c086b50c9120de15c82ab146520ce12781bf03fe069a12fc25f04ba00fa417c2d105a6191a15ec13906d20cf2156c2ad057a2082415c4cb099e27f4326869d0ca2209e280860e90471e742d387a09043245c4ec809a903b1d840d9877a90070b3c18347e990b6093c00887cd80321c523d7c24d049e100404d478f806e01fa3b6ca0d0c8e19f436585ad03751d2613582670b6e006c00881e28e6b20240088809049e006438b47318c4629c200ec73500391cae39787cc8e4f1cdc3d747258e261d2238cc71d0f1d1c5e38f876c8e231c6c38847158e56209a387c72d0e1d1c36399870c8e0f1c5438346fd8e621bf237cc7390df11bd638b86f48de71c6437946ef8e4a1bba390c43312d51ad639386b4871b011c1c643818e420e02373c04511ad0f1621983c4878310cc1e043c388660f0a200c7290dcd0ef621583bc877710ac1dd43b988560ee21dec38507790eee1c283ba87730e141dc401b80361002008c0110801006600c8400803b20ec00e47cd905e00723d7c83f00391d263a4801c8f1f1fa400e476d90060072388c7cd00391c3e415801c8e1b20dc00e47078eda007237ec83300391be6421801c8deb1e3c00e46f38f5e0072377c81d00391b9e411801c8d6b208400e438d871a00721c0c38100390ffe1ff801c87170e2c00e46518d6a1942359c6b50d651ab635a86ac8d1f1ad434746858d6a1a1233dc6b50cf519de35a86768cb71ad432d43fb8dde0fea044c6ef0111002637780088c971c1c32546df8e0e1bf236cc7070db11a6e386869a8d3f1c3434f44678e1a119a344c70d0d111a0638686808ce71c34339466b8e1a19aa360c70d0d81198638886608dbb1c444a746458e221912367c7110df11ae638886b88d4b1c44352465d8e1e1972350c70f0dcd142637a85088d3f1bcc28444678dba119a34ec6df08cd0fee36783fa85b31a8416c469b8d3a0b62332c69f05b1198634d82d881131994044465d8cba0222327c6610111002632780088c97192c00446518ca200221b2c57b06c927be14f8a4e927b0c9449e414d885e053248dc38913dd104648d841083eb18840fa496f8aa625ba4b5c38d12d524ce2c3893288cf0e1c233450987121422225c42908950e861c183a08bab10bc2ea44dd885a137226dc42d09b50e8e1c183a2873f0e0c1cf444988521122226c429089925ce21b8972875f0e2c1d7406b808201aa037c04100dd116e218845a822b010c08a41138086044a46bc28711ad08560228214842701141094211808a084210bc045042d138621a84e0875b0e2c1d643b187160ec22ecc4370bb1176e21b85da878b0e341e243c1871a0f022eec4370bb90f0e1c683c294ef0a2c129402f808200ba4b1c43512c529d62e48a7389fa14e2538c45d01ee1202331c663011125b6004896d0ce1194e25a865294df0b4c16881b10c8d29b631a85eb053218cc2f5815d054225fe4bf835694d7081414946458c8a0022534c39507a9299e2e4863494cb07c41144a618712183a52cc56d0ae6227a52ac0ed091928ae1ca85209443189c2378520943712d44f14283815a0a0a4f8c2810626049c18c48e3896a18aa381c33706251b26305851a8c8300ac00481bb0c821c3c33e46c78a36131630582e8898304b4407441f85820abc04d414d87f6175436487110e05051609d80c2821b04340a287ab0ec6) (ReplayFast.packedGroup 6 0x1c821e2c04707890f0e02383c298ff21dc0088c7e991b12645cd4c8b834a084a644c55d053e089a600c04f0096300254cc4fd0aaa2a62643c0c50261321607181d105e5320e21c84ec99030e640db851c98ff21dc00d80190df131d663a888898bf12d44ba4bb99772120a22dc5890752317c22d852c98fb081c63c4c7b86ba0c4a5cfc4cf09962e7a158c2b102fa0d8a63cc57d0a9130960d78c248783011c1e04c7784060d9c18942b186fe0ac40a44c758b922e4a548c555152131ce087849098e3110c2764c6f82760542636c55513af13f44eb4c6b98522fb2634c44307b10e4e1c983991179319e18b816b062531963ae8741067e1d12629c77b01ca314a631c043008a0c5a630c0dd05e5016e15c805b039a091262fc06107520fb262ec207062d059e0608166987b30f43ef4c5b8c320d3c2e9863498b3018462bc1d50489116e20a845a98ab12d4267862709ce17845c94c538dfa03743bd4c51868e18da627c6d30895313620d83b29787133c62685c903ce2f0a626c5c90c3630e2625c293029131261ae837e988f169c6204c458c3a2c4c32f8c4389a618da620c4fd0aa2146a61fc61914e930f63ea87d90fb630ee2d3812c987313f42a8853880630ff4218843300620fa2085c10b0629019e033824482cf059c08a4be1841a0c5a2a0c541078500c601883b296ff2dfc3aa887b0f36224c2b78be0986f003400b81e2815708f4055824093b31dcc4ec4c35867e30ce14f837092f705844bd454b8b060efc2a54c31896a189c4d488e285130a2414681a6985f07241774c2d8652241a602cc05061130ae0d982d3018e0ba2614c5a50c51309e23a86090a31309628b8b2108be11d2611c69d0c1d2d9627f8b64873f283435b839e92570c944954c2182c604c260fc27509da13a4051815d0c9d307610383250625232e30588ca98370b94305851c983306bc3234c178af2233a0a4c17d0291305616283270479304e15d8996851f262c14789ea9823027c05085ee981f02842754b6996d211fa606c3b708fd25761ca895c98170b3c1724c09857617e2603c2cf13b920ee15185ab107519260f681e90c91301610e811c980712d42744c0188aa197a5ffc60d09052ff62d281ad11792fee2d385ea97f304745fbc0c9019e19125fac0c902392fce25888f296c72d8c08f4bf188aa0c225f7c1f1069a18745204be9859e2fa41b84bed8c5618a42078beb895e1b2a5f4c30504360b92264c4d1099223ca5f3c2eb05ca03344174be58cbe193c322882f018e0b9a5f1c6c905c928de2d38a3697c30e54262453f83ce14fa5efc1b30a412f761a7835111e52f6e2d1862897b320ec3144bd78b9a17144794a6f85d629bc1734bd588ba03444f64bd383ce14f25e8c0b301f92f3e1db83d6979b154430c85c913a529d62a88a7493ab186c2e489d4979700a406b4bc9841a0c625e3c1a905e917962f28634978b0edc29e4bc386260d1c31c4bc188ba11fa562c34f05360dd22d0c5a115892efe1cc882e977b02e407e4b039606197a5ddc0ed09112ee6304853694f3111c53c4bb78c0217dc14285dc955f06cc5574bb58442048254dc4ad09662a6a5d9c3b70a6d2ec622085750bd92ebe06889e6898b03442624bad869a299a4e0c56f13812eae0e98a0097530c24182864b02b219d407f40eb826205dc0754ba78c8a1afc1dc445188a21092129c28704a52e960db82e8974718745d14253834a094a164c2c705912e8e167834d060d13160d984c517392e860f389aa973f0ee436086ca973b06cc28e4b9b88ae0fca4bcc32306c60c4c18a820f12f12e6618f8316921b03d4078864888ab0b5416b864485830b0422a890c972f07c41154b95869a187431b4b938c36133c319428f851e08425c8c1d909e52e3e28c860908e12e36258862a971707640ee81c9170d2e260ee86f2970f1d8c53d86f296fb1df40728b7c970b1d9c07287189707037417a4941888e25025c0c4b511d12dfe42683bf110d2df63be80dd0e192dee25a84ed08e210142254b7988c211d25bbc15b09d12dd606289a896e7039406e871496e309f413b822696df06f41144b6d84ee05325b5c4ff0a312da6304853a965b283459645c78532171a5b3c22703ce0c4a5b2c6cb0a02191a5b1c30104552d8636e8b13159223ca5afc0f302352d7632386a706812d6e1508b1296b313fc55b85c50532091c2ce4b57881a1bfa5aac297069e0dc25a9c20d0a892d461ce81b513612d3e32f80890c8a1a641548b268dff16bc1fd86fe969b117c2384b4b907223ca5a4c29d06ed2d1e079811e968b01541ea4b43832e183a366c5c50c6912ee36684ba96831de406e80e50e552cfe02a83d6967b12e459dc5ab0c4d2ce618d8af305de07740ec81c90de603743b14b37823208a259ac387070611c2599c1d90f512b8e57183a0961b140458649a98b3e18944d4852a96632b6c47945078a0e183a597c65d0d2b1a54154494f860a253c1834b2d8cfa06f2591cb23023d2cae02581b504592ca603c803e964f08b40c8822a964b01f421245c78b8e17aa591cab504552c862d485a10a2e27f43288461019211d24e7c9cf08912c7e439801b002200643934b1d818a2a223e6c85b0f992c6e1c7852a963318544b04b1781da0c5258ac6170f8d2c4e1aa83530cbd2c460d986c6961f20bc3654b0d835a))) (q (q (ReplayFast.packedGroup 6 0x26242ef870293131f6c3ee89890f8d2d4e0d48267055a20440d987c89443038417b49db868e334a4c8c927186a299c3f14927913a06cc3ee48db86da337461a87dc861715a40da839d107d0c0e18586070605208e25c86268b27099c0d382810599108608a80e9104233b41278ccd19961f6c131c1c505ea0bbc0708334822b03a44108ae9049e33346658263084206a40d98811067e327408a4421849e33346658ae901d210842c98703867e302c3fd8ce50fed164e1278ccd1996208440882630842205457480e90fca202c2b485a714422302210cced05b63334127801519e61d22142c10d1015098e4108ced01d2093c6668ccb05b62ba43c58789067e098c3a4829512ee1e92131cced10450456133829506e103a66768ae9002a093c6668ccb057a03a42108ceb0842093c0748295199a332c4108ae9022a24e440841158842093c15e801501d2107c10681a7199a332c0d4882115d204544408815067e296446582eb0a3a11bc315411595d200541278ccd041a069c0748263022a0af420f85a700360a145a9854d07b60f7c46d84248843093c15e801501d2107c6668ccb041a069c0e281a9104233b457487db0fbe1f543c387e30b4e15a4678812d06261f640bd8336822b093c15e801501d2107c6668ccb19da164c1428b5281d3093c10681a7038a20846768ccd19961d2407481150782164c5a985db05222f241898109066d0456074824f199a08340d381c519da1d2466585930a9103a6127820d034e07146768ccd0e92208407483bf0a9a176c14889270e0503a6210824f041a069c0e282bd199a00540078017022a0d9c19c809b02a205dc0744115841a005c5e48313024e0452210c24f0842006a4a9c7970ada21f2410c015049e0ab46768ccd04ce07143a481a9199609ac2cf882113b62ba40c7818102f20524270835f0526006c19e85c1080633e44a9816706322eba4a9c47912a61f6443d875516fe03444c8849092a709ac2cf8cfb04ce06a4135859f12a604b43a8495392a604b43ea4953825a21f40968859104a15a431384af12a603340638651157627f24a9c9a7109226444a94cf991021f7c44b875b187b034450d4baf987a33e45d74cfb825a1e5a67cc12d110a2e4c43c4baf91261e6c43d87f5175e1d5267bc60b0c060c12142c2850bb52ba65748cf7191e22aa67bcae9002a093c666826b115633ce20f8c4182720a0c19e4ae9849e3334665818f19e62ba450a826b04ce167c0d48871114222bc3d18565053e08b41138c410bde17ac51980a10b9a0d34560cac115612ba657488ae99eb191436a844895d333cc14a8cf5038a06fc0d08ae919ee0d1c1a687fd06260c64093833699ef0a541ba8cf299eb33cc1278ccd199609b42cf88a1115e15942f585c9114e069c10687fd069a0dd2679c81715d300541278ccd1996063c1b682ad142a099c0e28267035209ac2cf8883107a1f8445087a30ada338c5ef860b11960e74174834301962ba2678c34719e228cc3e44cf18c221f443e5834706da189c31483410c6e18d435484a30b8a20fc205864c999f333c3ef4cef867e185c5f44ced8402284a675c2ad083e1e2c411c82319bd33a60d48cd899cf0ab420f878b0f42339619f897c928f005450a82b9128d338e13582670b3e06a428d43c98f420f243ef4ce199ae205266eca6719b9337e19f862899bb206461a87e299b728cc4554cd98f3a1e8c3d08c470f3d335e66b881297df22b43ef8bef1029335e3e48a371021335644e87dd13ce1fe25f7c8a517de1fea669c7a10f4a299c3cf4ccb838e332c1364cd18f360a7c44b4ccf867e0dc2666c07d00351d2613585b90e91332e2dd801a99931f7c53387dc998f1f6c3fb889d17de20422a8c551198e22742ae889e998f155c2b488a48aa31e743d085510f3d20fe2d38520904306840d2820b107e2082662c90d023527de02989f69987054405380809983027c0904c2581a22e9461282e8997f033c5a84cbd819229fa65dc5e109d932e626586330bc2139a65bc6a9068102f607880bc873315cc02a8a87045231042908b0d05320e64322868703f932d606281a905ed32ce1af833c99631c743f7817d122e1fbc38e816f056a05243d4824d067a050c13585b9155132be2b58cad872a309a599cb3305e932ae03c826e99530bdc0e587a8994f18dc13f8632994b1ab41a04ca383522dc2650c24d04cd327e331867502013276451834d0fed326e19f8be69933015408f4c97836206ac3234c95838a075c3934c9392ae234a509c1bf14253246167862103e20c22647c5b9163d20ae530882a96c318745b04c1f809e047a372cadb0dc92d2e1c28b4a959f0e1c567490f8192243a609c433086e151a415c42d105529b65658a6c97b30a8c5ec4acd95b62b325b0cacb16c11b8621686e08dcb10b43724afd885e2bf25ebcae7183d2bae2b48aea87270e0c1c94a97885a2a5a53cc42f17ad10a62148a78899310b42644a53885a294a5dcc61b0c652a2e2168a8a973f187c5dc445b83aa116a5a5c42d173d0ac619082b0946f157451b439f87060e7a540c86d1695244e6318912924f125c49349d58aa227524dac5b918250a3e2bd828e921f0b5c54045558aaa26d2018c031121d31662c48c58943316d450c4aff81c22bfa527c7b5149d150602285408f1f10743c74721808e) (ReplayFast.packedGroup 6 0x2a24486491995e221aa12fc86f04b316dc3da4233934e1d3a016c86f0f6a323c01680618b3e18a2016c86f0f2a1ed403085b710ce096443582bb0b3e10c421b896f005a097c2ff402f82761002016c02f0f2a21bc3da82bb0352099c030808f0bea08fc016891904661f4c60a8a15093f051c17a42338f2a06a443787b5057601842fa823f009208f4647833f05c6202419681210e9d018643787b50b6e219c3ca859f00c20aec21b84310bfe160412f886a80c31e5443787b5005e018411987d280c31e5403086130c2e127a119c5f50b6e0aec0e58097011e099c1198919001a00b409f8923142908ce0e588670b3e10cc218807910b631344e38a150276051c20082f7040208cc43583ed0aaa211a50ac099012e0cf41b5851f863a2492030c1e710de1ed42db8867191e1e5415d802f0b3e0ff4314833f1012276428f80610fdd147e103835d10d60cf427e85530286338a030c59f10de1ed464785b710ce21dc314833f101218ec43183fd13b217d43ca82bb005e0b3c5208309068e0d4c19e813b143e13fc50a8433086225bc28d851f10d615ac1c78ced108e0fb40308400943f0ff443787b5191e16dc433859f13b200bc19e813b059e189c25b84b5095e1e5415d881f142a25bc174886b029a02cc67686330802007c4154a158352050c133458f81660c2224fc86b040e1fba12ec31d05dd09662c08c12805f00bc3da406f83022762017c06f10de21cc2cf8259005e287c5408259143e16dc2cf886710b61554423803109f218fa017c87310de16dc433806f0b3e17d4017880904ba0eb61d6887684bb097c437402f8b3e097412c85b70bea14bc24f87ef0c421b9c2a7886709fa207c2c7858b005e211c3e982cf0c1e25bc2aa8c810c52189c0d782e3094a164c3a7811b01de03dc3258c228b1f1e540f888770c42153c43384fd0a5e163c1e3853912de146458681b503e218842e986270816164c3a784fb073e208616b80ef061113ee40f842708de2a1224fc86710ee127c4048c4906360c843e98aaf0f29127e433825f075b1e542a7886709fa14bc40f8427086210d41fe858f13b2216c62d896f0a322c343138947036a12ac237886309f6124c0bd885f0e9e2a24662425f8b16211c2aa885a80df0ff4437886b142a16fc433887310422bc42a7857f0bea160421a859f0c4e12ac423824f10ce10cc047843107fa251c4ec886310b60eb427d839502f6127c613806f18e6031412f840095e310dc2198542942b16dc2bc8253182520863f7887310d621bc2cf83fd0a1616fc12c88210f2a160421b84310bfe21dc60981e7142a0d344048a818c76251c4314a1587fa251c43189d909f228541814a3781ca100250ac0ed086610d4244817b10be03dc3a74947825a216a410c3fd0a1616fc12787ef10e6167c04c8219042221dc435886f182615fc423856d0c2e207c313882110120d3431a86370946216c1ca84b916d614640a6827d19ed208621984350b261d3c02a811f01da1c0e07b849110bd164e1fe817913b100be60a8a01120a162c01744c1913a31d444943c998ce31dc04d42638fb615b43c340ad842a20846768ccd049e098c2ef83c9038a02b413343c9842a0454074882119da1f1c3c387c90fc60d345194263842a04544108ced002a093c666801b04c61f7c46d8c410e91098e0e2826704da16e4056c0ad0b25085600a824f199a332c574801b0806085417c82bd128e236c2a885d904c61c0c26082950792071417782f504da164c0d3831f018a167c04e81e7142a227c44088a5115a205427e834f0c320d4431384b10a72173c5404a158c4e17ac578827f142a1724409887f106a0d442588a78942b1d7c584898093b71e943cf88eb0f410f26574824f042a0054666801b057a236c2ec87030982332c4a389db002a093c6668ccb15d2085415e89470036236c2a884c1146e0a5450a83c8946f1e746738786942b06a4136859f16a6249c31485eb067e17243f149db99b20a544ed49f193e225ea4edcce112721f6c3ef8c470fb9130600a824f199a006c10a82bd11b6098c1a385d90e062ba413381a1052622d4127826b0b3e276c260880a93b7093c13381c504d6167c31389db096a337c3ea49db849e099c0e2826b0b3e337c3ec498991021f7c62f889691b7107c2dc826a84c733341278215057a251c5748015199617643818263038a099c14a837513b5098e1318cd91312167c135829511b6276e409881914ce205246dc8db199d2646069882e84c706a41e4826704c626445a9498999b2262446d889f114a2abc3ef470386ba1c0a4c4c81319ba205210ac01b002a093c6668215055a09ac2dc85d90e0605f448b4703849e333400a82ad04ce068462542158036005466682150e060a0c1278a1504d616e44ed4703842a006c00a824f199a332c19e8139128e1e2c3c487a5069a098c13582670b7233a2131c41f19a5085612780150432098c381821513120cf409c81a7083e07145f7470384c6006c574824f199a332c13582670b7206a40e288150e061f7a4c4c0150505098e10c8263131108561408214931300541278ccd199626245a98927146e06cc3e38bad0fc528de66388a29313093c6668ccb15d228dc135859f19ae0a7c66f8988946f093c6668ccb15d20a544c48b7f102228dc4094b7f95d233341278ccb052a)) (q (ReplayFast.packedGroup 6 0x2cf440f84270c4e04b42f585ef096211242e28aac90df0a5413387b4908f0ff44ec4431805a177c3948097011e0ff43d7807901ca09bc4e285bc86fb133c4b0425f8276276210ec0cb05cd0846280819e834b069410840b586fa277442f402f81da1212016c437086200b4437802f0bee17ec12f87b5005a21bc2188437005e17ec2fb863b10120a541bb802d10de10c421b802f0bf60aec2fb863b1012287c3a7887307fa0cfc3e989d9155e0cd442d8437086200b443785f70bf60aec3ca8433086a02d442f821d01da121c2498c99108d087621a8433092102d617c863b10120cfc3e98a2b05761e5414a8433086e11745188847119e219c05a854310d502d621984310ac22cac27e860f043a089c11581ad00922bc41f680b511a108760f58af1016a02e465e811d0c4a08744b74af1903e192c3324a3180aa15dc11581e7182621ac1db83d5071e0e545c88866943f287c1fe817b13b1287e3da886f005e00b421884370bf617dc15f863e9407040c18b425f84be18fa48cc93f0f6900be0178872916324fc17a44a783b6071c200403184d209bc03c87ae805f1ed4018802f0fa60cfc4378975094e28ac458891905d6034c42d4919836e06c443385870f2922de258885a91630cfc43b8cdf081e2cbc3f7886f116e138c2a7802d103e1ca42198097011e10d41fe891905ce0bac30582d105a620bc0d480090df61c1434688b107f2128c2d789d9194e18cc0d985d50f2a07dc134826f0b1614ec03c8847076e1ebc4a3cc7310bd22c6375881f084e22c248cc3fd10b603444ec817b0e9d22c63658595128e18d4319835109b5129e018802f0fa6218c48c897484ab20bc172402f806209543f788b10f6a129c01748b1869a21da253c3fd006221bc12a87ef165e276457889c510ce18945e38a1e805f0ff4018802f04aa1fbc4ec8af1138a219c31384a70b5a280a253c02f10c60ff4018886f145609544ec8aaf094e18dc43b44a78fde0db425388b10f2a0cd4518885f09aa21da518c433086a10dc24a848901da28c418148b18b0e162c43388471162216a501ca2b103e109c5a7808701060dd443b86370c6a056c2ca8b6d0606190c0f88a02969f0dd44378a2b0a9e207c21388770c6e18d42ca827716da23cc326829d0146027c376879509b6162c5e78846965f21dc58ec34d06e52bc6018825506da038406e80e508020714016886f0e52025c0478aaf0f5e0cd415d826884ab00bc431802d0e52025c04783fd0f6a2764557825505da037407287af029609b212ac2f5155e075c0e284010276095419e830d01850956016886f086210dc12a4aaf955e0bc212ac25504b617f427b8150955f0374072892f0801251e2a785970b2a169443385850af2211c5d9886a916f0a541bb42cb863e0bc2017c87709c600c41b6802d10de10c421b863f005e17f2119c1f1060500be1b68099011e00bc43385870b0a15e43ca82cb108e22dc1fe89d905ea03140708232805f0a541fe87b505761e544ec894706ea0d1c1a6802f0fde09643a788bf1511251e14a881f06ea0d3c4a3885b0b5a1694531ca8b180500be12a81c503ae00bc19e4259863e231a018c02d10de10c421b880900621e542c385810b160b14433886b108e17f431d886310e61e54404825910b528060e68caa8b270734019826e84b312d44718395135a247c06282e3035228043e94031901200b44378431086e0964018886284b321cc12c87ef0c2e153c43b8a630b261d3c55780f70a9e09643f7861710de21dc2c9874f155e217c597863506fa29043e98af10ba609dc435822b0afe2c5e02a884695e303cc2a7881f084e300411481a915e20bd458e8b16965f164c3a782590fde153c30b8877155e03cc2138353169e08a4113804f165d2d3e2a78877155e0bf41a980ef01e6207c21381a915e22c5c544804f018a2d8c05184ed05ea12bc25b84b50fa606ac171864b117a308c2cb8628962f03bc079854f10de207c21389e9035a2d3c43380550b0a211a578c427004e2c045448b2e955f207c21383090606307c1a98355188a300422a8229004e04722c9c59310112a0623d853a94c709643f789df83ce07c443585f5886610dc2a6437d886610d4531830684b3202412c886306fa217c43b88731702216a1bec54f1012164c3a7825910c610cc21a847918e6216c1be87d306361ed4551886710ee32fc4398611025a16b42d285f5018a0bdc49fc1c503ae10022fac86f10e612d465e854f103e109c55c89ad13da22f436e88470c121afc2bf83b913be21aa1bec85b0f6a0344404802d10de10c421b82bf0bfa0df41bd83ad962e046a12cc86f086200b421b80318c7600c2037c323021224fa018c25f0bf900b643782590f6a00b4037880910ce21bc01885f50432167c6478a1f035a06d454083ad10d52a062a7881f084e0ff42bf88470c4e276442d8947072a12e4258886316d6309c365864702f603243a74a2b8c2221da50fc54f12de21ac2bf88471456216a037c8730b3e216c1fe812d00de218a491c863123312d442d40318b3e21bc01889190c76218c4a38872923310c421b85ff04bf0afc3da403190ee21bc016825f0f6a323c40488670ada167c40f8433084e10c45868627123213f44b78c5b0a3206d41c7894710c6216c2aa846f108e00c424983ed0932217c024874f023a) (ReplayFast.packedGroup 6 0x26a053c15102c6029c0c646058c0a20dc30881810f0521be008801900361c3a42fc0190022006c395460590be21bc06886110c0a27b444d486f8c2222ba435c5770ada213a433ccb10ff5139e22584e690c7006400d80110e19217e308888490b7031408e4847867e0b9a41bc6110c0e2214068842705cd207e0d483c89013079c1a383108fdf292c3c244dd89da128c26e43c98b3e1492006c00d079102b600680ac842b003410a47d3801a27c23dac00d11b510860068420822b003408a40e9801a03a2161c00d05851d2600687488f2b0034665478f801a2ba23b9c00d12f50ac600682b0829300340a4474f801a25e2164c00d0591004600680108033003400c4729801a22e2381c00d106d0ab600682ac8037003400d4363801a0d8a141c00d05051aee006893c883f003420f45f5801a244a15ac00d0569171e00689168137003404d45bd801a22d227dc02d077910de453833f102510d64b1848a886724d43d544318f020cfc3b4442793fe22ba203c0a900d510063e185b711550ff6023891c86d7087c08f430b89d2101c275425f8ce604020d2c395133d051e51681e50c1a065423a802b011e2f9205ac2a306e9025e05085ec811f0a8c1bb400d801a21ca03fc6ad068500c60f380ed062100b632886c4801b21dc01685df001a023c31e400d80622024006807f0fa60c9c42d802d0ee6023c4318c3b10ce074c617836b1755023e01886bb101101fe42d802d0ee601fc3088031101200343da82b706fe06041a388630c6a297c096407f805a00c4404800d103e0cb4190874f0fde03443b98b3d0302046c43180f3025a250455c85a316c101860048683037100c60308031034a219a030c031005a177c1fe85bd06da0cfc3e987b50ee600340e58729012e023c5c182f501ca1ebc50a814704d900c600680310fde0c2c19f87d30a3e1ed2018c36d001a1ca404b808f00620cfc3e987b50ee6074c4e2892501ba03943d78401142a051c0d3823104cd00c600680b503a6097c01882950f6a01840068729012e023c1fe826f04d2164c3d78b8300fd0036006879484bf02d40d2825f10cd0c2e05a81a50616219a1b5cc61146d0c2e0068795059b0c7447041a592fa00b205ac7d310ee02d41a683510fde06944358cdf10ee00b440f8427157e0ddc31584a3107502d63e98877005a00343ca8a6710d606943f7861d0c5229042d381e7016a219a0d2c02d001a1e54219820718f225f443340b58afa304a04cc5ab0c5d00360168873016a1fbc0d28809053e00343e9833f006325dc43b400d8f6a023c10c802d0bbe02640d282cd016a0034018809707fa24fc4ec843106d60cf20d2c7b5061600340d288b10fa50c2e00681a50fa624fc1858729011e025c3d783fd01ca2762185c1a50fa602d43f78031086610d419e834713be0bbc181832901da1c0c3a742d981ca01e40a841a5816a1fbc167802d0c2e00c42b982190866026421a843713be0c24520887701da0d1c248833d10be06942a6886b0b922afc23e853c816b0ff44ec830b1012060418588090f6a1ca40478097001a0d74018833d0f5e01e405a8a4502a102d64318729011e025c006830b10120d74018833d05b21f4c3da87af10e600b406f874f10b612d459e8cbd01690b6618582d910110c2e185802d094f0a7c1bb430b811e086401685df01320db4166829f001a21cc1fe833f13b21ed43e98259127e1d3c2188a1f04d10b6600687b5127e2c2a006c3fd10e6129c006833f1012276401680b105b2189c2d5885b02f21d3c05ac0d101690b661fe8873094e003419f880913b2060449140b5805a21cc40f84270c4e235423985a3192e117c365400d8fa617d400687d304be219c0168a3910e500363e984a710e600b405a80b1001a00c42b9881f084e0ff425586250bea276466189c510ce2c3442d84b5096212e418588630012191c0bd86cb0e9e171c5b584ff09f611a416c860e8beb0ff43c744a790e600b41fe84a70b4e219c3da85f50fa627143c7c0dd13b117d6439802d094e16ac315878f0162207c64b85f48f1f00b44398bdb103e109c45b86ca8beb00c4439802d016a18ac25385ab17b6207c2198427086a0b94175860d059e03143f780c318e603b4081885f0e9e0334240882f09461b2a253c62910e50e6613d8226816b10cc21a86170fde18544a34031908e0e643e9813b006205e405a403190e600b410c85df0e52026404b808f10120b3466f859f0b4e219c3da84a700610e6605a8179005a202414f80b501c200b42b982f504b206a43f789df044d097e4e287b4816b21cc01685730e9e207c21383fd12321f4c12f85f50f6a06a443b86110c4e276409d84a710ce30ac41f86c9161a1b1c20580cd01a219141cf8399150e2d6c05a425f90e617d401687b50b4e219c1fe825f094d17d63da874f07fa0cec48c87d30bea21bc0a189d88beb21cc016833b011e287c13685f50b4e219c29581430f1d17d6439802d0ae60ff443b8611103e109c31485eb0b9217344ec886b027601e42fa840103ce063c106822704562c043f782dd009e27a41844a1f805a15cc43b85df08660ff42cf85bd0bd6172443585f51542079c2bd8b17045524663a7802d0ae60cec43b88470276246417a885b01ca051c20081a703ce21bc1158055009e287c2cf826d0f69287e439802d0ae6)))) (q (q (q (ReplayFast.packedGroup 6 0x4244058b191019284e0948a130ed1202623f86090c6e202429d4a13825225ec1928637068e0c44101871f188d1a662e78b9288871a64153412988861dd4094897a8887284c24b8c5d18c2133c2218c4098c31f5c62f888e98bb1d94625cc5f0f0131064bd83251882004c6254c4192f63104626c32518972514623c16d122d3106005801518821cda622ca1501be310662f87109427023c1e1849b0212284c4bd849b18a2268261acc77013520de5178837062130ce31a8c5b0b9e2a2a611c31509220da42704129864a04a260ac2590f05304e18f82cb01b6038c395892f0f752a9e18f82cb01b6038c38a892f0f6d25ee4bd808f063e0bc4177812517322a9c18a4bef8b6e2f3e20f826e954b0c5c552831496ff229c21b88e2950f0a1c6454a4581da25824bdc08f12f620644078817148a203426784e9096a202a522c109092e2f3c405497b811e25ec3ec88990ef2226c3cd8895022e2a1c43d888710c20cfc314862b081e20b417c845d09622dfc26c83730c622d2462d83730ac22ac4479850306ee183c29c882f043629125bfc33f0c5612c431b863312c20d445bf497b95e2023c4bd87e30fc22fbc3eb8c0997021f525f7c7e10212125c3ea8bcf878612d450984e892f725ec5e4ca370f46238c3cb4bbd97da2d4e3398b5292f72a1c4bd8885011e2a1c4bd8baf85f2045c5c84ae999be18ac5aa8ae90c652eae1c283871052133c23f4b9190fe220c43c8859104a21dc31584cf06ae2d6c5c984b7095e12045bfc5cf165f1b743388b5292f725dc62f897b06f9284e2638490935724a43dc406580820192390c2910e41181e0e481dd0e2d090e06d80e30e2d023e0478607048524ae3ba87771253133c58c437d911e0df444142438486023c18f8be105961ace06d80e30e0d181e09282ca888703b458c424384b2023e121880f1032023c221880d099e0c94103831701da2c644054443864a081c08489bb11b62f8438b800b00ba0a0c11d81cd0f55090e221808f1252090a221c08f08861f8c19286070be21f5a221c08f0886090e1218607093517c610389ab1291090e192820700d2160c121829513560dc2221c427011e181c2218607064a081c24d87b714260c5c0348583020624ac0e6871488870c94103852f05f2045c24d83c700d2160c597824305560ae42a4804718ce026a1abc60d08ca0b9c17281b10356035a047c08f1016023c40788190a5e0be422183c7092e20342678b4f16320eec36286b31292329c0ac83568887023c407880516fe17c42218a9b09d92dfe047880f1032134c5b0c4e9153712d440b45f1811e203c3c588050f922064400880705f217c433186b106ae2a5e40b84b5025a18dc31a84ed0b2a2a5a2f8c80f100a15dc40c8801100e28c4408863f102e12d40968ca709da26fc2cf84cb087210ec40a86ff0af217442fb86010c6a09ec2f8408f811e21ec44d89290ef21f643cd8b5510c214bc17c8117150e126c44383c706ee0dcc14e835115622a543398b53143924a63ec8677867e2262047c52f05f2045c54d83c7092e023c3e587d10fc61f5c3ea84cf08ba2d3c58c83bb0d7e1b1433b892909d20c2c25686dc92532e4c4a4859b06a22ef4307408f9536125c1e3852f05f2045c04784310f061dd45ad89290eed023e54d8497078e14bc17c811716c2023c45788e31109023e5ad8b7f10f2216441287971106133c5aa862b19be18cc25784b70b2a023c0a64b7f91c624a44474b61884e21dc19f888f099e2c644bdc0ed12f524a62678b4f16320eec4948b5296b70d441b94b5397a203f405c82e6969f133c5e04a9588562a52597c7b90f5a1ecc267845d163211fc1dd86bf0d8a19dc274830b095a1b745c989490b360d443078b1785a603f254dca9b15e31d94557c431155e1dd2574c4af096e1654253814c955f238c3c04aad835a191a550c64f15620a5c1ba4a9b89362a1e084897a94bf2db41ba4a4581a60baa51cc9350f4d28de3c3833f0f4528c60d983950a3a28ac54784ff0a022a6a515c3950da226b250fc39708e119a6506866892f3329c0a68632825304a44bc4a1581b2037c39349ff81b2037c38a49f1820605124efc20f134b0d9c18c497b825e25e60bb85f492c7043c061896318e510d60878435018507560ea89a4923327b445048b9807614a240fc01100362462047c08f11e5181609c809a83ab075430886050ebe1854448806f137107563088615112218143af89b90c0e07543d24607821222e20eac61103aa228c30381b3084e0b920eac61103aa22b42bc8611084e207c45741d583aa0d1c30886050ebe185444889b9021225e445c87a492f3184440c84271865075630886050ebe185444889b90212236c0ea87a492ef109c47188ae91b70c94103831083ab184440c88751082181c21388af03aa221417380cb192e236a4a3c8d907ad24fe0c18173013524f62c08c089277037c59448db8c5612c446d4923874a14a248cc0190e49245e0bb809a9227004400c801b0df9236e5ed8b3d0d95075619f860705c9070e0ff81c280e30754038803e80cb019404d48b9864a31722fcc05d02620a0c01c823a89df17e427785fa916f16545b648b581b21c5a458c93b0e891c862a687210a8921de405833f1105207e30382e5103e18a2439c873113e15ac42948738ae2159442748378406) (ReplayFast.packedGroup 6 0x19400b805b05020c7c06d80e101c61df41ab892b01da2f843594357821212345f0838c85030194074c0e901be036414087d50e2202b41ef4281850227fc05687b68503036462f82811889023e5bf887e80cb0b2c5e482cb05f2045c0328479099e2eac04787650ee2317421883e10f01023e0328017011e025660487e0811f045c17c84c108f22eac267808f01da2c64240887706ad023e23c8bab099e02540478ae91105023e62f808e898311e45d584cf10d21f745bf88a7086e0f8666f863316b60d5c2ca8bbd0901019603280e998ba1dd2032c01700b601943ee87d7021210d43f080e911c61f52074c9df147203a4388800b188d019600b806501d7318443c406580b6042403289df011e317c07541df91961472075c17702da23e2047c9df011d02564ef833f011f1cdc62340658212023c3df4017802e203c032852f0ef232c410a87ba80cb019416587d880cb1de43dd8899007f1cbc19f8cdf0c56167c255885f00fa054419d83390fa609aa00bc01707c2005c02d803f082a2034267880b082a203458c80ed0129005e2ad80c5007e016c17c8117002e077c2d884c101c21ddc2678c66802f14bc084848d18c60c5c18a8aa5076a0f0c0f3820906d2005c007809b00ca03ac0bb87750ec21584617853b0c1213f448c455b807e016c17c8117082a077c2ad85b1954e1f522adc415059613063eb8b810fc1077e29781df17221e5a0efc2db18be31840ef87a2882b042404ac131015217d201fc03f012a202a1f9c40d073d025601f831f0faa00fc04a879687cb133c31584b7095e316c3198b5b0b9e23cc1bb8213814613aa04ac03f012a04242978bae812b025401f8774812b00fc297805b05f2045c3db8b91011f085404780950631023e0478047091900fe01f821307c31da429780df01b21c5c10a87aa84270c7c01f82130eca0c7c29780df01b21c4410a87a687bf1f8451c88e284270c7c62e8c5f007e14bc50a82150f8500fe01f821301da0424494880c842700fc02d821307b720342678b608427205c25a8a1709d10256109809509c2122a047c36906ce245a01fc03f099e1174514808e83bf2d3c21584cf163211e45d5894906a20d3c47481df096612b41ed8c0f0d3223ca1edc561099e08ac29a8632811f00fc18f8b810fc22e043d1811705f22d3c21584cf16322e0423c8bab0a5e0f1402d89490ac20d1c1a8808f03be0f6c275837708720fac1c7890901a6032c1718bd1044e19c40f5864487b701244fd822a83bf0d4414e836f16a62ac2047c3b710a900fe18f8c61063e00fc3b2803f02da016c297808f063e04243c38561086a12341da80470982077c0bb809b06ce0c640f382090a760e3427e88f713261f6a0efc31f00b604243c38561091a0ed426087df008e14bc047843503520f6c0bb81df01360d9c2d8831904121c420efc7df008e0ed43c3856107be23dc2c284fd0a6e17040ef43db80920f9403283e1045208b40f3829506320a4441941df8352077c4b7841f0b3e18fc2fe412589962bda01fcc4b00b600fc1ed81250a5e042462f809506d20c6410982818f1e1f0a092c05b0a5e023c140805f024a10d4084848d00ca0fcc1c64281824a016c297808f086a04240b68177091a011c04d8281123a0fce104828906310a06246804701360d9c18c81e705020a1c62f83f30df6007c3f784150f3a154c5e6855a882b1584644855b0f790fce1d4852d07e6105458f46fb80f2099a092c05b0a5e023c21a81090df6017c09289b3071a06841b48318824b017c084805b091a049403248338c7e17fa37dc52f011e10d4084816d02ee1234023809b024a16c601e83f30872285c27543db876a26ca01fc05b0a5e023c01f83e5136500fe02d852f011e10d4084831f02da05dc2468047013600fc092c38d0412269201fc48d07b60ed42a7852f003e0494285858d0bbe16c401f80790fde156a2d8c5df003e06a42adc4fd18be25bc29b891f15ce173c1c1839b0b621bec37b882f0ab6190a092c48d07b60ed4092803f00f21ef42a785850f8213062e4853d03ce299c1a38318824b049462f88a0824b06a42a7858503b61f042e485370c1628e4172408f878626ca02dc125110a049444d808f12f61304448845d09361e0c02d80c513da22ba1f3c1bf04760aac15c809a80b7308c081805b0df220cc3e2405b820e01a439c832507ce1f1402d81cd0136080c12043e787ce1f140e68b2898471ce462644c1892e0f0c0848325184504a6260889e824b0494094897b064a316406d894505dd3166094897b024a0c9433bc67705e525160e081d10e5519de0e587ba8257038c39541258252023c44a897b0fb2251407681090206041c092812b078a221c24d887b08ba2c643bc832518b2203c33b845a98b31cbc2a785531126070c038872a88b7203c19282f908b63314395445b8e5e20b410c801f06e60d3c3188071112613f4307853905a20b4c6614071875201c422d82c918b132c606f8cb0998b20cc3dd49458e5e0c944a28c470ef12f4e1a3863117a60c42661c6450d0e07da658c0d90e55322e1928c7512520bdc63cc1c103a21c5263ac2f718e707040e8870e825304a44bd8c41864a231c6204c6798061e02620c3250596242c3594a13899e1ee2094c08f0252284c26384cf101a042424b83c30921284e0948a1301da)) (q (ReplayFast.packedGroup 6 0x2fa206fc12f001a037c3c5879701d2126c3d18c5f0f0e03843c282f708b602b40eb86f481d31e241a6849712921e6206fc12f01d2037c46387c881bf202c06f849707b5037e4058801100e126c40285771462204440b810d11c604b4219859f015a130406f88b4898302b438f845b0e2e076c03c826d04de0544126877281d304bc00680e9069a130446387c6898300341a684c081d304bc46380e888b704140a2442b896a17e2074c00d01d21f943e4842b092e2524406442b948207b44058801152e2012074c0e9092e252407540e9801a03a43f887d510ee2fa2074c0e90aee10aa1c8c50b0f961f443e787e1096a04b431b863518e2132c26985c10b2a07fc37f87df08760e442bc89bd07a504a60d9839513ce28ac28e80cb01a612cc256838915962d92074c00d0252116c08b80e90f961f441ef87cf0fc212d409686370c6a31c42fc859f0996134c2ca87db03fe1f7c37f85791386100c2f8852283ff2cf453c40e998be1bec5f48803148220f44388a3901da079c51880e9015a228451988ab080215e429189c30a9200f40ff45f9872a28ac4d68471035a06d423085f58c96156e33680d488b7116c3e34129801a156c1e38497129204a4445455b8be600342ad849b08f2045c047c107011e1f722f8c1db075d0b1e6388b770cbe193c1638673000203fa2adc7c709831fc422dcc5f0ff910562078520882307c42b08c93046633dc51a4103869a07c44698c930466233416a82d702b6174c07f86710cea040c32243fd88e21b2c01384610cd603521f7c1d705e90f9e2678b9487cb27143db437d85ea15b4414885d03520dd414e82970f722e540eb81c509a61c3c327865f016219cc07f83070c1611541abc39d0a390b1e59a864508aa118418380b308e50a063de83950f6107fe0a2838c83872e043fe4129822e04a424b87f30f3204ae2b0834d020d04a63f58791069a17cc08341238c0e0bd2083c1f111a608cc4668cf70a760b5c4ab842f0ba60e1426980ff0ce219d422a81038cc60a7458040af869a2cca038c8cb05ca0bac64082d105a6035a032c2e505d60b441698bca801b0034442800d00ca30543f14065801a25dc44d405b8752005e0ed893a801b005c19280650082018c02d82070019016e00b806500c60c9402d81030be9016e02d801700ca01a41e189b3009201c41f780af112a21ec42688871126154c1db8a68815f01a4031805d008202bc19281070e1a07fc0064107899e0c941f086ef02560f9c49040af80ba0c943878921024631d2032c071002e0c9402d806518c60c941038313058e041c4a280ae820f0c94103828106260b1c2f88c73015f0a0c11d40658252016c00b832500e20b1c6318065078a02bc08381c31126225c44a89450b9230e40f3823b001a0ae43dd41c387ca0ff4267832503860df41ab888086fb0c945e18b811155070e55f889e820f02bc192858b020e10440e8824480cb0c94084841513662484032412b81c21dba094c3c300b6005c1928071058e26cc094889510f6213444383b7143a03b40988921025504a602d8017064a0f0c4d98c6300e20df41f7812907ca070c1fec2590ef9070e0e18bc310a50fbe19288e086fb0c94163837d020e09144a181d103a631cc38686fd03861bba163c0db020604c2083c32505920b1c08385f486fb0c942c3837d113a222c43f8851099e0e5458c890901da321a1bec5870a9e0c941be83e507de1dbc192845b01b613040838c6d05920ff2260cb9903ce275a22dc325184204c4164810318da0ff60f3823b03522a6463c43ef864a03842ad813107cf03b464543e58eee0c94070855b18e90df6260888880e3005c02d837d00e21cbc1fe83ef0ef2081c39783250d660f9408383e719610fbe103872f064a017403183170206041c395809b0e4226621f2c72f064a30841f2407186fa1f6444c887b112a203c19f872f002e0c9402d877907de221c1e2845d0bf21e3c426845b00e2224a3c7c3e1076e157c3c780ed173e18c41b9478f97a60dca22dc0690d66041c39783250aa6116c65881ff07cf0f9c3dd445b80d21acc08383250ab6116a359c72f064a04c4658817702da00fc48a45f9864a0f844b0884d01da01a40988cc519610df61be8769002e016c1f785f910190df600b832500b60df463183fd064a17c4075469998be1c9a1bec37d15e110ae37d87ce86fb1a6400b832500b6318c1be43e582ee30d21bec32501d6133c1be87dd07c21f3c0348c770d66041c48b437d81d6133c192808f17560f8437d80690d6603b41be8485067e10ac1f246b3864a248435946fb90aa317c42446b38ab604c462289fe8d33005c02d83ef15e117e6267880b148a0c94267817702da314441b45b181be1c5a1fec207064a04244d989bb11b624842fc838c87df0c9420a80d907f9070e2a983b7099e00ba057c069064a16240e183f107de0ea448e8103015e17d21fec325021210544d9892101be0e32038c32500d2156c2c481c3123a0ff406f83c5184201c22adc10301b204c21fec4151366037c06c83fc8983213c26783e18abe0edc017c02f10110d5e2e48c39174225c201fc3670135005e00b8c13002e203c3ec88990ef21eec0568cb1007d0a0618f8109082a12345f080db00cb038c1c64017802e202c00b805b102e12d427484c7099e2034084848a802f) (ReplayFast.packedGroup 6 0x32f464b88d4882b132c31b4387870e0e0c412899f0e8d102e20584148cab132c27445f5868e0dbc5b340178ada06cc36385210a3600a45b28c2b01961d42006c017001a1ffc44d88af110a25dc25a87c50fc6210408b878301c202b417a89c503ae228c37c80b101b217d4448845d139626dc01480d50cda209c32545f981c6077417b44c181b6038c37c443f818a2f1a042ca1d0d7e0eea00bc017101e00343fa808511321de41ed87d90656038433b43db869a0df619f8372821b0cac08642f381b60bca0e1c19b0c1d04364858907190a1caa00bc085001a005c3f8880b11061dd458e833f0faa1c843db4017810a003408681c30cd6005c1f3877701d6041619580e105ee072c3dc401788f219ac08b83db087e005c19581cb0bf20bdc03480c5020a27b425a860d06f910fe1a68aaf18be1cdc34c8079039a05dc32a43db8d6610fa082c78101c20bdc09881c103a2041439341c3838604363b4810d11fa1f2407082f703961eaa086c817096a1da4471812d0866167c05684e9099e203406c8717021a01e40e6881104de169c48141c38cd6070c38583db09811cbe0e582f687b70f9c1ed87770e430cac364470b892e10fc09785f88d93072c51045f9802e072c17b80c501b6038407187070f021dbc61784b5135a1dea00bc1170fc21d943e584b50bf2183416b80d9015a11c438885f5071e017400b87da887f1d8c1ef843f01c20bdc1ef81d103820364379443f86560f7a0e1c2db18ba1acc0e18699001601e40e6843e83870b6c0e146b398be1f0a34cc0d9015a1a62335c7e50ffa1d9c3358c5f0f8e0384654466b8656317c3e3465582da0dd404d8295194118e62a989d28c0f15ac515449b8656241c485849b0e0e074417745f987ce0df61a685b10bca0c141be83068beb183416a847308e20e742fa45e589a613a2083c37509da09dc08345b186ea028c276451381a62e92260c3e70f71126e19588c6891f0cac470437d88b6126c239848f06f9126e22d80b301fe123e33a866304fa18d2244c0cb16f1116e217842d0c71110e0e681bf0e3110fe623812785563282042c085101e1e6c00687f5113203a43ec877901c21eec17880ad05ea075c395813b024e030a081c34d0ac2104408143e58ac60edc5b443db87ce1f5a1c9c4290baa0534385843f0ccd0e4653c863486fb117423080fe8257032c53f412381c62b1a08ac1c50e0d03a61a680e881bf07c42b0853d11ba0ed45dd4085810a202c006878b0fca200440380df022e048c08a88110ada2a6c27484c70996133c318880d025617e4402835710260efc243435783e229ca095c2cf0366279c06580d3144a11c4307839b16c904a62378b650a390456042876910162a6c08a84e88247202c00687e51002045c09188110ada18dc26384cf101a0d5c4098421100a04a454d85f882471da44058637022b133c40680d9022a043640b812d0b3e238c0868433098202b42d841158f9203840914107814602242f28442811f071449b408581be045c083834d010a1d843b58775155e31743c084b5129218dc31a87770256131c26584d30ec61df4210876f0aee17e4638877b03fe126a042c00d010a0f6c042808f01c2041c1a68117022a0e4c1a68391099e0df44444393938a284c1c8c34d0c6d021604780e1010a1e1406c80ad07de1bd21abc4fd0aae07c411980ed09120ed429d42c7836a0d5a042c479011e0384083834d01be045c0428859058e0f944a9887d0c6e131c2108849178e132c263834d07220c1c076848a8723182c16a82d70d9218d428e859507250b1e095887e810b023c08380df08b6045c23c812b01c20d345ca84c7085a132c16383c70842229c41a889d025a15b404242c7899610b423c812b069a21ac163881b10aa213c09680858b4e16b431a85a5029a190c5b6808503da195411580579602015a163c4d3085a131c1a68479058e0c1418182d701da18d407f84890cea0ed44fb82f51946198a163c1ed07222cd4163445b81c203644e282f5085707245c44421877e123c0768512858f10b40f681e9058e0e462728375053a087c4a342c798e20b1c32f830708aa183450f432f83920774386408f811e041c0e1c3e701d504564a48878811f2f24083800d065e023c08a811708f204ac1a680df001a070c22d83bf14aa144a0e1c86b03860e443e587e108561f6a1c8cc5f02522282047c11708f204ac1a68391011e181c28583df0fba108414743918faa03a4441408f88f20d3408b808f0c0e1f3c2bb83908c0f0d3462f87370f8602b406c872700f2076c0b68bef19b5023e1a685f3011d17c633880fe8a270c0c0f3851288b71f743df8cd51746036410a80c501da1c3402f8130822b0d3408b8479025620943ea887d10fe2e8c52080d913ce07a43db80b301ae045400f871483870d3440d88450f9e213c52089e706ea032c069829d0c92134c5ca405b80be016a083c00d0fe2070c00687f10ece1fcc3fe8c5f0f8e1ea407080d9015a0fbc38c40d981b2116a06fc10701be1de2083c0df0ed2037c3b080df001a2abc08b87670eca1dac3ba8781069a12d45c086370c6a1ddc26584d30ec6125c3b7857718e2041c2fc81ff0efa1dec24dcc170efd0f6e3c483e70f31037e06f880f001a1fd43cd834d025e22643dd80e90fb2038417b81d7038a29ec39540e9867e))) (q (q (ReplayFast.packedGroup 6 0x2e0459a8cbd0d3218c408084b5015d040627684090872049465e8b350b3e0d3c1a8834d0dfe165c2cc83cf014231c4090811f018a033c08086710cea1ae45fb868b0d860e841dc84710c1a067c0fd852f0a6e153c5db87c1138a227a1e7ccbd166a0d3c1a8834d1562197432f86730d121b4c080844b023e046c1e783d1079a2fdc23885370c1a07ec0cf4507869a1f0c3fe81cb063a1e0417b80ad09cf0374072872689871cfc3a181cb063a1cec17b8435815a2bfa1f1c21907c610d425a81078c6e10b40834435843220f4438878f06e612cc25689490c6e0dd40d284d30cde027c090811f019e032423583458a0e0d121f1c7470eba1cfc25a812d0e76167c05686370c6a16c432a85e515fe170437d89c50eb61d5c49e85ad0985001600680170c7e03ac1f180050869097e02a8577045900161a78351069a00143d187850f1a1e4c25a812d080a27143ce8b81197a02be09284ed09ce16b42d280a10d96097c08f4005815e0012273c4b5024a089447983f78b4a189a112c5ad0c4d02be25a834f06a20d341a388e3025a0dbc5658b81197a2cd409284ed081202e41fb804f183e2a24112822d01da03140f3856d063202bc3fb43f7869e0d441a68ab10cce19cc36d81011932112a05cc5a3085100161a78351069a20f443883f70ffa12cc25684e716920ddc2538ab111e6199c33986db000a1c2c2758855099e200c2b684ff0a3a11bc234811b0c1e02e4080480391561f0c45087e98b0a233a002c4b3000a269c22544e7868e0dbc1a286a90cc6013c60f8ab5044910d61a783510e9a1d1c3ae873d096a238c096836f0e761cfc27680ad08122bfc4e287570b4e15b430385a5045a028427343e3802e18fc1f187a30f2612d408343e387c60dd414b829d052a0dcc22d86350c6e170426986630d520d143f4843510711fa625a86370c6a0dd414b829d025a165454587d3881213b221ac4b5025a167c64185fc87c728cc3d1878d025a18dc2d584cb034903ae3a087e10fa212d4471812d07be167c5c084ed01d610e41f18219020e1a643ef82bb0c02162c2c387cf0c0e1f6a1f1c4ed08721954274859f0f961c6c3c3833707c60d1c1a687c7022217d42a785730fbe107c30043e389da102451985b10c6a0dd461988b687bb258c21a84a107c60f742fd44e581ba1392337c45b0ee51396072801c880b1d843c280ad01ba039437a400588d62b9c33386db0cbe12b425984e508961f4c3198577023e08a400288f317ee166c0cc860e87ef13a426784ed197a0d441a683f70142028c08f83770cde04021fbc4e9099e13b45738cbd166a0d3c1a8834d1562198c044865f0ce61aa43498101068a046c08f837717ee1fa445d87d3043e0fdc202824908e21834304819e8fd3129c34c47d38cce1b6c45d805508951e3e2f285b106ea116c1b9863504ee2c0a283c6a70d5219cc323864d02020b54283477395f622ea390c5850bf51c2e02a8577134e11bc1ec469986a20d3456284e909da32f44df84cf088e2ac43398101023e046c01088de834b0dd415181a48bbb0a2c2ee44c398661d6200bc00d002e202c40b87210d3220540d4880f0e8a202c25a80d11002201c096859f17aa2ae423b880d071e145c20688110dfe14b42ca85790b0a18cc25083c309851a6600b800d0e8a203c40587210d32205c06881a9096a2004403812d0b3e168c2d585a71976204465c847712821c2c365838f005623cc505852d04ea0e842a78a048d33205c0688699096a2004403812d0c6a2ae423b85950a2e2d5a34cc4b50d311c86006880f0e8a30f440b44e78cce2a2c36d84e68e17134c60146fb8b5629e2371c27b0a71016623b84ed0242028457783cf0896016435bc65b0db51ace35383428d33034455c8801100e18dc31a8a6709a617342e2839309d910f621e8afc8cef303c08f45898c560b9c2588b0e897b191c37184bc800b0e140028b4f02010e461cd8476842712cc21e84ec834b0dd41c884d31579065e27f859c802f003400b875110f6209442c887711060ddc3ba829516b60dcc66f82130b3e06a43db8269132e1fa200bc00d002e065c3aa8861105a226406882e70c56183416882d3096212e4175899f19be00ac28b882f141a1b2c33e8595037618d45a48ab0832f065c62f80d1107a1adc25989e0832f317c3ae4017801a22c419f84310866034444c883d10e2046c090801705ba008c0cb834d060a0dd44b386b2832f0344090833f107a21c400b802305ba06a408d82db034a0d441a783cb146e1a64450819700a21bec58f85891245065e1a88ab10ce61a040dd8003032e232408043cb804603440d9804f00aa06ac56641a5867e06a40688121107a0dd414a82210d32228458f85bb132d041e2f28106802f034455c81210236230446a82e909660f2c0d28017009e012c4178ab10ced0876169821c820f041c31a4213869a0b941758be705a20b4c0668ab10c8a027c109867115a2047a35bc9f306e628b40f2896906ee0d3411081a507951ace0c8827313d10f2e30682d105a6267c0128645141a19c435b83a1079e0f2c2758b4f15651a66068896913e6069428982e9035e1acc1a88acf0d311ace06882e9035e144c4b4869918862b3a34cc99f0a22183a0d2c60d05a20b4c0d2899f073a191432b867100b2020c5688c0e8cef18d42ca86ca8cd7) (ReplayFast.packedGroup 6 0x172e3308786822b001414f85cb022a0dd22c6cb7505e904561a6858d022a21322e5c29f03de00141bb858d167a0a7c52c8acb06ea0a7c2e58551956e15422e5c757193a157618f82ef035217d22a8c34f069a0a7c2d3862710122c342f784b113fa1a3c0fe822b01421e3a0f7c00509c615442e586990f4621c445587e10b92157414f85eb0bda10245338c5b06a21d340f781a913ea0bd234cc0050d32219200ec01d0f811a6634c87870f0a076441b46998b92142c00284e30aba0a7c5658a67069e0d441b58b3d0bda17ac3a681ef0b462c9c34c8625079e32f4596469996922fcc31545cb8aa2172c3d0886d10721f7c3ad8103110e1fea2e5c6990b962eb43c445cb800a172c3e3884d8f5221345514699800a04542c6c8450e81045608a831f086b1cfc39d8435138915462c686990a5e154400284e30f4620f443888a111560a7c2e48cbf14ea17b42f581eb0812299c55f835103de145c590845f094611c234cc0050d3221963ef87c1003a1dfa112c4b904491a6629785510d32001443288270fb5219629785a710ca22d44ed48658b4e23b234cc97d094e1e722c6c58d10ca1e8c34c88aa90cb14bc2a8886510d61e84436883902061fea435c5c912fa21ac1b7863490d7169c47548658f3a20c443281030fed163629785510b1a001443587a3114222ac3ae87e1053e172418f8a750bda079c21c8889131a223a444cbcd076a11744ea885509320fa41c7891f196a11d2435c86b0a5e154444485c9116a23244658bfb0fb5232e18f811491932fec3ab48b586de299a08ac1fb0596096448382ef01c604543b1488b81c21dfa435c88910d6222c31485a704b21dea445c97d0ead22263ef875b110f09643bf486b92fa1f6a429c5c514f21b74079868710a60c1a42ec07d14f921661d88171001600f420f8996885b2174217842d1771214e18182d503f119863b08785106e101438580b8832b2d245aa865f0cc206540cc8228909f233c3d4484d8ece1ea4056869b03ae0bb43858718842b1df410a87be908b05ec3b244e789ce1e0200ec0ad0039210e2f18370906f101417a48338fce1b72413c77b0f7a02b462982f503ae1c2c37e480987060e2428c4803867a1f4612685bc8f1f0a7c55b8bdc8ee7015411544e5969228b458381e4803b139417a81d70e1600720f7c55d053e322411681ef0e9b013c02a89ce842b08545be82f503ae1c34385c6c90db731bc03e80188d9312fc00c46b98efa08545be89c48d371d9c5c18b8505e91a662e587fc8d172f6c2c4466f88de0baa164c58b0592019c101823c80cf162c16480670135112e1e283dc805f13f41db845d05f2183c0178a9118b60b4433a868b03ed00be22e82f9005e183c50e84d9162d0f9e1da848287c712544d943df8ede1b243d843dd8b1623ea1b5c385071214da160c45d181906961f0855f076e18c45cf410787c2157c1db86310a7902e605c81cb0382074437940b98f0a075c0e286f4800b00141b680170fb202e43cd87bb0ef2072c08340b9800a1eec44c836d001a001405c80170fb21de431b86350b820db431f8219015a2d0416084ab0c4e06941a2c33505e10b06056836d014e1cac16c8139031a0dd466882c110bd06964e288930432210c05685c1105a167c2d685a70b2a225c17a81a903ae2dc43958375052a0a741ee8a53110d04a60e48524814f04ec05380c282230dac18140b9800a1eec1b68005002e1f6405c81a90ef2041e0568b4105e902e6002836d002e1f643bc80b90f7602b45a089c481730db4006800511321d541a8834f069a086441688611086224c05c8a8913620e6c08384b111e613fc2d2851a820f272c65e8c9f023502e61b6800d000a22643aa88930432210c65f882d10c2032405c84b9096204a205cc36d001a001444c87550432210c4498a2501920d3443080170c56189c238836f0a1a089c116860f009e066434d8ab0800b0db400b800501721f82002c36d002e001405c811107c6112c0d4883d10e20dcc1ba81250cde031406480cf05ee0f7c1f38107096611ac0d2863709a61dcc4b38345023d19be09283750242259c08384b3034a18dc269866e8897001408883e303520bd40628bb506e90f8e1b6800d01721d72088c00501720f8c1a6811107bf1ff418e87a28223001405c836d022206a400b82f5018a2b9c1a8834f1512048432f8221160904461b6800d0eb902e625a86b901720db4006801708961d043e884b5000a06a419b83df04321d9434c86db131102e61b68017089612d400281a90c4e0f7c3b28b810bca195427687d70d7202b42cf87cb0e360d1c1a6834f0f8e02e418a81111312043c20f8cab0e2100de01b83ae8db726d453e444b896a112c35cc107096a18dc313863506ea16c459a84ed0b2a0a5c2048a8a88971ae4225800503520d3436d86fb85ea101418e87a90ece02b45c18b848db70bd40628351069e0d3425a8b811512046c65e8acb193d1ae625a800506da005c00687470e9a1cfc313873b015a195457f89c50eae145c2d285ad07fb0ff423b44c395fe0bd2225c00507c706a4177400586da00121e8c2f105de101401c892512162e1a1e7c0cf15d907ee39d82f1086a1cfa080c24d0e9103ae0ed8bee815f043c2454005801a005c31f80eb000a0f8c1a684c30a0e12d41a78351069a08640968acb09d2)) (q (ReplayFast.packedGroup 6 0x206c36e86bf0ce20eec07e84828d1f11741ca89af01a6155c30782e10a39152e308845d043a2b2c27e886b0c1e206c16889fd0d1e194406982c70a950f8e3088acb0f22138c1f1884b07121a643c683831739212e56586dd15b225e20efc1b303bd0f8e3c8852f078623841f1884a91c313f454c8c81036606bc3b6878d134220a2428c611020e1d7439f86290e76167c40f807d10e20ec401e803b11c227423c8c5530ada15ac4288c1d0f2121961a6891510ca184408388cb10b31cfc39d881f10e216e442c49158e8623f60bd876690cb2a9c3a843e1876e21941f048fb83960cd247bc4b90dfd23b629a830286170c2c62784ea916f18a4315840f094622da475ca6718b622ea470c33b02a103d608f837501ea0a5c14e88db8cba1b4c2264195832a183a45cc33f117123262818536910f03dc443401783aa005a45ccc9b192e031c53748b5815a2dcc4e24889963e323c4cb488797fe2772439c347062a03b408f487188a616e4592486d815a2dca29fc369007d112e24c832500d226844e6844a80bf161402f83a919190a6e1a383b7143a0a6c07686310a7e0c42435c3b705362196318853690b70d3c560402f83aa00ba429c395136d21363b58a530eed210e2d685189077081c18c483987060e2441885650a391f9e18e89cc8f27072c17a4687943a047c02a804f152919fe17a88b911ad187e308801c8abb043c0a241578c2215720aac15702aa255c183455d8bbe0072217c2e306e5037e31080de86af18841ab44218c3a10821c9c42f0725104630d841087cb187c1f2455787122d92075c00b01d50d5e2ab83568a0f07544fc42c1863e241a14dc61f058108ee30f8c6c84630754520422f865228820a3c2d305cd04562b9822a816b17ac2f684090891007600284e3022a00744558107047603440a380b50c6e2b5433f414790e220f41a3834d069e0d443fe878112d203b40a3893506de2c7c18a8319040e08c411788a7132e17242ac859f0bd5051e06881468477007408388ab022a1f8411d87fd10e21f842838373016a0a6c0798ac516050a6e41e8a670aba033c10c8303060e0b5422a83750d0e0a6c0fc464188aa0c1a2aec0b5000a138c5af867e8477045400e81070a0e0c742ae88a7040e0c5c0768375052a1f0c0e5823b05ee012442d455d822a0074455850714cd130e05c82f6820f00744558115000a0db43ae84c30fc2069408383728987045400e88ab020e1d7453388a70f86072c1958ced05ee038c06d8726820f1d74438883d043200141b68347069a1ff44d08325111e27344538c410fc2041c0d2c17b0861041e2ac85c908ba0d3c1a6854b01a6032c1bb82a3156220bc32385050c1d007608a8219098620e400e87df067e337c08380d105ce183416882d305d6267c28b8640820f130c2ae4031834a00c4083468f8c62165459789608b1309a44cb8551849a1c8c2de401d803a130e261833f0aa21a3a2b3c2ab01351546261833f0aa2045c06882e70c56183425c8acb03ca0e1c23a8bdb005616222a8c351069a130c19f81150aa2337c2b3859f0b4e1ea43fc8c9d039e1e3e2be85248aa30cfc1a883470ace154434cc747183a20d22a8c33f0aa1176639f89a10f71159e31584b1167a17242ac836b15961a622a5c45d05ce0bac30582d105a614e40fb8adf08e9130e08a84c30bb22b2c31b8635167a17042e285cd016a1c0c06480cf0f1e1f2c6648a530fae152c0f382070f8e0c0c18282d513d1152e3e582190a9623bc43987cf0fb60e542d385670a321404030478f89862b2c2ec8637167a18d42e285cd016a1c0c0628a67022a08643c787e703a6072c3de85650f251f9e2ec84c30c6e2cf431a85c50b9a02d456588bf0e051e4e5658637167a18d42e285cd016a1c0c06780c914ce1e4c3f3883110a612c431385e306e91f9e2e685a71012189c25888528f271f9c3fb85a70c4e12c42378b650a311e3e10c831d05ee072c05c87bf0f5a081c52989bb0f711c0e56a8ad31661176608a834d068e00143c787650f4e1f1c0568a7d097e01f42ec8703045e07343888c6f017e0c62381ca7d00fa1c6c09385bc8bb31c6c4e685d902e216f43818203049a0a4a2a8cacb06a215441bb478f869a1e3c3d48767039602b434d478f84321d3618e83d08dc31eb434ccbd906ed130e08a869909851a3e34786348d33001424d88448d1f210c31444c3822a1cec253c7410e7e072c05684c2822b001408a84a70f4622ac14f85f506e919fe31a86370b9a1b822fac871107a0d3c1a884e501a22a2455883cf13e620bc1e582e889cb1e040bd875c894f045419f8373022a129c41c886d0f420cfc2728115094e15763bf800502f61d6a253c37d094e1e4c3c68351067e24e42a8c629171a20ea253c29f1271045608a88ab0aa21e8c5198871069a1ff42538351069e0a7c2b983471646013c5814551822a1e8c45587e10eba28cc2b9829f069a1ff42ae8376822b04543ef801d8efe007400241ef844a189c2588b6d09fe2dac28d846f1769045608a87870cc2001208ac11503de00142718551159628cc2b9850b053e0d341a78351094e0f3c2fa822b045a2c9c0de867f03f917d659e829f009e01543a68aa10bde17b4505862515c62cd4238845f03fd15460028acb167a28cc2a887db167a209c2a8c573053e154208ac005022a) (ReplayFast.packedGroup 6 0x17ec14a822b03ce14d42a387dc86cb0db408b8219066e0d3443987c685db02b42c284f307520e9400c8710834b018c51c8107067e1d94056871b0c220db408b8219066e00742db800503b61c4436481c3034a18d42e0829b0f9e0154090811f018a03b40a2429b88ae1c820d2c13b068e069419e80c504b631ba0e1c2af0b7906961a3834d075a1f1a083c0631472184400e80050f021f840688107029a269c42a414d815a161427983a9074a0064393410781a206a44f182e9095618344cf838f10e22c7a031c0630c22007408381d9106e161c46741078f0a1d8c2c381d305ea037407286f3034a04a2031c611003a041c0318a19149d041e0318611003a1ec40a68107034b16d4527414d86de097c21f89a6820f01542bb80630f661eb43b182190c220db408b8635020e06a40ee81c917160bb412f822916e21bcc19a829d0aba0f3c08f87b908ba24340cc81c2820f018c3e186110c6e18d43d987ad003a001417a89c3018a08545448ad515a6316c2e788f31352208a031c611003a1fa44e280c500c6040e4d3876e80c7271406281d9015a2e0c07289a70ddd017e51b8a390b0e16dc0e782bb04de13cc01bc41d006d00c601884e500c900c61b980e900ca00c41f1884480630d34018805f0c22041c074808700ca18ac25884b90c52018c47e83470c22055c253849502120c6408185411365040e0848319008a1254285848b0b3e2b2c26384df0c6617042ca84ef0dfe107c3d6406380c601941be80e880c71844565834f06a2055c03284e30aee040c1c2838307a6257c46d4031806203a4337806480bf0dcc02f834d0c22041c04385850c22041c074808700ca2114465884e80bf0d341a380e900ca021c308810700be00c431584b1097218a40a68063069a0d1c24c8157094e06943d48767015a036438c41a58c222b2c285810906ca0c640f381a50dfe0e141c488350ac214ea0d2c595142e18ca031c0630f11053601880e900ca19bc081817b0ed5040e22e86111596055c043850b0dfe165c3078377053a2ac44c88a6e81fb1844565406380be16143b087990212036418c86f5034214942da8ac280630dcc03280e90c22041c1a68031068e021c2c3815701fa018c3d485b7039e0aec27981030ece26d41378079075d040e0e785b71345018e1a3844b068e0c944e6850b0c2218ac25884b90c52018c08185d880c70c94517893300c61aea081c7ad0f621efc37f8597053500c61a386110ffa0c944d0844b139a223c42a8031114d03f63f689a1085903a604380e906da10d463240e986e61cec0ab875b010e01941a3873f0e2602b440f84bf10e20eac0d283fe810f00bc032875102f61dd2038c4570b1617ea017c02f01fa0192017c02f00e2040c07480650d1e0dcc3088107010e15ac1be866f067e0f72043c373067e184408384e308b618d40a6808706fa172c1eec84500d2162c195817b125a1d8a0a6c611044a0cfc27e85cf029a172c1ef84990b1601a41ee8c8d076a0e3c29d891f03ce06a4120823f06560aec3d343df8f9e0cac1ef414d872a155454c81fb0c4a2cd41fe410381d2019447e868f0c2215b422d810309c60dcc31b84c7010e0df424c814d070620d440484210c4a26dc414414d89c618442b6837308b6040c677808706fa126431b84c7108a0854210814d094f05ec3bb414d8c2215b422d81030c6e18d4112845d09b2053427f85d1058e183c22a8ad70cbd0df60bd876e810f184431a82250c6e0e544b281fb010e2cd43128808810f184431a8157029a021a0fdc4b1169905360ab84d514bd040e3088103070a2a4a074c74301d21d741ed873b094e1cf2043c84b010e0532074c74306da086419a86110eba03a40fd874080e301c401780650a960df4347c17b0f01152e0388065108a232c038c02f0eba0df43a08611020e01c403243e18026002c39240718e761cfc0568aff103e01f425f887118de21641d38a3f07fd00be032836d005e12ac038888307c21f5443b862a87c30d3403883e10fe101c6032802f00e2110e1a6890080e301c4032802f0956110c45088cb12ea1f6a221c611020e01c4032802f068e152c22583e108861a3c3f044438956110a2a5c07100ca00bc255834707c2110c42a87e10bea0e543d189b71342223a221c62b067e21121f0c8cb00e30194017873b097e207a032c61106da00340028750805f03f4017836d07c2110c0388443005e0f841a683470a9620943f888830faa1a6431485a71102112c3cb81b300ca077a34cc56512a6112c440454b869a23f43088107068e152c3f0844b0d1f17d43d1454b868e112c422854b0ada19ba2a5c347089618ac2a5866f82f61d822a5c1b30cde077a221c02f07c20f8e1a688cb11f90f863088751020e0d1c39f873b103e02b443883a70e4a004c0d2c13b100500be01780fd8eae05ec3bd402f86da21940178c6500e30694422402f90ca0d34308802f0e861fac3f887c70fda1ff43d4856b072a041c3158489171a1d9c25c81df0d1e1e243f98aa901b2110c4da402f90ca0d1c308802f0ea2209442487d50f2201c43cb83251342273443c887f09fa0f82038c1b300e100be4328851068e1e4407e88550fc217d43d1832513422734447802f114d03f630883470f22055c1a78351069a30a4314862b159608942588845043a0f8c22e854b0d1e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c20a6c611044a15b465f80c306de053c116822708da013c3078ab10332191a061c1fb0aae14745fe851880d7045c031877100be1dec3b589d900f601cc0588611000a114c2b68cbf0432089420e807700d6030c062814f0c6a03d42e0814d0efa0e543b7857f173613e42fb414f951215b465f834d06a20d3c08d8263193d030e1b6811305e2030c18683348227069419e407b8c220014229822500c6138c0ab800b03ae01ec137841f02a60bd4062803b151210942558627139611cc2d2845f17ba02f607a884a8067075c01982f480e7039c49887068083184400e8063000a01042dc8b1f017a01cc09c813b0e46107c05c849f0fa2099a039c59f0c4e12ac3088acb000a055c0a783470c6e18d40398151018a0dd40908ad504ee027c45d40738c220014031859f0c4e12ac0a783470c6e131c31a8261017202b416c838d0dea01cc1e882f50df60c74062811302d61244437813381ee046a089c7230b820d1c1c681170136044c14684910a9a21bc386888701ee23b205ec5b90b3e018c02f8611000a055c31384b10972059c09c813b0022244c391856d197e107c05e863504ae02b41c087d119c613fc27e8a5e817b04e42dc8723083e04ec05680110702017c489813300c6184400284e302ae0d4412b80bd0fa2338a05ecacb0c16182427f84fd0aae212c06480bc84af099424f41678b3e189c2558219015a018c02f8611000a055c1b6811705b2098437e83810ada053c1a3863502ce0544062837501ea07ba0b3c26500e60bbc391853f0669053e2a8833c8083184400e8063000a010425f8b1f02ce184400282570c22001436480b9015a1bd415d826f029e0bd212fc07904d9059e0318611000a059c12bc171020d059e3088acb095632f459a80050d9212fc056805f07661bf42b68cbf044a059c31a85c1029a0e54377845706ea0a5427b85fc82cf184402f86fd0ada32fc1c684ab197a00141a38351069e0dbc2218b230092015402786ef0d6a115c1f681ad0afe089c0f5870c808302b4308801d00c6017c0b3804104ae04e409d810701721bd44da82bb04d2231439187ae84af02b4308800505b2095c31a85c104c202e445f86f50dfa0aec03886ef04b715ac1ca8cad0c4a11da12bc0ad068e0d3412b840501ba1d345c24167815a139c08581390276041c393410b82a201f458f4041815a018c02f8611000a01041a3834d06a20d3c1b7810b018a095c09c813b020e1bf438c856d02ce010c022831882cf02b412b813b071a04e410c81170716107c3e8826b04d201cc0d4806b04be089c37781e708ae0fac18c849302cd095e19e815104b6095c2c4410b8c220f3c5658219015a018c02f80051512046c09089a701da01240f1810b0272041c1c686fd0dde115c131870f193e124c23088d107d5098e2b68adb139624343128b0c8217078c05682d902160cf20f1c0dd0289042e1c687190dde0c6422b8045150e0e2c2bf83ec8083018c02f8611000a0db408b86350b82010407a810b03c6098606e86da83c70b6405686fd0e1a078c16c8219015a098c3e882ed04c2107c17782bd06690bb61c682690352150c547857f0ddd098e0bf81710f5e107c135410b8c2218d42e080ad000a04e409d81070dfa1c342b682250216078e3918a2310e215fc1d8410b8282042a0d2c25b05e9010606780c9018a184431a85c115960864056806300be001408b804102a20b6403e807300320ecc0358375071a1bf41c082950ada08940a683950dde115c1f584f90bf90106308805f027602b40318139020e1bf4112856d07020e3406780c9018a18d431b8acb000a045c0858041029a0e3c1ca846f0dde189c22b83eb0b4a145c2498b710e1e294c027829d045905360fd89650aae1b2c556851c821702b409d8139020e0e041c6841f07fe04e430886350b8218dc263821906da0cec19c82f505e209ac0d4833500e62dc404d829303ce083c1878227042a124414e85cf14a621ba083c00b00f2075c5e7406380c6017c308800506da007451c8a37020e0cfc21888a1191e138c056873705762804393813b021618dc1a38802821702b415d8a010e4e02c40688ad3021606a44da8b1e8217045c1c380d113c60ba430682d1133e2b841ce84bc820f28e43b2814d0e360aec53e807d0fa209aa031c05f0c220014271806311421f842b680d1036617d426289e30d8e18d431b84690b2a1b92031ca3900be184400e8219000a0cfc3b280ad00c61f3c08381e300f2040638d81710b7a107c0804107815a1c6c1b6811704320cdc3088005020e0d1c1a687c714fa12fc43885b9132e0e9c20f810b0e21041e083814d8b7229f2083c6110c6a1704056871b000a041c3ee80f5018a1c2c3888079038609ba083c4570e3615fc0e185fa81eb184431a863718b6173c1c140638c22017c19f87db044a086413187cb000a138c0ab839500aa07ec1ec83650c222b2c31b863512ca1b7436a86e9089a020c07a84da80bf18441b6801d00c628e4083805f146e073c0d2833f029a10c20d2c2ed0ec9041e308801d00c628e40028107067e1d9405681a505da1f3c02a837d0af21f7462d83650c6e18d42e78383018a1c2c388807902e203aa1c1c611159600142718a8915aa198c38186ed0972272c56e437d80aa15dc2db861109e60e3c1ec83d508720ed41b286350b82) (ReplayFast.packedGroup 6 0x12fc44c4007803a001c3f1801d18be226c068836d084e210443a862b095612e43c181e512b600ac1c7868b115a1f144388c7e80eb2e3445e403d88aa00f43074007800e007443a406b8c2a2f02003c01d06da045c003836f00d6138c3e2878318fe02b403986f901ba2e0c53d81e3138a029c0d480ed1146104c20c8163031a02a40e587a5066a27042ae88571122127422e861507ce0faa039c0e507dd01c617888fb05e901ae1a3801d0e72226c3e2878318fe16f4056824d067a050409d82f503ae0ffa031c0e50083077417a403d8c06066c1844007800e09d41bb40338d3602b43b34007800e2c24003801d00662a244c080330432001c00e836d022e0be41bb8335053a046c09083cf15b6022418082fd044227a434987c5031e2a8c0208c53007901066148249042100ce0038032806b33041bb403386ee048456d8b8d013e22ec01d8bd8800f001c041834b02b2033c064801d06ee047c01a8033171a18ac062846f0f4a0884111805f007b1f144e288a2806700cc01ac4b90c5500ce0628033171a00f402085a708de18ba019c033006901062ab85a70aca146201ec219054e1a5c3e281cb00660bdc614831d106500ce4e2851f0fed001e01980c5003a0db408b837713020be400382190689001e5c6865d0cfa033c06288bb000e00ee25c8098800f0b6c5ec86e1000e27140dc8838806700740198b490f4900ce06283470066184c30b87930f521f9c3df4033803a0ddc14a82a3013e047c5c6862b013a00ec06284b900661e4c3d6403b818a0d1c61486290c56167c2cb846b0c1e0bf403180358f7a0b343d44033819e032436e89fd0d5e19441ad82d50c5611ac31486ff0aae183a00ec03306e60d441a78035008200ec3088acb003a001401e80d10eca1e9c42e81008083184456580330fc220f406881e5145a256c168802b17ca0ddc04f89f2807700cc30886290b3e00d4565800506ee00f414a80c501a21d943d380ad14021c2c38840358c222b2c01d8219069e0d441a68347003a00cc002815706ee010414a88bb018a027404f8035023e18a4076859f00c61d8c3d481e3063a130a031c1cb05ee09bc134831d022609343b3871d0c0900ee30880050066018c565803a80c72d24330403b80661844002801d068e0ddc14a8041006a18a4315846b08de12e425880cf01920d3c1a884e302ae22ec331865d0cbe1bb437b803b023e088410f822300be16bc2cb85950c6614e434384da80bf155c28e403b818a0b6c07681190076017c3d687630f7a19140f182f5031e2e2202fc9c5104d00ee1a8834d0c2215b42ab8194806b1e0439b87c30076200c0608034808300cc3088377052a007408d80ed00762b2c01ec0330c5612e431483770242027c1a7835102ae22ec55883cf134e088410f8a0b171a2cc461485970b322b341d08959033d00ee3c087c303c600d664a8888806700cc3b180330c22007401a87c30282184409d80050286293c25f803b0de61844002845300c601c4308805f0f7a1eb4565806302ae1e14020863506ea0bd42b681a9007a10942cf896f03dd01062b6834d06de0bd40d4803d044e08b4212804f0b3e2c344b7885a8077017c3de87ad0276018c3088005002a16f401d818f0c220894565806305b60db408b82f505e206a40e080b903420cd42b68cbf05f20c64076811b0192289432580c30cca00fe237860f0a1a189a01dc3670076070417a403b80c60db408b8344806b00cc3e180330c220074031805f006a167c31384ab0b7e108c01d80e502a100ee308800500c600fc06280dd0de6005403585bd04a20a340d38041017100d63088033003a018c01a878500760394038c1d105e900ee0198611003a00d43c2806300be001401d803f018a037403986f3002a01ac1a386350b820a0c038403b8066184400e803500c600140a5803a80e71ef414087b108ee15ac3128cac80771e1430882f5038202e4009803b068e18d42e0817f0102114c14185fb046e2e1a01dc1c1067a29dc5c38a4f046e08d422985fa806b018c30880050076039401f80e5006a0bd201dc0630c22001401d80c501ba1bcc00a804100d60a242de406b802a0cf412885bc8083017c3de856d0c2206a40d081a313620cf414083470c6a03d42e08a110f7d00ee308805f0432018c0028117007600fe51d815080770db417a81e1002a068c19e82f100360cd403a82bd007d00ce308801d008200cc2dc89d880670104308801d00661d8415d8063039609a4126826f0c22001408b803b00e6004c4ec845300ee026c17a80c502a61d8415d81cb0ee218441e886fb069a18d42e085fb0b020dd4090877d013e23aa01dc7610576072c2c982f480671844020878100be1dec112876b0ee200740318005022e15b465f806b006601cc00980b1027a030c20f838f072a1dbc22b803b04de06a44ec84250956189c286814d0c6a170427b898e80770db44ec8077031500ce02f877b0c2208943b5877100c6001427181570016075c019826f083e054c4ec845307de031401d8425095632f431389cb08e6053c2d2845f017901ae308805f0ef615b465f82250ed61dc40318005022e2764229807b00e602c403580c3071e0e54212876f0956189c2d285170a1a053431b8635098e17045b8838306ea0a5414e84f50bfa21342bf84f1015e1df43b38233018a)) (q (ReplayFast.packedGroup 6 0x2c0898042808b089c04f82288087005400580130e561c54022872d0e6e300c263804700861242128c05514c9011602284790939066e4b7802b0a31011600a800b00261cac0cd83e10df2011c021848d0e5a011404980910116133c39888f8843f03345d2419b802a004c0058113822605e43834113808a185c0064045808a1c72018c007006101160218045002a004c005831906ba1c5c1a381131732066c1b941138086011400a801300160c641ae87170126024404583e1000e23e2002c113112a094400281871025001600287dd06da10dc1288117043e22a212bc0d104b62572128c75910fe001c4098113112a06043be4237888e0a842f74235839a049a089c8a710fe00143ee84b5022618aa111c0250d950856196819e83c3017462b41df8292052c126814304d500be07182f4800b001410a8894800b21fc0ef881309c600bc3fc8617000a22a20efc8a7042a225412b88a7042a225412881e104462294193879f046a15b42f981df113908d601787f903c2185c1948759042a225445483270f3e21a441a823506a607b4653863506060c14265859504ee03bc16a8b010fa622f211ac02f0ff2078430b83290eb2085444a88a711520c9c3cf883509da13a420484cb09a61efc11b85a5046a0e4c02780a316c618d212fc4af0c4d088e2ef8223042a18f2122c3531591088e43188a704be21fc10a88950446091212fc77d04be085444a88a704c2094410a84ed1129098621c87bf00fa0afc13585dd0bf9097e453859f0c4e0854128889484af04b443f4251896a21fa122c7bf046f1ae444e4235906a229c45483f71515088e61d88a483c31df41778a7b03c108461ce8646805f00bc18d835d05de2bcc18a8101007202fc386402f9026084401782c10eb1087e018887e805f22a4409887f000e1d64017831f065e0bba108c00710fd07863df81d7038a1c32089c1130f3e1ccc21b87bf0efa218c0f081a9042221fa0f0c07d024e05220efca1910c5044e089873303be10dc3df877d03c2218c43f8211029206a412689d084231df421b817903021d6461e889483bf21a441a87330c5218ac255840f03be0b9417582d1018a21fc43180d300ea168c3be87bf02a222920efc1130c5612ac314859f04321ccc0d485250a561efc1c7886310fe0e942c8877d02a203144ad41138432229c16d889d124e077c2b68113114a1ccc3df877d0a36189c431860b09560ba4062815083bf1e7c44e88a70e66167c2d388a50f7e1df40ef8437057e218c03e826b049a05220efc89d0ada0b6c49381df05d608443154113913a15b416d89270c4e044c28d860b05d20846237887e83c316ec43141c3804a326a00bc017102e04b44054017802e1eaa0d1c0cf1361005e40b880b096a138c00b87c9100e200440c8611001a1d1465e81a3102215b465f822507ee030c28b81c114c62dc431a82750731070602784ed014608b20d1c1d905ea0314618418d844a0e5406140a78aee18540f883b707ca029c507853d09a2182c282850319ee0c2413f80f90345005e00b8211101603440c689a7100906360f088110f5602b40c683a50752006438b418d902e078440887ab031a0784408857b10260704108880b01a21c7c403881914ce2afc0ae85bd13e609c402783cb118225fa0c6c0ad050a063429681db0e2e00642278b248383084440581e1102220542c281c101a20e3c1d2899f0c1a28b41748433035216dc0e141c1838213cc3d54147818e051a108c2110e8901d610e80748423138c4aa41e1836615b440b81e10e8a202c0f7c0d103ca235431286c683c307540bd800c83bb01a42c1824083a3129430741c3815a006439a825f0e2d07063b487ab0e3e071c0ed8717038220140bd89510e8907062db813b03860a6c2de828b05220cf20d2c2990542198a0d1c9f711e6197c21d8645009a0f5a0cfc37f0306171a07fc309060a056407f419b8e3e1c6c19f87368333014c0cac2a1045506362dd8a3c82a301f40a8833b02721ed20b5c1a912060912031c06302d5062e2b18772802f005c40c4185899e1cc20b5ca7b185e1c5a0b3c2a1053223ca0a9c6110c6e18d41b886290bc622da0a7c4cf090903a60748750829b170c464414b8292093465941138aca20fa083c10702c20b62088c3950ad626c406580d3027a28aa080c1a1062502ae0c2893f0019029e30a83b70abe14ea04cc0b70c1d01c62d3887c803b02ac2b3823c800f007404c836d000e109c3f14025836e3062003c01d0f060074457801d108221d400387c5015a009417c80a7113612d403889c5114603d43d2856d197e0dd456b8cbd18060a5c09685a50b5a1c0c26481130202047a07ac31d0e5d01c607280dd0df1009600e884110ea001c3ff89b9004a0f3c08882d501e9009600e811706da1f1405380ad004a01c2053c0ad014e01cc37c414181ca2e1a088cad706ea0a5c4f48110827b12cc256846f00bd044e14b84b5197a001c5198c03044201545128b7b08e21b5c36a86d30736191c32e8b0d099a169436e410196ee327a07ac00715ae253a012c007018a2d041ba84b509da11dc3138121004a179c02c40bd8f061f140e580ad00e62e0c37c40af89660e42054cb8d09fa140c31588f70c51029e364826081330dcc003c01d000e22ba041c5590a71020619b831480f7117c23940778f02) (ReplayFast.packedGroup 6 0x169c613400f83a60cac007805d03c20ebc12082b3042d1386015802905d50bce19582f289b3001c3af817b0f0510963ba88b50f6d0dd62af8bb286c305fc04d407180e21eda161c32706fe05d41614297885213b20efc2bb133501c6038877480e70d1c1b083710c6a0f8c2e084d880e301c4405842511060afc03984ab0c4e041e2cf81de81570d7418d837f01560e4a038c883110a138c43e808700e213bc3ba882500e621b4255862707ee16b43c9879709c213a417a81a9020e07041ba8297151513be271807112a6072c3ba89b50f99109644184e300e301c42128626820f0d343f8836d03ae07640e28715010e041c3ba807310da12ac2ae88e910f113960f8856101ee2372271c8b50ee9137e308863689b30e0c2fe44258eea12ac039400d82ea003404d43dd80e61eda020c329120e01046178714878b162c1e240b783aa009428782d30c1e02dc173409987f6130c284809880e702b45b986db00e50f4620784de820f1dd43e683dd07a2041c3ea43dd9016209443b84d8820f02b45b987cd07ba16e403e8107084a31bc1c544e187a21f3226fc59508b513665a488b90925134614585fa84ab0f84131828d001a05d412a44cd95461f12111c6c30dd901ce039871481fb03f4111418d81fa06321d5c0fd0755132607e8652814f03f4053407581fa01d20d2c0fd0349131607e85a082cf03f40b340a981fa02a209ec0fd0279030e07e80c2898703f445e405f81fa017a25fc0fd0aad12f607e897e897703f461244a781fa3002152c0fd0549129607e8c6a894303f45f6449f81fa192224ec0fd17c9126607e8b20892b03f44a7449381fa2ac2246c0fd1625122e07e88f288b703f437f445981fa12ea22bc0fd16610fee07e83fa88a703f4321444f81fa1932226c0fd0db9112e07e89fc888703f4333443f81fa198a21dc0fd0cbd022607e8088886f03f432e443581fa1b2a217c0fd0c9d10b607e8a84884703f43b6442181fa27ba20fc0fd1235107607e89e8883303f446f4413905e1aca187c207061d0bfe30582ff0a750d6e07e856d096a0fdc112835a880b1cfc00387aa87ff074c47f42f383a60bca07ec0fd10e90f161f0860087671844319425581360ad414585fe84a3187412a4111878a0442122c56304a108d630e824482ab18740aa41998aea06620a7c61b029d05962c583b28157059411a408d811a02aa1fec4e30c790fbe271863e87d7138c250418989c61382006c189001905c60b8800c82eb05d40064187830e00321f3c49500190f9624c800c87c7116400643e188ae00321efc4df00190f76229800c87a312fc006417b82f600320bfc17f00190a3631d800c830306040064093851a024a1e7c1cf00090f2e2bb8b3e8377230c172802703750f160ea8acb10e90ece16283b287872b9c5eb84b717d50ae621d84b709d90ab600388828447088c37f42558c6a18cc1a98a52848f29bc64b80d304a9065e1948122801b003444d410d855a099a032c16f02920e4c650400d90f6019444b8157101e1eec3bc810d076205e43ec800d0f36019444b85730f7621ec3aa80d103be217c2cf85bb1622224a086c7bb0ef202b4086889900ca225c43d800d0f362cf4308857302ae203c430882d05b60c6c5a089c50fea224c12285a712fa189c586834109621aa4348864d048e17140cb410d90f6019444b863d0f76055c407877902de05241c9835f06fd019608682b9101e045c032889a857304340bc8778831b0f3c4d380c90319043643d8755000e1eec40782bf021a1de2155c2b90556026a1c8c1cb138d08d60b18314801b1de4006880f0f7602b40a4814b0276050c11a872a821b1eec0ef85b910bd003608687d903aa0db41c8800d0ea904361c8810d0ea90efe1678c0b085e0b9a0f1c0ed03c50b060c182c087670cb450343b1872604e40a540e382e60ad2017c1d7005d01060718040875f0c7c2fc4391800e21ea18bc3630721011e1038047062e012455541dd864a081c0ee43ad849a026a1d5c48901a6155a10ac19f02e60e4a005c00b0429077e00581de8157002c0554151801605420a5c00b02950e9e0058c46833f002c0cf401d80160072033c00b00cd0b2600582c88743002c49f439980161ed2161c00b05850ac600582b08293002c0a442c180160b021c9c00b0e510e2e005838a855b002c156436380160d8a1c8c00b0d750e0e005841e86fb002c4b942b580160ad2052c00b01490dc600585c68137002c04d436587722bd21adccbf002632f445e407180e222021a2c7e510ce1d9a19dc725000e1c52002c78f000907760ee8004867320ec002432f98fa001218ec52f15490c3e4778004861b14bc54342ed982e001216cc9eb00090a3e1478004859b270c00242c18e9e001215eca5700090a9e54f8004853729ac002429193160012105c20b0009083e1078004840b0814002420184020012106c20d00090a361df80048517175c0024207840e0012144c58100090a0e2be800484db160c00242658af60012131c57f0009098629786e6842f14bc10b425b8a8e0012089c5450009024e2a480048123150c002408b8a5e0f1203dc52f0785011e4598004808715e400240158a5e1642009c4b100f5002e0458093012223e400a80130016011c38b80070e26010c0bd8706808f005400580130e0e0604021c013002a))) (q (q (ReplayFast.packedGroup 6 0x5243d6813308b600e43d483fb0d56001c4a688e30a2e23041a04133856a1e1401c87a90f8a1eb40a4844f0dda11342d3824314ce2afc1aa848d0266250426d42b580721ea43e287ad029210d4360844d0c2e0ad42d387bd02660d6c31a8a8909190d6e3dc85df0b9217841de82a707961ec215ac7ad00721ea43e28149089a116c15a856d16a2185c1ad8a8906470b54188c48d09290ad608b828784a61012121c0390f521ef42cf828304861e9c16782e7118218940d48a4884870ffc00241fd8c6618d41aa84da834316943de85a30f8216542cb80390f52167c30b81a10f4e07f4121878511ca010c291424387fe289a0fec7bd0a9e148a0d0c5a50f7a168c3e085950b2e167c01c87a90c2e23040d4852d0a9e161c02188e50f09052625c8ae48247034453786250cd5042616882dd105e07f4541410183aa0ba40d58c970d3e145201cc7b70072090c18d87a706461cfc06883210f0a04043de8a4b0ada1b1c46a82eb0c4a1f0a080c7b70072090c18d87a706461cfc3e18763020204b40c0410181a2167c080862505ce079430681a91636267a080c0d111aa27840d489a8817f15dc57c40398f8a090c01c873f078a0a1c0848a5c80730f140a4824300720c440d08123029206a43db82b5050d00e61ee83c50292090c0808af3007202fc37943dd850e05240d487b70f4e0ad60688a1b0f8505d6146817506fd0a1e121825383021d8a0a4c24306ba0524189831504a6030419e414987ba0c4c3d383150f6e090c0768149050e261c0bc89690e7d05260a4876282c7058c04d417582ea0ad2084c7b701da04244d543dd9616090a1e2c35d04850e8e14683c48723103420483d8854b028c152437583aa29b218bc50b062d07de29b853b04fa07da121c7c504861eac3db843300610da61728c1b17c60b4416984e107e50c5e04387c484b308ec1c8837484871edc3d3840504b21d8a0a0c38f0a4d048e3d3876302822bca05dc0bb01ee119a082c1230f8903d60188782811b041419281091242060c18b808d048603d43d54317822e02342478316811b0c944d0836918ee026c1d181d501190e8e0bb8764820b060c4068891020a1f5c1d183bf901a0cfc4474105820a1dda1d1c03110f10e4613e8cc2862f021c05e418383060c5a1bdc3a106f60a4a1b2c56b0c5216941b280b709410b0e440861f11590946003888080e7018c0c0404f83221cec027876500e61dd20fcc629081a0e8a039c0f712d1013e0c8873b009e001c3ba404f8ec6064439d87690f020b6c3b580630c2e013c314862706821a9c35481f90ef601cc1c8876083f303dc4e280c5023501ce07b86170ada2c3403981a9036a0bd432380c505ae3012039c51b0816182427f844f09aa1202027c0f70ed21dac2cf81f90efe0a3403982bf05861d8408d811f018a013c02a89c50ede1dec1f085ad0b4a17f42e0825083f307e4062813283f3169c3bd89c50ec506460fc8765022e06443b4834d0ec60bf4195876108221dd404382ed0c3d0bf608b8aa3010d096e652844a83f3018c0c3876908620efa01fc56d044a00fc061419180c6061a035c61f030e1da2031c06312920d340358185902e05e43c0406b80c625241a688e9096a202c0bc877480c7018c167861714c225241a98355099e01ac31985c105fa1d4407b867707ba141c24084850112061447481e70c12118c1da85350d1a1c2410c84b704b607e453c8191094d0bf65c0806b899e1d74398888280c7133c031873112920d3403582fd029f205c04ac4f50f01018e04a888300c6115c3a880f705fa053a22bc8c70ee9018e2678949069a025403186170c660f74278801706521d4200bc0170ed10bf630b84cf0c66252417e847917560254031834d09d212dc257847f08f6183c22b859b07761b0421a447f861214d41dd86bf0d4a13cc22643dd899e03dc33b8485099e0bf41a98355152a11fc29885350931018e031878117021dd2031c063099e0f74441873109eb05e43ae43dd91d212ac25a83dc830b1e5c3a8805501ee047a031c949069a1da400b806311ea1d140c2807080c725241a6881700c6202c40884b510a513ce2ca83410c5113c647a8745064e1cf2277c5950ba9138e21b8694894f153c2ea85950a36129c3ce8289113d129e14180430f410bf630682fd0901126624c830888ff133c304845708fd1266540860e88af14cc5c943bf869a0efa21ec29d172d0ebe31b8635060e17140ad844f12d50d9631485a505ca306c5df84a085670c841038c7a80cb1f14032878284f306c406688c0849303dc079842f083a1b041b2424188aa190418280ef03d219120cec3f70c4e16b41fd843509861a4c120819d03d2092413c83048483191c25f81ad05aa29420a5ca4d0a550196056814b030205840a481430276093403286f918fe0e640ed88ad114622bc61d8884842f06d45414123920e048c49786f883c315a430b8cbf042e089c0d688210c8e07840ca842f0482117c55c84ad023211c45758302848312642f7843d0bd5085e30b81e10ad2065465f829904422aec10b8241157202bc5af81668483046409e8309060613a40ae84a683c315a40ca8cbf168e078411581ad053210745fc843a832b013c0ca421788c203245708ab916be115a0f0cb47045a08a414c82a103d210745fa849e83a7001c442405d8aca) (ReplayFast.packedGroup 6 0x116c219875d0e821d1c03a82cf03e2158464882e701660d6c01085050152035a03ac2cf03e2158464882e701660d6c0108bdb0a0a035c31584b900e910ce3a0843311611196083800888b7086417c845b066a0d5c3ab84639546002222dc3090865115e1638ba88867060439d43098c2e15843ae835b0c1607c4184853d08661d4c23e8c030ea110ee4e2800888671d7430b856106b607c429e85050c1211e421987470ea20fac25a8473078e00841638ba68867185c06f84c70c661d7a215c8e701bd0dfe0698b5086c70d8c1bf441181d21d12206c5b90011102e492800883af075c00443178c2e0c5a0a9cc5b069e054a202c92f001109de2f782770bd1100e2db80088763184c31c4107825a0ec408343ff83b20022042c0f717ee02121f9c1c700110f763a9800710f1073e0e7800880ef01dc58f43c5895e32e412f427b896e2cea0a6ccbd0b92094c0a6853714ce14f4304850504f6179423984710852033c2f4840d09850ede25a8655001d0ebe06780c9097d0e8e2b78395197e017c238436183e2188447288dd0a0a1072195c0070e810c4615f80088327064c0dc42fb87061d22179c6c1085d0ade2e48280856b0adc00442a580a2047a120c24109d9094e26586328483128c27541f78c260edc29b827d03ee330c34684650112120c0ad8c0c845f12b423841ed88e2118422f84c283c709fc3714141896a286c0d48627028225320e4c17106c106b622285ee831312ec0688cae818f0b8c06386270a3612dc25f4169864e0bc209bc4c30896243c33d813680e70d54039414b8ada185c0f88357152620841dc86bf0482191422a827f035a0c240228248822b191418840d58c5216942d682e50c5602dc28781d10869002600487c280af015c08a407381e60554269815e807f0f842fe4039800e021a014c1690311003e1fb86270b5a112a004c7b7007e00e43d480090f4e185c007876301a21cfc167807305ca00a4315403f807e100c527403f8f8a1eb400780090f4e032c069864700721ea43b180d10e7e00fc315807382f210ca01fc6eb059e185c23584b50962183c21a85970b3618a40fe8073086500a62358b428013002445f800e8013003c06a8253007e1ef400480390f520a943c287ad0352072421580b1185a1cfc06781e3136e1ee414787b10aee02fc02a81e909f60f52004c00f08de0e3c01f87bd029610ac058803f0f7a0e3c007846f0296002401c87a9054a1e140f4800f08de0e3c01f825301aa29343de842b0352148c13287b1017e30b439f4009801e11b4014846f071e00fc3de825301aa0db401c87a905b6185c3d680090c4e167c29180430f82168c3158509056a183a01fc0d506da00e43d482db001e185c01f81a9004e08bc237846d0a22145c0f6860f056a18b2117c00f007e009c0d482a50f0a15b406a87ad00be11c425c80c303db1d8c064822f0e7d017e3048461065500fe15287850ada003c512803f03f611c425c84b50ec605ec39f80cf0192017a01fc00f08de189c0078029054a1e142b680390f52185c51285a70a1a00fc10882a50f0a00e43d481ed03d2094c30b87ad0c8e1c14277860f05f618d43e2403f801e00a423782a50f0a15b401c87a90c2e289406a836d05b61eb416382f3007d0cae42180c284a700e43d48617001e0a943c281f10ac20b1c12980218042009c11442c785ae163a129c25300721ea430b82a50f0a07c406a836d05b6003c06282f106521cfc163830905e70ad431542c78ac200e43d481f1018a04645e3822884a703540f1c4b504a504ce25c81e281ab10143b1813301a9078e27e82c70422030a06ac00f0f560a943c28007080a0bcc3de876300721ea416d80c50c2e1eb417a842b016203643dc89b700520354336864b05aa07a40f1830885e70bcc3d5431788da00a428682110c1e035416a866885e7001c18b42a5801e0a94202832b043203143b182f714f602e215ac0390f521eb416a8b5c854b0c9c00780c505e10a1e60889f2850317ac15285e884870b3c30b8c07075d086e14a822a801f003c31384b50ec605ec0078627096a0a1a0d0cc11024104ce25a817a81f719c4150821b087603fc07d8308801f04cc39f800f0b4e168c2d587bd03421e140098243096a05ec3b142438f5a10d433980390f52185c4e5847308ee1ee4306846101fe296c0f487b1072e130a0d0c00f0b56168c2d381330e7e00e43d486170f5a08641218013086a19cc24d87a7059e23044618625139611dc095802b01fe07cc211400f834216943de87c102661cfc2cf80390f520a0415a800f0f4e0b3c42387ab02f21d8a007c5870252003c17986f2856b06842d28243050306842d287bd0b2a165c3e0859f00721ea43c2835b00860ad4140894c856b0ad43e2435b8c2e158447242b583421654099873f00721ea430b8635069a061c3d54281871e148a108c2d70a290686099873f0f5a1f14009814908b6142c04387ab03421e140c380390f52185c2b68b5100261eb425a89ed08c206720d0c7c5026600e43d4861700261eb40a4845b0a16021c3d58435034219cc3e0873f0b3e240c10883a302ca018c4f681e708c203fa108c7c50266004c3d6814908b6142c04387ab0e7e0a044a681868343183416a82d7042211d2099c1a1002604ca0d0c1a1071e045c202894d04a504ce08b840504a6)) (q (ReplayFast.packedGroup 6 0x2205ac2c3102902ce1618179102902a61268008814f09f413f8230812f099c0044075839a0022020c7e5011a1e2a010c5c90001007e0328426802b0e141c4853a8003007c000802107ce185c21580750232206404b801f000200841f3811703e2158430b8041069614f406f801507be22b400485b7138a0e0c04784c0812f025c3f1801f000200841f386170855028616780b303560b9204bc01f000200841f38479022e07c42b0861706d60d6c06f8505098e02cc3198097030e206204bc36d084d015e032881880430284053856103e2015c115829f111e0a64114801f022e185c1b5835b11ba182c28280f901f61914010802b121204644054057814e000400f811703e2158430b80a90a7a025c2f683cd00ae1adc05a40a98142029c14f8119102d025e15080968143007c00081870ac207c400f8117014e010430b853d11ba056400a835b0a0a0dac000880d178a03e423e86330142108411540a1884217ac2f68b010b56028467a401586920a7c2f6822b01420f3400a8056814f0be408c80a700820d5c64e8810814f02a400f80a70fbe002444589c4814f046406b8001003e04d41f280a6826b185c2b081f1178a2014020834d10ad029e08c80d7014e022c00083e10b0a0fa41c78135101601041a68884826b07c42b0861708ba0d6c23a8021058e11c40fd84b9083d046600f8001030d035e054888d0fae158446680d7101a0d34448410d8706002206bc561003e00044668347065205d2054c0a7011602a44148001003e045c0f8861706b61414059833f030e2032059c2cf05ca230c0d88456815302cc1ad84fd015102ce000801f0586061c40a40a98152035c059887c815300040f885610c2e0a34648835b0a7a11f431988190152221206bc6170ac207c45e28001003e00242db80b310920f941f0858507e2062c30040b386b6000400f80a9030e02ca054c389067e02a2059c17b0ed1029e000801f030e205c4a58040811301c43ea407586ae228a020c5611199005632c842e800307c42b0861711ba0dac1ad853d119a056428280150692000405380f908fa010414f829d086e0c2a020cb010456191c607842e80031584466801506b6141430581f111ba056430b853d06ae007c08b800106920d340ac81f10ac2185c03a843f08861bb433a86c5008203fc1dc80b3079a230c1b7822a80030d241a681f100ea10fc04484430dda19d434186c5008203fc1dc8001079a2dba03ac43d0142014c02082230771010626e84ea802b035c1ad860b0ac223340f888dd02b2185c00f8117001200540d481d9038e076c1138119034a19d402080ff016202cc4608710808305640318420802b043402080d706b614143048561119a07c446e81590c2e14f41ab836b003e045c0a2801500c603e42108227160201d459640158ac2086409a82750542110c36283b9078e110400a83c90bd101d61ad85030ac223340f888dd02b2185c29e835706d6007c08b807501f204d413a82a10442110c0de86c50e020ee422085e9072216ca0dec27b0842094c0b34135976217b41dc84470d8a196c02b407583620d6c28185050c12182c2b088cd03e223740ac86170a7a0d5c1b5801f022e325c32286790ce201d407f827b08fa107c09a84af0951062e024821a828b07c42b08119102a260c3ef82e3115627b4440410d8ac223340f888dd02b2177c08c81a902190466113804504ea138a086c00901ae16dc00f8017057e09a412683a080830d6c28185050c1607c42b0861706d6007c08b804111860b941638021192e1914250861711860b1c33880ff00c622ba03ac61700ea09d407d404181ae007c020881701ae007c3f08329185a30bc2fc87268083238c00b80410fa9035e1ab8119102222842b088cd06b618240f888dd01da007c10c80d70316027402281a9037a1f6c3f7877b020e02b44ff81450dfa01e40b683ad0219035e4088275044e06a406b87db037b0ca417b80c513da21f206bc81104321fbc06b877a831704641ab88a106b6140c2b088cd03e223740ac86170a7a0dac221843f0d8a1ac41ac806304a60ee415c848a82330d5c2b088cd05f2327203acbb1045617ac2f680a10812015c2d986cf0cad007e03a84e5037a0c240f885610c2e208446e836b06b614f446680f30a0a0b9c13a84330772015412281a90316007c2008119163631a20c5c1f10ac2237403a861706d6139429e882106b6141446683090a16062a0dec07507860c2428581f10ac2185c41088dd06d60d6c29e88cd0a0a062e2b081f105ce062c1dc86bf0c8a012c0108120831707c42b082450232015405189a707b200843288a0d0d7a19f40de80d105c607e208cc0550232048200fc56100ea07c40ca85df0612086417983c70316091400a82990352235c00f836085e715840f881950c2e20841b5835b0a7a237428282e7077203cc14c82f2878701d44418007102e06043c0430986120f0a219c6bf0d8a1914221802115110f0e1ab88a0861301d418481f10ac2185c1ab883110420d6c46688dd0a7a141428180f705ce0dbc20783c30d82191c1dc8021134d103e40881810ef50c260f885610c2e20841b5835b06ae237429e85050a0603dc079862b0c520b9c18480a910f90c262078167171a21f2173c18b16022e9a08cc11900422d8c13a841c81af041c43e40758612) (ReplayFast.packedGroup 6 0x34c16f80990e76089c03781e90ecd002e3c08783003230ec3bd85df0c3e1da41fe801f056a0a0c0058a43028100fe2d1812c807708745c6803b17b6091c21a40198efe00643b480070e7600fc3b280db01e900fe0508019807e1cec0c3803f0e761e043bf88e30032018201fc781007e02c402c80618eca00fc03040b1807e1d843bf82c5003e02c41bc800d01830a2c054829a81631dfc01f8761058a007c14480b105160032058c28d0bfe0f8c1b88174807f00fc3b2877f018202c43bd40c18ada03043bf8781003e1dac073818704aa1cec0c6876e81cf00fc0608781096a0db43b587830c5632941db40c1807e1d94050c77f0ed20284058c01f048900fe3bf80b10a9e15b42bb877b018200fc39d40c18ede1e0400f800701a21da40a0825481631dfc00f80b1008603040d484030a490306060899d05ca036c39d40c1803e010c306803f0e76267c1c784030a4500fe3c080db11c6061c01f40b184321e043bd881d01621cec06d82e505d6306c23780c081b7006421840c18f020b7c31540b181a20794588862513c501b665f899d08260792030c0fb0ec1007e3c0801f0ed2018419f80f480c30184096801f0ed2001c39d806d0eee02c43b381910f0502c63b2801f0ed2001c39d831f049e1e0a036c765003e1da4003873b00da232c3b3406d803e1da4003873b07ce02c4036849b0ec102c62638b950f0501b62b08613028a0d343c14061803e1da4030833f0eca01b4050c0390f0501b61ff858c80c3007c01fc0f50ed1007e309876b06da1e0400f87650f0600fc193831b06521d843b3873b0ac20084000804f0b9e0184036862b171a0f4408c814a80db1dac1b68781003e1e0c01f876506361d9c194873b064e1d8400085cf00c2013c010862506821aa435686df00da0fd40fd85af072a052a036c76b001e113c3bd8149018a10ea030c6270c5212e4258825a807f018401f8781025a061a030c03f0f021e0c00f87650ed61cec0508767009e189c03686130aa613f44b785550a3208440cd814b08d2018416a860e81430d7400f8765007e1e043c18b3918f61dec0f3812d02ea30fc3bf403f803e1d943c0803f0efe169c036403f803e1d9401f806d88c61dea01fc06d0e76177c2cf87810f06007c3b2836d0c261dac2a984fd0b4a16b418880a102d20bdc3b081a903ae069465f8a990e0e1dbc0588133007e0d1c0928174807f18d420a85c1051a00fa050c73b0f02154c27e85df003e1d941b6876b018a004c05081a901be075c0d1876101ce02c409940a185de1d92036c59f003e1d940cb831100da036c047870680db007c3b2819705ee06946168706803f028410c87810c261dac060873b0f06007c00684b500b213a44df812d0ab2084c0a685a31695007e3c180a101821cec068811b01da0ad410c836d04e202a40368767118203cc0d481bf0b3e007c3bf8559056d030605082b5030e002c3c088e300320ff2050c7810f060284060873b00de061c5c087768183028417c87810f061d842b0836d0ed6034400980c10efe17241ba85a3167a048c21a40c181a202843b080c105b60c4408d89a701da1dbc18c830d13b20cf42068a1902c206fc61b813e81431e043c1876101820b6c30987670042013c00081f1148e1dfc31880a10666300c0ba40a18ed6045c00c80a081c718240f140c1868e0d7452387668053195421a882f03aa13a407e88d51055007e20689d880330c442ef836d030e0e840b980a906be0cf409f80c10032088c206801f0052105c52e834500c61ddc4c28491025e125c071807b05160dec2a085fa809710542658ca7097901162b081f10c2e00545b88229008a089c02582a904922fc434b41d383a62062135c2c50642011a0a5c56d029607c410b4269910a001c02b4267815206fa0cfc14703861292071c0e3033d094e156875c80371d2c00388488023006c00840c38ada030a05cc0b90ddd067622e811705b612d459a847308e2067418b825e833b12d422e8471073a0fdc2398b35044a02c408b82db089e156a05cc253033a125c387861501720bd20cec38d04ce02e430a86170e1e26cc38c40b987fe1bf439380b90ada094c38a81a9096a189c09a850d073a0e0408b82db05961c64108819d062e2ae2133c2f504a7038438342518fca1fc4003874283db2aec29089b10a3a16a409e850103d9068e1ce81a280230064008833a80130bec00441df83be0022127c2fd001102ae0558008842b0854004402f805e00220cbc19700110936155800884970f3c004424585da00220a8c1510011049e0938008803b0074004410b82160022119ca01001100ce019800881d703ac004405b80b60022111c399001102b605680088443338c004421b8f2a00220fcc393001107ae4cb800883b7241400441d9849600220e6c2af001101e603c80088397093c00441c784d6002203ec07d001107162dd8008837f09a400441bd84de00220d8c1bf001106960e280088317076c0044159857600220a2c8d3046603b453882fe826b12d4368894c8267184c2b0844d09861a5c0f58539008a089c5b882a882330e8c1ca8132820f032448840c3872a030a059c0b30efd03ee193840a811f023c00440df83960022059c0b30eb603ec06f405981a2286c25a89f30046016207dc88111560024083818081bf094440a40d78f26)))) (q (q (q (ReplayFast.packedGroup 6 0xcea09fc3950ad632bc290851916d6009c28083ab08a619f40dc40e781ce204409f887d021a22820a0c49f0456023604684e2827f039c207413b895e195202bc35500ae057c18186cd09ae07a42614139888607fc3788096826b03c407581f906c504ce075809a81cf0db4073802e809f013c406413183061ff446080c5065a01a40c38063111e125c09880ed0a0e079c10a816507f900364508035102e04cc00682e506d2079416780a10eb9003640b883d036e06bc15a8135059e0b4c3fe8651064231ec62482030d8a019c0064135902e04d44414067856a06a442a81d507fa162c11e80f103ce215403382c9040a1ff427e853b00c60ee209aca2d012904ce4508035102e220c4ae809481d3013c0744011802228f2097c1cb034d046640883950b4e15ac400805d044a07ec5b5851908960eac356834112f904260058119021104ae2cf81cf0a49034e17582e501a60b44261411f883a046a03ac1b100ea1c5a08ec0e501aa1c5a005c171001504660bf800a821705b400540f182de002a072c0e5001503ae0be800a81bb05dc00540d982f2002a06ac0dd001502c60a1800a810b188c04240ad8c22035204ec2cf0375025e30e81fc811b0d4c57d40878ae2279203ec45f045d015e1aa815480730fcc02b4035807200d2018c031006901e601a880a80ef0724005404f800e00d2004c00b067e0b6c056808d142a013c3fe894b001205dc03c8077021501e6056813b02721c9c04d80790152025a004c2db146e0cfc0048cda80ef016c03b4009811a002c19f82db001202c403b4009815a28540bb810b163e04e403e80090135013e00580ad142a045c4f88727005e02740278086813b187c441408d867e094a02dc09d00b60234058c035000e1d74005836d015a00bc50a80390062013c39380d9077e27c408c409d823e00d2041c505010502363f0805b806a001c1b6808d067e002c3a080ad01621c4403c805b02da03ac04e825f0b3e0474078811f8c3e00ba078c07902da00241d340eb896a0fdc09687db0b4603ac05a40b18e82002c25a80d90fae23a4017405b811a0cfc01a82250fb6002c003874100b60ae43e7409d811a002c01a8007067e1d0425a8b350896027405885b10886179401740b184e20e9a04fc157005d027601a80070e820db427684e914fa057403e816d013a0d3c017409d888610a404e80b5013602a4111408d91c600d60178883011a21f40438035011102364128883013e023404480b10f2e073c08b800b06ee004414a81c503d502c65a488b909260dca04fc33f084a1f52046c36d01d2023405a88830c5612ac00580ad13fe05443e6408d91062094044833f0c5202c40a987f106ee220c2d585a30c22209414f82a30bc61e5c3198a53011900d60038825006a0cfc0cf4035822e0e1c095833f1852001c30582d1059e18ac31485ad006a1164251802f03aa0cfc17580cd0c5225f40a984df0c660d4404f8b490939027e0ea833f02a60bac0668147000e070c24e870509de0ddc2a9809f06d2047c078896c806b0cfc314862b05a230a40a381b3036e0b840e18423094600bc26f8035092504ae19f81d5000e0b94614862b0c5216b428781d108b104761268232820b127c11340db902a036c201800b020a28f208cc0630ff90436232800a820b0e940824109821a134404d410580fa1142081c07d00150406129881681e308ec2b5825903ee03c415240818672020207ac313062a083c0b140e7902200e443e401b80362012070c3dd1019036e3e48285102d025e1268075012d00260548008817b075458a40b9802e1e2a05bc7e50fe2055c3fd40b182ae0f6c44140a78f16001c3cb40a381c2002a050c1830ff902660f1815d050101be5af82cf05d2087c0c484bb035e00ec143841d08320472035c1ab03d2230459b850680cb0ac4005405f82f6002a02bc20903b2069a017c02f00ad013e03c816d01d500be1b6802f0fc6109c457888511c61362017c00b005e038402f402f8ebe00bc02781d2805f019405e802f066a133202fc43b005f221442080bd0f4a228c2b688af005e215c1ca805f00ca136440c405f896a04d423881b500bd00be017805680c30604005402f9146221426c8885000e1d7c60a87ff115e002c05683c7005e02e406c819d1121013e18d8269020a1d7a01dc0a70bd609cc13a8230803f02dc1b4401988060b32005c775001600642ef87830c3e1da43b28781003e1dac01d80610ef62ce41ff89c908761d9c4c18761018a013c39d8777054e040a030cb3d0b4e25f461d8627068212c435486d9089e2dac2e28ab7072a17a405184488077002c3b280190aca15cc3bd89c90ec1002e00c85df0f06187c3b4800b0076061c39d403b80760864005878100321e0c2ef861f0ed22cf400f876b01a2004c1598767048623041a3835306aa06a415a800d024208140548049052606fc11f85c10b3e153c140403b80161e0400c87830bbe187c59e801f0ed61d842b9803b00c21cec068801300d6026421a868902462c441ba806f0b9a042204cc5a30b8a0dd2037c101086901ae2b981d5059e08d41218279118206ac602841d06020652030c0190016177c035878280171e0400c87830bbe187c3b48b3d03aa007c3b584b5078a238c61d812d18aa04ac2f285a30eee10d400587610ae613240b38123192e) (ReplayFast.packedGroup 6 0x17940e080250b5a012c2458b2b04e6085a00fc0e70ada00ac0d984af003e021c588401f805612dc257800d01ce16940a88625003e10d2014c32102610096073802f0056189c1fb85ad0051005601a800d1106003c3f8801501ce154c27e802b005e01cc30882cf043e009430780ad0056039c00680f101d6008c04d859f04e2097c0638050802b003400787f1005a01244408797056a0052024c00d110600ac017861101ce15942d3897d078a0224167803b043e033406381af02ad00b60168035801a0222016c0e70ada0034441800f005600bc0d982cf043e30ac08a80230382167c257814c804703c407581f906e2026c054815f038d005607880eb01360dc4060400f801a03643a8400d801a003c0b1400d801e20f400a802f0056003c011800d006a03643ae802d0fc20c6c011800f11560c44073802b001a15b410c835d02a631ec07580f509fa0c3411040458ce601fc3234015804600bc01a83450092003c01780350056008c006861101ce00b43f080730ada32fc455831100c6223c0a98045015e2ae45448069011a005442a826300ca208411384bf0352088417a81cb09cd01960f38092808b003c01780350056008c006802d0fc203145e380c90056003c011800d005e184407380730ada32fc01a813d03820112024c00f0129008e017800f02c2008c03685df001e00ac1fe80650f45008e017800f006a205c011800f1079008e01580e70aca01b4024800f0ffa1e8c03787e102d2008c273406d805e003c01a8817014201b42ef800f00560ff405587e0814300bc073802b0aca012465f800f107a1ff40928073046a07840f480a1019210b2050c1e90056039c24f8647098a08da03fc1e905aa03fa03ac32901460bc2036c0e70aca06cc1bf806d05a6032c174406d805600bc07385651072049455d800f006a07b41cd844b00fe034a024c00f005e00d40a7400f801e08640178035005602e4086802a808b0234082400f8056039c61d800e805700ac03080788057017c030802f006a00ac40080dd009202d4050807700c200bc01a802b10021044073856d0c22037402480b5039a32fc112806d100a02a40df8075038e06a4058833d068e0d9c31a804504a1012607382250ada25f42d380490c4d01d61f08263021101b606180c9134d01760eb80e505e9012658684b100ba012465b405d8ada2f7c2378b10809300bc073869116b2113a016c06d01cd00ae01780dd005600d403087c90f16039c01680b300be01dc20880d104ae20142c589f302360124076805d0406269202ec7c904a20cc40b588c0805b00bc06e802b006a01843e4878b01ce159408c85a7005a25f44028627096212e405d87e500ea10440f7805d0a2211a40a240dd80c2058a05dc02f01ce1594015803500c21f2416785131002017c03b841104e203444ce84bb13e606bc608811e8057018401780350f16126c01589030166037c04c80a1881a004204cc1bf015201da03ec0df05ee242c08e402b805e018401a82db01ce15940b185a712fa089431384b10682039c404802f0d4e1aa4340844f09fe2aec5b585c50b3a00ac0c9407b900229e4536406981ce15b40178611011a2cac02a899501de0502033c2a1035900b6073802f0c2215942d384fd0b92299c04c8abe804b00bc07382cf043e13f42a980ad004a12bc25b862512de031c28c81af073e03bc08d4025859e00bc073861109fa183c31383f70b5a04ec2748435169602ec1d88631060d003e006810d001a12d401780b301ce00d43c58801120600b42088059004a0e54471807d194a003a012c02f006a0fbc0128804805b12d4073802d100a181c09681a90b3e011e13380dc805b0fbc012c4b50c4e13b42cf843903bd0036441802f006a00343d1881701f61f82006c7a3016600bc07380351206009400683c70ad60e5403e8489005a0fac1c38817068a0c843ae806901a224240238a8d015e223c03d80fd0b9e121c26383b2805b205c0c18344801b009401780350166184407380a1102e1d740688345064209ac1c3810b026a13f42a9800d08260ba430781af00ce118401640a18142205a012c02f006a02cc07382cf0a2600941ca8111091206bc0c283870c8e1a9c3ae834312b901a6073856b101204fa012c2cf01ce00bc28980350c2201a41c3875d01a228b403988c1015e2ae40d78343026e1a9c27f8211004901a6017803502c60cb442a80690b1605ac0904163805e058601a881682971874246863682670b6454e8092802b154c0f88015029504c663b8132822b1844167806b04f20452090c02f01ce0444098885480a3048408d805101ee03bc21f869c82bf02c419e40cd8b4e097c2b286c7010f03340a640238f460c9c0b48883031e031406f82b5107a2d7c011820103b608f4024826d1412021c42a402389fa07d40ab81a3004604820abc11b01de107432381a1088e0904262406d8ada06cc0364155837a054e0818b1e826703c4099413f872a01f45c784b3027d02060768080810f15941ca844100fa021c1e98051077a236436084c504ed01be068856500dd042e1ce81b7123d037606e810b013501d61928207140601d40ee41518c4a0d920a6cbe3018e1b1a0a4c0a30595050e06a8142822f045c080414780b602e202ec5650b4e01741d78518828b075416e860e814f029c39e414381ca)) (q (ReplayFast.packedGroup 5 0x17406280d515b60074001874a803b2b6c00982350c22046c07980f7007a04e4377819503ce04ba004c07101760144037841b071e002404d808c803302ec41b400981760bd4062890910dd001600380fb000a037c055806f0836126c0084007805e00740588019010a01e40038009100a003e3c5805f12a21042003c079017a1f243e387cf0f0e001c30f834d0aee010c5ca86350b82003c013847907820242013c7cb0226079c182830305ae11540ad85f0801f010c00783b50121000e2bb800308ba01141a086a70d521a9401880270192192c30780f900fe0c1c2d180670919009e2bb8b3d072e009c0fd806701ba113a022cb3d0c522f6c5c6844d07f6112c01380310ca201cc108403185aa07a40cc848d0609009e2bb8397009a24241ec80270bce08b2001c57700a60d0435386a30d821a841de800f008a000c108807f07f200c2029c577167a08d43148bdb171a10d4226844b0d821ba41de8097001e17841eb8053091a052c221815b060e0b5c02b40c985aa0b5c325400f872e003a01ec055020e00f41a086a70d4a1b041de80c907960e5c22283230c8d00f659e862917b62e3421a844f0d821bb41de80970bc20f2a00cc01d017a02c41e3808500f2033c00487e510020064406803d00be1042067c07900be0332057c1cb015d033619587c8803b02c402f8085015602c419880c1001601dc102801c8063171404b4009801200c2042c0b100c100f622e80f7143a0eec08d86bf019e00f4042409b804a033200cc0a101360b6404a80ad041600642ed40dd891a1b3206dc0a3003d02c601780d300f2016c05880d9902e009430f40b180b601e4096859f000a009430f80b880b701e402d8817017204b42cf80b0800b037c00240d38046167c03280cb0c4e12d43e640cd814204ca065c065163d03262bb8b44805b00b4059400d82560032063c0db001900e601c800c8187062c00640c1839e003205dc3ff001902c6125800c815f086c00640ad87e6003200cc01900190276187800c802b005404e40ab85060032054c32f00190016002800c81430994006409b851e003204ac2910019010e021800c81270af4006408d8cfe0032044c1290019021e59c800c80ff005434f4073802a1422037c529001901b62c2800c80d30ea40064065838a0032031c52300190146292800c809714ac00640498a5a003201ac403001900b62c3800c80570e940064029841a04ba012c2450019007e21d800c802b142c006400f809a0f52006c00d00f20034412800d1106003c015802f0c22039c00a82f906da0034012879712a600d40d98c2b003d00960148014803f033400f862707ee) (ReplayFast.packedGroup 4 0x5e013800f0bbe005c02c4001801e000c03c8411019a034412880e910020cc401180a70002158413c806b0ba610b2011c5df005a05640114027801e045a00ac0030c2600540f98082804b02b40284023800600d406081bf04c208f200cc03b0501003e0698060801702ec01a806d0112012400e838a8007000c00581490016000c043800301760bd401480088017002c007805b00bd003e00582c10005002e017801901d2000c0118079102e1f240128805001e081c04e80ab0182002c03b837d014a049a012c00301d21f2403c841101a21844009880105f200943c580c70ae62cf45448027161201ec015c1230b4610d2013c611002618d431b8ad503fd0096001807908221844103809d015202542e083b5009e18d450e83470101008e030801980b60064001835d0566008c08687e10eba21543d180d10aee01544ca80ed0632079c05f822b03520a5406581548047016c3e680650045006602d8019021a032c0498b1e803b01a40618048803302843e6802b00ca018a004c1430239001e19a80bb080a0bd40a18008800b035400f4003805e001c05880031106018406c4003800e000c05d80328007001c00280b1000601c401280bb0c3e036c004c33505ea101408e400380e200242a780a1008602cc00c807501760db430882db05ea))) (q (q (ReplayFast.packedGroup 3 0x40405a8411167a15642e480e9100218640688013000a029c010802b14d9001600780c1043201e42088001016a03a400280110206049c03b40058006034430c85c90c6a2c242ac8941000a27b407184bc800b000c13d86190b9215641b583b309a60f1453383530032168c214844b0d0a005431284ec8003000400780bb006a001400f800b0012012c01b80ae8003003c001841100f203a406680d1002e008c053800101c2022c484838f003a269c00d401d806a0f84036801d080e0fb2000c00f00f203a40668411002e008c05383370002254400d800f000600d4036801d004a1c5c087831c804700d406081590131) (ReplayFast.packedGroup 2 0x405a803501820564023400b80be0002004c00100be001e0078146800b003c03c4001805e003c07480050f9202ec00080b9000e0bd4004803900ed0006001800f01d200143e480bb000202d430c85c90c6a15641d9815d043201f412e80b706a60a0406b859f001a002411c808e800b003c00180790002)) (q (ReplayFast.packedGroup 1 0xe0028003013e0022001c00b000e002c10c802f000a000c000800f0012205c309803f096a200462a85c9078a010431a85e506a60a5a004c009001e) (ReplayFast.packedGroup 0 0xc00f80a30001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  intro h3 h14 h22 h28 h44 h58 h60 h64 h80 h93 h94 h106 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4065,(R u1 Z5 1),(R u1 Z5 1)⟩,Z947,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z2911⟩,⟨⟨(R Z296 u69 69),(R Z4136 u106 106),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1161 71),(R (R Z2193 u44 44) u171 171),Z3491⟩,⟨(R Z519 u3 3),Z1358,(R u57 Z2497 57),Z3817⟩,⟨(R u80 Z800 80),Z1659,Z2680,(R (R Z3978 u14 14) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,Z982,(R u101 Z1940 101),(R u57 Z3014 57)⟩,⟨⟨(R u7 Z341 7),(R Z4156 u126 126),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1201,(R (R Z2275 u106 106) u124 124),Z3560⟩,⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),Z1425,(R (R Z2567 u58 58) u178 178),Z3913⟩,⟨(R u65 Z840 65),Z1735,Z2754,Z3995⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4101 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1020,Z2028,Z3317⟩,⟨(R u65 Z424 65),Z1224,(R (R (R Z2376 u106 106) u109 109) u126 126),Z3645⟩,⟨(R u80 Z679 80),(R (R (R Z1521 u14 14) u22 22) u29 29),Z2630,Z3942⟩,⟨Z892,Z1813,Z2806,(R Z4013 u22 22)⟩⟩,⟨⟨⟨Z183,Z4118,Z183,Z183⟩,Z1114,(R u57 Z2074 57),Z3385⟩,⟨Z478,Z1296,(R (R Z2432 u109 109) u127 127),Z3742⟩,⟨(R u80 (R u71 Z733 71) 80),(R u93 Z1582 93),(R u60 Z2656 60),(R Z3960 u14 14)⟩,⟨Z913,Z1851,Z2862,(R Z4032 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4069,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z954,(R u37 Z1908 37),(R u57 Z2926 57)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4141,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u71 Z1169 71),(R Z2218 u105 105),Z3501⟩,⟨Z529,(R (R Z1365 u28 28) u155 155),Z2511,Z3824⟩,⟨(R u80 Z804 80),(R u37 (R u1 Z1678 1) 37),Z2689,Z3982⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4087,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4161 u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R Z1206 u22 22),(R (R Z2299 u61 61) u173 173),Z3602⟩,⟨(R u80 Z579 80),Z1432,(R (R Z2591 u113 113) u122 122),Z3920⟩,⟨Z864,Z1754,Z2765,(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z141,(R Z4105 u106 106),Z141,Z141⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2033,Z3322⟩,⟨Z444,Z1228,Z2383,Z3663⟩,⟨Z687,Z1558,(R (R Z2644 u113 113) u123 123),Z3947⟩,⟨Z899,Z1819,Z2811,Z4019⟩⟩,⟨⟨⟨Z187,Z4122,Z187,Z187⟩,(R Z1124 u94 94),Z2122,Z3412⟩,⟨(R Z490 u106 106),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3752⟩,⟨(R u71 Z746 71),(R u93 Z1591 93),Z2660,(R Z3965 u14 14)⟩,⟨Z919,Z1865,(R (R Z2880 u64 64) u184 184),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4073,(R u65 Z23 65),(R u65 Z23 65)⟩,Z964,(R u101 Z1932 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u71 Z327 71),(R Z4146 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1175 71),(R (R Z2222 u105 105) u123 123),Z3522⟩,⟨Z538,(R Z1388 u89 89),Z2551,Z3868⟩,⟨(R u1 Z814 1),Z1723,(R Z2698 u124 124),Z3987⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4091,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1001,(R u101 (R u71 Z1988 71) 101),Z3231⟩,⟨Z387,Z1213,Z2335,Z3610⟩,⟨Z596,(R Z1443 u124 124),Z2600,Z3928⟩,⟨Z878,(R Z1762 u106 106),(R Z2777 u22 22),(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z159,Z4109,Z159,Z159⟩,(R u93 Z1060 93),Z2049,Z3327⟩,⟨Z456,(R u57 Z1244 57),Z2389,Z3670⟩,⟨(R Z703 u94 94),Z1563,Z2648,(R Z3951 u106 106)⟩,⟨Z904,Z1837,Z2821,Z4023⟩⟩,⟨⟨⟨Z284,(R Z4128 u126 126),Z284,Z284⟩,Z1129,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3424⟩,⟨Z497,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2473,Z3757⟩,⟨(R u80 Z788 80),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 Z2664 60),(R Z3969 u14 14)⟩,⟨Z926,Z1869,Z2889,(R Z4041 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4078 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,(R u101 Z1936 101),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z332 71),(R Z4151 u126 126),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1189,Z2267,Z3550⟩,⟨Z548,(R (R Z1393 u89 89) u123 123),(R (R Z2562 u58 58) u178 178),(R Z3902 u22 22)⟩,⟨(R u1 Z825 1),Z1728,(R u37 Z2710 37),Z3991⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4095,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1014,Z2011,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨(R u1 Z401 1),Z1220,Z2346,Z3633⟩,⟨(R u93 Z628 93),(R u125 (R u93 Z1489 93) 125),(R Z2616 u179 179),(R Z3938 u127 127)⟩,⟨(R Z885 u22 22),(R Z1787 u3 3),Z2795,(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4114 u106 106),(R Z164 u3 3),(R Z164 u3 3)⟩,Z1106,Z2057,Z3353⟩,⟨Z467,(R Z1256 u29 29),Z2401,Z3692⟩,⟨(R u7 Z722 7),(R Z1577 u29 29),(R u60 Z2652 60),Z3955⟩,⟨Z908,(R (R Z1844 u44 44) u164 164),(R (R Z2853 u117 117) u127 127),Z4027⟩⟩,⟨⟨⟨Z290,(R Z4132 u106 106),Z290,Z290⟩,(R u7 Z1143 7),Z2170,Z3445⟩,⟨Z509,Z1341,(R u80 Z2480 80),Z3811⟩,⟨(R u80 Z796 80),(R u80 Z1638 80),Z2674,(R Z3973 u14 14)⟩,⟨(R Z940 u3 3),(R u37 Z1885 37),Z2907,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4066,(R u1 Z15 1),(R u1 Z15 1)⟩,Z948,Z1905,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z304 7),(R (R Z4138 u106 106) u126 126),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1163 71),(R (R Z2194 u44 44) u171 171),Z3495⟩,⟨Z522,(R (R Z1362 u28 28) u155 155),(R u57 Z2499 57),Z3820⟩,⟨(R u80 Z801 80),(R u37 (R u1 Z1666 1) 37),Z2683,(R (R Z3979 u14 14) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,Z989,(R u101 Z1941 101),(R u57 Z3015 57)⟩,⟨⟨(R u7 Z344 7),(R Z4157 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1202,(R u37 Z2278 37),Z3598⟩,⟨Z574,Z1426,(R (R Z2588 u113 113) u122 122),Z3914⟩,⟨(R u65 Z843 65),Z1737,Z2755,(R Z3997 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4102 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1021,Z2029,Z3318⟩,⟨(R (R Z436 u89 89) u105 105),Z1225,(R (R (R Z2378 u106 106) u109 109) u126 126),Z3647⟩,⟨(R u80 Z680 80),(R (R (R Z1524 u14 14) u22 22) u29 29),(R (R Z2641 u113 113) u123 123),Z3943⟩,⟨Z894,Z1814,Z2807,(R (R Z4015 u22 22) u126 126)⟩⟩,⟨⟨⟨Z184,Z4119,Z184,Z184⟩,Z1115,(R u57 Z2076 57),Z3386⟩,⟨Z480,Z1305,Z2435,Z3745⟩,⟨(R u80 (R u71 Z736 71) 80),Z1584,Z2657,(R (R Z3961 u14 14) u22 22)⟩,⟨Z914,Z1852,Z2863,(R Z4033 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4070 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,Z956,(R u37 Z1910 37),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z319 71),Z4142,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1171 71),(R (R Z2219 u105 105) u123 123),Z3503⟩,⟨Z531,(R (R Z1366 u28 28) u155 155),Z2541,Z3825⟩,⟨(R u80 Z805 80),(R u101 (R u65 Z1692 65) 101),Z2692,Z3984⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4088,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u71 Z366 71),(R Z4163 u126 126),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1209,Z2329,Z3603⟩,⟨Z581,Z1434,(R (R Z2592 u113 113) u122 122),(R Z3922 u106 106)⟩,⟨Z866,Z1757,Z2767,(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z155,Z4106,Z155,Z155⟩,Z1050,Z2034,Z3323⟩,⟨Z450,Z1229,Z2385,Z3665⟩,⟨(R u80 Z689 80),Z1559,(R Z2645 u123 123),Z3948⟩,⟨Z901,Z1822,Z2813,Z4020⟩⟩,⟨⟨⟨Z188,Z4123,Z188,Z188⟩,(R Z1126 u94 94),Z2124,Z3415⟩,⟨(R Z491 u106 106),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3753⟩,⟨(R u71 Z748 71),(R Z1604 u127 127),(R u60 Z2661 60),(R Z3966 u14 14)⟩,⟨Z921,Z1866,(R (R Z2881 u64 64) u184 184),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,Z966,(R u101 Z1933 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u71 Z328 71),Z4147,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1177,Z2254,Z3524⟩,⟨Z540,(R (R Z1389 u89 89) u123 123),Z2553,Z3896⟩,⟨(R u1 Z817 1),Z1724,(R Z2699 u124 124),Z3988⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4092,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1004,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨(R u1 Z389 1),Z1215,Z2340,Z3612⟩,⟨Z599,(R Z1444 u124 124),Z2606,Z3930⟩,⟨Z879,(R Z1763 u106 106),(R Z2778 u22 22),(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z160,Z4110,Z160,Z160⟩,(R (R Z1072 u69 69) u117 117),Z2051,Z3328⟩,⟨Z460,(R u57 Z1245 57),Z2392,Z3689⟩,⟨Z705,Z1571,(R u60 Z2649 60),Z3952⟩,⟨Z905,(R (R Z1839 u44 44) u164 164),Z2824,Z4024⟩⟩,⟨⟨⟨Z287,(R Z4129 u126 126),Z287,Z287⟩,(R u7 Z1135 7),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3425⟩,⟨Z499,(R (R Z1338 u89 89) u122 122),(R u80 Z2474 80),Z3769⟩,⟨(R u80 Z790 80),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R u60 Z2665 60),(R Z3970 u14 14)⟩,⟨Z932,Z1870,Z2892,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4079,(R u65 Z33 65),(R u65 Z33 65)⟩,Z971,(R u101 Z1937 101),(R u57 Z3011 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4152 u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1191,(R (R Z2270 u106 106) u124 124),Z3555⟩,⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),Z1421,(R (R Z2563 u58 58) u178 178),Z3904⟩,⟨(R u1 Z827 1),Z1729,(R u37 Z2712 37),Z3992⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4096,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1017,Z2022,Z3310⟩,⟨(R u1 Z402 1),Z1221,(R Z2351 u14 14),Z3635⟩,⟨(R u93 Z631 93),(R u125 (R u93 Z1493 93) 125),(R Z2618 u179 179),(R Z3939 u14 14)⟩,⟨(R Z887 u22 22),(R Z1788 u3 3),Z2798,(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z179,(R Z4115 u106 106),Z179,Z179⟩,Z1108,Z2061,Z3359⟩,⟨Z469,Z1288,Z2404,Z3696⟩,⟨(R u7 Z723 7),(R Z1579 u29 29),Z2653,Z3956⟩,⟨Z909,Z1847,(R (R Z2856 u117 117) u127 127),Z4028⟩⟩,⟨⟨⟨Z292,(R Z4133 u106 106),Z292,Z292⟩,(R u7 Z1146 7),Z2185,Z3449⟩,⟨Z512,Z1352,Z2482,Z3813⟩,⟨(R u80 Z797 80),(R u80 Z1642 80),Z2676,(R Z3974 u14 14)⟩,⟨(R Z942 u3 3),(R u37 (R Z1888 u5 5) 37),Z2908,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4067,(R u1 Z16 1),(R u1 Z16 1)⟩,Z950,(R u37 Z1906 37),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z305 7),(R (R Z4139 u106 106) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1165 71),(R (R Z2195 u44 44) u171 171),Z3496⟩,⟨Z523,(R (R Z1363 u28 28) u155 155),(R u57 Z2503 57),Z3821⟩,⟨(R u80 Z802 80),(R u37 (R u1 Z1672 1) 37),Z2685,(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4085 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z991 u28 28) u148 148),Z1957,Z3178⟩,⟨⟨(R u71 Z361 71),Z4158,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1203 u22 22),(R u37 Z2281 37),Z3599⟩,⟨Z576,Z1428,(R (R Z2589 u113 113) u122 122),Z3916⟩,⟨(R u65 Z849 65),Z1750,Z2758,(R Z3998 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4103,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1022,Z2030,Z3319⟩,⟨Z440,Z1226,(R (R (R Z2380 u106 106) u109 109) u126 126),Z3651⟩,⟨(R u80 Z682 80),(R (R (R Z1525 u14 14) u22 22) u29 29),(R (R Z2642 u113 113) u123 123),Z3945⟩,⟨Z895,Z1817,Z2808,(R (R Z4016 u22 22) u127 127)⟩⟩,⟨⟨⟨Z185,Z4120,Z185,Z185⟩,Z1121,(R u57 Z2080 57),Z3388⟩,⟨Z483,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2437,Z3746⟩,⟨(R u80 (R u71 Z739 71) 80),Z1585,(R u60 Z2658 60),(R Z3962 u14 14)⟩,⟨Z916,Z1854,Z2869,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4071,(R u65 Z21 65),(R u65 Z21 65)⟩,Z958,(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z321 71),Z4143,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),(R (R Z2220 u105 105) u123 123),Z3505⟩,⟨Z532,Z1373,Z2547,Z3854⟩,⟨(R u80 Z809 80),(R u101 (R u65 Z1698 65) 101),(R Z2695 u124 124),Z3985⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4089,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4164 u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,Z1210,Z2330,Z3604⟩,⟨(R u80 Z583 80),Z1437,(R Z2593 u122 122),Z3924⟩,⟨Z868,(R Z1759 u106 106),Z2770,(R Z4003 u22 22)⟩⟩,⟨⟨⟨Z157,Z4107,Z157,Z157⟩,(R u93 Z1051 93),Z2035,Z3324⟩,⟨Z454,Z1233,Z2386,Z3666⟩,⟨(R u80 Z693 80),Z1560,(R (R Z2646 u113 113) u123 123),Z3949⟩,⟨Z902,Z1825,Z2815,Z4021⟩⟩,⟨⟨⟨Z189,Z4124,Z189,Z189⟩,(R Z1127 u94 94),Z2126,Z3417⟩,⟨Z493,Z1328,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3754⟩,⟨(R u80 Z785 80),Z1606,(R u60 Z2662 60),(R Z3967 u14 14)⟩,⟨Z922,Z1867,(R (R Z2884 u64 64) u184 184),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4075,(R u65 Z26 65),(R u65 Z26 65)⟩,Z968,(R u101 Z1934 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u71 Z330 71),Z4148,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,Z2256,Z3545⟩,⟨Z541,(R (R Z1390 u89 89) u123 123),Z2557,(R Z3898 u14 14)⟩,⟨(R u1 Z819 1),Z1726,(R u37 Z2703 37),Z3989⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4093,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1007,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨(R u1 Z395 1),Z1217,Z2341,Z3613⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),(R Z1445 u124 124),Z2613,Z3932⟩,⟨Z880,Z1765,Z2791,(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z161,(R Z4112 u126 126),Z161,Z161⟩,Z1103,Z2053,Z3351⟩,⟨(R Z461 u14 14),(R u57 Z1250 57),Z2394,Z3690⟩,⟨(R u7 Z716 7),Z1572,Z2650,Z3953⟩,⟨Z906,(R (R Z1842 u44 44) u164 164),Z2829,(R Z4025 u106 106)⟩⟩,⟨⟨⟨Z288,(R Z4130 u127 127),Z288,Z288⟩,(R u7 Z1137 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3427⟩,⟨Z500,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2475,Z3773⟩,⟨(R u80 Z794 80),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2666,(R (R Z3971 u14 14) u106 106)⟩,⟨Z935,(R u37 Z1875 37),Z2896,Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4080,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z973,(R u101 Z1938 101),(R u57 Z3012 57)⟩,⟨⟨Z334,Z4153,Z334,Z334⟩,Z1199,(R (R Z2272 u106 106) u124 124),Z3557⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1422,(R (R Z2565 u58 58) u178 178),Z3906⟩,⟨(R u1 Z828 1),Z1732,(R (R Z2722 u61 61) u181 181),Z3993⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4099 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1018,Z2025,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨(R Z410 u137 137),Z1222,(R Z2353 u14 14),Z3641⟩,⟨(R u93 Z637 93),(R (R u93 (R Z1494 u89 89) 93) u94 94),(R Z2619 u179 179),Z3940⟩,⟨(R Z889 u22 22),(R Z1791 u3 3),(R (R Z2800 u117 117) u126 126),(R Z4011 u22 22)⟩⟩,⟨⟨⟨Z181,Z4116,Z181,Z181⟩,Z1109,(R u57 Z2067 57),Z3382⟩,⟨Z472,Z1293,Z2408,Z3701⟩,⟨(R u7 Z725 7),(R u93 Z1580 93),Z2654,(R Z3958 u126 126)⟩,⟨Z910,Z1849,(R (R Z2858 u117 117) u127 127),Z4029⟩⟩,⟨⟨⟨Z293,(R Z4134 u106 106),Z293,Z293⟩,(R u7 Z1148 7),Z2188,Z3488⟩,⟨(R Z514 u3 3),Z1353,(R u57 Z2490 57),Z3814⟩,⟨(R u80 Z798 80),(R u80 Z1651 80),Z2677,(R Z3975 u14 14)⟩,⟨(R Z943 u3 3),(R u101 Z1889 101),Z2909,(R Z4048 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4068,(R u1 Z17 1),(R u1 Z17 1)⟩,Z952,(R u37 Z1907 37),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z314 7),Z4140,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1167 71),(R (R Z2217 u105 105) u123 123),Z3500⟩,⟨Z525,(R (R Z1364 u28 28) u155 155),(R u57 Z2506 57),Z3823⟩,⟨(R u80 Z803 80),(R u37 (R u1 Z1677 1) 37),Z2686,Z3981⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4086 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z992 u28 28) u148 148),Z1958,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4160 u126 126),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R Z1205 u22 22),(R u37 Z2287 37),Z3601⟩,⟨(R u80 Z578 80),Z1431,(R Z2590 u113 113),Z3919⟩,⟨(R (R Z859 u89 89) u113 113),Z1751,Z2764,(R Z3999 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4104,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),Z2031,Z3321⟩,⟨Z443,Z1227,Z2382,Z3661⟩,⟨Z683,Z1553,(R Z2643 u113 113),Z3946⟩,⟨Z897,Z1818,Z2810,Z4017⟩⟩,⟨⟨⟨Z186,Z4121,Z186,Z186⟩,(R Z1123 u94 94),Z2086,Z3390⟩,⟨(R Z488 u106 106),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3750⟩,⟨(R u71 Z742 71),(R u93 Z1590 93),Z2659,(R Z3963 u14 14)⟩,⟨Z917,Z1858,Z2875,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4072,(R u65 Z22 65),(R u65 Z22 65)⟩,Z961,(R u37 Z1913 37),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z322 71),(R Z4145 u126 126),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1174 71),(R Z2221 u123 123),Z3506⟩,⟨Z535,Z1375,Z2548,Z3866⟩,⟨Z811,Z1712,(R Z2697 u124 124),Z3986⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4090,(R u65 Z63 65),(R u65 Z63 65)⟩,Z998,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4167 u126 126) u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,Z1212,Z2332,Z3608⟩,⟨(R u80 Z591 80),(R Z1442 u124 124),Z2594,Z3926⟩,⟨Z873,(R Z1760 u106 106),(R Z2776 u22 22),(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z158,Z4108,Z158,Z158⟩,(R u93 Z1054 93),Z2048,Z3325⟩,⟨Z455,(R u57 Z1239 57),Z2388,Z3668⟩,⟨Z696,Z1562,Z2647,Z3950⟩,⟨Z903,Z1831,Z2817,Z4022⟩⟩,⟨⟨⟨Z192,Z4125,Z192,Z192⟩,(R Z1128 u94 94),Z2135,Z3422⟩,⟨Z496,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2469,Z3756⟩,⟨(R u80 Z787 80),Z1608,Z2663,(R Z3968 u14 14)⟩,⟨Z924,Z1868,(R (R Z2885 u64 64) u184 184),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4077 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,(R u101 Z1935 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u71 Z331 71),Z4149,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1187,Z2258,Z3546⟩,⟨Z546,(R (R Z1391 u89 89) u123 123),Z2560,Z3900⟩,⟨(R u1 Z821 1),Z1727,(R u37 Z2706 37),(R Z3990 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4094,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1011,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨(R u1 Z396 1),Z1219,Z2343,Z3632⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R Z1446 u124 124),(R Z2615 u179 179),(R Z3936 u126 126)⟩,⟨Z884,Z1773,Z2792,(R (R Z4008 u22 22) u106 106)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4113 u127 127),(R Z163 u3 3),(R Z163 u3 3)⟩,Z1105,Z2054,Z3352⟩,⟨(R Z462 u14 14),(R u57 Z1251 57),Z2398,Z3691⟩,⟨(R u7 Z720 7),(R Z1574 u29 29),Z2651,Z3954⟩,⟨Z907,(R (R Z1843 u44 44) u164 164),Z2839,Z4026⟩⟩,⟨⟨⟨Z289,(R Z4131 u127 127),Z289,Z289⟩,(R u7 Z1139 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3430⟩,⟨Z503,(R (R Z1340 u94 94) u122 122),(R u80 Z2477 80),Z3810⟩,⟨(R u80 Z795 80),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R u60 Z2667 60),(R Z3972 u14 14)⟩,⟨(R Z938 u3 3),(R u37 Z1876 37),Z2906,Z4044⟩⟩⟩,⟨⟨⟨⟨Z35,Z4082,Z35,Z35⟩,Z976,(R u101 Z1939 101),(R u57 Z3013 57)⟩,⟨⟨(R u7 Z340 7),Z4154,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1200,(R (R Z2273 u106 106) u124 124),Z3559⟩,⟨(R (R (R (R Z571 u16 16) u28 28) u44 44) u140 140),Z1423,(R (R Z2566 u58 58) u178 178),Z3910⟩,⟨(R Z833 u145 145),Z1734,Z2753,Z3994⟩⟩,⟨⟨⟨Z87,(R Z4100 u126 126),Z87,Z87⟩,Z1019,Z2026,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨(R u65 Z415 65),Z1223,Z2370,Z3644⟩,⟨(R (R Z647 u69 69) u109 109),Z1513,(R Z2620 u179 179),(R Z3941 u22 22)⟩,⟨Z891,Z1799,(R (R Z2804 u117 117) u126 126),(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z182,Z4117,Z182,Z182⟩,Z1112,(R u57 Z2070 57),Z3384⟩,⟨Z477,Z1294,Z2415,Z3703⟩,⟨(R (R Z728 u16 16) u143 143),(R u93 Z1581 93),(R u60 Z2655 60),(R Z3959 u127 127)⟩,⟨Z912,Z1850,Z2859,Z4030⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4135 u106 106),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1149 7),(R (R Z2191 u44 44) u171 171),Z3489⟩,⟨(R Z515 u3 3),Z1355,(R u57 Z2493 57),Z3816⟩,⟨(R u80 Z799 80),(R Z1654 u94 94),Z2679,(R Z3976 u14 14)⟩,⟨Z945,(R u101 Z1890 101),Z2910,(R Z4049 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
