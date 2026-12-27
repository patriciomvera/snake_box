import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2467974 : Store4 := (node (node (node (node (node (lf 155653) (lf 12349513876) (lf 7047274537) (lf 155653)) (node (lf 12147957909) (lf 1581121) (lf 16577650871) (lf 12147957909)) (node (lf 2214846489) (lf 1941709) (lf 3211543) (lf 2214846489)) (node (lf 127005875314855) (lf 1843419) (lf 117659958689846) (lf 127005875314855))) (node (node (lf 22541666164741) (lf 1107986675685179542) (lf 9224444023324234498218) (lf 22541666164741)) (node (lf 100615985488019) (lf 1153027620231053472) (lf 2056411) (lf 100615985488019)) (node (lf 106113677861009) (lf 1728709) (lf 3342663) (lf 106113677861009)) (node (lf 6789194545579406164104) (lf 140202833862875) (lf 126457259802696) (lf 6789194545579406164104))) (node (node (lf 1433759) (lf 16778772634) (lf 131407344877742) (lf 1433759)) (node (lf 6789122479188201341064) (lf 179227241021511) (lf 141304358953151) (lf 6789122479188201341064)) (node (lf 55528894308389) (lf 9076798002144061571222) (lf 3187075) (lf 55528894308389)) (node (lf 3288719399) (lf 6778806307) (lf 138553766936676) (lf 3288719399))) (node (node (lf 10403094675) (lf 11732696719620923834398) (lf 2023543) (lf 10403094675)) (node (lf 4228128799) (lf 8560262138234951729288) (lf 3195139) (lf 4228128799)) (node (lf 125906229469349) (lf 14564384969) (lf 117659019165736) (lf 125906229469349)) (node (lf 11879653521) (lf 1062975421309026468) (lf 11879653521) (lf 11879653521)))) (node (node (node (lf 10872832132) (lf 34638307680279) (lf 128108608659657) (lf 10872832132)) (node (lf 30238650343447) (lf 35738221944865) (lf 8389615723) (lf 30238650343447)) (node (lf 53330676293663) (lf 53331750363153) (lf 3277083) (lf 53330676293663)) (node (lf 1035923583082487970) (lf 2072801) (lf 138550679928886) (lf 1035923583082487970))) (node (node (lf 9740205143287027277828) (lf 101717107974297) (lf 1639370194860933196) (lf 9740205143287027277828)) (node (lf 963857191877664914) (lf 55530236715013) (lf 8389607484) (lf 963857191877664914)) (node (lf 2617548835) (lf 1777813) (lf 3293515) (lf 2617548835)) (node (lf 11745452195) (lf 1008928926708973726) (lf 123159664394326) (lf 11745452195))) (node (node (lf 3288473609) (lf 68723839311925) (lf 1007699) (lf 3288473609)) (node (lf 7969822190145161560200) (lf 15436792007) (lf 9445881521099733975230) (lf 7969822190145161560200)) (node (lf 10773348921001831055364) (lf 1777753) (lf 100065759117336) (lf 10773348921001831055364)) (node (lf 7449600047) (lf 15369789603) (lf 139653412798566) (lf 7449600047))) (node (node (lf 1677893651) (lf 17114341567) (lf 974903) (lf 1677893651)) (node (lf 6375596059) (lf 1925325) (lf 3326211) (lf 6375596059)) (node (lf 15369281669) (lf 15101272265) (lf 138549740404776) (lf 15369281669)) (node (lf 3557187619) (lf 61029808365639) (lf 3557187619) (lf 3557187619)))) (node (node (node (lf 2483200005) (lf 531458844581576742) (lf 128108541313192) (lf 2483200005)) (node (lf 10256777031044749778962) (lf 141300197744825) (lf 17114833147) (lf 10256777031044749778962)) (node (lf 4362346513) (lf 123159329734800) (lf 3178801) (lf 4362346513)) (node (lf 468396903785332744) (lf 1826911) (lf 123158187999296) (lf 468396903785332744))) (node (node (lf 110512261177481) (lf 106115288703145) (lf 16980484325) (lf 110512261177481)) (node (lf 13745439023113) (lf 15369576645) (lf 69827243663423) (lf 13745439023113)) (node (lf 11476967587) (lf 47834326425623) (lf 3342673) (lf 11476967587)) (node (lf 15772016811) (lf 53332622901280) (lf 138552827412566) (lf 15772016811))) (node (node (lf 5436219409) (lf 35738356211759) (lf 679987) (lf 5436219409)) (node (lf 14698111123) (lf 44535120453641) (lf 141304359002337) (lf 14698111123)) (node (lf 125905424130211) (lf 5973401673) (lf 123155503644696) (lf 125905424130211)) (node (lf 1450033) (lf 1053968771944571042) (lf 1450033) (lf 1450033))) (node (node (lf 3556974613) (lf 140200686117039) (lf 7986798679) (lf 3556974613)) (node (lf 3468267126628559306774) (lf 5436448837) (lf 3195149) (lf 3468267126628559306774)) (node (lf 30239321546787) (lf 6376087579) (lf 109963242962996) (lf 30239321546787)) (node (lf 1482805) (lf 4353900032388126785574) (lf 1482805) (lf 1482805)))) (node (node (node (lf 13221601413) (lf 105015642742935) (lf 15906726059) (lf 13221601413)) (node (lf 118207768879251) (lf 141300197695649) (lf 17114816747) (lf 118207768879251)) (node (lf 53330676293657) (lf 1794259) (lf 3178821) (lf 53330676293657)) (node (lf 97318121824393) (lf 53332690001951) (lf 138551351017536) (lf 97318121824393))) (node (node (lf 9731940485) (lf 833265998702641304) (lf 69826438324327) (lf 9731940485)) (node (lf 396334361072549896) (lf 1026932878649892996) (lf 572024230804963390) (lf 396334361072549896)) (node (lf 29139809902627) (lf 4353827965996922093590) (lf 3285391) (lf 29139809902627)) (node (lf 129754184630412) (lf 17248821457) (lf 1835104) (lf 129754184630412))) (node (node (lf 1204243) (lf 69823350956063) (lf 2023635) (lf 1204243)) (node (lf 17593931038732) (lf 3837319128084159971336) (lf 141304291655872) (lf 17593931038732)) (node (lf 12148088997) (lf 53332287234073) (lf 139648178307096) (lf 12148088997)) (node (lf 11879702697) (lf 468429893160960036) (lf 11879702697) (lf 11879702697))) (node (node (lf 10268876947) (lf 17114325167) (lf 17114783959) (lf 10268876947)) (node (lf 14966579355) (lf 7315496973) (lf 3244303) (lf 14966579355)) (node (lf 56628540203047) (lf 1794203) (lf 138550545711156) (lf 56628540203047)) (node (lf 29140413874196) (lf 9076870068535266394278) (lf 29140413874196) (lf 29140413874196))))) (node (node (node (node (lf 141839281831940) (lf 12148048020) (lf 57731273269289) (lf 141839281831940)) (node (lf 12147925125) (lf 35738356260913) (lf 1144050110474928310) (lf 12147925125)) (node (lf 4362346527) (lf 1712209) (lf 3277079) (lf 4362346527)) (node (lf 100617059360931) (lf 16980386011) (lf 125356540198966) (lf 100617059360931))) (node (node (lf 22541666230281) (lf 1107989974220062870) (lf 1941613) (lf 22541666230281)) (node (lf 118209782145171) (lf 9445602264933327044768) (lf 2072701) (lf 118209782145171)) (node (lf 123708011454617) (lf 1728661) (lf 3162443) (lf 123708011454617)) (node (lf 8560118009301034123428) (lf 140202833862871) (lf 1638472) (lf 8560118009301034123428))) (node (node (lf 11678236816) (lf 16778608794) (lf 1007735) (lf 11678236816)) (node (lf 7969822190145161576596) (lf 179227241136199) (lf 141304358887615) (lf 7969822190145161576596)) (node (lf 55528088969221) (lf 9076770979996205891734) (lf 3219847) (lf 55528088969221)) (node (lf 4228259887) (lf 6913024035) (lf 139653278580836) (lf 4228259887))) (node (node (lf 10403111059) (lf 12953575607) (lf 1040503) (lf 10403111059)) (node (lf 6375612447) (lf 8560262142083443753096) (lf 3227907) (lf 6375612447)) (node (lf 125905424130181) (lf 14564384921) (lf 123156577386536) (lf 125905424130181)) (node (lf 12953460881) (lf 1062977070777794724) (lf 12953460881) (lf 12953460881)))) (node (node (node (lf 1409359877) (lf 30239992635415) (lf 128108608659625) (lf 1409359877)) (node (lf 47832447000599) (lf 35738289143856) (lf 8389615707) (lf 47832447000599)) (node (lf 2214797329) (lf 1513254010118275088) (lf 3178789) (lf 2214797329)) (node (lf 1384489) (lf 16980385997) (lf 139650191573046) (lf 1384489))) (node (node (lf 92918464454789) (lf 106115288719529) (lf 139104127639781) (lf 92918464454789)) (node (lf 963870386419851410) (lf 1459208065542299652) (lf 8389492796) (lf 963870386419851410)) (node (lf 6644080675) (lf 1613973) (lf 3342667) (lf 6644080675)) (node (lf 1433771) (lf 1144037465621479582) (lf 125358687682646) (lf 1433771))) (node (node (lf 5435957257) (lf 8389140541) (lf 1007667) (lf 5435957257)) (node (lf 1269787) (lf 1646665) (lf 9445881521099197104318) (lf 1269787)) (node (lf 10773348927598900822020) (lf 53332287348809) (lf 105563317338136) (lf 10773348927598900822020)) (node (lf 11745452199) (lf 15772475619) (lf 2064508) (lf 11745452199))) (node (node (lf 29138736029715) (lf 106115691372719) (lf 8523800679) (lf 29138736029715)) (node (lf 4228112407) (lf 1925339) (lf 3350935) (lf 4228112407)) (node (lf 125906229436549) (lf 15101272217) (lf 139649252048936) (lf 125906229436549)) (node (lf 3557187603) (lf 61029808136231) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 4630683653) (lf 531458844581576726) (lf 1925227) (lf 4630683653)) (node (lf 10256777044239291965458) (lf 141300197744817) (lf 16980599019) (lf 10256777044239291965458)) (node (lf 6509830161) (lf 1728595) (lf 3244351) (lf 6509830161)) (node (lf 468400752277372936) (lf 53332690034775) (lf 125357211287616) (lf 468400752277372936))) (node (node (lf 110512261243017) (lf 106115288703129) (lf 15906676941) (lf 110512261243017)) (node (lf 48929945346057) (lf 13490495621) (lf 69826438225983) (lf 48929945346057)) (node (lf 15235113123) (lf 52232641372183) (lf 3318163) (lf 15235113123)) (node (lf 15771984035) (lf 53332622835744) (lf 139652339056726) (lf 15771984035))) (node (node (lf 9731940489) (lf 35738356211743) (lf 549504032302579762) (lf 9731940489)) (node (lf 119857371898002) (lf 44535120437257) (lf 141304359002305) (lf 119857371898002)) (node (lf 12148056227) (lf 48934106505241) (lf 125354526933016) (lf 12148056227)) (node (lf 35737416622121) (lf 1876069) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 29138736029701) (lf 140200686117023) (lf 7986798647) (lf 29138736029701)) (node (lf 12819112095) (lf 7315529805) (lf 3326221) (lf 12819112095)) (node (lf 30239724216359) (lf 549490837693284378) (lf 117659824472116) (lf 30239724216359)) (node (lf 33538661720085) (lf 4353927054535982366758) (lf 33538661720085) (lf 33538661720085)))) (node (node (node (lf 11074183301) (lf 855785096552431766) (lf 16846282987) (lf 11074183301)) (node (lf 100615985504407) (lf 869299194036617376) (lf 17114816731) (lf 100615985504407)) (node (lf 53330676293649) (lf 1728659) (lf 3342661) (lf 53330676293649)) (node (lf 97318121808009) (lf 69825498701855) (lf 117661166649416) (lf 97318121808009))) (node (node (lf 112159850864772) (lf 864792845495894168) (lf 69826438291503) (lf 112159850864772)) (node (lf 396334361072533512) (lf 1630279) (lf 572024230268092478) (lf 396334361072533512)) (node (lf 55528088969251) (lf 4353854988144777674774) (lf 3309935) (lf 55528088969251)) (node (lf 129753781928076) (lf 1859683) (lf 139653010145376) (lf 129753781928076))) (node (node (lf 1543675923) (lf 69823216672815) (lf 2056403) (lf 1543675923)) (node (lf 32987496529940) (lf 3837319128084159954952) (lf 141304157438144) (lf 32987496529940)) (node (lf 11342749829) (lf 6510288921) (lf 98967321215016) (lf 11342749829)) (node (lf 12953460911) (lf 1062977070778040516) (lf 12953460911) (lf 12953460911))) (node (node (lf 12147925139) (lf 17114325151) (lf 17114783927) (lf 12147925139)) (node (lf 12819095703) (lf 1712333) (lf 3260687) (lf 12819095703)) (node (lf 100616656707747) (lf 14967070931) (lf 139650057355316) (lf 100616656707747)) (node (lf 32988905898004) (lf 7047274597) (lf 32988905898004) (lf 32988905898004))))) (node (node (node (node (lf 1204357) (lf 101167217803412) (lf 7047258153) (lf 1204357)) (node (lf 1237015) (lf 35738356260897) (lf 2056315) (lf 1237015)) (node (lf 6509830175) (lf 53331750395977) (lf 3326231) (lf 6509830175)) (node (lf 127005875298467) (lf 2072795) (lf 126456051843126) (lf 127005875298467))) (node (node (lf 40134926016521) (lf 106115288719541) (lf 68726792478821) (lf 40134926016521)) (node (lf 118209782210711) (lf 1153027619828400288) (lf 8389607532) (lf 118209782210711)) (node (lf 123708011454609) (lf 14161584277) (lf 3195211) (lf 123708011454609)) (node (lf 8560118009301034123400) (lf 140202833862815) (lf 138551887888456) (lf 8560118009301034123400))) (node (node (lf 1187857) (lf 137451705548954) (lf 974899) (lf 1187857)) (node (lf 7969822186296669536392) (lf 127008023060679) (lf 140204578693311) (lf 7969822186296669536392)) (node (lf 55528894275589) (lf 9076798002144061472918) (lf 92369177608216) (lf 55528894275589)) (node (lf 7449485359) (lf 15504023779) (lf 1884262) (lf 7449485359))) (node (node (lf 945840594210685075) (lf 12953575599) (lf 974951) (lf 945840594210685075)) (node (lf 2080595991) (lf 876621) (lf 3252619) (lf 2080595991)) (node (lf 12148056197) (lf 123709622509721) (lf 126455112319016) (lf 12148056197)) (node (lf 106114751733905) (lf 1892455) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 2483101701) (lf 34638307581975) (lf 128108474212521) (lf 2483101701)) (node (lf 47832446984211) (lf 35738289143840) (lf 8523833451) (lf 47832446984211)) (node (lf 4362346521) (lf 123709085524113) (lf 3195173) (lf 4362346521)) (node (lf 26940786647049) (lf 2072781) (lf 109964048269376) (lf 26940786647049))) (node (node (lf 110512261111941) (lf 106115288719513) (lf 15906726117) (lf 110512261111941)) (node (lf 1253401) (lf 1459221259950268420) (lf 140754468946156) (lf 1253401)) (node (lf 3615787041520735256611) (lf 118761350267028) (lf 3178833) (lf 3615787041520735256611)) (node (lf 1400995) (lf 1843297) (lf 126458199326806) (lf 1400995))) (node (node (lf 3288604689) (lf 8389107765) (lf 811091) (lf 3288604689)) (node (lf 1270064574955216914) (lf 44535120453701) (lf 9445881518900173848766) (lf 1270064574955216914)) (node (lf 11342749859) (lf 6510288983) (lf 109961363914776) (lf 11342749859)) (node (lf 16040452267) (lf 15504007331) (lf 2080894) (lf 16040452267))) (node (node (lf 3556941843) (lf 106115691372703) (lf 8523800663) (lf 3556941843)) (node (lf 6375596055) (lf 15705260236) (lf 3227913) (lf 6375596055)) (node (lf 8412526037914533249156) (lf 14564270233) (lf 100067638165556) (lf 8412526037914533249156)) (node (lf 3691405347) (lf 4353927054535982596166) (lf 3691405347) (lf 3691405347)))) (node (node (node (lf 4630814725) (lf 531454995955236886) (lf 7449976939) (lf 4630814725)) (node (lf 87421443301523) (lf 141300197744801) (lf 16980599003) (lf 87421443301523)) (node (lf 6510092321) (lf 6107619411) (lf 3277119) (lf 6510092321)) (node (lf 468400752277356552) (lf 69825498701915) (lf 126456722931776) (lf 468400752277356552))) (node (node (lf 900812294115631236) (lf 101716973658265) (lf 16980484301) (lf 900812294115631236)) (node (lf 396334361072549908) (lf 15369609413) (lf 572024230805094494) (lf 396334361072549908)) (node (lf 1017906985415508131) (lf 4353854988144777773126) (lf 3309933) (lf 1017906985415508131)) (node (lf 11476967565) (lf 436900846807679008) (lf 125359358771296) (lf 11476967565))) (node (node (lf 10805715081) (lf 69823350956087) (lf 2056439) (lf 10805715081)) (node (lf 4093911067) (lf 3837319128084159971396) (lf 141304358772929) (lf 4093911067)) (node (lf 15369281699) (lf 5973401625) (lf 1245208) (lf 15369281699)) (node (lf 35737416572945) (lf 486445941139456068) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 3556941829) (lf 12819292335) (lf 7986667575) (lf 3556941829)) (node (lf 10671579287) (lf 5436448781) (lf 3162383) (lf 10671579287)) (node (lf 56628540153895) (lf 1827035) (lf 125356405981236) (lf 56628540153895)) (node (lf 32988906012708) (lf 131407143526567) (lf 32988906012708) (lf 32988906012708)))) (node (node (node (lf 13221798021) (lf 1107989974287311014) (lf 16040943787) (lf 13221798021)) (node (lf 118208171548823) (lf 1153027620231119024) (lf 2089211) (lf 118208171548823)) (node (lf 106113677910169) (lf 14430134419) (lf 3211591) (lf 106113677910169)) (node (lf 128104984289445) (lf 69825364451415) (lf 123158724870216) (lf 128104984289445))) (node (node (lf 148437157003280) (lf 12752076954) (lf 1648378493627318318) (lf 148437157003280)) (node (lf 88520954929289) (lf 56630687899719) (lf 572022031244836926) (lf 88520954929289)) (node (lf 55528894275619) (lf 9076798002144061571270) (lf 3342703) (lf 55528894275619)) (node (lf 129754184581260) (lf 6913040483) (lf 126459138850916) (lf 129754184581260))) (node (node (lf 1812127763) (lf 69823216672799) (lf 1859795) (lf 1812127763)) (node (lf 32987496529932) (lf 7969930299079227113608) (lf 3162371) (lf 32987496529932)) (node (lf 15369314469) (lf 5973286937) (lf 100066832859176) (lf 15369314469)) (node (lf 106114751783081) (lf 1062977070778040484) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 99516071190661) (lf 140200551833775) (lf 16577781975) (lf 99516071190661)) (node (lf 14966579351) (lf 1679557) (lf 3293455) (lf 14966579351)) (node (lf 127004935774371) (lf 16846151899) (lf 105565330604086) (lf 127004935774371)) (node (lf 101716973625493) (lf 57731273498665) (lf 101716973625493) (lf 101716973625493))))) (node (node (node (node (lf 1335443) (lf 1499191) (lf 7047028777) (lf 1335443)) (node (lf 30238247673875) (lf 35738356162593) (lf 8523849851) (lf 30238247673875)) (node (lf 53328528793625) (lf 53331750395921) (lf 3195163) (lf 53328528793625)) (node (lf 127005875364007) (lf 1843405) (lf 1490998) (lf 127005875364007))) (node (node (lf 40134926082057) (lf 101717107974313) (lf 68726792429645) (lf 40134926082057)) (node (lf 819742003801809042) (lf 1613893) (lf 68727664902204) (lf 819742003801809042)) (node (lf 1335331) (lf 1777861) (lf 3244363) (lf 1335331)) (node (lf 8560118009301034107016) (lf 140202699612375) (lf 139651399532616) (lf 8560118009301034107016))) (node (node (lf 2214731785) (lf 4362575925) (lf 1007715) (lf 2214731785)) (node (lf 7969822190145161576584) (lf 15436677319) (lf 9445881521099734106302) (lf 7969822190145161576584)) (node (lf 10773132748219717271556) (lf 9076798001593970114710) (lf 98966247473176) (lf 10773132748219717271556)) (node (lf 7449468967) (lf 15772459235) (lf 138553901154406) (lf 7449468967))) (node (node (lf 1220629) (lf 12953575583) (lf 974935) (lf 1220629)) (node (lf 4228112411) (lf 181426532859980) (lf 3293443) (lf 4228112411)) (node (lf 15369412773) (lf 119311441666201) (lf 1376296) (lf 15369412773)) (node (lf 3691421747) (lf 61029942616135) (lf 3691421747) (lf 3691421747)))) (node (node (node (lf 1409392645) (lf 279253416822489110) (lf 128108541542600) (lf 1409392645)) (node (lf 47832447049751) (lf 35738154827808) (lf 8523833435) (lf 47832447049751)) (node (lf 6509830169) (lf 123159329734856) (lf 3309861) (lf 6509830169)) (node (lf 468400752277372964) (lf 138553499271372) (lf 117660629778496) (lf 468400752277372964))) (node (node (lf 92919001391241) (lf 101717107875993) (lf 16980484331) (lf 92919001391241)) (node (lf 18143619768341) (lf 13758963909) (lf 2089087) (lf 18143619768341)) (node (lf 11208532131) (lf 1761367) (lf 3211601) (lf 11208532131)) (node (lf 1925291) (lf 53332622901328) (lf 1753174) (lf 1925291))) (node (node (lf 5436088337) (lf 1564735) (lf 811059) (lf 5436088337)) (node (lf 10671579283) (lf 40136939708425) (lf 9408965512754617893054) (lf 10671579283)) (node (lf 99517145063587) (lf 53332287348761) (lf 117657945423896) (lf 99517145063587)) (node (lf 12819226791) (lf 15772442787) (lf 139654889193596) (lf 12819226791))) (node (node (lf 1677893637) (lf 140200686117047) (lf 8523800631) (lf 1677893637)) (node (lf 6375858207) (lf 1679437) (lf 3178765) (lf 6375858207)) (node (lf 1368103) (lf 123709622395033) (lf 105565196386356) (lf 1368103)) (node (lf 3691405331) (lf 4353927054535982596134) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 10000375941) (lf 531458844581478422) (lf 7315742819) (lf 10000375941)) (node (lf 100615582834835) (lf 141300197695665) (lf 2072827) (lf 100615582834835)) (node (lf 53328528744465) (lf 1761491) (lf 3350935) (lf 53328528744465)) (node (lf 92919941079177) (lf 69825498701911) (lf 1572928) (lf 92919941079177))) (node (node (lf 1207006482650996740) (lf 106115288604825) (lf 1957999) (lf 1207006482650996740)) (node (lf 396330512580509704) (lf 15369543813) (lf 572024230805094462) (lf 396330512580509704)) (node (lf 1351717) (lf 4353854988144777773078) (lf 3211631) (lf 1351717)) (node (lf 129754184630436) (lf 53332220182560) (lf 126458870415456) (lf 129754184630436))) (node (node (lf 7674638256168252833928) (lf 69823350956079) (lf 2023651) (lf 7674638256168252833928)) (node (lf 4093911061) (lf 3837319124235667931144) (lf 141304224555201) (lf 4093911061)) (node (lf 125906229436579) (lf 6510288969) (lf 138548666662936) (lf 125906229436579)) (node (lf 1369129474381430800) (lf 486445941139456036) (lf 1369129474381430800) (lf 1369129474381430800))) (node (node (lf 99516071190675) (lf 17114325175) (lf 17114783975) (lf 99516071190675)) (node (lf 12819095707) (lf 7315497029) (lf 3211535) (lf 12819095707)) (node (lf 56628540137507) (lf 2056411) (lf 1474612) (lf 56628540137507)) (node (lf 32988906012692) (lf 9076870068535266394310) (lf 32988906012692) (lf 32988906012692)))) (node (node (node (lf 1122313) (lf 1107989974287310998) (lf 15772442795) (lf 1122313)) (node (lf 118209782161559) (lf 1153027620231119008) (lf 2056427) (lf 118209782161559)) (node (lf 123708011454623) (lf 1777875) (lf 3227975) (lf 123708011454623)) (node (lf 128104984289417) (lf 69825364418591) (lf 125357748158536) (lf 128104984289417))) (node (node (lf 1302673) (lf 16778772650) (lf 140203773485287) (lf 1302673)) (node (lf 119307817394327) (lf 179226167279687) (lf 141304358985951) (lf 119307817394327)) (node (lf 29139809902597) (lf 8191327264458147414166) (lf 3252619) (lf 29139809902597)) (node (lf 3288719403) (lf 7181475939) (lf 1867876) (lf 3288719403))) (node (node (lf 10134659219) (lf 11732417495893667069982) (lf 137455464104146) (lf 10134659219)) (node (lf 2214846487) (lf 8560226109437932765320) (lf 3187075) (lf 2214846487)) (node (lf 99517145063557) (lf 15101272279) (lf 105564391079976) (lf 99517145063557)) (node (lf 12953460905) (lf 1044961022799544484) (lf 12953460905) (lf 12953460905))) (node (node (lf 10268876933) (lf 140200551833759) (lf 16577781943) (lf 10268876933)) (node (lf 1318945) (lf 13758931085) (lf 3326223) (lf 1318945)) (node (lf 100617059377319) (lf 14967070875) (lf 109963377180726) (lf 100617059377319)) (node (lf 12349513892) (lf 7047274569) (lf 12349513892) (lf 12349513892))))))
set_option maxRecDepth 524288 in
private def p2467974 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1822380c15502d2002237fc36d06591bf6129810905191bee270851d057d1a1605a8685076101be010806f0175191622584b6830f08b4135821d043e061c3224135836604d237cc1ed03de138237bc08b042d1bd6040820287bf0ac41ef86f388ba0cb2378c17503251bbe2368397096903b606f80ed07611bb60e381c5031d1bae0a581908a6b11341f843c18a4e0f04271434785760d1a214c20d0325095e0e9825705150b9e21482e70a69144602680ba83af14440eb46e987920f82373c02102860652372c10f01691b8e15383e08dc3008c08580ba8dbf04641474435886a10bc17646dd88d215b236dc25d04b613da36cc22503fd1b5e07580b4892b124c24a82ec8dab063c00681928da7009c0c846d187860fc2367c22504011b362e684d189a216e2365c4310b7d1b262cb84bd89a61732049c4bd0125038e07080e309711a7634e82aa8d8f1b1c1a1425984ae096427344df8616137c29646c7814a0eac19e46c582ce07fa361c309060a1afa139c46d04e50b0627384f505811b06239817507fa0ef41f846bf872a0e6c30546bd8046045c05d46bb8042064235cc17302e219c227fc4ff05850fde23b843f07ed1ade08a80da815703d403180aa8d6b00bc021445584c608b435a829b03b619ac04d84548d6b077c11b829a88ab086c10f845508fe08fc0c4c1ad03111ace35082ec8beb15641ad85ba8a9f15641ae85a68a9b153c2fa854c8a9f0d441ae854e8aa3198c2a8835d0b39198e1ad83570a99150e19f834108fa0b1a2a0c3c708bd14fe03c86628a6707a40f584e2812b127411f402b8056015a032c31b012a033c032452986f21284121451f88b60cb228bc1e7042514160688008829319f4271850b0a4e109c0a444fd835e0bb21a5c517069513e628b850489e7145c27942e78a660b9a01ec5330079000e299800289eb14fc28f44e18a861382278c54309e113a62a084e885cf14a4173403d89fa00f2274c4f50079139e27c803c8007139c001434b89d2000a166c34b059918de11786368ca710bc329464387f6190a358c3bd07dd145622184a889f713ec01e44bd800612f4280425f8a2a097a270c4e100051abe01581a08d5b05d40c846ab880a16fa354c04b03291a9e1e481348d4b113c1eb40a38146087a26ec003029213742a0850a8a6f06b411f452585ce10f429285430a6d0dde24080a5043d0dd61bb837509911a8e12686808d43127c0d7823e88b3121c252439f826e06da1cec1410b7d0d161cf839d0c150b361d782cd066904b60b8812c867f0cfc22c83448d3f0934343450d8a86143234ec4df0a3114e613085158a2a00f227dc53909f51a6e09b85de8b17118c2c5469983ce17a234bc37706f209022c0c46708d2160234ac1e704211a4e0f385e48d230f141ee468f849a07da346c14103f118de10f821d013618da30dc17f0439172623185c884d709b4135804284ff079430d427d84fa09fc02144cd813e031a265c4cd08aa132a345c63f03e91a2622281f68d0f121c2544685810a0e441a04683835a04d2340c63f03ed19fe18a8393066919f62a084dd000519ee12684aa89db14fc276461d8456187233cc1df053919de11882048a5714ac173467580e207da16cc24903e9073e18482d881e7088410f81cf01e519ce03880ba8ce3022404384e48cdf05042ef460982f61822336c08b08ea084a335c1e303b6010a32ec3590cb919a604580b489ef13dc01e46678282199603881f88cc702640324661822a0a3a32fc1670405162e234858a8a4f149c173465d821e196e01380ba8b9311942e44659817a068232bc17b0439195615a83e0816f009c1ae80b68ca706bc0dd45e988e617a2328c40b0345193e1fe8175031d19360ba84030321192e1bc80d28c9308cc0ff451589f614e428a4647878a0ac420483de8c8b026c021452380fe0cb226fc4df0a460b9a321c3bd07ad12f62a184e0897712f422184ba8c83111422584b88c7f112c254463b835618ea1edc2b107b5181626986048c7b0f241ee463b84ea08fa2ecc2790bb1099e1d1847909910996132826684e70e5c25c427184e209cc02141a5834a04bc0d3463984c6087a31bc17f008518d60d681b68c670c5c23c83428c63054c101462f88620f72316c46508ce159416285608c570b1423e83428c531154120462782b207fa312c2b107bd188e0bd82208c4309bc23d84c68c3f0ef41fd83d884cf099c021461d82fe1872079c0f300851876135821a8c3707740214619829e07fa30bc45d0792183c196461588f20d02283c5430a0d01de03b82008c27077c2cb461186da01e4062460f80f20022306c0810401182e01e82e709ee150c2924609843a088407d80a88c0f0c5c153832c8c0b12442564603862e0d0a300c07b040117fe08a83b08bfb125c22f45fb8636117a1fcc3c508160fe22fcc397076117de0ba83ee8beb0d542cd45f3862e0cf20b0c16103fd17c600f80b88bdf11cc1f7844f042917b621184aa89ff1484275c03d09d613fa2f5c249095117a60ba82108bcf04dc0fa45d788e6175a2f2c14103e9178e08a828c89cb000c01e84e10a8613da271c00309ca138a2f0c1e703ed177e0f381f88bbb019c10145db80060b9c271853f0a4d176613d80428baf05d41f7844f0421175619b84510425174e1a6835b0a9d17462df83fb0b89) (ReplayFast.packedGroup 6 0x9f613e8636839f15041fb40a5814a11941ac84690b0a1d242cf81cf045609bc2698678885710ac1f0458188ca119c2d640a58e7a11a41ac8749014a16242b5c4d3092215962568147885e1d52052c1cf0e920d640a3818104de08ac10d80a504fe0a7426985ca828f0d640e784610b0206040a3435986b2165a2a8c3c508bd0d6612380710d11099e25083f6839f1cf4133855108c615ac234855d08ca15942b484d306b2119c2b0846104de124426483a7039e0bb21acc4990b65099e133844500e21a3a133c3590aa211842c584d508ce11a41c485890b6209bc133874d09320e1c176458b86b2118c1c485ce86b3162c24e83588b3f1cf42e3459186160eba1acc73d06b10fde15a82ec86b30d64222866707ee16422cec0710cba168a2c8c0710d1a19742cf43f788ca16f41fb831706c218ac042835b0ac7043c3d343f788ce1e921acc58b08ce119423083590b8e16442d8435988ce1194230856306b60fdc1ac45638b6e16a41e2868286b3119c23284610b3a0c5c2b1810f06b116ce21f86208b3b1c0c2cd43f788ce11942ce85b70b520e141fb459d88ce1194230859d0b5a0c5c1b08071021e1a122cec4450c8e04dc332458b88c6162c39e85ce8b17118c23385b3015a17d42dd85c90b16167433985a68b3b0c5c1b082c5070a1b1a2cac3c908bd15462ca85510abe0e242e085688b2b15443a4859d08ce163c1d184650b2a118418b835f0be6185416280850b1a01c405b459d8b3a170612485148b3b15441c485ca8ac70f142b145518b2e15442ce45b5888a17942e0459d888617ac2e54591878a0c5c2b1c49d08bd15462b385510ac611942ca85b702320d622a8c5630e9216742a885b50b22050438c45518ac602b42a887110b1a19ce01387928b3b02b42a8879f0b22167401386728f3f0f14233849108c21c44341858e8e231e842d1462d880e168a2b1c4610e22157c2b184670c5a0d6c08c8561062e0d841a180850f4d1c463cf84650f5616542db835b0e2216f63d185bc8e2304641b0831708c20ac4388832c8f571d243cf8361062e118416285f3074e1eaa333c6670b691eae24884610f530e3438382ec8f4f01c405a43f7858a10241c683f705d91e7e23284670b5a1e7c3d2c5ab0f4701c4346479f87a610241e2879f07b51e8603880f48e93118c2e645a182de093c10d43598b4201c41ac46978d2e0bb2328c7490ca10df61be845e8d1b11143464673821a19ca365c6cb0b951e7e21885aa8f3b027c10f414784561d62001c0030a1e051a272c12909c91e6e119860c8f33035c1d840a9843a02a410d47778eee07ea3cbc15702d61e5618d80088f27043c3394791810a0cea3c7c497095913b612385e2805300a427684e68f1b02043c5c22904011e2608d84ea8f0f05d4107433186620fc23c2c3630be51e0e11684810c73027c31c4781884611623bfc14103211df611386268ef7016c10a46ab83de021c10a46198462186210bc6ab0acd083e10b8445041d1a0e18b845e82fb05f4341439d8ace0e742bb465582aa10cc32a4779885a10cc17641cf860212b2012c025039d1dde03a8532812b09a404a46a980a21aa23bac4b9039212d23b9c02301711dc622581f48edf109c255476d804e02e23b5c13f0272138a10fc22d043d1da621983e08ecf054c0b280088d070f340a68682879f079c23981750429045e0118116826b0f3c09a42cd862a0b32330c2470cc1175623a85d48def11d437b4719848e1c62304c0070c111b1e24086c68d6f092c35b46af83c21aba016c40d005914fe18e853e87ef0f2c1fb406580f201923a3c49f0e8d06ae0d5823e8ecb03fc061403580aa00d23b1c1af04851d86158832c8ebf10bc25646e581160d3c37242f985f20372394c1750e511d76154814507b11d6e22b83dc80630794018475984c60872357c15b0d5d02a624080a88eaf0adc1f083c70eab0e141c682ec86ef09ac1bb804284eb05fc13a821c876b0c241da475386120b6a07dc22101f608720afc4870969053e0a7815f001114d619682fd05710ce608783b6834f14d419c40a980c602a2016c02d02c6069a3a8c49704810dc61b880cc8e9f0e6c25c40a184d6010c050821e806300c40d340f582320d62054c0f501511d361d0849b09910016002800702d91d2e12682470b311d260b1815100110d66013835901751d1e25082ec8c0b10c4302474582ae07fa03bc23300ed1d0e2448425094d0f061ca83b0877f0efc1e04741812e184239fc09f09020d8c301473d849a146603886808727035c1db42cd87260b320c3c47f030d0aae33e851905551a2e126868a8e7708bc04d80c68e73070c1db83b100a203bc2734737889e179239ac06d03ed1cce0fa844f07b11cc609e84e2808f012c02383b48ceb079c33a472f857a0cd2396c1e703e9045e08b80b88e5705cc0b884e48e5311cc0458353057a0854393c451067110a621480b88e4b1be410a472384aa11bc34a4721891612a238fc0ff05351c760ea811b051d1c6e1cc83930c151c6603881fa8d4b1a940fa470f8e1e0f5238bc1370e2b019c0fd4713821e0ec2388c0670d091c3e22384a48e1b11fc0c28222814f04dc101405f86860cf407e805f014d1c2e15e83f28e131234247860a867f021419f47078796117a382c2b30a451c0e038865c87db0af41f64609844e)) (q (ReplayFast.packedGroup 6 0x5f42e24187830e1712315c62b0b8906160c285c4858b0b142e2443f887e17121e6c3cd0b8906060c085c488ef11dc2e2447d88fa171223fc47f0b89102620485c488830f9422045d187ca17421fac3f50b890f461f283d087970f2c2e243c5878a1712164c3e50591103e1f2840e858f0f94163441187ca1042241c3e509051a26150829f03be08e206fc0df05191a0e0c78049032119ce01386ac89ff009c0ca864d09fe06422cfc167078e167a333c04b076d19961f582148caf043c1a74591849a1a4a0f2c2370b220a7c0f28264899b00cc04f84cd0c3a161232ac49708aa18ec2c240bf8b0a02fc30e42e186da0b82317c62f0a4d13361b384cc8c8f0a9414f81e304c919161b6807e8c5308dc2c840cd898a1c84066462380fa080a245c48b0949042e08587728203022408080b489ff070427f4325854a0a7c136827e82ef0c641928176823304642d6461180e216de12685e087ab1de4374417788ba188a001c3fb077a11a432183d5002a000c0bb434382e20642035c06b0b8d0156019836300a90c7618e809906851646152829d02420992048c215042203ac04842af855e0bb2002c201000a07fa294c4030b6d145e07c824084cf127c13344fd8912145a10ec49f08bd05b61cb833a82631a1c2ab40a9815218a2030c47b043900162c8856f026e001438a401b8ee2129a002c0050b2215bc00d814d001201843a5849704860e141c684fc800b00140988385071a0bb438080610c2104c609885910e2e15ba098c5910e9615ba002c591003604dc0b680050262019c2b786450a52034a322c1fb092e1d2a2c8c01b00f6164231ec337066a023c160463980f6080a08cc11906b6092c36f81c30e4212ac2548713076e0bcc24480ef00a2182a239c4730db1119e23382bd07fe0fc231bc31905d913be21684ee82b30564101817d04f918d639085268c5f051439846238ef20f82001c1ef00050f7e23a83de843b09dc10e441d8ece07fa0e6c41d039a1102310c0e10dad185611382048bf708042fd82028c23127c3b1460d8496155a230c0db0aed05e60a0846082ef0844109817902ee19c22fcc137085d0d3e1a785f88bf7056411d453d821a14f22a0c49f0a8116ae250845e87bf022c1ef44738c021d9a1efc7270cd90b5e15482d680ff0ac4206862500fe0f7a00ec01d0011107e03d80088267107c09983d08817056410140e981be038c225821281cb03a4072864104250ff60d680d286b3102c1ac43b583e60ed219fc473067d0bd623983fc819b070c06642e9848e0bd20f0c2e903c1154623f855087fb0ff42d545f586da1c122e4c3c90ca90bfe1e986ca80330bfc00c4359878a0d622e3c1eb03ed170637c82128b7b102c34845bb82ca080a2dbc027032516d601780c88b67121c25b459182a600220abc1570c7914c62c482270ad1065601384070329145e21284a48a1313ac35f85310b2110be21781af036d13be1e383dc89cb016400443b58022145c02d83b488570ac41018797065901fe03f8616876b0a2c1468695009a070427242f5851e03cc1da4235878e10aa0f0c42f035e194c0db81e10075036e11a860c819b0edc02884fb09d2142427780cd01b6037403a82f5006d162e03c858a86e7182c18a837281a708fc06982428b5b045429ec24b05190c1e21e85250a7a0c1c27540f78102197a069c0f701a50cfe0ba840107e617bc15d833e8b5705d435841c58382071432282108963054c31a42b982121e2200cc0190571114e2fe8203077604dc1ec43ef88a612c41f74593814e187a29ac535003a0cb202ac22f0902027c02a86230b2516a6190845e8b43051c3c745938c22162e03f800885c300cc158840d05c109661ff82bd0f2209622c1c24f0ad71a841c6869688c31cdc1ec40f3898a118202ac481013e0314061805501e5148e3a586868a2b0bdc15544b9872e0d341d84439869a16ba1dac1d509cd07660ec81e10085096619a8449089a12e42d083f0839710e43614189847e08740e581888223091c088425788621ba20b5c15702d60022089c1130769044612b84c508c2040c147828d03aa0962081c1030222139a230c76b08c113160f587348933092c34344938d3e172a230c77703e9110e1c2838d063e0bb41a0c4930e0d09f603d80830011029605284650b89029605284690b0d02963a482770b1609f404f80a50a46159a13ec58b0e9209dc23380a50ac20604117874908c2148c32b809700121abc13e40a5893211a405284c50b11029605283410e921184137879d08ce12642d88443095202942338341093208b428a84610c71145612685b0814b029424c8557098b093428a44998e9215ac1a0c5a906820d8c2c543a78932126c17643758bf600221a0c44506ea13142c9814106821d2c0fa4341898a162c3a484670b1e11a42be809f08c20c5c1a083a7071a09dc35944c586ea13143a58443095216d2262c4c506ea162c2348445048e16ac2f285828b571d242488461013e0c5c1a083a70f5113161ba84670b56050422284bf848e07d21bac5a90b1611a423087490b0e0c5c15b83c5013e0d0422f8499097e13141ba870d0c1d16a623385ae8b3f10b41f0458b814a1552291c22f0302086a15bc2b70a450dd6196837507ed05a615b816907c11616090811d00850d660ae862e813b030c064809d0d69) (q (ReplayFast.packedGroup 6 0xbcc16a406182be04a42d18249014a0e1c1c082ed0206161c11780fb07fe01542d782bd0d0e12a42e6844700c103ee07d841b07f1057e18a85be825716fc2b3821702f104a609483150b7e0574322412986d609240948381056212ac211852507aa0f842c586f28253159c2dd85be8207079c0948103048e07da094c1e7097d040e00881f302c20f4c03681030ace137409581290e461732081c0f300920944129810305d104ae09b81610256172c17f875703c21d52095c16107a6062c26e815f0aaa12ac09b86450b46108c12f82c7025604a423385af08f213343c2416183ce16fc0b085cb049205b60fa85510cf505862d081e7048e07d4024813704aa1b3433081d1085e1d520afc2470ce904ce2c5832c81d3129c17b82ac81ab023c34f80e90b95023e1398469069a03a40478255072e0ec408780d502be16643cd855681ab023c12e834d072e11a4139825b009e13a429683b1021e0ebc19780d501d209540ea816d066a19fc106844d06160b94179830708b20b2409983f10b32155c119816083ab0e5c104825b04ba0b040ea83e707d6081a06ac30501d2023c12d825d04aa0d3423480d50b3208cc11885570ad2022c087876c81ab0e5c06a815e860b180420e427381d215e41398571090e1bbc047825d04b603562438397069a0ec4343811308b20ebc06a8415060a0dca0eec1dd0b0909ce0748579059609cc2ba808f04b609741cb834d09fa116402784270a1109ce1e982cb01d215e413983c508121e041ed427381d215e4243808f072e0d341978469059204cc0e3808b04120cec33286ee8267023c1cb834d08d209ca074c34d011e04cc12d825d072e0ebc027803d0a761d54209843d0dde1124384830501d10b862ef879903e9013e1d7804f0761075e27481d68267023c1cb834d08d204cc0458209066e0cec10a844907d61bba099c08f072e0d34234813304e705d420081d5040e08262288209066d081e103821483ab0e5c22681d50669081e19883ee83ab111c1f486ee8267081c047824f0ace12bc197848305920e5c1a681330aaa0b842d1875501260c4c2a04133895e120c0ea81330aa9075626b85a08267125c11b823f048204cc055845f06460c7c3b283b082c30ffc1fd81c70ace05842e841c78a8e156c2b882e10ae9023e1cb834d08d2175413984bb0c82023c224848f091a084419a81c707d60c1c1d7413f83aa1bc206fc22b0302037a039c13f00e6177a0f6c08b0112139c33884f506e105c637c85c10422021c0b884e0819f1a440678042825b138c1df813b03da04b22dcc72b0321158e0a186ba862b19ec1268425084e0c543454551884e109412683158e42131418a4525826e1a2a20bc40d0c4903ee23f81810aa203ec0ec43ed882e10541f6451789ae0e221bbc48104d6186c1bb44db87fa127c17640158462189a009c015002607ea145c6fd0e3a139c0e9825105150fb61ff83ec89b3099411f44cd87220e8c1ab85fe84b30d441cb825888e70f5c32183bb0d2904960ba8401011617ba08fc11f024a010a13dc1d904f6145c26744718c8e0a74092826487f311fc1fc438387060e2c176446b870e0e0417642c588fa0c5c1624403810218c21fcc18107f10df6227820b07e10dee1bd837c867b10241e283da858b0b1419e425988d60962074c4750c79038607080e8812711c40494367880619ca072c46f01c9084e11b821280ff0db403f416d88da05b2112c22508e509c611b8270863b0d9c18e43ad845a1332192c22b06490e3e1d6838e89af0eb426c44d5875a136a188c3ad06210c3e1d6830e87570eb41d543a9875a0ea2092c1250b71047e08f85b887070e0c2dc4381870216e2091c1230b710d7e1af85b886cb0d942dc436f86de16e21dcc3b90b710c3618685b8874b0e942dc43a1874216e21d1c3a30b710e1e1c385b887170e2c2dc436b86d616e225bc4d50b710da626b85b8868b0da42dc425f82ba16f2049c3510e5d01ae18283b6801b01ac1ad80a50ac601c408781f7017607ec2f0844b03d200341a28093072e09cc023877504bd0d16310874e862b18bc173410b8116042c25b86ed0a4a0d1418a863c896f12dc25a825b06891966124863e8c9b0b3c30f461785620db430b42cf8c9a0b3c36045bb82821a2a2dac0830b75084e2c2817f0cb2187202fc47d058a017a024c1e7014a1cb40fb804904251466125851884e304842da4187824209c20b1c121030d01861f8816f00c101fe158807f05c205440b182c900120c5c03c832c8d5b0f240044651870a0ff2311c1650c450c76162831c8c570d8431545518302154418d86508d2f0f3434ac47f08bd015602a82c70e7d1a461328240852708dc149827f076b026c10d40df88fe1d62024c0df076900a60ba81e7014a085434c80eb0c9e1dfc0e18049005101f603e807700110c0604a82eb06010ff600383fc85d7025417587548d1f11fc111468d862e11f422f44198c2215da175c2eb086a0c021c4c3890b710c0621185cb08b2173204ac597012a106413483010d2d171639e855486e30afc36840e38736038c1d8433d86c20cf202ec05d06e10f960e6823e82670f9409941cd87ca07322dec5bd0b8905660ac85c486b30d642e2418987ca0622221c4430b890d061a085c48b030f942c043f987f217122a8c5510b89194632885c482fb) (ReplayFast.packedGroup 6 0x1004008846902ea1c2c17a85bf0002168c1b782b1070200a4010c779004100a622e85f50c2d00861f0816902aa1e54099400b8282002c014400180020d240ba840108d203ec17a83f30bde111c15d8085007a0cfc1c884b5004218cc2e1402180020d24010840102ea17bc042803d06ae00440c5803501f6111c2348001069200f419f8391096a05d420085ef069a113c00880ad06ae0fcc15f852109f2024402d8059010a0aec18b8603056e11e42bd85a7001207dc2ef824d056204dc12b85ce807b10e40004035862e0adc04087610b1a08cc01a40218802175c0ba840108d20fcc0008357069a0afc290825304a213ac200813f00960ae4000834d06920ecc1c8833f0b5d00060ba840108d217bc07d83f30bae03ac1e1802104a200040468333007a0a1c1d8403d8daa064c271804709cd000620085d7004203ec1e1844f02ea17bc075846907e60bd400880ad000209440758175080211a401e804d09f613ac2818521076e024415f805b05a217841418192807b11a402482850daa0a2c0fb812109c50006128817500020a1c061818f0daa14340a5400182ea013427d803d09d6140c2878521076e024415f800105a21baa026c667027d008620085d702ea17bc0758021026e0132010c021033603ec1dd80110316165c324857700a209342e5405188620f741f082b1082101360c786830386075a010c19b01f60f0c223844f02ea10042348011015a00842f081210016138425484690bc20484280809101aa17342e586050b2d00860cd8011004203dc2b740218336004403e857680231554092801106b6066c0ba840108d21aac2f780fb07e6175c04483bb078602c40e1819d057e009c1b3813700420bfc02686e30ea501360e18089015e03d40eb402182ea10042f7855508d20494008835b07e61aac07d83c30bae111c0cd83d3004100462aa81a103360f4c0ba840108d21aac2f780fb07e6175c04283bb088e0f0c15d802106ba02cc15f81910a3a04dc27080730aee00441588769009900461a4854d062e150c0088391096a153a026c2b10702167c1764021880205d405881c30112013415f851d0a421384275802100161442026c1c3011205d42008367009a02bc0eb82870cb50136013804d00a2196c16d800b069619f428d850b029607cc07441a18712172a0cec51d0a421384275800b0d7902c629486d50df502be05880af001610a40e1867083370bd42df416b80f6197a078c0f10a9503960b584d106d21564072854a82d70e2c1c184950ebd04c629b827c81e303c40728131049e178a098c4990ad6155a069c1b301a503c624c8557092e194412385470b6a09f400484990aae125c07284af05020c6c12385470cbe102c31c85fb0aa6151409b840508e6108c26b878e81cb03941c4860c81cb0e2409840e18736097407680e501c203c203ec23300ee1d140b5807d0409066625e80d506d1065e1e68008830f048c25b82a283030cb4153870e82f30e1c176416d88de097436d872b0e49058601b84f30a5503e62ec84c9098e03e40e68244809f013c3ba850882a3134c11b81df0cf2061c152411b84c615aa084c35f0be500ae015873f0ac1030e084811b09ed00d60618035018903360a880cc811f15b40478572825318a40ee81e4820f041c12e812882bf1bdc1048214829b1014234817505ea1b0435582bf0a3a05c427086f9039204ec10a868303d904be1598083065904ae1bf80f9075101261448287009104a604480e5073603c204fc06d0291024e1c88092802311e404f400b801600440c8412183de1dea088c0a70321040e09b80f281f711a420085f681e7101c369401383ea1ccc35281e903d6004c28a40ef854e114a066c3c9082d031e1e5821c817b0b8c1b082c8813f0d7c301409781521d6202ac3cb084100ae2d7822f0902027c11080550301005e00b8097033608bc07780bd0055025e06380cd002e056c04b40cd802e08bc09781a504fe09b41da4097812e0022063c0df002e067407983ad05920db408182dd018e03ec13181210199031e06f83ad05920db416e8123061a09ac1dc80c6820708bc3a08017029a007207dc2fb062103ce06f801702ba103a064c12306d6032204bc09700f208bc30e8585018103be00b822f032e00bc135821a802f005c19281dd0425031e11782a30e7609fa05fc465034d00ae01780ee802f005c015817f0b0a08bc05f80c7005e0664077c26b053502fe015817f0b0a08bc04d821904fe0a6a015c22f05260684017826b01dd005e1b580bf045e005c13f8293013605ec0cc858b0181005e1b680bf045e0a6c135802f034205ec10c80c10c1e005c01582fb061d03be109829a819b08bc14d401b8036172c1c480618036172c2c184ec8037092400d85bf0bd6112c0b6401b8cb20b6409b801b0ace01841248119022a155432285a306ae0a3c2d680cd01de0ec200dc2810946018426a801b0b460d5c08185870bd6121424385cd08f609dc26483910bfd006e0c580f3049207c42df839d0256006c17b842503ea004c299863481e70ac40308249023215541b6868102c2019c379406180c214642aa4061849204a40af80610ace18b40818587022203cc39085cd095611ec07d83c502c20ad41d385a882c3092425584230a4a0f8207dc0a50b460b1c39f85af06a20fb415e852705ee)))) (q (q (ReplayFast.packedGroup 6 0x13602685868137057c0c3822d0246026a063c11f018d06962c8857682f30664150866b034a07020acc0dd047d026e0f4866b0136087a08fc19f0332066c08f82a1039e07320a2c19f03321a22062c15f018a1852063c003018d01861a9815900c20af41ef40398072002209ec3150add00fe125876f0d1604f40a287210e86176c01f85c6818f031c024818302f1031e0638095009106a60af80dd030606a42da805b04821a840cd85370012117c031844107ea1a3a063c5bf009202041b58033065a11ac153859302ca031a0f6c5bb0ad907560c1853681cb03942ab41a981ba06a2054c22b002e098c0ea80a9023d076e0cf822b03af077c23841d583be08ac14d41cf834a19aa093c12703a9064e3958193029f053c0eb41cd81ba069c11f81b1039a05920d5c29d053e076c08f4061849e0182065c24b0e42045437e85ad095612a412782510912090430580cb05f1066e06e819b035506760ce805482e312642b7404f81c6013a0a8c321039d050e1e3815502d20dd2088c5690222009c0448141028615e435c8193021e02ea044c027010e0224045819102a20b5c3954111811616c418b80850b4a026431540238ad2101408b80230222022c042820d02ea05c428e85b101860b0c01285a483d704940d841e9830e067c15140a982fe02a413a41c386c6181a0dec1bd0b41065e178869c82930c5c2fa81c3058a052423e819706f507962e5828103c316840de838882f307842da82410a6e1a84282817883c30e1c3a341dd80ce04340a54109824a058408441a982be06a20ecc569000216220eac15f030e06c20e1c0c303860b120e2c1830d4106a60c181a8836f060c1f281b381ba060c0d940198032194a07ec0c3058a03f41c281b6838703f40db41c181ba06c2085c46d021506f625784d6836f12bc1d541b3899e17320d8c4c90b9906a626385cc834f132c2e641a5874a17320cfc4b70b99067621f85cc833709e42e6419984d217320c6c4c10b99061e13785cc830709dc2e6416588ee17320b1c49b0b99058623c85cc82bf11ec2e6415b892217320a9c1e705c1038623780e082a3101c27f413988ea04e20a7c25b0389003600d800c81930554064409784c6025a0a6c44506f9052e1ae865a80ab127c02a40d382aa034a090c3c70241052623e831c81471204051413f86ba168a09cc3550116057a094c77902d1049e1d085cc807f01d403685da807300fc0ec803902b606f206ec49d0b99003e35b80dd001e1c843a1876f02c101560d78054817704dc0c680ba824b0e8c2e640c18e56063a029c053018102f605e82de824310b40b4406b8b6203542c4401d803a01ac196411d863216aa07dc22b06ed029605286dc8177177405d40f9862e0d843b040f585620e0400840ab8156090a074c4bd0b41034e0c181a90d4d032637481ad04ce13640f181b6818b182413e405b8632016a061c3170c5502ce09c81e903e902c618480f3032a07040eb40af82c6115204fc06b03fa0cb204ec0830cbd0266202814d02ea158a04ac23b0609014602885688123000c2b3408d8c62188c004407d82ce10c41f0406b82ca054c3ca405b88b616d41fe8794806718c4019820280a316242ab85b10e521692025c16502a61e5429a403382ca1e5200ec153003900be0918454800700bc2aa800300a2165c06f85870066172c025841880a3006c2bb804b80060562019c04b0aee000c019859701be00bc2aa805b0b0d012e01980150b2d00ce1c485a1003615dc02882270b0e0a0400184d708ee00cc01ac3410ea900ce0178555062e0c6c2d7814f0bba1b92017c461003600cc2e5802f012a09342cb80170b0e079c00181f5026e16f401985cb049a006c2cb80170b0e1c840f381f50b6e01d4262818b0b7e04f43a181490cf500be34f85cc8007000c2aa8461005e172c00185550067006c2cb811b000f161c09481990b5e0544003402f806615dc126802f095500ce001804a805f000c2aa8461031600d400d85970006155400b8587049a178400185550846006c2cb869f0b9a16fc033807f0b4609a400b858703ce08dc12681f50e4204dc2548489005e0d5c30982e70e3e01aa017c269093a000c2aa8237019212dc0c3802f04fe067c3ad80f8800700cc00185cb002a165c086824b051a093c31382270b0e018612a85cd093a14dc13e840a8067000c2bb873d0b95000e24b80610b9a01cc00d85770b4215ac260807d04fa000c191859480070184039801b0aee00cc2e6856b049e01f413e81270bb201142d084c30982089c2c38497031616fc001827b084612c203ec01b081615da039c6c90b41018625780610502145c2d040618066165c08d82310b0e15dc02dc1e700e2184c0fc85f90ea900ce02885970236161c17580330aee1d540f380710c2607e40d7839e80a3006c3138576809b19b42d7404b81b61552024c5770036165a020c0610aed00ce30c860104fa053c33b4007870a0e341c484970066001c06982ec806708dc18b83630b1609c40208265009200cc2fa80c501320022020c2370082047404e404986c60eac0218041062e150c04c864b047a06c4176400b82ea002c3374035849a1a2c27e868109561c8409e8145013d00460aa83d480030044000803506ca11a407d833f088e0e441d184b50b99011e1c48598807b0da425640358b5e) (q (ReplayFast.packedGroup 6 0x59c05685b50c72012c0be8008803b00141e2817102ca037422f831b063204a43bc8009033a172417640198aee0014140801304fa0c040644015800a11640b58423013a032400440138cbe0012006c779063605a4004400b87a60016005800509320792005c015001a002c3c6856f00260014291804c802b002c00680190caa00543c182c9003a115407f8054803b16fc01585bb0b61006600680af0015005600a8655004900563cd85bf045a00740028463090e02bc00a8573069a0e5c12c8459084a109c02740158f360cbc01d4013803a06f4002400b8b0e00540488005003a16fc0a0868b001a02b406a800b0bbe1a4c033807500da007c011838d0b5e001400e80d5008e0e1418b8013065a14d400c82ec8047001400e80d50b62004c2d2401f800a118c00e85bf080a0d5c1c980e10612011200ac00d003a001400a856f0afa020406a858f0046009c01b80a7003d009e040831706c60cb417e801d071e0de429f808c804715bc06d855e802b00343cd8576802700740a48004801b004c00e8005002a008c00681bd0e95008e08d8493000900562aa80130b7e01c4048866f0b0d004e00a801d000a008c2b78013037a1662009c00501e2004c3be855e8047005408d801500b200540128013004500961128578802716fc002801d06b60ce422c84fd05e6004a011c005003a043c11285790ab608ac22c834f012e108c2b9826302f603ec0518038802b155400e8091002a043c1ad85770046161c0ba80250a5202ec0794025803a00142df80d50131008e00e80230cba019c0198587000a118c00e85bf020e03541ad810f004e02e4042865d00d201bc20285af032611f4089802507220d1a011c587003a001406a801d007e001200ac01d000a118c2df802f0aae16642c48579021e0d6c00a8569020e1014037806300ce01a4011872b0222015a017c0050b7e024422c8425084e1554009c5bf003a00142318687080a121c087835b002601bc1db83c101c601a42ed813b016200ba02ac01d09720012026c00503ca1662025c0950ab5011e1b683630b3501160a780c080771e0c2b9402f803a00143cc8393072a1aa426f401d800a00bc00e84990b2d00be022801d803a00bc01d401d834202442df803b06d600740d281ec803b02041198077003a081201dc0910b7e10140d08047068a017401d8033070206041968387055e108c1538593000a118c021c6b300aa093c021403b80f616d4140827d0ece0c040d684b10376078c1c3803a808f011c02582250aed012e2aa858700ba04fc04885bf000a0684243828100960d7c194868709fa12942138203026e021c06b85a3004e03cc05c820b041a0132043c13f0b7e101400284630dc204040a78087032a193c0854087810e166a025c05d07020e1c044804b04050226041807b09b60022043c5bf080a0014231814f0dce009c05b808703250176023857680b308942a34057842a083c0f7816c808f02442df85bb0341011600281e5008d010e21b85b2807f16bc07e85a2806f16fc2028081000a03542c7831706c611f4077832c803f00142df80d50b1e070c30f400d801a03c2002c5bf018e00140218089013e02441ad83390606043c1d8839100de007c00980670d9e161a009c35b080a0ce408783b100de197435e80b501da004c213830b0a5e13c4283803700ba036200fc35b080a03740cc81590336090402d85b50a6e07340c881af04fa002428282010406016406782ed052e0a6409b81b5008a0bbc02b803f07b2007c1a182aa813f0014044879b0aa9022604885bf008616ec2bb400b82821014005406386b610140c586bd022202d2021c0430b95002e326800a808703a4002400f8a72170427b40058006024400780ad000a056c0638597008202541c685b5038a07540c1800905da03443a8400f800a056c2df800f080a0e342aa80810f1600cc2c385650dea064409b83d9054e0e1437f832d0d66168c0c682cf0885003e0078041018d003e0398005818e003c002855f023215a2002c005001e166400d8579015a025400d857902be031c06e85b500b6060c0e2845f048214dc00483d100c618e4111813702de0fd407981b30b4a030c0954005801e001408c80c6807f101401380890171004e24583b709fa065c3874005801e02b4063873d06b615bc389839101ba001411d815f030613540d8400f818e027c00785690a8a004c040878b0aba080c06e819b0ece019402180450195004e04f800f0ad216fc01f855a801f027c0078557002602043c585bf080a031c0408589022a037402d86f501ce066c0c8813700b2019402183d9008a0a9c19686ff06920d8c2d283b1076e16c4154839905a616e2009c0c70b7e15e41238141080a1cdc00983570eba179429981150cc21ce427640e7880616d4004400f813e031c2df8115049616b439084fd051e1c743b781d30c16039c007409f8b7e16642a5809f027a08a4002409f818e157c2df84050afa11a418a856f01021bd406e805b033613f404680a7040201640328043008a06441eb83d902e6109c1538105013e1bfc1b1858d0b1e0aa4166872b0c16149c0c781bf025906461dd83bd02ca117a0b9c405062a15bc040820109fa016c37a83d707b2109c153809f0dfe0d241b1858d07620edc2c782d30e3605cc0c84123833e075a08fc16103d5) (ReplayFast.packedGroup 6 0x37421b811f001e15ca008c2370245003e00283ff08ca0af41a880bf029a0844233824f089a024c0d34007801a000c00380e5001e00440ed815f001203a42d280170ad1004600180190af2125c21a803c801f000c00380e500120034008819f01d215e4038800f015d001e0048003001a0244003815f0aee168c2aa801780e2052c07f80328023001416381090a99003601680030341001e00885768007001c00180e8800f000c003801b002e08b4006401b800615dc00282810b9602442c3824d0b6e00041e786990166131403a80eb0392138c28982608007007c00186550035007e0018007000a002411682c70e7e007c34f85a504b216c200fc0050ae209642b940078aee17142e540038006006c2bb8007000a00243aa84110122168c2c3804d0d3200041ab81370966054a00dc577001202442ce85548007000c00d8005001215dc34f85a50b1201ac0ec856906ae0c5c1b1843b0d32010c259825d0226054c01d84e7013a13943b5401b80060024331801b0d3e16942ab87030ad1006e002855b0ada15c42a3800106721c4c21d81ca8013002400d801f06da0e140148020803700241c4801b0012007603e80990b6a029200dc00901d2002400e801b0b5e195c2aa401b892e0c5c2408385071a006c22f401d803a16bc06a8586803b007c004809700ce1d542bb85870d360112007c19f01ba066408f85b10aae02a40a2858901fe19a2004c0090b95002e1c0801f070e01a4176400980160d140078047010601ec0468008801f002c1c0802d070e0bb40cc86a08017002c2e5400d800a061c0af80dd0311002e006879b001a002c00f836d08aa1614044863b0b16147a005c005001e1604006800b0502007c0148023003a161a011c029003e093404780dd033214dc2c586ff063200ac3ca401d800a05d4000840109561a1c31f84230bd2085401381c901d604dc34185388017003c0068005059202b4165801f00b200a4005855d049a079c25584230bce009a007c5cb001a025c18b801f001e05842c580dd00c5003e24384a50b16108c036804e801b0014006802f0b021554112810f0ba60a0438985af069e0e64002810f0b0e0244000808b00de1e1c08b81c9001d00362e5802f001a0a042e9801d0aaa001439e87130ae60e441cb80dd02be06da00ec5c50ba6023c011400d803a00bc00685d3003e00c42a4854703ce09340fa84ab026e108c0124031800a007c087873d067215cc2b68303011617c405e402f8b9600bc2aa809700f6019c1b08317025e007c087835b0d0a058422c80810846013c004402f812e019c3518576805b1a7c2bb4023800a15b42a3855b0ae605d4000808b0272045c3c38399039214e200dc02305d90036115805d003a077c043802d034600dc018800902fe115c0504005801a051c00d847f092e015c002401b801a010400d81e10019006e006838d070a051c24b85a100ae01dc00d809d0f2a00bc004807900ca1acc176866b04ca0a4414a81af037202ac029402f80ae11f42fe402b813e01dc01782ec801b172c00681f1014e00ac0244033833e05e2015c24d02ca015c06e81990a6e17b403b83748037017c00d802b005e00cc00d80dd0c6e017c23f805708bd00ae02b807708fe02c418c879500720614036813505d9006e02f802b003500161c2838d000a009c05182ec8057125c0158039030a01b409a86370d2d00ae02b814700ee11fc3ca803480371554006805f08fe015c015801b005e00cc08e82ec8037006c2cc80df0ad211fc02b805b0b4a01c405b8085023a098c3508223007e05bc08180268057003400d805f0b2e1e0423f8057049a01c40fd8137004e00ac08e82630d65017e02f807f00830e2402b807d008201ca03ec14700ee02d403e40af847206640d5407f815e172a02fc0a70712017c04081370aaa051c02d807f0aee02e42ae87030afd02e603885de80bf0e2402b8147004e017c2c3814700ae01dc05a857701aa1554193832100e2043c2d7847d0d0902d604c8009065618c2057c4a3015d02c606e845e80bf0d242e98663062e017c04b40af80220032053c5cb0d3e0032008c5870c221552006c00d0aee11fc02b8010800b054400240a58d5a0012051c1430009027e0908004813b0324002409982d6001204bc0f90009023607a800480fb01f4002408981a60012043c15d000900a601480048103059c002407f86b2001203bc16900090086010800480db055400240698b3e0012031c59500090176066800480b70cf4002400b8016071a02cc07f0009015e1e2800480ab05dc002404f8dd20012026c4ef0009012e0ab8004808f10ac0024045846a0012021c2b7000900fe1fb800480770bfc00240398b92001201bc625000900b60168004806710b4002402f88660012015c2b50009009e1f08004804b0f8c0024023878e001200fc2b10009007620680048033067c0b18126801b006400685790aae005607b8004801b001400a800d003203dc00280f1003900560068015000a00760b283c50021005600a800c8023001432f805b08be09f413384a10021003600c8547009200740028165078a03740cc845f0a6e0c64006401d814a15b400e800507020e1c3bc804305d9007600283c501aa15cc18b83630d1a12841338011026500662e58019003a0014056801f031608ec362401f800a))) (q (ReplayFast.packedGroup 3 0xc29e824f0013001c00680dd0262004a000c00100060454003801d0aae18342558009051d00060018119000e0034040801d0002169400981ff00ce09f40ee80550a62037403186e502c216ba000c001000e007400684d5002609f40d4805d0129003600080f100060434003801d0b96121c125828f094e00260e884230b6a004c258841e800f000402440038b2e0006048818b000a0004004828100261044180804b04f90006001800d000e026c0018007001a00442c380050002093c34c8090800300240cf80910b0e00140ba8001086e069c09285a3001e16ba008c005033e00242b8856d0022156c0ba80010332) (q (ReplayFast.packedGroup 1 0x14000800d000e002c00e800f058e04240018051001a060c0044003800a001c00e80010016003c2d2800d058e04242d88081000603140308588801f) (ReplayFast.packedGroup 0 0x2005400340018aaa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467974 : (runProg 5 (evenMask 217) (s2467974,get4 s2467974 0) p2467974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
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
  intro h14 h22 h28 h56 h58 h60 h64 h89 h93 h94 h106 h110 h120 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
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
  have u78 := (R u14 Z652 14)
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u86 := (R (R (R Z4013 u22 22) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2467974 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1337 u89 89) u94 94) u122 122),(R u60 Z2656 60),(R u1 Z5 1)⟩,⟨(R u106 Z482 106),Z1606,(R u121 Z3041 121),(R u106 Z482 106)⟩,⟨(R u14 Z759 14),(R u110 (R u101 Z1939 101) 110),Z3424,(R u14 Z759 14)⟩,⟨Z952,(R u110 (R u106 Z2356 106) 110),Z4042,Z952⟩⟩,⟨⟨Z155,(R Z1391 u89 89),Z2748,Z155⟩,⟨Z531,(R Z1656 u94 94),(R u121 (R u93 Z3150 93) 121),Z531⟩,⟨Z801,(R u110 (R u106 Z2148 106) 110),Z3651,Z801⟩,⟨Z1017,Z2411,Z4109,Z1017⟩⟩,⟨⟨(R u71 Z330 71),(R (R u93 (R Z1496 u89 89) 93) u94 94),(R (R Z2855 u103 103) u120 120),(R u71 Z330 71)⟩,⟨Z593,(R (R (R Z1788 u3 3) u33 33) u39 39),Z3244,Z593⟩,⟨Z879,Z2219,Z3866,Z879⟩,⟨(R u7 Z1135 7),(R u57 Z2497 57),Z4156,(R u7 Z1135 7)⟩⟩,⟨⟨(R u65 Z418 65),(R Z1577 u29 29),Z2999,(R u65 Z418 65)⟩,⟨(R u7 Z713 7),Z1868,Z3319,(R u7 Z713 7)⟩,⟨Z905,(R u106 Z2251 106),Z3991,Z905⟩,⟨(R u86 Z1220 86),(R Z2592 u122 122),(R u86 Z1220 86),(R u86 Z1220 86)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1353,Z2676,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z499,Z1620,(R u57 Z3110 57),Z499⟩,⟨Z768,Z2029,Z3446,Z768⟩,⟨(R Z966 u67 67),(R u110 (R u106 Z2367 106) 110),Z4048,(R Z966 u67 67)⟩⟩,⟨⟨(R Z163 u3 3),Z1423,(R (R Z2776 u22 22) u56 56),(R Z163 u3 3)⟩,⟨(R Z541 u67 67),Z1728,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),(R Z541 u67 67)⟩,⟨(R u1 Z814 1),(R u110 (R u106 Z2156 106) 110),Z3668,(R u1 Z814 1)⟩,⟨(R u86 Z1050 86),(R Z2430 u103 103),Z4140,(R u86 Z1050 86)⟩⟩,⟨⟨(R u7 Z340 7),Z1513,(R u57 Z2924 57),(R u7 Z340 7)⟩,⟨Z598,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3260,Z598⟩,⟨(R Z887 u22 22),Z2223,Z3943,(R Z887 u22 22)⟩,⟨(R u7 Z1149 7),(R u121 Z2523 121),Z4161,(R u7 Z1149 7)⟩⟩,⟨⟨(R u14 Z441 14),(R u93 Z1583 93),(R u60 (R u57 Z3003 57) 60),(R u14 Z441 14)⟩,⟨(R u7 Z720 7),(R u101 Z1892 101),Z3327,(R u7 Z720 7)⟩,⟨(R u86 Z909 86),(R u106 Z2260 106),Z3997,(R u86 Z909 86)⟩,⟨(R u57 Z1244 57),Z2606,(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1363 u28 28) u155 155),(R (R Z2698 u120 120) u124 124),(R u1 Z43 1)⟩,⟨(R Z515 u3 3),Z1639,(R u121 Z3132 121),(R Z515 u3 3)⟩,⟨(R u14 Z772 14),(R (R Z2061 u103 103) u120 120),Z3545,(R u14 Z772 14)⟩,⟨(R (R Z994 u28 28) u148 148),Z2382,Z4072,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨Z186,Z1431,(R u86 Z2797 86),Z186⟩,⟨Z548,(R u106 Z1752 106),Z3226,Z548⟩,⟨(R u65 Z843 65),Z2185,Z3696,(R u65 Z843 65)⟩,⟨(R u93 Z1064 93),(R (R (R Z2458 u46 46) u64 64) u176 176),Z4145,(R u93 Z1064 93)⟩⟩,⟨⟨(R u7 Z344 7),Z1558,(R u57 Z2928 57),(R u7 Z344 7)⟩,⟨(R u93 Z644 93),Z1825,Z3293,(R u93 Z644 93)⟩,⟨Z894,(R u60 Z2231 60),Z3953,Z894⟩,⟨Z1182,(R Z2537 u97 97),Z1182,Z1182⟩⟩,⟨⟨(R u14 Z452 14),Z1588,(R u57 Z3013 57),(R u14 Z452 14)⟩,⟨(R Z728 u143 143),(R u37 Z1906 37),Z3373,(R Z728 u143 143)⟩,⟨Z919,(R u37 Z2291 37),Z4022,Z919⟩,⟨Z1288,(R Z2618 u179 179),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1384,(R u101 Z2736 101),(R u65 Z68 65)⟩,⟨Z523,Z1651,(R u121 Z3142 121),Z523⟩,⟨Z777,(R u121 (R u106 Z2096 106) 121),Z3632,Z777⟩,⟨Z1002,Z2389,Z4077,Z1002⟩⟩,⟨⟨(R u86 Z285 86),(R Z1444 u124 124),Z2817,(R u86 Z285 86)⟩,⟨(R (R Z571 u28 28) u140 140),(R Z1761 u97 97),(R (R Z3234 u64 64) u191 191),(R (R Z571 u28 28) u140 140)⟩,⟨Z866,(R Z2194 u171 171),Z3823,Z866⟩,⟨(R (R u86 Z1126 86) u94 94),(R u110 Z2475 110),(R (R Z4149 u56 56) u120 120),(R (R u86 Z1126 86) u94 94)⟩⟩,⟨⟨Z387,Z1563,(R u121 Z2937 121),Z387⟩,⟨(R (R (R u14 Z674 14) u46 46) u142 142),(R Z1843 u164 164),(R (R Z3315 u120 120) u124 124),(R (R (R u14 Z674 14) u46 46) u142 142)⟩,⟨(R u86 Z901 86),Z2241,Z3959,(R u86 Z901 86)⟩,⟨(R u86 Z1209 86),(R (R Z2565 u58 58) u178 178),(R u86 Z1209 86),(R u86 Z1209 86)⟩⟩,⟨⟨(R u106 Z470 106),(R u93 Z1594 93),(R u121 Z3037 121),(R u106 Z470 106)⟩,⟨(R u71 Z746 71),(R u37 Z1915 37),Z3385,(R u71 Z746 71)⟩,⟨Z935,(R u110 (R u101 Z2311 101) 110),Z4032,Z935⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2642,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R Z1339 u89 89) u94 94) u122 122),Z2657,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u106 Z486 106),Z1608,(R Z3050 u124 124),(R u106 Z486 106)⟩,⟨(R u14 Z761 14),Z2011,Z3427,(R u14 Z761 14)⟩,⟨Z954,(R u110 Z2358 110),Z4044,Z954⟩⟩,⟨⟨Z158,(R Z1393 u89 89),Z2753,Z158⟩,⟨Z535,Z1657,Z3158,Z535⟩,⟨Z803,(R u110 (R u106 Z2150 106) 110),Z3661,Z803⟩,⟨Z1018,Z2414,(R (R Z4110 u56 56) u120 120),Z1018⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u93 (R Z1498 u89 89) 93) u94 94),(R u57 Z2919 57),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z595,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3246,Z595⟩,⟨Z880,Z2220,Z3868,Z880⟩,⟨(R u7 Z1137 7),(R u57 Z2503 57),Z4157,(R u7 Z1137 7)⟩⟩,⟨⟨(R u65 Z424 65),(R u93 Z1580 93),(R u60 (R u57 Z3000 57) 60),(R u65 Z424 65)⟩,⟨(R u7 Z714 7),Z1870,Z3321,(R u7 Z714 7)⟩,⟨Z906,(R u106 Z2253 106),Z3992,Z906⟩,⟨(R u86 Z1222 86),(R Z2593 u122 122),(R u86 Z1222 86),(R u86 Z1222 86)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1355,Z2677,(R u1 Z37 1)⟩,⟨Z503,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z3111 57),Z503⟩,⟨(R u14 Z769 14),(R (R Z2034 u39 39) u56 56),Z3488,(R u14 Z769 14)⟩,⟨Z970,(R u110 Z2369 110),Z4049,Z970⟩⟩,⟨⟨Z179,Z1425,Z2784,Z179⟩,⟨(R Z545 u67 67),(R (R Z1734 u33 33) u42 42),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R Z545 u67 67)⟩,⟨(R u1 Z821 1),(R u110 (R u106 Z2161 106) 110),Z3670,(R u1 Z821 1)⟩,⟨(R u93 (R u86 Z1051 86) 93),(R Z2432 u103 103),Z4141,(R u93 (R u86 Z1051 86) 93)⟩⟩,⟨⟨(R u7 Z341 7),(R u14 Z1516 14),(R u57 Z2925 57),(R u7 Z341 7)⟩,⟨Z599,Z1818,Z3261,Z599⟩,⟨(R Z889 u22 22),Z2228,Z3945,(R Z889 u22 22)⟩,⟨(R u71 Z1167 71),(R u121 Z2525 121),(R (R Z4163 u56 56) u120 120),(R u71 Z1167 71)⟩⟩,⟨⟨Z443,Z1584,(R u57 Z3010 57),Z443⟩,⟨(R u7 Z722 7),(R u101 Z1901 101),Z3328,(R u7 Z722 7)⟩,⟨Z910,(R u106 Z2262 106),Z3998,Z910⟩,⟨(R u57 Z1245 57),Z2613,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1364 u28 28) u155 155),Z2700,(R u1 Z44 1)⟩,⟨(R Z519 u3 3),Z1641,(R u121 Z3136 121),(R Z519 u3 3)⟩,⟨(R u14 Z773 14),Z2064,Z3609,(R u14 Z773 14)⟩,⟨(R (R Z995 u28 28) u148 148),Z2383,Z4073,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨Z187,Z1432,(R u86 Z2798 86),Z187⟩,⟨Z555,(R u106 Z1753 106),Z3231,Z555⟩,⟨(R u65 Z856 65),Z2188,Z3756,(R u65 Z856 65)⟩,⟨(R u93 Z1067 93),(R (R (R Z2459 u46 46) u64 64) u176 176),Z4146,(R u93 Z1067 93)⟩⟩,⟨⟨(R u71 Z361 71),Z1559,(R (R (R u57 Z2929 57) u58 58) u185 185),(R u71 Z361 71)⟩,⟨(R (R Z647 u69 69) u78 78),Z1831,Z3294,(R (R Z647 u69 69) u78 78)⟩,⟨(R u86 Z895 86),Z2232,Z3954,(R u86 Z895 86)⟩,⟨Z1187,Z2541,Z1187,Z1187⟩⟩,⟨⟨Z454,Z1589,(R u57 Z3014 57),Z454⟩,⟨(R u71 Z739 71),(R u37 Z1908 37),Z3380,(R u71 Z739 71)⟩,⟨Z922,(R (R Z2299 u46 46) u173 173),Z4026,Z922⟩,⟨Z1305,(R Z2619 u179 179),Z1305,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1388 u89 89),(R u101 Z2740 101),(R u65 Z69 65)⟩,⟨Z525,(R Z1653 u94 94),(R u121 Z3143 121),Z525⟩,⟨Z778,(R u121 (R u106 Z2100 106) 121),Z3641,Z778⟩,⟨Z1008,Z2392,Z4106,Z1008⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R Z1445 u124 124),Z2824,(R (R Z295 u69 69) u78 78)⟩,⟨(R (R Z572 u28 28) u140 140),Z1765,(R (R Z3235 u64 64) u191 191),(R (R Z572 u28 28) u140 140)⟩,⟨Z868,(R Z2195 u171 171),Z3824,Z868⟩,⟨(R (R u86 Z1127 86) u94 94),Z2488,Z4152,(R (R u86 Z1127 86) u94 94)⟩⟩,⟨⟨(R u1 Z389 1),Z1571,(R u121 Z2940 121),(R u1 Z389 1)⟩,⟨(R (R (R u14 Z675 14) u46 46) u142 142),(R Z1844 u164 164),(R (R Z3316 u120 120) u124 124),(R (R (R u14 Z675 14) u46 46) u142 142)⟩,⟨(R u86 Z902 86),(R u60 Z2242 60),Z3981,(R u86 Z902 86)⟩,⟨(R u86 Z1210 86),(R Z2588 u122 122),(R u86 Z1210 86),(R u86 Z1210 86)⟩⟩,⟨⟨(R u106 Z476 106),(R u93 Z1595 93),(R u121 Z3038 121),(R u106 Z476 106)⟩,⟨(R u71 Z748 71),(R u110 (R u101 Z1933 101) 110),Z3386,(R u71 Z748 71)⟩,⟨Z945,(R u101 Z2313 101),Z4033,Z945⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u60 Z2649 60),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1340 u94 94) u122 122),(R u60 Z2662 60),(R u65 Z21 65)⟩,⟨Z493,Z1609,Z3105,Z493⟩,⟨(R u14 Z762 14),Z2022,Z3430,(R u14 Z762 14)⟩,⟨Z958,(R u110 (R u106 Z2361 106) 110),Z4045,Z958⟩⟩,⟨⟨Z160,Z1421,Z2758,Z160⟩,⟨Z538,(R Z1658 u94 94),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z538⟩,⟨Z804,(R u106 Z2152 106),Z3663,Z804⟩,⟨Z1021,Z2418,Z4112,Z1021⟩⟩,⟨⟨Z334,(R u93 (R Z1499 u89 89) 93),(R u57 Z2922 57),Z334⟩,⟨Z596,Z1799,Z3253,Z596⟩,⟨Z884,Z2221,Z3940,Z884⟩,⟨(R u7 Z1139 7),(R u121 Z2516 121),(R (R Z4158 u56 56) u120 120),(R u7 Z1139 7)⟩⟩,⟨⟨(R Z436 u89 89),(R u93 Z1581 93),(R u60 (R u57 Z3001 57) 60),(R Z436 u89 89)⟩,⟨(R u7 Z716 7),(R u37 Z1876 37),Z3322,(R u7 Z716 7)⟩,⟨(R u86 Z907 86),Z2256,Z3994,(R u86 Z907 86)⟩,⟨Z1225,Z2594,Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1358,Z2689,(R u1 Z38 1)⟩,⟨Z509,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z3116 57),Z509⟩,⟨(R u14 Z770 14),Z2055,Z3489,(R u14 Z770 14)⟩,⟨Z982,(R u110 (R u106 Z2372 106) 110),Z4067,Z982⟩⟩,⟨⟨Z183,Z1426,(R u86 Z2786 86),Z183⟩,⟨Z546,(R (R Z1737 u33 33) u42 42),(R (R Z3206 u94 94) u122 122),Z546⟩,⟨(R Z833 u145 145),(R (R u106 Z2167 106) u122 122),Z3689,(R Z833 u145 145)⟩,⟨(R u93 (R u86 Z1054 86) 93),Z2435,Z4142,(R u93 (R u86 Z1054 86) 93)⟩⟩,⟨⟨(R u7 Z342 7),(R u14 Z1519 14),(R u57 Z2926 57),(R u7 Z342 7)⟩,⟨(R (R Z625 u5 5) u29 29),Z1819,Z3262,(R (R Z625 u5 5) u29 29)⟩,⟨(R u86 Z891 86),(R u60 Z2229 60),Z3948,(R u86 Z891 86)⟩,⟨(R u71 Z1171 71),(R u121 Z2529 121),(R (R Z4164 u56 56) u120 120),(R u71 Z1171 71)⟩⟩,⟨⟨(R u14 Z446 14),Z1585,(R u57 Z3011 57),(R u14 Z446 14)⟩,⟨(R u7 Z723 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3353,(R u7 Z723 7)⟩,⟨Z914,(R u106 Z2264 106),Z4017,Z914⟩,⟨(R u57 Z1250 57),(R Z2615 u179 179),(R u57 Z1250 57),(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1365 u28 28) u155 155),(R u37 Z2703 37),(R u1 Z45 1)⟩,⟨Z520,Z1642,(R u121 Z3137 121),Z520⟩,⟨(R u14 Z774 14),(R u57 Z2076 57),Z3610,(R u14 Z774 14)⟩,⟨(R (R Z996 u28 28) u148 148),Z2385,Z4074,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R Z190 u67 67),Z1434,(R u86 Z2799 86),(R Z190 u67 67)⟩,⟨(R (R Z569 u28 28) u140 140),(R u106 Z1755 106),(R (R Z3232 u64 64) u191 191),(R (R Z569 u28 28) u140 140)⟩,⟨(R Z859 u89 89),(R Z2191 u171 171),Z3816,(R Z859 u89 89)⟩,⟨(R u86 Z1108 86),(R (R Z2460 u64 64) u176 176),Z4147,(R u86 Z1108 86)⟩⟩,⟨⟨(R u71 Z365 71),Z1560,(R u121 Z2935 121),(R u71 Z365 71)⟩,⟨(R u14 Z655 14),(R Z1839 u164 164),Z3300,(R u14 Z655 14)⟩,⟨(R u86 Z897 86),(R u60 Z2233 60),(R (R Z3956 u56 56) u120 120),(R u86 Z897 86)⟩,⟨Z1199,(R (R Z2562 u58 58) u178 178),Z1199,Z1199⟩⟩,⟨⟨(R u14 Z457 14),(R u93 Z1590 93),(R u57 Z3015 57),(R u14 Z457 14)⟩,⟨(R u71 Z742 71),(R u37 Z1909 37),Z3382,(R u71 Z742 71)⟩,⟨Z926,(R u110 (R u101 Z2304 101) 110),Z4028,Z926⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2633,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1389 u89 89),(R u101 Z2742 101),(R u65 Z71 65)⟩,⟨Z526,(R Z1654 u94 94),(R u121 (R u93 Z3144 93) 121),Z526⟩,⟨Z790,(R u121 Z2106 121),Z3644,Z790⟩,⟨Z1009,Z2394,Z4107,Z1009⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u93 (R Z1494 u89 89) 93) u94 94),(R (R Z2829 u39 39) u56 56),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z577,Z1773,(R (R Z3236 u64 64) u191 191),Z577⟩,⟨Z873,Z2217,Z3825,Z873⟩,⟨(R (R u86 Z1128 86) u94 94),(R u57 Z2490 57),Z4153,(R (R u86 Z1128 86) u94 94)⟩⟩,⟨⟨(R u1 Z398 1),Z1572,(R u121 Z2942 121),(R u1 Z398 1)⟩,⟨(R (R (R u14 Z676 14) u46 46) u142 142),Z1866,Z3317,(R (R (R u14 Z676 14) u46 46) u142 142)⟩,⟨(R u86 Z903 86),(R u60 Z2243 60),Z3982,(R u86 Z903 86)⟩,⟨Z1213,(R Z2589 u122 122),Z1213,Z1213⟩⟩,⟨⟨Z480,Z1597,(R u121 Z3039 121),Z480⟩,⟨(R u71 Z749 71),(R u110 (R u101 Z1936 101) 110),Z3388,(R u71 Z749 71)⟩,⟨Z947,(R u101 Z2316 101),Z4035,Z947⟩,⟨Z1328,Z2651,Z1328,Z1328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1341,(R u60 Z2667 60),(R u65 Z31 65)⟩,⟨Z496,Z1614,(R u57 Z3106 57),Z496⟩,⟨Z765,Z2026,Z3443,Z765⟩,⟨Z961,(R u110 (R u106 Z2366 106) 110),(R (R Z4046 u56 56) u120 120),Z961⟩⟩,⟨⟨Z161,Z1422,Z2770,Z161⟩,⟨(R Z540 u67 67),Z1712,(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z540 u67 67)⟩,⟨Z811,(R u110 (R u106 Z2154 106) 110),Z3665,Z811⟩,⟨Z1022,Z2420,Z4113,Z1022⟩⟩,⟨⟨(R u7 Z339 7),(R u14 Z1512 14),(R u57 Z2923 57),(R u7 Z339 7)⟩,⟨Z597,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3259,Z597⟩,⟨(R Z885 u22 22),Z2222,Z3942,(R Z885 u22 22)⟩,⟨(R u7 Z1148 7),(R u121 Z2519 121),Z4160,(R u7 Z1148 7)⟩⟩,⟨⟨Z440,(R u93 Z1582 93),(R u60 (R u57 Z3002 57) 60),Z440⟩,⟨(R u7 Z719 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3325,(R u7 Z719 7)⟩,⟨(R u86 Z908 86),Z2258,(R (R Z3995 u56 56) u120 120),(R u86 Z908 86)⟩,⟨(R u57 Z1239 57),Z2600,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1362 u28 28) u155 155),(R (R Z2694 u120 120) u124 124),(R u1 Z40 1)⟩,⟨Z512,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z3117 57),Z512⟩,⟨(R u14 Z771 14),(R (R Z2058 u103 103) u120 120),Z3495,(R u14 Z771 14)⟩,⟨(R (R Z992 u28 28) u148 148),(R u110 (R Z2379 u78 78) 110),Z4071,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨Z184,Z1428,(R u86 Z2788 86),Z184⟩,⟨Z547,(R u106 Z1749 106),Z3211,Z547⟩,⟨(R u65 Z840 65),Z2170,Z3690,(R u65 Z840 65)⟩,⟨(R u93 (R u86 Z1058 86) 93),(R (R (R Z2456 u46 46) u64 64) u176 176),(R (R Z4143 u56 56) u120 120),(R u93 (R u86 Z1058 86) 93)⟩⟩,⟨⟨(R u7 Z343 7),Z1553,(R u57 Z2927 57),(R u7 Z343 7)⟩,⟨(R u93 Z637 93),Z1822,Z3263,(R u93 Z637 93)⟩,⟨Z892,Z2230,Z3952,Z892⟩,⟨(R u71 Z1172 71),(R u121 Z2532 121),Z4167,(R u71 Z1172 71)⟩⟩,⟨⟨(R u14 Z451 14),Z1586,(R u57 Z3012 57),(R u14 Z451 14)⟩,⟨(R u7 Z725 7),Z1905,Z3372,(R u7 Z725 7)⟩,⟨Z917,Z2267,Z4019,Z917⟩,⟨(R u57 Z1251 57),(R Z2616 u179 179),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z1366 u28 28) u155 155),(R u37 Z2706 37),(R u65 Z66 65)⟩,⟨Z522,Z1650,(R u121 (R u93 Z3138 93) 121),Z522⟩,⟨Z776,(R u121 (R u106 Z2093 106) 121),Z3613,Z776⟩,⟨Z999,Z2388,(R (R Z4075 u56 56) u120 120),Z999⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1437,Z2806,(R (R Z270 u5 5) u22 22)⟩,⟨(R (R Z570 u28 28) u140 140),(R u106 Z1758 106),(R (R Z3233 u64 64) u191 191),(R (R Z570 u28 28) u140 140)⟩,⟨Z864,(R Z2193 u171 171),Z3820,Z864⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R (R Z2461 u46 46) u64 64) u176 176),Z4148,(R (R u86 Z1124 86) u94 94)⟩⟩,⟨⟨Z386,Z1562,(R u121 Z2936 121),Z386⟩,⟨(R u14 Z664 14),(R Z1842 u164 164),Z3306,(R u14 Z664 14)⟩,⟨Z899,(R u60 Z2240 60),Z3958,Z899⟩,⟨(R (R Z1206 u22 22) u56 56),(R (R Z2563 u58 58) u178 178),(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩⟩,⟨⟨Z469,(R u93 Z1592 93),(R u121 Z3036 121),Z469⟩,⟨(R u71 Z745 71),(R u37 Z1911 37),Z3384,(R u71 Z745 71)⟩,⟨Z932,(R u110 (R u101 Z2310 101) 110),(R (R Z4030 u56 56) u120 120),Z932⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2641,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨Z141,(R Z1390 u89 89),(R u101 Z2745 101),Z141⟩,⟨Z529,(R Z1655 u94 94),(R u121 (R u93 Z3149 93) 121),Z529⟩,⟨Z794,(R u110 (R u106 Z2144 106) 110),Z3645,Z794⟩,⟨Z1015,Z2401,Z4108,Z1015⟩⟩,⟨⟨(R u71 Z320 71),(R (R u93 (R Z1495 u89 89) 93) u94 94),Z2843,(R u71 Z320 71)⟩,⟨Z579,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3240,Z579⟩,⟨Z878,Z2218,Z3854,Z878⟩,⟨(R u7 Z1132 7),(R u57 Z2493 57),(R (R Z4154 u56 56) u120 120),(R u7 Z1132 7)⟩⟩,⟨⟨(R u65 Z415 65),(R Z1574 u29 29),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R u65 Z415 65)⟩,⟨(R u7 Z710 7),Z1867,Z3318,(R u7 Z710 7)⟩,⟨Z904,(R u106 Z2250 106),Z3984,Z904⟩,⟨(R u86 Z1219 86),(R Z2591 u122 122),(R u86 Z1219 86),(R u86 Z1219 86)⟩⟩,⟨⟨(R u106 Z481 106),Z1598,(R u121 Z3040 121),(R u106 Z481 106)⟩,⟨Z758,(R u101 Z1938 101),Z3390,Z758⟩,⟨Z948,(R u101 Z2317 101),Z4038,Z948⟩,⟨(R (R (R Z1336 u89 89) u94 94) u122 122),(R u60 Z2655 60),(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R (R Z1336 u89 89) u94 94) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2467974 ok2467974)
