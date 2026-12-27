import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2425682 : Store4 := (node (node (node (node (node (lf 155653) (lf 8560118009301034123400) (lf 123709622509769) (lf 8523800679)) (node (lf 11879456905) (lf 12416606359) (lf 1826911) (lf 3350935)) (node (lf 88520954929289) (lf 1026937276964839556) (lf 130307497435301) (lf 138548666662936)) (node (lf 11208532131) (lf 6107603027) (lf 7315693645) (lf 11208532131))) (node (node (lf 10000375941) (lf 130304007577765) (lf 14967087323) (lf 16980599019)) (node (lf 1677893651) (lf 12416524441) (lf 1008928926708973726) (lf 3326247)) (node (lf 51131384602653) (lf 3837319124235667931144) (lf 9076870068535266394310) (lf 123156577386536)) (node (lf 3020201989) (lf 396363501956268052) (lf 1135037413930598604) (lf 3020201989))) (node (node (lf 110511187370117) (lf 11745452199) (lf 68725987057749) (lf 140754468946156)) (node (lf 117108257235091) (lf 17248542897) (lf 141302345474257) (lf 3227975)) (node (lf 4228112407) (lf 15705260236) (lf 7047258185) (lf 1867876)) (node (lf 56628003282983) (lf 4353854988144777773078) (lf 7449976913) (lf 56628003282983))) (node (node (lf 918828891648401540) (lf 97318390276241) (lf 139103053766813) (lf 9445881521099197104318)) (node (lf 10268893331) (lf 55530236715013) (lf 15772459235) (lf 3318163)) (node (lf 53328528744465) (lf 15906480269) (lf 4501501009324950700074) (lf 139652204838996)) (node (lf 468400752277372936) (lf 5973401673) (lf 549504032302579762) (lf 468400752277372936)))) (node (node (node (lf 1335443) (lf 95669055742114) (lf 123709622493337) (lf 17114783959)) (node (lf 7674638256168252833928) (lf 12819161239) (lf 53332690001951) (lf 3244303)) (node (lf 7969822186296669536392) (lf 179227241021511) (lf 1044961022799544484) (lf 116558702215196)) (node (lf 8338730055520019054755) (lf 12470404365078758055954) (lf 7315497005) (lf 8338730055520019054755))) (node (node (lf 13221666949) (lf 1062944631225090188) (lf 14967070931) (lf 2072701)) (node (lf 5704425491) (lf 68723570745373) (lf 53332690051153) (lf 3309885)) (node (lf 88521223348365) (lf 119310502125705) (lf 1908841) (lf 1409068)) (node (lf 125905424130211) (lf 121510330785989) (lf 8523735147) (lf 125905424130211))) (node (node (lf 110512261177481) (lf 1450033) (lf 68725987057693) (lf 2089087)) (node (lf 117108257235077) (lf 17248428193) (lf 9445746397716005191840) (lf 3244363)) (node (lf 12819112095) (lf 7315529805) (lf 860201) (lf 116561655005256)) (node (lf 127004935774371) (lf 9076798002144061571270) (lf 60480119504944) (lf 127004935774371))) (node (node (lf 1433759) (lf 1466419) (lf 139103322218701) (lf 17249067233)) (node (lf 14429659287) (lf 11953940561512800755716) (lf 15772442787) (lf 3285391)) (node (lf 15100813471) (lf 53331750363153) (lf 15906726059) (lf 138552827412566)) (node (lf 128104447402149) (lf 6510288981) (lf 2023603) (lf 128104447402149)))) (node (node (node (lf 2483101701) (lf 1417261) (lf 1008925627905638552) (lf 2023639)) (node (lf 10403094675) (lf 1107989974287270054) (lf 12913288357932669026334) (lf 3211543)) (node (lf 1270064574955216914) (lf 15436677319) (lf 61029808365639) (lf 126454307012636)) (node (lf 3020202019) (lf 14698602707) (lf 110016824868412175078228012) (lf 3020202019))) (node (node (lf 40133852209157) (lf 4228259887) (lf 16846119067) (lf 68727664902236)) (node (lf 1677893637) (lf 1564847) (lf 436900847076180000) (lf 3277119)) (node (lf 990879889489084564) (lf 7969930299079227113608) (lf 860263) (lf 125355869110316)) (node (lf 125905424130181) (lf 990910679573217476) (lf 13503584176538450182190) (lf 125905424130181))) (node (node (lf 900812294115631236) (lf 3288703017) (lf 105180088500219139439820828) (lf 572024230804963390)) (node (lf 954846693886673028) (lf 140750240481440) (lf 1859683) (lf 3178833)) (node (lf 12819095703) (lf 14027432133) (lf 128108608659625) (lf 126457259802696)) (node (lf 11745419427) (lf 9076798002144061472918) (lf 974931) (lf 11745419427))) (node (node (lf 5435957257) (lf 1466515) (lf 121510330736797) (lf 3187075)) (node (lf 963857191877664914) (lf 112713432342661) (lf 486445941139456068) (lf 3219847)) (node (lf 15100813469) (lf 123709085556937) (lf 1941613) (lf 138553498501216)) (node (lf 97318121808009) (lf 5973385241) (lf 1859795) (lf 97318121808009)))) (node (node (node (lf 9463472261) (lf 59927477723173) (lf 1794139) (lf 8389615707)) (node (lf 14161207443) (lf 1107989973884518550) (lf 140202833862871) (lf 3178785)) (node (lf 1286173) (lf 40136939708425) (lf 4353927054535982366758) (lf 1376296)) (node (lf 55528357437477) (lf 1744981) (lf 139104127590605) (lf 55528357437477))) (node (node (lf 9740205143287027277828) (lf 7449468967) (lf 53332555816989) (lf 141304224768237)) (node (lf 5704491029) (lf 17114325151) (lf 141302345490653) (lf 3227973)) (node (lf 1302559) (lf 181426532859980) (lf 7047274537) (lf 1638472)) (node (lf 1026915284114751620) (lf 990910679573102740) (lf 139654017663206) (lf 1026915284114751620))) (node (node (lf 95118293082253) (lf 97318524526761) (lf 139103322218715) (lf 140204578693311)) (node (lf 17044108140563) (lf 46734412161093) (lf 7181492323) (lf 3342675)) (node (lf 53328528793629) (lf 15906480325) (lf 128108541313192) (lf 123159530176596)) (node (lf 1384489) (lf 5973401685) (lf 1007667) (lf 1384489))) (node (node (lf 2951695242168969035784) (lf 4026941476) (lf 8265136760400524181660) (lf 3260675)) (node (lf 396330512580509704) (lf 125908377247941) (lf 130307766132963) (lf 109961363914776)) (node (lf 15100813457) (lf 114912656949392) (lf 68726792478821) (lf 139653278580836)) (node (lf 6789194545579406164104) (lf 5973286937) (lf 2023543) (lf 6789194545579406164104))))) (node (node (node (node (lf 141839281831940) (lf 8560118009301034107016) (lf 123709622509721) (lf 8523800663)) (node (lf 14026940553) (lf 12819259559) (lf 53332690034775) (lf 3326217)) (node (lf 119307817394327) (lf 1630279) (lf 1062977070778040516) (lf 92369446043676)) (node (lf 11476967587) (lf 5704933395) (lf 7315693613) (lf 11476967587))) (node (node (lf 11074117765) (lf 792728653582860428) (lf 14832853203) (lf 16980599003)) (node (lf 46730922074131) (lf 4094009373) (lf 1144037465621479582) (lf 3178801)) (node (lf 51131384569877) (lf 3837319128084159971336) (lf 9076870068535266394278) (lf 125355600674856)) (node (lf 6778363941) (lf 414379549934518292) (lf 1067481769849749676) (lf 6778363941))) (node (node (lf 110512261111941) (lf 16040452267) (lf 53332555767837) (lf 140754468946140)) (node (lf 117108525670547) (lf 17248542881) (lf 141302345441489) (lf 3342663)) (node (lf 6375596055) (lf 1679437) (lf 7047258153) (lf 1884262)) (node (lf 1324083581899038754) (lf 4353827965996922093590) (lf 7449976881) (lf 1324083581899038754))) (node (node (lf 148437157003280) (lf 11879686289) (lf 123709890928845) (lf 9445881518900173848766)) (node (lf 118207768879251) (lf 55531042086981) (lf 15369789603) (lf 3228003)) (node (lf 10625473221738958618640) (lf 1712209) (lf 16040960235) (lf 123159664394326)) (node (lf 468400752277356552) (lf 48934106505241) (lf 2056439) (lf 468400752277356552)))) (node (node (node (lf 10872832132) (lf 128654538801323) (lf 119311307448473) (lf 2089207)) (node (lf 1812111379) (lf 16577454247) (lf 69825498701855) (lf 3260687)) (node (lf 7969822190145161576584) (lf 179227241136199) (lf 1062975421309026468) (lf 117658213859356)) (node (lf 1351717) (lf 14430150867) (lf 68726792429645) (lf 1351717))) (node (node (lf 13221798021) (lf 1062946280693858444) (lf 16846151899) (lf 68727732019261)) (node (lf 15944596496389) (lf 1423205656064000028) (lf 53332690051105) (lf 3326269)) (node (lf 121506840682637) (lf 114912455598217) (lf 7047274597) (lf 109962706092076)) (node (lf 125905692565667) (lf 121510330785941) (lf 8523735143) (lf 125905692565667))) (node (node (lf 110512261243017) (lf 26941189365801) (lf 68725718556749) (lf 69826438225983)) (node (lf 117108525670533) (lf 104465954111648) (lf 9445746397716005126304) (lf 3260747)) (node (lf 14966595743) (lf 6241755205) (lf 7047028777) (lf 117661166649416)) (node (lf 11745435815) (lf 8191327264458147414166) (lf 59380607877168) (lf 11745435815))) (node (node (lf 11678236816) (lf 417827) (lf 123709890863261) (lf 17249050849)) (node (lf 10671546515) (lf 11953940565911115702276) (lf 1876069) (lf 3342703)) (node (lf 88521223381137) (lf 5436416017) (lf 16846282987) (lf 139652339056726)) (node (lf 97318121824393) (lf 53332287332377) (lf 2056419) (lf 97318121824393)))) (node (node (node (lf 4630585349) (lf 33538393350181) (lf 977398781112287384) (lf 2056315)) (node (lf 12013707411) (lf 1107989974287270038) (lf 123710025195735) (lf 3277079)) (node (lf 87421711769747) (lf 15436792007) (lf 4353927054535982596166) (lf 138548935098396)) (node (lf 6778298403) (lf 14430134419) (lf 139104127639781) (lf 6778298403))) (node (node (lf 22541666230281) (lf 7449485359) (lf 1810525) (lf 68727664902204)) (node (lf 46730922074117) (lf 1564831) (lf 436900846807679008) (lf 3350935)) (node (lf 990879889489084556) (lf 8560226109437932765320) (lf 7047274569) (lf 126455380754476)) (node (lf 125905692565637) (lf 990910679573217428) (lf 140203773485287) (lf 125905692565637))) (node (node (lf 1155085) (lf 3288702993) (lf 105181121531399715726917660) (lf 572024230268092478)) (node (lf 954848892909928580) (lf 1153025970560958624) (lf 6913040483) (lf 3244369)) (node (lf 14966579351) (lf 14832771277) (lf 128108608430249) (lf 138551887888456)) (node (lf 15503515811) (lf 9076798001593970114710) (lf 974899) (lf 15503515811))) (node (node (lf 3288604689) (lf 4094058533) (lf 139103053717661) (lf 3195139)) (node (lf 1253401) (lf 125908377215173) (lf 486445941139456036) (lf 85772107743256)) (node (lf 10805780625) (lf 123709085556881) (lf 7315742821) (lf 139653010145376)) (node (lf 128104984289445) (lf 6510288969) (lf 1859763) (lf 128104984289445)))) (node (node (node (lf 10000343173) (lf 3984766962290204639244) (lf 6376104027) (lf 8523833451)) (node (lf 14161240211) (lf 1515689) (lf 140202833862815) (lf 3211559)) (node (lf 18143888236565) (lf 44535120453641) (lf 131407277777063) (lf 109962437656616)) (node (lf 2751766533) (lf 51132995510293) (lf 139104127590573) (lf 2751766533))) (node (node (lf 84122371432581) (lf 7449600047) (lf 68725718605909) (lf 141304224768221)) (node (lf 5704425477) (lf 17114325167) (lf 123710025212065) (lf 3293509)) (node (lf 2214846487) (lf 1794253) (lf 860261) (lf 1736788)) (node (lf 1026915284316102788) (lf 1761367) (lf 131407344877742) (lf 1026915284316102788))) (node (node (lf 112710479126669) (lf 11879702701) (lf 123709890977949) (lf 9445881521099734106334)) (node (lf 47830433718291) (lf 55530505183301) (lf 6913024035) (lf 3277149)) (node (lf 53328528793625) (lf 13758931085) (lf 128108407095464) (lf 125358553464916)) (node (lf 26940786663433) (lf 53332287348809) (lf 811091) (lf 26940786663433))) (node (node (lf 10805715085) (lf 4026941460) (lf 9298167940976811344028) (lf 3285391)) (node (lf 396334361072549896) (lf 125908377182341) (lf 128108474425541) (lf 116558433779736)) (node (lf 1335331) (lf 123159329734800) (lf 59930565189677) (lf 138553901154406)) (node (lf 8560118009301034123428) (lf 123709622509781) (lf 1040503) (lf 8560118009301034123428))))) (node (node (node (node (lf 1204357) (lf 96218878664867) (lf 119311441666201) (lf 7986798679)) (node (lf 11879587985) (lf 12819259543) (lf 69825498701915) (lf 3162383)) (node (lf 6789122479188201341064) (lf 56630687899719) (lf 1062977070778040484) (lf 1277980)) (node (lf 12013838499) (lf 6107619411) (lf 8389501005) (lf 12013838499))) (node (node (lf 13221601413) (lf 1062946280693907620) (lf 16846135515) (lf 17114816747)) (node (lf 1946329107) (lf 8389107757) (lf 1144036915530088606) (lf 3244349)) (node (lf 3394471143134332141588) (lf 3837319128084159954952) (lf 9076843046387410583718) (lf 126455112319016)) (node (lf 6778298373) (lf 121510599237843) (lf 1135037413930401964) (lf 6778298373))) (node (node (lf 92919001391241) (lf 16040452263) (lf 68725987057741) (lf 139105000063196)) (node (lf 86321931657349) (lf 17248493745) (lf 9445746397716005191888) (lf 3162443)) (node (lf 6375858207) (lf 5436448837) (lf 57731139051561) (lf 2064508)) (node (lf 1324114368627269666) (lf 4353854988144777674774) (lf 60480388137040) (lf 1324114368627269666))) (node (node (lf 1302673) (lf 11879653521) (lf 139103322218709) (lf 9408965512754617893054)) (node (lf 10671562903) (lf 55531042021381) (lf 15772475619) (lf 3309933)) (node (lf 10805829789) (lf 6510223437) (lf 15906726115) (lf 125358687682646)) (node (lf 97318121824421) (lf 5973401625) (lf 2023651) (lf 97318121824421)))) (node (node (node (lf 1089541) (lf 128654404575394) (lf 123709622395033) (lf 16577781975)) (node (lf 5570224147) (lf 16577257623) (lf 69825364418591) (lf 3326223)) (node (lf 7969822190145161560200) (lf 127008023060679) (lf 1062977070777794724) (lf 123155772080156)) (node (lf 2751766563) (lf 14698586323) (lf 68726792429613) (lf 2751766563))) (node (node (lf 1122313) (lf 1433647) (lf 14967070875) (lf 68727731888189)) (node (lf 1946361877) (lf 1564735) (lf 53332555735073) (lf 3211583)) (node (lf 121506572181645) (lf 128107668971721) (lf 7047274597) (lf 116559775957036)) (node (lf 95119098552453) (lf 119311307415701) (lf 7449927727) (lf 95119098552453))) (node (node (lf 756688309946753156) (lf 3288719405) (lf 68725718556701) (lf 572024230805094494)) (node (lf 702645114753925252) (lf 140750240546992) (lf 9445746397715736690848) (lf 3293515)) (node (lf 10671579287) (lf 7315497029) (lf 7047028777) (lf 123158724870216)) (node (lf 127005338443943) (lf 9076798002144061571222) (lf 1007735) (lf 127005338443943))) (node (node (lf 2214731785) (lf 417811) (lf 139103322218653) (lf 141304291885280)) (node (lf 14429642899) (lf 117111747322053) (lf 55531981545509) (lf 3252619)) (node (lf 10805813401) (lf 6510223377) (lf 16846250155) (lf 125359358771296)) (node (lf 128104984289447) (lf 5973385289) (lf 2056403) (lf 128104984289447)))) (node (node (node (lf 4630683653) (lf 59926672416805) (lf 1008925627905540248) (lf 8523849851)) (node (lf 14161191059) (lf 1107986675349635222) (lf 140202833862875) (lf 3195163)) (node (lf 120407060603027) (lf 1646665) (lf 4353927054535982596134) (lf 139648446742556)) (node (lf 3020234789) (lf 14698569875) (lf 130307900350637) (lf 3020234789))) (node (node (lf 40134926016521) (lf 4228243499) (lf 53332555817045) (lf 68727664771132)) (node (lf 5704458261) (lf 2089151) (lf 436899747296051232) (lf 3178821)) (node (lf 990878240020267148) (lf 8560262138234951729288) (lf 7047274537) (lf 138550008840236)) (node (lf 774711505958748292) (lf 972894631594852500) (lf 140203773485231) (lf 774711505958748292))) (node (node (lf 42334217805837) (lf 3288670225) (lf 105181121517887267174711324) (lf 572022031244836926)) (node (lf 954848893111279748) (lf 140749837828256) (lf 7181475939) (lf 3342673)) (node (lf 8191210140627843104918) (lf 15906513101) (lf 128108474212521) (lf 139651399532616)) (node (lf 15503581351) (lf 1777753) (lf 1007715) (lf 15503581351))) (node (node (lf 5436088337) (lf 4094058517) (lf 139103053652125) (lf 3227907)) (node (lf 18143619768341) (lf 117111478853765) (lf 468429893160960036) (lf 92369177608216)) (node (lf 123705863905425) (lf 123709085524113) (lf 8389501035) (lf 126459138850916)) (node (lf 128105521160357) (lf 53332287234073) (lf 1728691) (lf 128105521160357)))) (node (node (node (lf 11074084997) (lf 95119232770189) (lf 6376087579) (lf 8523833435)) (node (lf 7748434236364146507923) (lf 1515673) (lf 140202699612375) (lf 3227943)) (node (lf 33537051025429) (lf 44535120437257) (lf 128108608413863) (lf 116559507521576)) (node (lf 6778331173) (lf 414379549934633028) (lf 130307497500845) (lf 6778331173))) (node (node (lf 92918464454789) (lf 12819243183) (lf 68725718605853) (lf 141304224653533)) (node (lf 83418980732527781374738436) (lf 17114325151) (lf 123709890961617) (lf 3342661)) (node (lf 4228128799) (lf 1925325) (lf 7047258185) (lf 1753174)) (node (lf 1368103) (lf 47834326425623) (lf 139654017663150) (lf 1368103))) (node (node (lf 95118293049477) (lf 11879702697) (lf 139103053766869) (lf 9445881521099734106302)) (node (lf 47830836387863) (lf 55531042054213) (lf 13060772241828668530722) (lf 3211615)) (node (lf 53328528777241) (lf 15906611405) (lf 1925227) (lf 126458065109076)) (node (lf 468400752277372964) (lf 6510288983) (lf 811059) (lf 468400752277372964))) (node (node (lf 11879456909) (lf 3355738132) (lf 9298154428528259072156) (lf 3293443)) (node (lf 396334361072533512) (lf 954875284611965060) (lf 130307766132933) (lf 117657945423896)) (node (lf 2617548835) (lf 1728595) (lf 68726792478765) (lf 139653412798566)) (node (lf 8560081976655523119240) (lf 119311441764553) (lf 974951) (lf 8560081976655523119240))))) (node (node (node (node (lf 1335429) (lf 129204227498147) (lf 123709622493385) (lf 17114783975)) (node (lf 14027202705) (lf 12013854871) (lf 69825498701911) (lf 3211535)) (node (lf 7969822190145161576596) (lf 179226167279687) (lf 8707908163813707907236) (lf 109961632350236)) (node (lf 11476983971) (lf 5839151123) (lf 8389500973) (lf 11476983971))) (node (node (lf 11074183301) (lf 1062946280693907596) (lf 14832853147) (lf 17114816731)) (node (lf 46731190509587) (lf 8389107741) (lf 1843297) (lf 3277117)) (node (lf 121506572230805) (lf 128107668906183) (lf 9076870067985174806694) (lf 138549740404776)) (node (lf 95119098552483) (lf 119311307530437) (lf 1957999) (lf 95119098552483))) (node (node (lf 110511187435657) (lf 8781505959783715651750) (lf 53332555702301) (lf 140754468831452)) (node (lf 117108525703317) (lf 17248493729) (lf 8302034753247350751392) (lf 3195211)) (node (lf 10805829783) (lf 6241787981) (lf 860233) (lf 2080894)) (node (lf 11342766243) (lf 122610110881943) (lf 60480388137008) (lf 11342766243))) (node (node (lf 1433745) (lf 797232803100295312) (lf 123709890928797) (lf 17249067261)) (node (lf 118208171548823) (lf 11953868503918762827780) (lf 15504007331) (lf 3211631)) (node (lf 10805829785) (lf 6510223433) (lf 16846266603) (lf 126458199326806)) (node (lf 92919941079177) (lf 53332287332425) (lf 2023635) (lf 92919941079177)))) (node (node (node (lf 1409359877) (lf 128654538793122) (lf 1008925627905638600) (lf 2023655)) (node (lf 10134659219) (lf 855785096216887446) (lf 12913153249393756520478) (lf 3178773)) (node (lf 1270031589472165906) (lf 14362935495) (lf 1892455) (lf 125354795368476)) (node (lf 55528088969251) (lf 14295916691) (lf 68726792233005) (lf 55528088969251))) (node (node (lf 22541666164741) (lf 3288719399) (lf 14698569883) (lf 68726792364093)) (node (lf 46731190542357) (lf 174826577051678) (lf 436900847076180048) (lf 3244351)) (node (lf 720662262378037388) (lf 8560262142083443769540) (lf 57731273498697) (lf 117659287601196)) (node (lf 125905692598437) (lf 121510330671253) (lf 8523735087) (lf 125905692598437))) (node (node (lf 900803498022609028) (lf 3288719401) (lf 68725718491165) (lf 572024230805094462)) (node (lf 954848893111279762) (lf 140750240546976) (lf 9445746396616225063072) (lf 3342667)) (node (lf 14966579355) (lf 7315628109) (lf 128108608659657) (lf 125357748158536)) (node (lf 15503532199) (lf 9076770979996205891734) (lf 974947) (lf 15503532199))) (node (node (lf 3288473609) (lf 1466531) (lf 139103053717709) (lf 3162371)) (node (lf 14429708439) (lf 125907840344261) (lf 59930162274341) (lf 3187075)) (node (lf 10805813393) (lf 12396644407632368042000) (lf 9224444023324234498218) (lf 126458870415456)) (node (lf 128104447402121) (lf 48933972287513) (lf 2056371) (lf 128104447402121)))) (node (node (node (lf 4630814725) (lf 59927477755949) (lf 1008925627771322520) (lf 8389615723)) (node (lf 10403111059) (lf 1107989974287171734) (lf 123710025195679) (lf 3244315)) (node (lf 119857371898002) (lf 44535120453701) (lf 4353900032388126785574) (lf 94569274638376)) (node (lf 24741763391493) (lf 981902380739747986) (lf 139104127639725) (lf 24741763391493))) (node (node (lf 40134926082057) (lf 4228243495) (lf 68725987057755) (lf 68726725247036)) (node (lf 1946329093) (lf 17114325167) (lf 123710025212113) (lf 3195205)) (node (lf 990879889489035404) (lf 8560262142083443753096) (lf 7047274569) (lf 139649520484396)) (node (lf 1026915284316102818) (lf 990909030104334484) (lf 140203773452463) (lf 1026915284316102818))) (node (node (lf 95117487743109) (lf 11215841098488869093392) (lf 123709890978005) (lf 141304358985951)) (node (lf 1237015) (lf 1613893) (lf 6778806307) (lf 3277139)) (node (lf 1318945) (lf 14832738501) (lf 128108541542600) (lf 117661971955796)) (node (lf 1035923583082487970) (lf 53332287348821) (lf 1007699) (lf 1035923583082487970))) (node (node (lf 5436219409) (lf 4093943829) (lf 9298167940976811344076) (lf 3252619)) (node (lf 396334361072549908) (lf 125907571875973) (lf 486445941139210276) (lf 1245208)) (node (lf 15100813465) (lf 123159329734856) (lf 7315742765) (lf 138553766936676)) (node (lf 128104447385737) (lf 6510288921) (lf 1126035161941164210) (lf 128104447385737)))) (node (node (node (lf 13221568645) (lf 130303739125901) (lf 4501428942933745877018) (lf 17114833147)) (node (lf 1220629) (lf 12416524441) (lf 140202699579551) (lf 3309863)) (node (lf 33537319477269) (lf 3837319128084159971396) (lf 131407143297191) (lf 117659019165736)) (node (lf 55528088969221) (lf 414379549934632980) (lf 139104127393965) (lf 55528088969221))) (node (node (lf 92919001325701) (lf 16040468655) (lf 53332555767885) (lf 1153060609606910172)) (node (lf 86321931657363) (lf 17248542905) (lf 141302345474265) (lf 3211591)) (node (lf 6375612447) (lf 1925339) (lf 7047258153) (lf 1835104)) (node (lf 56627600613411) (lf 4353854988144777773126) (lf 139654017630382) (lf 56627600613411))) (node (node (lf 112711552966797) (lf 11879686313) (lf 121510733455517) (lf 9445881521099733975230)) (node (lf 1252047977422446610) (lf 46734143692805) (lf 15504023779) (lf 3277151)) (node (lf 53328528777233) (lf 14832738445) (lf 7315742819) (lf 138552693194836)) (node (lf 468396903785332744) (lf 53332287348761) (lf 679987) (lf 468396903785332744))) (node (node (lf 10805715081) (lf 4026826772) (lf 9298167940976408625308) (lf 3326211)) (node (lf 88520954929301) (lf 1026932878649892996) (lf 130307766132901) (lf 123155503644696)) (node (lf 3615787041520735256611) (lf 5839167571) (lf 8389501029) (lf 139654889193596)) (node (lf 8560118005452542083208) (lf 119311441764505) (lf 974935) (lf 8560118005452542083208))))))
set_option maxRecDepth 524288 in
private def p2425682 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c479447788ee23ca490c0b51161247e1538704923b0a9c48dc0b911ad2466458839f0336063448bc38307021e4248ac481095d244e271850a862f12bc18b83be9223137c30685268d330fb41f4874c82c7018c0b186850dde1a62487c615121b22c41cf83a30c62005c0c68383070216143c843d18b561d0a1e5c3630b4e17221afc3cb0bce0f4202bc40d11ee0dd4023808906be016402b8421099a0afc3df810d011e034a23dc0b5073d11de314839908f6019c0b7826300b204b4097842708ee0cf41ae879a9217153c2814845908a018a345c6e90d1504b6219809f025a22c41cf818b0bae08ac2b8863092130fa41f886fe8e630674398490786ba11da482c3e907b21d8a23ec73f0e8e121c39e435f81120d7c02c847c8f571eac3824903857201ac12d82d092030c341e448ff816a0e8a283c1af09be141a47ec0e9079923ee149829101ca1ff247cc1cb052123de0b6817708f523d6211842107911df62fd877c91e70acc158806a91e3068c0ca872291df23bc2a685370e4923be38d85390ea11f6e13287da91db182c330865f0bde15ac14881cf0b7523ae074810a91d310cc4734663808a0222330c6630bc61982473c2a511c911fe1b385ca88f711fc19d847a8d1f010c34748e58b0e18da471c5d304f5238630a863491bf035c24083cc91bb0dfc43348db87da21ea46cc0490401235e40c827a91ab1854328416b80b205ac09b466f8dde19bc00146b98dda1ae2469c19d09e5234631b863104ee215a467c60709ce17da3f1c29b0fc5233605c88cb915e09ea464c4490c69231e05680fc8d9f1b3c19c48c5833a14fc0f148c3837a0a62460c5710c8922fe2f383b0917b0e2c1fe83b2917717d41da48b9816a03f245bc5e3052122d6220839e915700b445548b38bae0e7a443c2dd110d22c613e88af8bbe0e7a456c48107a522ae0de81e09153071c3dd46a384c6096c035425784ae1a8c03148a782ba12d243ac3f510e9229633587728d0f1a1c03148a3860a22862698512913f0674056827c913b17b426783510761226e0a781168da3018c36886ef0d0922660e7829090fb14b443e489788860e7a44ac35506a6191a449c37f073d22461ad850a911f02bc43a488d86ce12d2445c0ed052922263648338910f134c278488581d20f3a441c2dd0a7a13da440c02d03c5216e04b885a90ff02e4221887890fb134c2c184f290f713d42ed83a090f30f9c16e83a290ef03a4149487582ba21ba439c2d7074521c61f7886f806e03f2436c61f0e8d21ae0b681368efb17f43be4869831609f2433c0b50741219605a827c90c70924165486186c204da42fc10103f120b640086210bda20b242ec1c705211b2e17c850a832f065c0f1467b8db6090619c867b0d95061e1208187041d216e0a6811690b300dc1fc80f890af175427948558b920c7c2d383030a4d214e41d81b103fe14142848359003e0bf2428c54b06ce0c8a427c0e90529213626f860d061a153c292484b8c061854402483f88ba20fa0ddc0b504fd06de0db80070375212615282788ad30d742b48340908f05cc13282a105a5211634586e90d61210e2bf86328d1f06c40ff40bd800602f433786ef0d1d210617c83b0907f0e341db483d89be0bcc2a78508907706c417d8508907303940354837831609e241ac4e10a0520ce06483b49063010417a8334905b1e54416482f856a1972416c2ed07611b16042823f00d519c633886c5067120ae074830d079d20a62d584870ca5209e26984f2904b1bc4339482386da172a410c3130aa60c3a40fc6150c6520761bf83c09037177c1d0465589a6180428a46538caa1734329480b84be202a3f6c1770fd920662ec8634902f0bcc28148158b561712409c5eb0c891ede33387b68d8f1b1c19c48118936197a407c60b0525203624c86090cbd1ebe13787ae9017069c0fc480988820e8a403c47307160eca402c4870ca1200e1b884ce90031884311834085730adc15c806a8fff08040c082028ffb072c03547fb89be140a3fcc59b0a091fde1ac83570c7d1fd60e781fe8fe7187c31f47f1861a18341e747ef8c2a163431947ed8cd60b523f5c2f30a111fa60e3826f05291f9e15a860b0cb91f9616a82cb056a19b23f1c1cb0fbf1f7c15887e18bd20a5a11ec1c704de0a3a0a4c23d029201aa3efc2b1051d1f7612e81cb04011f6e12e806a8fb3160c2e547d789a614b427a47d5871a0eca3e9c6410c8e18843ca47d18be2138c3e183b48f9f0c3429246958de21a523e6c5830f9714ec27b47c98b3619020fec1af0aaa07f23e3c40b018204223e2c44307d20e8a3e1c0c100151f061bf83d907411efe206817702151ef603183390d0e1bc436347bb85220a540a880f0874f17c41d385088f7311cc32147b78c3e19023dac38b079d1ece2d585c68f63121c25847af84e2002a3d6c4730c891eae235845b06811ea61f2874a8f4f0e2c1e447a58ae218ca3d1c0c1071e0eca3d0c16700d51a36361868180c61a04346479f82d205e4035479d833a09e23cdc22b044e060c10747998006018c33986f10d0d1e5e00186778cee19d23cac45d0f2711bc1a0479180060ce433a878f8dda1b223c6c4650c7d1a8e34286ef0d451e2e312862706811e260b882d08f0f0d9422384b48f0b0f741fb86fc8f070f541ee83f30e961d5c3c0c2f30761) (ReplayFast.packedGroup 6 0x8dc2e3873903ba15c40c5819d0c8a1d042f586210c46142c177834092770fc44bb894510891b6e1f885fb12ba25142a4897b0b5216bc36d848b02b61944259896f127603dc07e85d50bae1704367888901b200bc1d0867f0d720ba40c7c18f09e525ee32785c70c26230236dc6db0ae219144bcc6130c42188c3278651068216a41a1894692ef056c4bac14101ed25260af84b48db7172c4a4836d0d0d114e36d8452914b00dc0ef46a98cce22921a3c347068a0e8a001c0030d5125ce1a683a292e3093c01b836703c208e42e4496f86ca10fc25746db873e0d2c1d0445384821b6c229496d8d3607124b5c2ad126125a62cd864492cf0e0421a8485083d25961bf83830d231a4406f4963827a04fc3284079806609541b680789293172c2e383651291204e409850a92c316ac300864c92bf15cc26a84f292bb0e0421a839e857f0a5415f829892b716a42b985c692170bbc485495989e6077426881bd0a45255e31085930c89255616a82cf05661a8a3d9c6470c8615c43d9886c92a706f406b82988e6306543984951833213ca44bc3eb015e225a4a7c5210a4a09142de494d85ae13d211fc23f0b75252e2d385c6929316a435b48058c062012498c60112610c2633e86c10611251e242848b0f792516019816101f9250e01b854b03c5250612881e2927f0e0c1cf48838b06220a49ec3650f7924ee1f580370a960d9c4388325073612d2428c03710a124e601b83f510a124de32186470c42188c36fc59f0681123e36f848e866f0d8c19b49358d1a0c2a499c57109e52496284850506b20bf248dc06504cd246630385b30a411c863b685430e4124362f683b2920b097c37fc2a105950f963c2876307ca1bfa3d4c9050f521be2482c3e107f21bf2446c6f10dfe0fe43a646f187ee0fcc37c46ef86be0f3430683108ddb13842fb46e984d609b43cb46e186ba0d641db40898efa074c005403d807a022236cc485090e1b3c12086850cfe135c2f046d78c6e18cc21e844f0c2e2222366c5f5076d1b1e381819d0e1d1ace1f9888c8cff1acc33f46ab8d661aaa350c6b30d411a0e359868286731b8419c40038dc2000a35dc6e10d7519e637486788d831bb436046b78de21b1a339c6f10ce51a2637886b680c71bbc03143898db20e22342c6d707110ce6366833880c71a14031467d8d12018a001c67d000519e633c80028cff19fc001431787b60c5a47dc29f11f5223e1f3888e91270f64449478387d21e0a45cc3f111712276231889c8a0f15442834831881620c2412c52d104d1f7614d87dc87970ae41e544dd8a92246413d86150c5e13742e343cb8cd2126c33083cb09951b8e1b185c881a3034437147e58b56134c28a478f916618d2371c91f12361c1234ec2a7089a23822d0c60d061a148226ec5a90b5613743c785a08d171a2c031469180062094348416b88822492096c5750d9103460b589350732015c0b580d10fca0b44334812d0ceb17ec3a3412d8732015c0b580d105960a6c3f282d10cd21d1c30a86f70e3202d42a486750d3a15d409686c98c5e168413d827f0d9209b4135819b0f2d1a7632785c7049e241233ac0b50c2a16a42d785ab0cea1bb4364890d0b4310ec2d04675816a19d434e84dd0bbe09b4135886700060714017801703bd1376371867504fa066c0c6819d000613741c185e0920b19342e3814504aa211642282ae81a30ac415988f300b204cc09b809101a2045c0038027067e24ca3f2c16b120a1f9439f89278882249a3f2c62905361f92339c673000524d61f886f69267083c111492f807a07e22d0c44b067105ae02b8629053a0b2c15682b505620acc479805902d604cc05f80c5022e0cec19f8431085e1e6c00587af0b42138c497877d0e8e1d0c30a89318b56193a497c60f0bed24b6103822492571104318466d894e19b20a4c3e91161021604281489247138c0c449218bba13ca48dc44d12352476226891c921f13cc476c5dd04f923a6153827a8d2f081c0c44677800619dc34b405791d2015c3944811854e10cc46b44bf89020f2202bc43300ae12fa3d5c61101de0a4a3c5c5ef0cbd109621284210cbd1e2615386348ad30fc449044bf923e246c38244b991da197c0e5812b8bde0a4202bc12b00ae097c12d82630f1212e414e86f7016a0fc4162846b023201ac2b4860b0f16204225cc17100ae097c12d82630f1204641678669097e12e403587ab01ca055409381068f130acc035405782e2015c3c482cb0cd20a6c14e890e9233248c47b490f82321eae37b83f1016a15a621987470e321eac2ae890e825b161448c405788b610cc479805900ae1bdc1f880b51162062c11585690445015e479805902e2116c1cc8629053a015c16a8739097e0fb4096812f10b6041a47bc6150c6104ae095826304b6097c3148399086601ac47981651256242414e88f70cda0b3a495c165073218a449682cf0cda24ac47bc60b01ca0a5c14985ef0bea09bc3d781d700ba03140828107025e01040a7840f0cca147c1e94477856a0a5a095c629073210cc4828477125a0b2c16688f7025605bc0b2866d00d624ac30581cb052217bc3d781ad0456088c2b4824308421992496c29b053a24ae493873e925302d413d49278dee02d438c8925916a175c31889238b0a15d448c490587aa2414484869901d205b414e82cb0216)) (q (ReplayFast.packedGroup 6 0x3ac14b42278536012430788f304e20a42111c9bb041d07f60fe81af041f14ec3a041fd84be14a414d81fa8393151c29d899280f314ec3a085310e8626a42a48719054a1ca40d7883d0e76097c26f8529130614242ca82d700f207340e4820f0446247c068805901ab05940354079835e20f439d825f03fa2134025873d11ba1bda037c06f00e2172a029c74513661cec30582b5105e014c32f80db05a20a7414d86a30dee127c05a873d112610cc4c040538c1620bc06d829b0e320ad432f805300f21d1411380d50e7d089e24a84bb02e21e7c32387050b6a0a8c1a081298b3e1ca206ac60b105e0ad432f80db05361c6402980790e8a0a7437b80d50e0a0a8c39489b30e76110c2b440d58e8a0ad4305865f029620bc0b7806b0b6a16dc50a80d508ea0d0203cc14b056a0a9448f872902e2089c210812880a701e4029874481b70ad430582cf059a1e2c3624079832a067439487c90e81014e13982770316182c41785a7056a197c152891f0e52014c48182d1053a0a6c12482630d461c6426e849f0a9206340cd819d0e7e1cf41f28741124e17fc39d85c7138615c431585750b0a1ce41c382f30bc2134428540538316055c0b6817102ca278c362816f0dee1cfc14d806b07ee1c6411685b5048606340cd82250446014c1b080f700f20d0406d849d0e79285632187448cb7055c07b41298e7e120415a86a3044e0b44166849d0852055c0b6816f05360f9403587190b6e090c3a18531124e1cec41389e10e821ce417983b7018604a44d88222844f1a8c168816f00d616d42db824306821d0c02f82270ae21674412874081ab108421280d50cb5284e29485470a120bdc39c4799861a1e62036c07100da12ca0bec17d04f115f630b857d0c651b760ab82d289231b742484a1182c203ea507c445095d28360c58508941702d41e54a0983461ca2503c437140b186431a4a038c6a18cc1a78437111128064908278904f15fc0ce88268f17051c0a5878a93c705bc0b288f313c527fe2bc8888933b0b744ce49fd8a7e06740ee49ed8a6a27b24fdc5750c2e18ca4fcc5af0b521ef24fbc55d0f2127d600d802703fd27ce1b38533102927c60de851893df26c4394436b806a0dac4f549ed8b5a17224f5c533060a0c8a4f4c52b0c0216ac45047e58a561f92451c6030b56228a4f3c5d50c611e2e3c5829293cb09bc30781d30531278e35182cc93c30d9c25949df928e19324eec9310baa144a4e3c9c70a05275e30d89d68cab080410181bd039e06bc3a186550e81276e1c583b093b316ac49886530c36251a4ebc61d0f7927562ed851293a713942fb49d181920ed400f8108939f11741d949cd8c3a19324e5c2f5106524f61b6893c939302b443a49c780560bf24e2c2e90d7b19fc35e49c386ce152c2e449c18b06171a15bc9370e51035615b85ba819f033c00280d4937726ec4dfc6430c8e26f631189ae9377118423a89af0682188432049b984a2250a4dbc59f136b165c1a0499d816a26724d9c7d3126e165c3ca49b1835606cc00549af8b2626b62cc83409357137c29249a98a8e1ce24d3c40b0769269635f83069347069413e45c18b820c7a4cec19d11da26724d0c307133f1b04444499d833a13d2346c5150a26070434648df81ee237c258468d8d1a0c1a4ccc02905fd02ae14e80e913321efa017c02f015603f24cdc29d11e60a4414981d5107126562bd8994870f0e141c387908f33184407487b481b7037406d879893330a740bb804711e60b4a4c7c2f30a12261e2f883b49253121c2574903854a0b54167898f0e511b4630184870c991a1627885db073918be07683930fe1137633482b90cbe126c48143cb87d622d2096c54902590d1e32685e1090e1a1209cc061026d04b64c083470e761bdc09c80b51252235c2ec812d0c6504e637b80b507e20a9439480d10492098c3518139124e1cfc1e587470c2a17ec4c384dd0bbe09cc1cf894303c6077431780330da1265e1c183a0932b13544a849938e82213439c499186160c8a4c7c2630571050e09d8143096108e611c823303b921c642c813b10e125f62ed8516915f222426b87968d930c0c1e9434793021cec1a386f7016a0fc42ba8587124e1ca439f80d10cd209243a385fb09ba1b2445743478dee02d41f8898f054a249c394873f01a219a412486a30e8e172c2e381390bf623dc1a385a90b5e137421d87bd04e625f24c7c81f0c6e1d1c220898d8cd21cfa0cfc2e5033e21ea190c0370641262e1fc8748931316a432744518cf61142407c2b5101d261e22589858b0a18c20c7c4d7031d260e26f854f0a09260606c871892ff0ad44064197805e065a1e5c3cb12051b6e0ae80f681b31b6c3a240a387e2028c06c80f692b316042b984ef0d9e19fc1c180a307411b462e385cb04721b441b746db8db61cea3d9c0ad04f51b6e37b86db07e2190c2f585e30c3e1884311886d068217ec3238937112a15c42cc87290e8209440cc85490f66171c4a181dd09e61d0c2d38739037a176c4ac852706060c34193873d099e11f41df481d8bfe20724bec03303c525e60ce827c927721b432146db8dee02d437b83f10cce1d1c2fd85490cd61cfc4a2893b0db60944127872912f219144bdc5710b361d044bbc19d121d24ee37b83f1128a25dc49d824f108925be37488889277152449d85af12e2) (ReplayFast.packedGroup 6 0x137408889e1090211f407486ee883b1cfc20e84af090211f4308838b11f913762f6838d087326dc322441d8e7e0f541ff840b08fa1ce41a3c367095d044639f83d507fe102c23e89e10e71024e01781110dee0a8423b8092862f135445741438bda0eda049c1230e8a02ac39f80930886111c21c8433028609ec13c80a5016e068c0c986790f2e1ca4444893709aa199c3a385a90c360d1a0a1c53b01561cfc04984470872050c13f80b70dd2257c44441438bba1764091874501561cfc22384390866068c0d287290dd224dc35788890cce1d1c2d485730c9e19342b08235028a0aba088c1230e8a02ac39f8093086600bc056815d07ee044429d87b30bba0a6c13f80fd0316068c016872904be24dc0fc8667037a073c3a38743024b16ac28a4111815a238a049c02f0126174c14d84770f661bda049c0ab0e7e024c37b80ad02ba0fdc3d9827f01ee0494258826b04da06940a1841d0221024e01783170e86073c30782970126011447984dd106e167a049c02f062e1d0c0e7860f052e02ac39f82a10b6a233439d80930e7207e40c583670d6609e4257815709ba1b5c15a847c852f0a84132825d11e601ac07282968127073c15085530096102c3ee820104ca1e840494317805e02ac39f82a10b6a233439d853b02461d14275850f09a61e2c18b872904be26cc33387470b56145432a81bd0aae07e440581ad001615ee07087c6862f143c01780ab0e7e0a842da88cd0e76068c41287d704f209fc1a6857b0bbe09ac13680b70cde1e5c18a888906220c5c39e87b581d218441ff87b48f17143c15085b5005a012c39c831106ce27ac257873d090203a41ff835e88ef17e42fe85ff0bf61d0c39e8747039e03a423b467784ca0b2a088c67702211b5e07481050216027c20283ff0e7221e439d45b587aa0fcc1f483dd0e721cec39e804b047b03a411e458b88920a9c2bf86368af311241538483815a235a11ec78b021605cc479409384ca0974479806b01ca18ac11e8107007e07ac0058093051d02ae055874502470a9c1c38193034a048c13d80a50f2e1b5c2c58579111210f621e8a0482470a9c2ec88190dd2048a1c3c2a704fe09e405280b70bb209ac40c8797024718cc21e844f13fd047e424811d8bb218ca055c53b0cd6047437b80ad01560fc439d846504ea24dc504827e823b19ac017811d0e520a8c0d1827904fe177404f80b909e61cec2b8840908ca243431f411d8542097c3f640ab8cd602b405581a30326069439489b30e7624dc219846908b20e7c1d1834107060e0417189f6815709fc13e82750bba177c39d84f3073e15c42198646805f02ac37b80ad0e3206742a1811d0e7e05741fb827d10ea00bc2ee85df04d609b427984f5112e107a08ec0ab0dee02b438c819d0a8609fc15387450cd602b415182750e521cec2b4843312f6191a055c719033a150c0558739023a1cec08f8745054e1efc1c3873f04f209fc27a809f0b69047e0558739023a1cec0ce8543090609d433586670e7e1d1c1f9836712be1e3408f827d0bba234c27a858105c225ba08fc11f024612d2241c0ab0e7206742a18387090619ac333873f0e8e0fcc1b3827904fe13cc4af80b70b021ba4444878d887212142574483870e02ac39c811d0e7606742a184f30ae21f4a18bc483062d1b66499878c8ce3183c4cd411d833a150c05c82dd11b502ae055873f033a150c3df8745023a10cc221873b081605242f68671118213ca338c19d0bba0e1c091827c82930ec41d982d7013e23b427a411d8a860674055873f0f7e1d1418a81490e76047413a838704fe09e427984f5014a02dc135841f869a19ba13ac2a313661ca208ec543033a02ac39f87bf0e8a052439d840b062a199c3a385fb12be220413a84f309ee177416b827d013e047c08e83b50f0e0e2c1ee873c829302e40a442758a860674055873f0f7e1d142c083151102257c33387470bf61cec205811d04fa17642ee826b04da13d4337801303c6095412785c313bd047604f80a5023a02dc13a86710baa176c26b86d90f2e107c444467189ea0b5c17383b50d6a0df4338861d0bc122060ce8543070e09fc13c84f309ea02e405280b704d61604337c66f0d6a0b9a3dfc44911b902ae055866b0cd21d143a3857f092f0a9c40f40ab833a150c24b843311ba1d14232873b0172224c39e80ab01d20a7412488810f7d2376153881904f1125e2068177033a150c267880306ea125c3a282a70afe0e1c279449782ee13240ce8543092e0e1c46e809f01721cec481c94d077123760ce827e905f160c39444978546191c39485970682125c351806b05620b423fac44311991f0614f87f48f17012c205829f01d204243e3823d0c7b0324005462b853e039408545b585ae10241dc843308ca20643a24233846608bc28a459f839e0a7c14b829103f20384137803f0015137613481cf0c1e0a7c14843e587da0e821c3c5dd0f39090e052827a844f09e42ee84f48447064c3cb41fd85ba1f020e4c19d09ed03560b780d48273213439e40798a921c6403c85310e8501e60e780790e8a07f439482a30e0a089c11185290a8e14ec0e487390e821cf426f883d1306284c284829b0e76166431e82d703f607fc3e080810592027c09c42278a52088c2a3853b0e721d040d481b100160a6c113820104ba0994160806b0c1e))) (q (q (ReplayFast.packedGroup 6 0x17fc2fe85cd06ce24b4428832506160b5c35f868907ea027c05883b7126b0bac219834d0c610fd64a283f502b624d2517c5cf145d290627185f6941b153c5064901880224023aec5fd0eba28fe5158774947b035c07d42f585ea0ee2026c38b05e6153c1fe830d066a0cbc4dd804c900f17342a784df0f4a205a363c38b0b9e03dc04f80ad100e0ed438786c712991d66186838b1446153c23789190681151639385450ea5036e06d87e68a8b1ddc2a2875e87df17443ac83ef0ed928ee2308340936b11844da4a39828203ea519c09f05ae28ca51bc0d7146b06f4509c2ad051d0fbe1f78a12946710cc1dc4a31833a1b1c51887768ea31d4438880ad07e928c630f87b88e6323c439887168f3b0e2c51142f18ba61f243ce87788087010c17887e0945f0674516c57f09e528ae05a8978810315440404a29876200a41d949998fb60b04077828e8fef0ec41d987f71331020626f84dd0d1e0202215c42b0bed289e2e983b3013e09f2512c2c705860a4a511c3fd0f0125060ca894092f3174c4bc4a21886619124a8c5cf12a1287e29f84f2943b0bdc3fd49518b0614fc4a84a1b867e117450a4a1980521eba50bc2f3077128563af871308e2117c1a04a0d8ba2174c05a886704fa0b5c5064a1385ba219a4a4c36d12911aae35582aa9423097c0684a09854e210a502c305077d113e2c2844f0c6d27fe0bb82ce93ef057c25949ed853a05b416549eb82ba12c24d9c9b304fd27a62eb896082ff135c0bf496d8ce616bc4b648c782ba231a43bc0d707891c8e07082948dcb065413f46cb8c2221da2c6c2a70b19164630887a6897f27a44b08303097d0ce619c86e50b21152e0d5859d0d9514f62a5853d0e45278e2ca859d06811c96392853f0a6a1dd2392c7230a561c922a5c53f0a961d3a4efc57f09ed27561768471076126ee17a80cb076926de320835d0c8501ee098813500f601824d9c0b70dd1014e05a89a300a609f2059c0b3033d26ae12a824f128d0b86163812c83bf152401b894303be209427b818f049e0b844d4c67312d90dfe1bf84870c060efa49dc46d1275268617d86cc8d27150416e83ed00f11a2e328823b0c99037e345869301bd2676222863692e3066c0c6879692cf0a74149493785420114082403380662842415c611105524b62a5897090a7181449b47ab85361eaa413c535104d1a3e34788529057101441548a3849e27b2443c52b11451f3e2ca892c84c309843e742878bd20a1a297c52f110d20662aa88189193182c46448858c222212485c61d12cd207626f890a87b30f6440e45618c221582476c61111d924662728918925b06ac49644a58842129203fc5e51249014603f8050809b020c026499b85e60ed24c9c5970c8126061b3831e92fb118c1a0497b85c2069427a435186a20de24b7c533060a24de4ea83c2925f073c30789368f1709943c548798b3608aa3e7c1ad125d1eae2a9860f039e0c343e7852504ca09743d547cf839e154c43c87ce92b3121c24289a08d1f155434748798be617940e7855310f107960f282ca906b0bcc2aa8834926f15444d549338b261902029c19300a50a1e2fa828707a51eae2f981ff91e61eac03540818102013c0ff48fd88ea191a20ec5330b561072454c009115123b61c980ed07a50da61b484b282a30a540a8829091c700a417e48db8c2a19321cbc3970bed234e2c181a31049233613880f09193072c15d8290915f07ec00e8200915309bc454485d84de2172448c38f011e0eda445c97d078522062c3881e829b025c0a648798522080402488f2906f16ac3684819808606c410147ed8c2a24c23f0c30d06691f4e24586508f8f15fc47b47bf8c021f92075c27101d51ece2bf892a81d723cc03580eb05251e2e0248202829b053407843278a460c9c29346d7818e102c1dc4031816200c407e46af892a189c32f467984de074c14a466f80a2042a32ac1070036042a2dac26f001515162a2899c810307ec04081fe8b3f02e405686fa8b1b1854464456184e2222a26ec1b108fb06a400544778ef21d5443f876086530ca4187428f8fc20a3a20ec3050c06121c28985d50c990fd601b83f501f90f461b08890863302e44494275916618c2088c11104fa00543374111833a09b4050827c815716341528093834614ec50040798742176c278405389de25641c083a0805f044437b80ab0e7e0fdc0ae80ad012603f401680f701ae00bc151872904be13ac14d807904ea014c0c585570405014e017809305461ca412f81110dee02b4055873f07ee057407b80d701fa00b414d82750e8601e439c812300a61d1c3eb831913d109d60e7860f03f20a540c5826904f901e6091809305461ca402987470bf600bc14d81110dee02ac39f83f702ba02b403c80fd005a097c18a878707a2154c3a184d304ea16ac0c58515037a07e2029c7450cce187c0294275815a1f5c13e80130bbe09ac13688970cdd0446017809305461ca412f812301561cfc1508111009609d420e83d10aa61d0c269847687a3080432a81cf07a111de150847704be16ac28a81bd03f2202c0d6800b04e203841478295055a1844414873c883b1d143a3886d0cce014a13ac5290a5a0804090c1cf0e85044601780ab0e7e0a842da809302461d1439c811110fe1cea088c73905461ca439f82750cce0d9c20e84330242) (ReplayFast.packedGroup 6 0x27c13b8433129a1b32200c55109be20ec0e782b505361ebc1484043839e0e2c1fe862f061a154c1e4852512321274273800b00860d021fac55109be20ec3d785f6879710cc35941df8a8e14ec3a7414987321e5450a411187160ff44ea4089872617da026c719009a02241e5840102920ad402b86690bf21abc088880d0c4a11ea088c5ff02221d5a0a4c401056a013420083cb011205240ef80b50e75077e079804d01120f2c20085fd029219a40ef84990cc225e41fa877483bf17fc3b28a2b0ead052633485f90d5e044424c880d0cc218940a48340822317fc2fe86690bf21abc3b38765098a06741a08979015a028438581710222077c3a541498bda126433483fb02f605242db879e898b189446f4401879601342fd8779098a100423387590e2913162fd83cb0ef228ac3b044018bf617fc3b583fb0801077e2bf81de8803150c0ce89790b9e027c48143cb8cea0ad433a83cb0c4e1894044804d0802015c23dc97d0e751006026867505e20f2c31386250bfa03cc3a184010cd2126433083f58b6e0fd2200c3fb0ea2276a1fac79f02590f2e0268675056a19a440682f18bfe1cf20a4c3c9098a0dc4188411188c6101c4014089809a17e404481110cd217f42ff81490ef61da415a8499101a1abc33085ed0c4a16dc1a0879f02f624042a2417b87f622720a4c6690c3e25fc2ff85d30eca06742a1814910ca1d5a0a4c61f0cd2173c36c4111809a02242fd85d30efe1de42ff819d0ed604444328760822311941c583fb144d022604486c70cd217fc0888669029225fc33485ff0bfa17e43b382b50fce1abc390414988d21fca088c97f0ed102262fd877f0cd621b449d871501121d542a6803702220bc44a08736822321b415187c90e6d02263be84df0bfe1dac2fc84010a9e2134186862f129e02242c98a1c809b17442e9804d016a04440a48a0b11d21c320a4c3f50d8e17f40268149147e052402680b50e1e05ec0a4c3f50bfe17f42fc81490ede1d8c3b882b50cce187c344414987ea044402681490d8e0f2c389888f0ea50f2e1f885d10cce190c219847a8293013408881490bfa174444b8710829305240264111809a044405a873f0ba20f2a088c04d016a0fd408886df0c3e1c3a36fc04d02221b7c1cc875c8dbf044402680b50dbe1c3e4bc87768dbf04440bdc3f50cce01341f880b50bfe17442e985f912f21d9415a87e70cbe16cc24e827d08f61cc421986df0c8d04461fa804d073217fc2fe80f30e1e187c31286270ee21dec3b4834102221d4c2fe83f1016a17fc0bd470f87ea1ccc38787708e670fd402683f1016a17fc2fe87330ee61c3c0bd87528f6f06544dc47338bfa1dec33387c90c861ccc21981950ad11dce1fa804d07e20e642ff80f30ba21c3c3b4884d03aa035423d843301b11c3e33387b70c8626dc2c98a3a87eb013405a85fb07ea25e43bc43f5809a17ec3b983f1016a17fc2fe83f502f61d521fac77d0293137c1f88a0c809b013439d4111909a20740ea890701aa04b2026c6750292187c2fe804d07ea0444387867502921b1e30f874487eb0fd43bd41118cea052431286270ea2013430f81110e7e247c40386c6822317fc3b887690e260fdc463802d006e1d4c2a783fd0fc1013602681110a9228bc3a04111809a19d40a4861f02221dc2026c5fd0e8619d40a4861f0e8a1cfc079804d0d8f13ac2f683f70d8d05260a4873a8e4316cc1a046898fce197c4db8a4a87eb1dbc2bc8710829305241fa86890e1f1734387870d14121db2387c5490af228bc387468987ea0524344876d0e4228ba344c3f5029217f434487750a8628ba344c14907ee0fd433a85ff0a9228bc3b2838b0d12290c3a746898a9228bc2ff876507160ff431789bb001609bc46743f582921a2439f85fd0af21c4448f880707e91a26344873e8ea30be41a046898bfa1d0c0a480f3009a0fd61fb854909d617fc2fe83f5013e02c4344838b0d8f290c39c468981e617343a58415006e0d9c428832506160b5c35f83b90d1224d21fac73902f724b41fa8850809b17fc026873c829319d43a881490ee21ddc0888979015a1c4a088c1190eee150c0ce85ff0ed20e2c1fb85fd0ef6173c4bc809f12a213d4279873505ae0d3408887530ab621441818919142a0eda088c2d7033a174c1c585f9062a0ff418681110fe21e9c31783b902f6120424e8433001612c402e815710b604ba0a4c5d3148a0524386889f0ed9052652281490a921b1c056897910ea1d3a363c6670b9e28c438784f30ae21eda0a4ca450bfa05243ba87590e21052652285f9122a0e2c1fe830d0fe21e9c2a480d7093a291448a838b07ee199c363815d144628c4387846f029124562ff870b0eca1d6605689788ea319d448a87450bfe17f42fc8a4907ee1d643a84a498cce29243b78763056a1f9c32f8a4b8b6612741a04a4988de1fce2cc87f28ea3199c2fe864308de1174511871102ba1d42511c34111bf16cc3f347598bfe17f446f876f0ec60e2c511845d0eb1237e2ff85fd0bf229243b3871107160ff451180ad02ba10cc46f4a4985e6174c26f883d0a9e062c40b827d0b26166404f8a47907e0d0248ac5ff0bfa03cc2fc8119148a1dc43bd8769056a137c026838b0bee1d4c138826f00160d9c17d80cb076e10cc50a85b30cca0fdc48a4a458cce1ee2521c0370a9a)) (q (ReplayFast.packedGroup 6 0x223e2f383b6911b1ba413d80a10321088e0d28222906710fc21a839b106521f64f384f290ef175450f476d887e1db243ac5310a292186430864490c714fc0cc81dc90a304f44ba484f825a1c62424c44b0b1e18da21dc619087520ce18b84f4905700b451e402586b60092410c9c70a0920360c880bb0f63068413f41918f2e1ba40c8884887bf0f7c3d8480785da0d02381c5ed0c42188c38145338a6614d438d4803837a1efa3fcc7f907651ff639083b88ff328a4061800a870b106c1c283be8ec70bcc2aa87eb0ec6263a17ac0c905e91fde2d585330a251fce015800a8e071d441d8403b819200ea375c01f02191a8635086ea82731d0c3a081390e71073e0e7860f053e17ac2f7884f08010f5e3078702809b183c026437f87ae0dfa15cc60b0571174e0d585d28c3f187c52244538c2a114a10dc60904351c0e14d870285c3076417047078c021c1a3aec6010eb90fd630783f482f70e2c0bd404d8aa201323f3c60512dd04b60ec812c8e1b183c386465b86ba196a3f0c40b13951e661fe87988fbf05cc49b454b89c6152a1e6c61107991d9e253876681b7183c06d47c18732286a29ec3150a791c861ad87208f4302a43cfc26d04f51e4e077806a88a7186c30e85d708a51df64a980fa8d071844427403980721a0c1b7477b808a043221dc43b0c69192e28b8537060a192c28c4775833221f23b9c60f1131009601282fc879b0e4c07683cc8dab11d436a445388a622ca06cc63b01b11dc611b85148dab166432246838d061b523b7c6a505551db617183a28ca325743c8434f8c3a1214328434b86960d3a3b3c3f712121bea3b1c0c90fa11d762d589dc83bf13840ef467f871a273a1c4c67f07111d6629688a08e9b02a44cb43db890e0f6c1a347078b561c1a399c0a9127d1cc605c88b1073e0e0c4b84721804a0bfa1a7c34f09ed19e60398678817b09ac13680bc8e0f14542ea8960878327a41e045178a6e0c1428b46af8aa213743e0469b80960cd6179855506691a66270856e8a2f21dc28b43a582820f02121c24307491a2624383c08cf301dc259467591a61cda339c1cb03f1070e339869b0385145e1df85d70bb6194451a85168cd31ff4147465980da078a18cc443063117e618287068ba7166c48943d9890e0f621b4c02f0e81057e0af83688ba310cc1a343a592e20e92121c26d04850e964d9827885e3117423783a505e20d022e6c4a307a513163078678884b02fc1e3c0c500150bc631089d281b7139c2e6400d878e0bc433a800d01b6073c15a829b051e03a437b40db81b61c6210dc8470436197a0f0c72900d60984005417b81d20ffc4e8800a808717cc0e780430f5d036e33a82b5001a17fc0f080db0cd217e4357817b053a27fa0bdc669098a0ad40ec86fd0e020d0424c880d0cc216dc3cf817b0df6015c09641e18cb219d415a829d084a0bc4074828f0e2e06f42a485d304f6027c082802d10c60782212c675056a19642ff85f90e7a03a44b385ef0cb217fc06d8675056a0a7439e85f901d2259c2fa882b0e2e1a2439d86990596092414781bd0ba2152421281dd033a09dc3b688b50eed1a2607483ff0caa1eba212c6750cb217fc15a829d0e7a17e407489670bea20ac2a487170596092414781bd0be61744212873b0d3207740f0818b032a09dc1d082d70a1614242b8851b0cca127c35185cb063a1caa212c3ff0849196600686f68caf00a428440db81b619d4333861f0bf20ad434440db8cea199c30f85ff001a1bf414e80da884b0e2c38784df01d20f343d785f70c4a195c32c842513ca1f0a38bc29d0d8e07543ef408984e20222026c29f039e01343d782948e230a7c0e7828e8e1f0bec419470d839e0a5a212c3b5076610943a8421b893e01aa02ac58900aa086a381c1cf052e080236fc2fb0db306cc28546c782e61e82347c1af0ff1196e38189b50e2d173e2db84008b9b074c29242b9857223ea24ec6ed0ea104ae09583d707ce1d2a095c75707b61d2201dc03b02190216023806a809b00fc14f81cf051e0a542a289f5010a0412021c5510d1d00362fc804d001a19d4334812b0086126415a829b0cbe19842f786250b9904ae00686750cd2013407985f9093a1264095449d8cd217e424e45cd919216ea24ec1cf056a0a6c095828f0522126c466412b839e0ad414d812b0cbd11ee1f8898a8803149c4108522801b17f4006874287df199c30f80da801b17fc006804d01e610043b181cf053615843d5874d01020fba200c3f70bfe003433a804d0bf2073c15a829b051e0a4406b85ef01b61cec05a873d1332196c165400d801a0f1e2fe874283bf164c28540438bfa17fc3b3400d8cea013407985f905e200340e78043053622342b08081078e077c3b8400d85e219d41fb800d03bf013407985cd0ba617e40e782b500860a6c14785610522035c07780810fb6077c200827b04f218d404f818b086607e4366801f0f5d10062e782cb0e82055c2bf80f704ee13ca006c5f9009a19d4178840107ee0eec28785d3039e0ad4021829b051e21742b0829101ae03bc3ed81df08f60f1c00587530eee00341b3827b014209e40c5819303f219fc01686c313210f1e14d81cf056a0a3c14885ef00860e2c33384c50cbe12741e387930fed15160e788af0f5d11ee0ef83f70b9e0b34165866702ae1d4c3bb80f70d66) (q (ReplayFast.packedGroup 6 0x1bdc38c89b1006e250c4a28729049a03e223ec7050c42188c3a885ed0f2a0edc2f5847d133326bc285447d8186032c23e49918c42188c3a8898f0862264431086230ea2263c29486f710da1884006879507e61c0c1ff81590e79265e4c889c90e312646310862308ca19ac1a085990c8d10c631189af0e72153c1cc8430931f188c31085eb131726b428144318c4618844c584310681262e43686130c8e19ac39d879d106f20dc39e443188de1cea215c375066110a6214842a885f10bc21885f6930710c408b45ad8b5a09342e4478f87d211043c7488d82ee041a40bc54f09be205a186c30d111925fe2348646894f129c483c4650c85233e2068177099d192e300864a8a2f180428b47e78c021f9a391c2a10e451a6e205869a91371814502482d82da226a301c535119d0f1630183c48fef18043fb477b85421dea071c40501c5198e0b986628f1b0a743c6473f8536241a253c40710590bd620582f4881f129c2074417894e105a208c4a7082111e62538478882b129c20a437b894e0dea1bbc4a706ed128e25384a28943129c25044cd899a1cfa263c4c70e7d132e265873e8993132439f44cf899e1cfa0bac1750e7d05e60bc873e82d305a439f449389261cfa22dc45b0e7d116622c873e88af115c39f417782ee1cfa1fdc3fb0e7d100e201873e881b103439f44c189821cfa25ec4bd0e7d0dce1b9873e8987130c39f437586ea1cfa25dc4bb0e7d12de25b873e8937126c39f4495892a1cfa24cc4990e7d118e231873e88d711ac39f446988d21cfa1b8c3710e7d119e233873e88db11b439f440988121cfa232c4650e7d05c60b8873e8cd719ac39f4407880e1cfa4bec593102d25062cc881c90ef183418685248d23003432640118f3e0fdc00686db015a057413d80fd04fe1764135801102761a44243880500da1f4e3458844827721443e940f981fa03e409d80de8fa30bcc20587d090bf15fc43b86308e471b1c0e5885f0fc51b4e138872286df0d1417386d306dd1dee0b9877a8fdf0a943f747638aa6250234dc2f30ec61a6c0d481b10626002c1c580c1076925e6271800a874f0bcc4c783a7076d25d626f85f68cdf039433740e3861a038a3f8c3fd0fe11f360d187cc92e30114085496f8fb60b2a4b1c8f311f523a620588e88127160c04949538d8e042a4a8c4e70c1e09bc2fb48c7813e20fa11ec23d06221ed210cc251118d084e10c82130b8d253e15082c10fb62536072828e8fcf16ac298830513e21f9a4a0c04b07ad24fe14f87728e9b1d3405d83168cc70994331493b8c1e0a6249bc38b0c1a17da49ac7af01d20a7432a48ef8916258c258488d87fa0f2236dc0ad0db5221612885c68b9b184444280e9080617323f3c3050a6e16ac3f380d714261d72287c615111908fe287823e8e87143c47745cf8b9e1d0a0dbc1b70e850e5e1cb8742839f073c3a147738ee61d0a497c92f0e850bc617887428d5f1abc3a147998f321d0a262c4c50e851c3638687428087010c3a145458a8a1d0a388c7110e851c5e38b874287eb0fd43a140db81b61d0a1ebc3d70e8501360268742880310043a1408181021d0a392c50f0e491eae3d58742864f0c9c3a145a18b421d0a3fdc7fb0e8524b64f287428ce319c43a1462f8c5e1d0a40ec81d0e85247e4c18742922324443a145078a0e1d0a41ec83d0e85215642a8742909b21343a147f18fe21d0a0eac1d50e8507360e687428a3f147c3a1451d8a3a1d0a0e9c1d30e850c3618687428a37146c3a145b78b6e1d0a2d9c5b30e85139e27387428c0f181c3a1460d8c1a1d0a2a8c5510e85154e2a987428c1f183c3a1454f8a9e1d0a0ebc50f03ad16ee28785ba8a4f149c3a145238a461d0a292c5250e85148629087428b73143c2dc45bf8a1e16fa272c4e50e85137e26f87428627143c18945578a1e155a188c50f062115662878558922714ec2e448d18162268a446c2a51119024604883928d431a842d84881854a2202455c583088d1e3602580e911d61f8c363468987ba1a22259c29d0596092435180e5020a22ac14744478346243a0afc4410afe2344220891282b30d9c3c683db090e111c259815f02b227e445685c882071b1c08187e28d37102c34d416b87d205aa48cc04b0542080a48ac9f9115a171a473c44111cd239622088e491d7101447546e585461b92450c54114012236450888d0f6302c43d849138afe09d2484c619086e18c20cbc251032d0aa6154881e914f110c45340d98c520362483c2d5059e0acc3ed4893889a224a477c5290fd623ba481c571103d24064ab82fb148d226e06381369093278c48946d788e20bb436b455f8abe178208fc2a5032a047a3cfc0a10f3d047e2c3811e847b012c1ff829f047910ee2be8849087622221e7c03711710e4e216889a81c70e4c07183ce8cdf195433748e98ec6155441d847c8f97068c3e541b7836e060420046bb8ac60d0234fc2e70d761a7a46fc5ed0c46188437083408783180c1e048cf8b5a070428c48c7832a0772371c587055218da369c6b90da50f1624383c486671b8c19948b58afa18dc2228888915f14ec4ef43978012139c1868396867f0cec19f85a290c7094443148ad8c9a194c11889d6914315f450145cf839a173a0a3c14701e1227e0c081850521227609e8a3891330e341a045a5915a27821aec35d0b49) (ReplayFast.packedGroup 6 0x1fa0fec03f04ba0a540fe82830ef1008608180d3053e0ccc01087db04ca253c07281ff038e07ac082840f005303243e14021807e0ccc188810301a60a7c16588f305660ad4022866d03f2080c0e382890516155c082805b0042002c04a85f709f213ec40980c1081e0e442e640218052008401e837706aa0d4c4094333807e1e34189840b0096040c1ea80d3053e0f5c12487db04ca253c07282b9037a071c0f68105013e0f1c3b58757084a14c42d5870b0666110c43943c7807e14c41e343d788161e34025803f02060a7c165891903f223cc15a82890a5215540de81c70fbe0a541e3c285052f1d842128296852b0a543b5429786321c5214ac7bf0ec90a162438706850700fc14f87e684bb1d3c3df87548437108425041b78d960f54407828f0cda06f420487610ebe1d243ab86150c9624c2069c29f036e034c0fc872305060b2a0fbc77f0ea61f9c3b440d3836e09bc13885ef0bd217cc01f829f0fb60a5c0b382b301ca07b4315810503ee286428483c70c7a034c014825d0fb6097c124874111a614ac1ea872d050a086c32f865d0626126c2d38333081d0a164c6866702be1cd20fbc7db02ce06dc14f80e5020a17a414b81ed04be17cc01f81f70052142414a860105090a5633a8778850b17a414b81bd0e821f9401f41f78bd209942f541b78bd206dc0f58296836f0a7c0acc04511e61c8c165404d860a0f8428b403f853e0484386804d03f200fc022812b8f5e19c2026c70d053e013402281f70a8a19c2026c04d03160484307829f02b224fc34182ad056a04ac0d384e7036e169c00683d70a5201343a08747039f193c41788568257048414f81590d06183c14a80e1025605cc1eb8529009a062c38687f30016009c01181ad007a0d8c0e785a70b8a20bc3a041cf82e60a7c086804d0242183c3b181cf0802134427282850b460ddc26184bd0c7e0f5c294804d0e820dce5168744850b17c41a98373076e103a0acc26f04e204ac0b9829f02b20a1408283b5804e002a0acc12b02e61c3437f412b8e1a183c14f867111e617cc2fa827104de1c443f980e501d201ac2e782cb01d2035c1eb8529009a1d8c0bb816d01fe040c1da800d025611dc38a412b82560f64384874902b21d5a1ecc3d90e161d2c43f876486a30ee41a880830d5f0a7408646a5918e09fa1d3c555074d167e1c7800a8877167c21d44cd868211d4430417582ea0dd4266467b801e078a337c25d0d8d01d603a84b08cb3121c1ee866f0cb1144624385db077e175428886d08cf3012c205810c80eb01d4257466f890e19e20bcc29b0cd61cfc0bc81690fb60b32247c241091d18ee02587548b8315543f541ff8c2223cc47c81fe8a5f0c1426982dd0a26170429745eb8f5e258a00bc017002a09fa2cfc7a110191466232863e8a2f16ac429875d146e14620eec1dd037a148a026c04d01c21aba23ec5870b8d0aa62c382a888d3016c499445788b211a41a043918c221164210839111ea0f4c074841688ab11a431f436f87c2121c28b417991e605e439f431d8a76160c0cc825103c613dc2e5806f00260c741b743e5861e14821e8c16902f201aa1a1c67b08a90c362c486b68453019433741f581d20a740bb810b126a011c47986ca83d310b425141b5871a115c3c04151815a1b9207cc60d07160c3206cc6b91111016e3118621068207a407c89bd02a2062c1e8805b01b206d42cf86f3016a1c220dac7670e761c140c3c443116103661e886230bc617bc47e80d902ae061c0da80d7144906d63b380f70ded061e47e82c3058e11d40ec809f144a227c114885b036a008c09a405b80b607a40ec81510bc617bc0c380e9137a0f44436805b0e7a121c436861312c1061e14e829512ce0ac423e405b937a200440e81e901f205440c5886d0bde1cec1e883430c520fa439c805b04fa22c413f895d04d609b41f2844305be1ba43c886a50b520aac12889c280b702d40c386f708ea19c402d81f4845311d447e805f045111f60c081d683d307a440043a1800a00240da435b925e04842b0830e83d31c6407c873b137a21b40a880f90c26178c2f785eb074202d40f4850306b60d5c0fac09f030e21ac37b41e983ea07a21d0c9bd07a20fa40a8886d0c26178c2f785eb08fa177c1d0829b05ae07a4281447d90d205420f4c55103d225ac14844318a8e1c6a1f3c8f312cd0f46335897e82a303e443686210bc617ac21888010b320f44285850505ae0bbc1ab86470cd60544294873b0e721ca41f3836708fa085e1b385ab13e6085c2e4447d8a52154438c821904a206f442a41518bc617bc0a844318c4618841a085eb0b32142c17782d701f210c413d83e58bbe1cec1f28738886317ac2cc850b06ae0f4407c86230bc617bc04f818711fa08a609a813710b628920c3c73b01721c12034c0691235054611582290d460b140c3815081f310c431086230ea217ac07c898a819b046406640f98c42188c3a885eb01f226b428540f9836206a40f481f503e610c42a880f902321884311875110da178c2f685ef0c760edc23e80cd011e0a5231dc6130c7625ac166447d8c42188c3a885ed0f860eda218c0f90c42188c3a8898f0862265c4c840f98c42188c3a885eb13321c1431086230ea217b43ca83b70186031c23e898f08620c5404f870307aa13fc323866b082a0eec0c5827d04da))))) (q (q (q (ReplayFast.packedGroup 6 0xa740824101862a11cc39082ff026e04d4002810083d714f418f41e988e6191c46f87b883cf030c065800b0c3e042c39481e703d21eb42b8854706ce0c542e285a704de1d1c4f984e703a6183c293830f126e07a602d874083cf027c0d185410b06243a085c66b02e2042c2f686210c460d042398647112a1b841b084cb01860e4c09941e5871610520e7c277014221f42798445062d071e0b486c50599070e33584a6836f0e2c1fd83b2836b101c0da41ad829e07a20d3c6170c32222203bc5c700ee17120c2c44b12e5060e2a688a482eb016c4ba40858d8e0214475408782ee10340fa82cf05aa0ad415988f3010e05d425284ce8303055c45c40238242154c011417d869a0d241924159880e0fec2ad83e480ef01dc12b414784de290203ec473105a031c4f6807d12020182085c66b120d040e2d585310c8a190c2b8866b102a171c3c1848710521b4403b836504620f040a089d68203059408b40dd8ee6200c14840d3854e113c153843d048627ec444404b8f3e070c135817c802f09e41138a0104d609b400b841e808b138c2e0403f87c60c141c283c311361adc06e8490807b1024446402b8bea179c1c7838b028e0a4a011c29b056623cc3ed88d88043096433940078042001c0f8829f008a04040fe400780420a7c025800701d218442b0810b0fd20ed2003c021004605640708007076a001c011815901c2008401581b1001500ae011877b053e04340b68157040600840ac80e1000e1fcc015803d07d200fc189804b03fe1f6c100855706620d8c1bd833b067a002c0d680d304ba199c25a844308821c4a069c2b10b7208341234007807a008c01f831300960a7c0ff87db00560e640108007030606140d480d30206080c3bd82b11192091c2dc833d06020dec198410380960a7c0ff87db040200840d481a700460564294803f031603fc16582ad056a1d040e7867481a700840d4804b053e07fc3ed81c7040100f601e80d302ee1cfa069c04b053e07fc3ed8201004206a4294803f031619ac3a084d306e500f60108023053e05dc086802702b20384005402380960a7c0ff87db040214a4015803f00420f5401e802304e2038436987e302160a3c40785e50bc6027c05f82ad0b7e040c2068557035e13fc104856f01a607dc0f5873c81a719ac069410380960a7c01e802301c20a3c156810b04e2203c0158399007e1cf44148296807b00840d481a70206012c14f81ff0fb6080401f8557081a0b2c15682b50e821cf441486748047040c025829f03fe1f6c100803f0042002c0f681b100460cb42ab4023804600f2025c04b055a06f401f804d02870ad43a340d388ae18fa026c5fd01a5012e14f802103961b1c0f2402b80561cec0c087dd0d8e008401f829f047a079c02587f303e606c40138023035a042c0f780d701ca1f6c0358201007a06f4144828d108e01341bb833b067a0d4c25085bb02861992026c04d05061d92026c04d0e561d3c3aa87ef036d0606010829f03021ffc3ed81ff856625320f9c1e70015012e01f823d0626079c3ee86c7053e102c418862b00161f6c3ff402b807e008414f852903e607fc3c68555062600ac39d840b0af60a54198836300960b0415c800b0042062c01f81a705ea0ab419987410b061cdc0e7c5fd0b56073a199c825102a1de217ac1730dfd0ae6479837b00160d4c45f885c809700fc3c6831308160cc414f857b02ee0dd4479804b098222fc15c4159853e0562160c29f056a182c15cc85d00150a562aa82d7007e00840c587d70e810a0e469872e80570c4c0158027035a0a0c20582f503de1dec198835306f50a0e3ad88d30e5907fe0ff873a84bb182c15a829f09720b4c250817683ff07fc0f3803f0042002c0d4855683ff00fc01081b10aad07be0bb84090219079e07080c10215071e2ab803e82b31f8c4a9410b853e1f8c3638104808b008414f81e7008a23cc14740d38a6216ac49885d50a2901fe2f282828043008439f866f0e45012e14f82d30c561f6a010c0d3004205640e586c7038e012c03f810b0ed5071e14f80e912e207fa085c29f05720ad433b407f809600840ac81cb0d8e034c14f807f06660a7c407863b021501fe025803f0bfa00840ac81cb04061b1c0e381bd01a60a7c18a853707c2013406b880f0216195402281ef001623cc47d80c10ec201fc2978778809b0f8418285370bfa222a025c15903960e44324803f004205640e582030d8e071c0de80d3053e042c32a804b008a07bc47988fb009a002c060807f04b9013614f8295007e17f429b804c852b0a54010815903961b1c069829f078e042c31582c0878f0a7c025804503fe1d2a14ac649007e00840ac81cb04061b1c0e381bd01a60a7c18a83c70216195402281ef11e607fc47d800b0bca03044928294878f05640e583918d8e0a7c199c0e505830a244b742038d8e0a7c3bd8839020d07f602281ed91e60b2a0acc29f129e05640fc41b7836e1d4c33583dd090e0f020dbc3e103ee0dbc335402182060f5401f829f0042100c4c6840d081219ac0db82cb055a23cc02281f90406071c1448529020a027c0fb873d084a07ac3a487e70ec107ae44981eb0eba1c520f5c8930bf106de010866b081210344c6840302060f54069803f053e1f6c132894f0582039447d81bd03da07ac08281b70bca027c0fe82838cae) (ReplayFast.packedGroup 6 0xa74042410987020422043c29d010d112e2ff8688888f1854327443b87f221ba1f5c3eb114d10e63a1872483a306ac0e840238536008a21ac4e112f910963108424879b13841e641ff853a07fa071c60d01c510a61fc8738884b164c34c44218c8619041458456847308f411c438581820e1208ec4950e8d02de2b8811c814b02dc0528790883f15e437d4349898a002a05ec27f017a09e21a2c345069213da20ec4990e8d100e2f788b680eb10d403a4137826e1c12200c1bd127504c60988704879b0a2418b43ad81da0e2c2178429013a0eb41e643f586060dfa1f7c4610e090f9630a86d083ab117c3824173935e146201dc60f000e00ec363817303aa19c42f985f50a4a1c3c2ad403b81920a7401d810d0ce2007c45d43e388c621021ecc1d50a4506a617b81a887af02b41eb86e50e390f5e15188f103750f564908864878f092436e43c383462804490886500110e962e4847d07490e4630a8390876b0a9440f43a586ce1d4a1d0c11f0e390e462c3892a870b0384015438387160ff44cd437b85e606d40c84329820e0ca4082416d82da1c121b9c71b083a1c7a1b0c753083a1da21aec07d028a01da1adc43308920ee4063c0c70e090d66382859f0ff10d4e2c2899c869f0024049434d82c201bc45c433f82c201bc07e420180b6080211cc2f311d203041c789a680130a8c00487048103001c14d8080808b24bc2a884df07ea20ec022420588ce1c120e8c1d1040a248a02ac251032a01520b8c1710e0906662c1819910c608e44ca818f0d420712028c79f0f620142192c36707e60c9219ec38b0fe106be12f81ae8677063413582788667056c3de432d8c9219b20edc52d0bfa16ac3df81f302160704489881504aa076c2b9858113b222743de423b84fa07245198630834f0d3c24287d2832306ac11d405180a215f40c881a714050bd63cb815b0cf9081e27482070add029e1c180a7073d04064af84f710f613d42c0883309ae0402108c62105e906be0d7872880130844004402180421ca2193c8790e510c5e36f872880d30844034430184220e8217fc5070e510bd64c9872885db12cc39442cd84220d72163c4390e51091e12387288583174c39442b98d1e1ca215ac9e30e510a7e3e7872884c3098439442978a961ca214ac9050e510a4e351872881a30344394428d90161ca202cc0590e51087e10f8728843b08743944205840a1ca212dc25b0e51081e103872884430884394428b8b2e1ca2144c5950e51017602e872884bf097c39442678422099a141c79b0e51017e02f872884c716743944225844a1ca2115c22b0e5109762cd8728836706cc394425984c61ca20d3c58f0322069a123c4e90d2d07be152843a82372844394410f83de1ca2045c0070e3101d6242861d0bf6242c477807512ba12c434a811b0116043a121c61b131108f62f887e10fa108ee4248728844f15c42cd88850e51083612a8162841709444e0419f8176067a104c59f04e217da021c8f30599008e01180428407101c3c0420192d21ca2022c38b071e167c18784dd008907f64df84690f2907de232864483eb17f43ac41af8aaa06bc48c41f38a6a16ac1b3836d06ca042c0f887070ca619340e085d50bae186c4eb85130d6e07944d241f18a6a16ac1b3836d06ca121c245868d09b2251c4ac8602835706ac39441ef80b61f220f6c1af0e5107ae0ea806a83d324f42e2404380861dca0f3c54708fd079624483a4839b16042b985490bf60d9c01b832509de250c2e189ab04aa2784329813d115906e62228984835b0fec1c58611097d01d634580750d0d049626d81bf024906a636c8728826b2554394408186b6048404041178d661d2a08ac29b07de1d1a06cc0d905d504461fd87a6821712144e64109886a0e72080c917073901f611d877080a322d431981910bb2068413c402b820e01440844009801200ac39c4067800e1c6a015c02b0e7611cc394807d00ce03543d685a308e603543d685630aca15c408085e70e8211cc3e588d305ae0ee419381bd0242218c38c410384a6208a080c3b705ae1f2c3a040d58bda18843118807076d019e03e88010e521eb42b8806680fb0bcc0f680cb08e6255c03e805b0c1e1ebc44c897480fb11cc3ce89570682016c30f8473071a1d1c081873c80f706a4022402b8e761b5c08881c30c3e0bb4394807b01aa00ac04f87470e7a16ac368807d0c261b52015c33d067611cc1db85ed099a0b1c161802a81ab1ca4176833d067611cc4a080d5076e17b41c784cd0f5a05941b081170269035604f807d8e8214ec455407b88e61ee44df86470bda15c43708067813e1d0429d84468013002439d406184a21f6200cc3b703ca0ee2004c61f021611cc18a81e703d200643d685ed0bc6016c311890d076e0f5416b8721026e04d4416816501aa05bc16382c9035a216c20a898307a6001400483030622013c0dc8061039a07e2030c36703d5006618a81e908e618e4080801912ae240403d81ed0ea214041c68115001607bc416806100ce082c03e826f028e0a2c49141ef88e60c540f481010032240403d895703da1d4408a800b0cfe0e3431c84150c22051a0f6c47312ae291a080c47306b20d8437083b9105a079200cc315067e11cc08083b707720e2c1c78415105a05b4098801900c2019408b401982da04c419f801910b6)) (q (ReplayFast.packedGroup 6 0x136c232813700be1c84523418f8186032c005410382f21d12041c741002a17ec29d857f0c2a004c26985ab0fda0d744b04061802a18543a08843054e05c42bf88f70866004c39c806101060fec049c29b0c1e043409088a905620acc47981e100b2030c09b4083802a18543a088430afe23dc219873900c20a9c009806f82e20a6c086812111e601641308091026e131c0618083051a002a030c0150c2a1d0444381ad0e7900e610883d70c460fb426683408027005400987ef0e81004e00987410346220c2c181c51141004e081820f0e82160c0d1809304a20c741ea8061068a23143e6806f002600e2049c18f0e82024c0e2c0090e8901a603482d2831f040c3a081a3041e160c1ea86f700ce1d042c1820f03460f5437b80070e4e021e33580868207040c3a080150eea0944107858308be01842d7836513fa23140c787cd002625dc4d481c501521a7a081c7390e82160c0d1882503ce040c1a787270f561da2081c7410b0600540d18825041e17ec24383dd10ae1a442d7880509e6040c2ed83bf03ca0c220f3c7410b06068c10784f30bba022c13241538b42144443b82450971048e1fe862f02a502ae35f86c30d6e1a0430d848b12c101ae04680f6802b0cac15080150e820cac055812303ce0a540a183f70e3204340af815702ca05bc0c5806b0cd220ac01041e782460cac00a874103ce0a560ce815e83cf0a6c38c415f8afe242429d890f0162108200ac74106560a542a18123033a057c2bf88af10be209c4af84f3121211142ee86b7111209f437386b9002a0b9c0f38367049e16c42e242958656048c3a0858b05290a86091858b0e810a56055812309760a8437b873b0e3205b414a80c705aa0af402f837700b2198a150c6f705421c6225dc7410656048c107815e81eb035c07a85a4830f06740c3432b86d20cac3a244958dd21dba1e1c3ef08ea0d02195c0ab10da1214280419982ca141a055c1990e8202ac3a2419983320a8c049874085bb001c38e419983320f0a132c8650ded066616e820f0e8209940cc8718859f050c16740a7888602bc053865085bb234c3a042cf890a0b3a16ac0c70cf109960b682a1090a0b3c13282d482130fa416e81090d0a10fc19544219402073c48743ed82520fb21ebc6410cb6190a0c3c3e90172061a148c0370efa060a0e3c291119a0a3a091c3d70246050c4368499059e071c24f84bb0c850f5e1eb812308420a841e1c6f70e82160c29d83c287af0a7409184990dee21b4483846d07ae1086091886d09321082091c49901e2048a048c0590996024409b41c7838e0b3a091c7450e8202ac091871883af03940ff81d704de259a091c4990e82050c24a812309e305c416844958a86126412482930936127c2bf894a88ff19c424d85ef09b10e1e0ce838688f311fc233849509490dd61ba88ce88c312640bb829d02860b3a20ec47f057a13e2201c4670b750aee14e804284e70fe40e582ba801b0034139862d0bc10fb6145834087a321b4354890686570fb416e85410d261d342784169893203c639f814309320a6c00383f902d20f440e587e30522100c13884d9083a03c211fc3f9093205c40a1829b05a61f6c24d84a7093e17bc233823f0ee5043612f829b0595025e1028409018e11e4230810d020e04c419580970726131a230c2050812031c230451387d21fd2261c3f7016a21942b484c304d609b421f89c482a711cc1c588bd02a6032c3118951001514462b285630b41047608e84d888db11b4321447d82da04dc082812f07de216a02fc47100be04da09ac5310b5611f2021c13502ca05bc14980428a0f05bc035426584ca0af215dc2bb052114063208643136e0a2c27fc3ef068113ee1ee8928893b050c1fc84a487530ea417d87af0939082627081ab062e08244f7420b806e0c920ccc199041513e625282d30912099a27bc14309320b4a27ac05d018a04da274c3a70b8213840a444e78a8e1d4c2a487270a761ddc298802289cb08141fd81710ffa04da230c46108f11376063867f058d136e310828b03ed11863908136875f0ebc4714111883a118408842bd857a0aec03544d987f2050c253433d87d20f743ab4153867a054c07c42d5854205b416a44cd88ea191a141c05f0505132e02c81328987206c13e400f802a003c19244c18196167a25fc1d50fa911e606382050771054e0a984a2817709fc13c80bb04d61e42020c041018a043208cc11908f1033e08c80ce825f04bc382413382661c12236c46d0e0911ae235870488b7116c382416582ca1c1202cc0590e09017602e8704824f049c38240c5818a1c12065c0cb0e0905be0b7870488e711cc38240bf817e1c12061c0c30e09017e02f870488e311c4382447588ea1c12089c1130e09128e32484a2897b19242df44b98c9216f2259c6650e8d129e32f8746894b19743a3449f8cc21d1a24dc49b0e8d12664c68746892b16cc3a342bb85761d1a15ec2bd0e8d124624f8746891316dc3a344858cce1d1a23fc6070e8d11de313874688cf18943a344618c121d1a1fcc60b0e8d08ee0ce823a839b0fe40e6403f8c0a00fa0f9c60103e507c630081f0875b09c41d64385800a0e1222fc5491109115e300851082bf0fa40af43818bfa21d20b9c05b02e50c962a3832480ab0a8c02a40618a7e0182105c53f041504963008124810b) (ReplayFast.packedGroup 6 0x10240638205033e00e2132c7b70e4d098e2a4843084c3240c051425d81860eda029c59f00ee0d0400581b50b1a030c02940038752000a121c979000509062748002802f005c26142098412000a11ec3e3000505ce0b9800284770f3400141a98352000a11cc425000508d64d08002808b011400142338472000a113c3830005088e1bd800283a3074400141b38366000a0f6c1ed0005008e0118002835f06bc0014211847a000a107c2270005080e12e8002821f043c001420185fe000a0fec317000507e600b8338835706ac00141f58406000a0f5c2010005079e4cd800283cb07f400141e1935e000a0efc9bf0005051e0a3800280f701ec00141dd864e000a0bac1750005076e40b800281b3005c06c41cf88d2000a02dc05b000506d60da8002839b0e9c001407f80fe000a0e4c4350005071e34d8002838b250400141c39222000a0d8c4df000506b63fd8002834f247c00141a58a9e000a0d1c83d0005067e50b8002833b213400141918322000a0c9c2b50005061e41080028273005c09c417f866a000a0bdc1df00050596160800282c30ae4001415f8ea2000a0acc79d0005053e41a8002829b0a7c001413b852e000a09bc7eb000504c640c8002825327bc001412392ae000a090c6ed00050476144800282131424001410389fa000a080c1b1000503f617b800281f3005c17440dd802e0baa06ac263000503062cc800281670be400140af85f6000a055c5030005029e28280028147142c00140978a1a000a049c4e300050236270800281071e0c001408185de000a03bc2f3000501d62aa800280df053c251406d848e12e4293406b893211dc08e405d836e05c40988137029a017402c88f3125a002c138806e80c3000c0118080807305dc20480c7040a04c43d1839306a2131a017c00309be20f42a7818b03b9005e2758002802b001c14e83ff0f3203a41c284c502f5004e2c68744801b0f2c322400386d200bc39d807500720fdc00a874100c2076c03a8061002a17ec3a0803907ee00340098473041e18a4017819d12be000c2b88581039a191439c80170c26048c06a82ab0e7a027c3538659100a21440d3824080c301d400a8013007200342fd874107ee11cc107806109a616ac0fa806b090e20a41e086d1077a079403e8613118201da035c0150bf600e42d5810b041e1d04269838103ea1cf4308806b0ae227cc40a85c7060e0d941b6822f015501ae3a080150c8a1c642f78613053625ac06e4061801a004c23982b700ea03cc307806107761c6412f829b0242024c161803080c30034009806b051604a42b8801500ea00e410786290e7a048c39c83670b8a172c00185a90492062c38c83410536048420c81f9005a0182035c4730c8a1c642f786210c46097c14d877306820ac414140038e82004c4908a01121e13cc46882ab0142135c0014031859605940e3400d8e8a01d401c8741005e003404b82950e39003603a80390e820a5404180a30e82005401c80750c2a0fdc2fd8437012e083c059881f006213542798193034a09dc006813b00d62354345884502c201b407e406b80720fdc00a802f090e12ac03583888063005401c87410166207c22284370c2a0fdc2fd824111121ac401888d50d160abc0af827710a100c6360801500721d04059881f086e0fdc24384a90956029c185871b063e00c40e7842101ee13b4006808d0445029e01c80150902121c07c871e812f005401c8013014d01d601780970dee01d439d4097812e1bda053c29b065a010a04bc0130072005403cc32d057501d6239801302da031c09b80750e4220fc1db85ed058d01d606384730816035426e406180720d9c1f9874106460c9418582db133d014e0ea83b6805f00bc00a85fb0e8200e41f4853b00ea014c221815d015e225c3e2894911661e1c2ef82e511de27e43278845046e08c411a895b0b8e029c277817e80a700e41f487410a7600bc03080b500a61db41a683d500f2064c0d284ed01821d0400a85fb00720fa43b68075005e056c04b40c18e8200e400980150bf60fa429d80c102121ce438c8075122a27e424380770b8e1cf411987aa8183040406040e183e613ec37e402f8e8200bc07041018e82061c01c40e18dee022c060c74100720fa429d819d033e0304054c26d015209f2060c03907d200543a0853b00ea257c030801302020b8c36786ab0175018601c80150c2a1ecc3a0403980c200e439d40b38afe1d0201cc0b3002a1d0401c857f11ee150c0e4839b12ed02ce1b4803901661bdc00987450cd60aea059c741033a150c00983f101660304432405387e21d0400980530bbe219c17284ef018312540dd40398e3200e41b481710026046a01cc3690026040c393866b0071028e00a87c70e81025e42880a304861e42030c06106d205dc14e809680df24ec08981ea80c301bc03087410a86005430a819d0bf607641cc885f0afe0e1c4ef882712be10cc1a58a1f05ae114426885dd083609f411d864d013e169c447815880df01bc0e1874480df1d04030819d002a1bdc2a1801306d208140b8806f013e04dc09884e503461c8402c814d0ed21d4c36688f3110e10040c1406f80261d0413e827f0bba12544bd8738807b0304070803c80c31c6408187410afe01842038013002a207c47b82a70866020c0374061800e018408141a38026))) (q (q (ReplayFast.packedGroup 6 0x110419682bb054a2382015c1a5053a001c00181b1012203a4071802b074206a41a4409182da0a74307800303621d5c1ee83e50b4e14844258303055a0f1406b8967065203143d74015802a1d12040c60f036212241ec4015802a018407f4023854e144c0994015802a050c001802300c205cc24c8479018602040c083a0810312640a1860f000613c412d82590122020420984d9093e1e4c2f785ed0532147c1e9417380c2052c01d4023804600ec0b9818180ae05c4001884e82e7008c0a5402f82e200ba00ac01500cb1d1434e80610006032200ac01502e21d14001803b00ca04b20b5c271051904b602b884e805f00bc096401582d600ec3a2844100060e4400a80570e721c6437b8037030204b20b5c0030ece008c39d89270e89052e38c86f7016a05aa04bc0fd0366025a099c41f0ebd030602d80c108a9048e335805b08d9046e335810e820b07e430d855e81ff000c073c91d0193034c38e401591ee15c400a40c388b611ac1a0409182e21264264808182e2126424d809105260af427840659102046a02ec4230231014e02d8645000606c40d68357030d00f604080968077000c39d4025843a08e200fc05b0c82191400181b1014600941ab82fd075e077400f82c505920a4c0738104802b000c0f6825f002a0802017c0570e7500ae0d881a502a50056012822a800700f406480030cd605ca001c003007a0324029805d00b600bc14e8015090a1364250814b00ca1072001c03d00b6032430780ff000611bc02e8399005609a41a0817b0316002413c402b818600bc00a830f053a014c01e860f01fe0bc40ba803b06fa0eac01580d708961cf207fc03d01fe0326307805b005e0e3422e895102ea09c4064800a81ff016c322812301820d02064c0c90469030e02e81c90079017602e803d8e8a00f4029815e807b1d1401e81430186014c131802f0e32034c0b680c705d9030e017829d0816076c0d181ab036608842cf82cb03ce03fc38b406b82be1d12029c007005d00f63a28881007a15c40178053092e00e2029c32d092e0aea01ec02f002a076c18781b103fa0a743d78045007a0892022c32d0b1a0aea017c053005e0f44029802f0dee016c022860f0286121414484a5094e169c240806b0ae2117c38c406b87ee016c065863f086627aa017c6f70186014c0a18061005e01ac24c847903121c9c0c981330225064e030872703b6044a0c4c06102bf047c38c41338346101c1808341059a067c1aa8027019a05c4267402f80c2030c3078051005d030e029814300c2030c035849908f204cc09dc0d5068104ce0af81910c1e06c40ed81fd0146062c09987270ea60d04005818308c609c444888c28267057c0c881fd0b3e1c641a0800b08c6034c12e40c380c2014c38c80c301aa0474099813b0ea60d044e4820b071a11dc3e082d712a2063c00c413b80a615e409d88990c1e06c44a885f704e20d0400581d5015d04ce30781b1034606ac0d9859f023a0354099813b88ee0d02099c5f704e204a2061c0610e32183c1cc81b103b607f4061875304160b5c05189c90356002c0c7859f04e20edc2fb84671429030e0d881fd03b60fdc0a1860f0af21ebc09985f708ce11dc0af80a30322062c005873906820a44061815700bd04ce1c6859f027602c60e981ab048e0d02029c0530dee02c402e410382a21c62058c3990012016c02281030ae21e7c0e482630e32065419d827f016208644b6845e8207016c0fb80110197016c239864480bb06c430781eb0406016c22e846f0006028c104834080a71bdc307805311020184017c72700ba1d4c0ed8571005d0176030826480a71d14081860f0362014c2b888f7103e10cc153805d02e2032c061800b032609bc0e981ab031210bc10f813280a70184029806d81a61c62029c1b100a610a40fe87af00c2081402e80c3001606ac39c8719014601b416b83030505014e0ed81a30446035408e805282071bdc14580610206143c0e1c72702271edc3a9410380c20a2c1cc81030e4e1d4c4e4854d022615c406a811d142a0d04105836712720e3416b85c5060600641d885a7031e10540e981c282271d4c03087270c1e0e640d881fd041624e416b83030146062c0d581830016063c0de82710032149c2cf85f70ad62852037c27107160a5407688ed00de0272081c061051615e4089857101aa047447b8433015e0a5c20a830f06821f541c680c30762002c08180da852f02bc30781b1052e0a540c9429784de0a5a057c0af0196006214bc11d03a2074c39c84b90e3224e418181c2822715e414581b103fa044c20a830f052e0e3c06183b308661cf41ed8738852f1ebc112c12900db183c0d8800b03a2074c0364113836207f43d7857900c20a2c378860f071608940d582950252030c076809d02261ce438c84a30d9224e214ac00b03aa030c1d68018844b018413181b103fa1ebc49b85790c1e028c16b8225001607440e982470972070c18189810e71089605180b30716030c07683ad013a0d04089856d05260892146c1290145014e0d9805285170a2c0ed85710046183c1da8727005f139c017428b8e8a068c0d981ab03b6047406a805283930e640048077034a068c0e281c903161a941a04289890a043a017c251129600ba141c54d064109f606986f480a30a94503805084db028c08e83408073) (ReplayFast.packedGroup 6 0xc0ae89eb03e212d2004c6f50e3e057400883df001210cc0f5401b800614c42d580cb041e1c6200bc07700b60e2c0ac82270c221174237802b068217dc0bd80270f5d001600a80170732001400480110ded001603d8473031e001200ac745003600540118460802b006c00a8041055206bc0734041842201dc01180150552088c153826111c206cc219859f03e9006e00d8015123a1cea016c44d0e75006e001802d0626008c20381b500ee00540208059003610cc23182a7023e235c46e809f0316261c136401b8046126420381b500ee00540fa88bf033e17c42f6838f019a006c013842b0662028c15e83710d761292020c003005a0c4c011801500b2010421982a70092120c37a40498046118c24c8407036a01dc03a817f065e012425b82bd093e0d042b1814e8083101c03b81f5033e17c41c7809f019a009c05182a70081016601180150c2a0164219878880b31854203807703ea067c2f8838f019a009c05182a70f4900b600a8227013e20440ac40238e8a008c00a802d054e001c28980c8805b08441538077089218dc2b880a303162372011c745002a008c2bc827c80470054011801508921b8c00b40158e8a00b4045811f0029015e1288134802b000c00a802d011614e420682bb0932185400182bb09320a740b885ab12620ab44b082cb0902092414985c901ca0d8c0838155024e131a016c02d0e89014e24c814309e2096c149849b09b2100c24f402d802a014c08f802d005d014e02b81ef00ae014c0af405780761c62029c2a50b0e18cc31b85d9086609ec39d809f000900b603b8407040a088c1dc84c10761005600a802d00a6239c3a24047853a184407488eb080a011c49a83e680a7000c00a81af02da0a7415d832d07f2050c01ec2cb04b6075c149402d800605b4029875f038e102c06387270a7200f40ca825103c600b4357403d82da00f2029c053023e015c119873a80af161c38e807708160a941ad863680a705b439d803d80ee102c063821103ce017c25f838f025209b200ac745002a07bc00a874507d200ec18a84410e661bdc38c80b50ad209d440481850336063435e80f8807701d412f81ed053607ec3c581cb11e606640864015802a1cea012c1ed00ea035401e4015802a1d14012801f0075010605b827a8077000c0498077035606440518439071a07542b8815901061c6401a83f908ee051a01ac00303e62052012c01f031e01dc113802508e2075401a83f900560d0408e84670412028a01ac0030c2a20da015c08d068100961db85f1071a167c0fe823b02750056001807b0bfa0054012818f044e09040028769020205242cf800b0aba053c2b382710ae214c409083f908ae121c2d5882900fa0f04085814103d1009600b801f80a21bda00bc29b00f601d412f81ed026207ec09b878b0016072c2f280ea800b01ec03b8004802b1e140c78226800b07341db81010b3d000e00b800700060054002801f0e7602e43728718803b0a8c00e401f8c1e06c4101811b03d610cc01d83e901720e7c1d1837d05ae05ac0ba401d8a261cea002c015002e0a7400380030c1e048c0b682cf003a0014012826307d2016c0d88719032a094410c81e30e7206f401a8367138621542e585af0b520b642b889470ba21912002c017002a00740b6812303d6001423a812904060a7400181b1003e028c20782fd11c61baa00ec123053a05b41678003003a00940d283150c1e06c40458549043206f429283f50271009607982dd00120654128854904fe19ec05e401d834a0a740d88203035a069c0d4812b03561fcc02c8047017e11f200bc6f700c2005c056801d02060054001860f0dee11ec10182890236043c0f5805302ba105c21980f701ae12c41ef8481022e1bbc1af85f50a3a0afa00ec015002e007437b8061020500760e2860f000606c4101811b03d606a402e87af02e9005e00a801d004a0184131800302461bdc0158041032e0654054801710ca250c0c1826b049626a2015c7490f6e1c72012c12300c21bdc00181eb08660fbc23a8005005609bc058400583d611d41f7820300a6043c3078003000a09c41a082fd02ea05ec04c809b012a0afc512812f0a360092015c7670056002c0d9834102f60b5c47f402b8e921c740058341041606cc16b817a803b00540e2801d090a073c27f81de803b005403080030c1e048c3b3802b00ae069402d803b003a09bc0e980db033a1eec181839706fe0fbc38f82e10c85015e3078271060205d40d3839503c1007600a800302461d9c01581a5036201041288549001603f405581090ae2054c00e85cb08220cda020c0610e3100ae0d2860f000606c410181eb035a06a421982d70f5e05d41be839d0e75005600a802b00821d14003800300ae02042304057854e0a740038003019202e43c7849902ee13dc12c847f05250106032802b802a001c020802b093201ac15d402b802a001c01580410006015c3a28081854a23941d04057828605b414e80070c1e000c1658259052619c40ff82290bde103c24884b30a3e0a1a020c0150e8a220400180410e7500ae00a802b0e8a0694040814302da0a740038057093213dc15d847904ce030c1ba40578076239c020c05702da13d4048402b8e8a00540b6829d00561034020803b1102024614e860f01a2096c12c867101d616d2015c0150056)) (q (ReplayFast.packedGroup 6 0x18544b0848d0bfa1fb41dd87a90e720c141b586031089002600180070c2a00044b0800911021204017800b0e79001e00180050022004c003871b07c20a743f3401380221c64001800507761ea414d87e70e710046045801080130a9c00186150b5617f42238961087a27ec227800880231cf400185310b5617f4000801100260a8c37b80ad04f617642ee8931070201f413f81a10095004e09188810e89004600880010236004c3a28615054e00b431a40138022000408d8745000600040028311054e000c30a838b07f616ac3488635090210cc1af81b71452023c06640118002004438c400b82e200141fd838b040a002c11e84c704b20de2008c00302e2046c002825f0016004c380875f085202d422980108027000c0b88615002324c4156810c8017000c18883fb0716081411e8a2906b205341a084930b2100260a2848e8003000c005853102860fe4000805b090a129c24e84810b4e002414e801507e60d9c4f083c70b910026001800b0002016c242849d0b4e0fe40a184a7090214c400286f100121bdc0ae811513d610cc31f89e1041e1c6a000c00b00260004008806d0e89005e069871a80230fe40a1806b001f000c0b6829d0079000600286f10026002c00a800306ce00141fc83110e321bdc3a2820b1272228c0a5830500021cec39e838b001e004421d8859128a056c06b806307a61ad42408a0f01b900460018037014209dc07a8183006603ec0df82f4801f082c1a9801080030004007843b10b225140ad80de8023000c1b388a313f6281c008800f01b1004e00380130e8a15e437b4013800a001c378800b002a006c00183670536001c1fc8143000a0c440f6825f0596055c0b78199096a278413981cb004210cc24085f50062013c1e480af082d004621d8945066500360c383570155002e001800d001600141f485310022004c00b802300cd005e00186010b56042c1b389f30b9216b42c4857704a627643de8947027a2782009c0f3000a07ac219873900060fa429885ab06ce0d1c2e484b5091601cc009825702c61cc433e4013800608bc118804c8023000c00586010b56042c2988011002a0d9c4f982170b9216242bb87a1042a02ea008c00b001a0fa400a836700220fac37b4011802e1bda006c00b001a0e443a2400d8e8a0114001800b000a16ac298800d0022085c47383a513e61c0410a81ba801b000c005832d07d218042d585310216004c00a836713e600342e487010e4e095412780b5006e082c092887110b219f40be82df12ca1ba408240138536004c021400d873204b437b871902ae0f3a005c73b0016000c00283110f6a0a7439c836f0e79002e005800300b600544f9857101961bdc0ae800c802b001439c400b8e7600540058003000a0c443da836106e6047c00e400b802a006c00186010b56042c00285330de2156400f87530e020d843938035006e27242b8817d0032002c0fc855d1429007e00186010b56001430a83e511b606e400f83730e96270c4d5857513e5007e00186010b56236c240832d000a1bc42c680430fda0ab430a81b906220e2c30883d301ae0a04077829305a2055c0cc822d03a2007c35984330015007e00186010b56236c245810b0a661be438d8035006615d43de401d8006001414e83110f6a01e42c6875306de1da200dc01f0e89002e002818f0015006604981ab014d002e001861107160c440578019001602cc3d7806f01da23b4015842d013900560018005000e1bc414d86010b5614c4196810b0026010c00883a513e6093412985870b1215dc4a38343068d00463a980510df100160088005010e0052008c005002a016c003829d002212141448143093a136400d801d0436077a00ec29d01d20214122828e8037059c0344011800a004400d801d004a1cec18c873c804b00540878203008e03a43088a250be606a43d7401b800600442988007002a05b4023833d0036008c38c401b80060cf42d58531000e03cc0f5843300361c62008c01500ee102c00880250116000c2d585310bfa042c09286e500aa117c2bb80a4804b00541088077040605940d4859f0052269a011c0030b56009200dc1f3114612d425785c9027e0832008c0c708e60ee2002c0050dee005408d812302a205e438c40058dee004400a80050012121402d815d09b212043b384b108861cea008c015000a12140f24009890a016c32181cf0785001600180110012001430087670e7a121c29889610baa186c30e83c11052050403e8845127a27da008c009000a000c30087670b5614c408580110e7a121c14288290da20f0411b8141055e186c0f4830d0d5900460018767002a07ac01d8433002213ec0f9871880231d5c00b86fc80131bdc00287670012033c00e8009002a07ac219802300221c62004c0030c0216ac298810b002a016c00d873b016a0024219843f0c8a15c440a833f095a12a407b865302822452004c003016a14c4004402583e609442e4401b802a080c0f583ef08ea00ac0d4801b0006080c02d83c3001609bc0e884bd040d006e308805b0111004603a801500221b6c15180d7040605840f58025012e17c42f982430232109c04e4017816a080c0f5843307de11d42b483a303160b5c01580a2801315a410988ca800b00540028017000616ac1cc805b0a62006c004820f1442000c3c280e10047) (q (ReplayFast.packedGroup 3 0x400280030dee05a400481c30206048a004c2890e89000e0008007093203c400180050002001c00582a713f6113c188891d0e76044400b80d300060a9c37a871f015a0022005c007000208fc0af80530005002613d88d70bbe00fa003c0030002001c29c80090b56002c12881950432078c2e481c100e2005418d875d0fee21142ea814512c100260018009000e076400080050ab2015c00187ed055a034c00181770a7207640028039001e0bb405f812900fd002600180070a720764000800500121bdc2d58559001609442e385710226016c33581f70c7e003406084590055002e08d87448013000c00280070012) (ReplayFast.packedGroup 0 0x40038461000e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h29 h32 h56 h58 h60 h64 h93 h94 h96 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u3 := (R (R Z3907 u29 29) u93 93)
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u91 := (R (R (R Z4034 u27 27) u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2425682 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1021,Z2254,(R u57 Z3010 57)⟩,⟨(R u71 Z366 71),(R u91 Z1370 91),Z2382,Z3328⟩,⟨Z577,(R Z1763 u97 97),Z2586,Z3958⟩,⟨(R u65 Z840 65),(R u57 Z2070 57),(R u56 Z2765 56),(R u65 Z840 65)⟩⟩,⟨⟨(R u65 Z66 65),Z1115,(R u101 Z2304 101),(R u121 Z3136 121)⟩,⟨(R u26 Z443 26),(R u96 Z1437 96),(R Z2430 u103 103),Z3506⟩,⟨Z668,(R Z1842 u164 164),Z2641,Z3992⟩,⟨(R u26 Z881 26),(R (R Z2141 u58 58) u170 170),(R Z2800 u120 120),(R u26 Z881 26)⟩⟩,⟨⟨Z182,(R u71 Z1167 71),Z2341,(R (R Z3206 u94 94) u122 122)⟩,⟨Z470,(R u96 Z1641 96),Z2475,Z3645⟩,⟨(R u7 Z722 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u60 Z2661 60),(R (R Z4059 u29 29) u93 93)⟩,⟨Z924,(R Z2193 u171 171),(R u56 Z2862 56),Z924⟩⟩,⟨⟨(R Z296 u69 69),Z1220,Z2365,Z3261⟩,⟨(R u91 Z522 91),Z1728,(R u121 Z2519 121),Z3756⟩,⟨Z776,(R u101 Z1941 101),(R Z2722 u181 181),Z4139⟩,⟨(R (R Z995 u28 28) u148 148),(R u60 Z2231 60),(R (R (R u57 Z2929 57) u58 58) u185 185),(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1070 u69 69) u93 93),Z2262,(R u121 Z3037 121)⟩,⟨Z386,(R u91 Z1384 91),Z2389,Z3385⟩,⟨Z596,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2591 u122 122),Z3971⟩,⟨Z859,(R Z2086 u33 33),(R u56 Z2769 56),Z859⟩⟩,⟨⟨(R u65 Z70 65),(R Z1127 u94 94),(R u101 Z2313 101),Z3158⟩,⟨(R u26 Z450 26),Z1520,Z2437,Z3603⟩,⟨Z689,Z1853,Z2647,(R (R Z4001 u29 29) u93 93)⟩,⟨Z894,Z2148,(R u56 Z2808 56),Z894⟩⟩,⟨⟨Z186,Z1182,Z2345,Z3211⟩,⟨Z481,(R u96 Z1652 96),Z2484,Z3665⟩,⟨(R u71 Z739 71),(R u37 Z1908 37),(R u60 (R u56 Z2665 56) 60),Z4105⟩,⟨Z947,Z2217,(R (R (R u56 Z2884 56) u64 64) u184 184),Z947⟩⟩,⟨⟨(R u71 Z330 71),Z1235,Z2369,(R u96 Z3300 96)⟩,⟨(R u91 Z529 91),(R Z1735 u33 33),(R u121 Z2532 121),Z3823⟩,⟨(R u96 Z794 96),Z2029,(R u101 Z2736 101),Z4145⟩,⟨Z1000,(R u60 Z2235 60),(R u121 Z2938 121),Z1000⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1076,(R Z2272 u124 124),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u65 Z418 65),(R u91 Z1389 91),(R Z2406 u39 39),Z3424⟩,⟨(R (R Z625 u5 5) u29 29),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2606,Z3975⟩,⟨(R u26 Z869 26),(R u121 Z2102 121),Z2778,(R u26 Z869 26)⟩⟩,⟨⟨Z156,(R u7 Z1137 7),(R u101 Z2322 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u26 Z454 26),(R u96 (R u91 Z1584 91) 96),(R (R Z2458 u64 64) u176 176),Z3610⟩,⟨(R Z701 u94 94),Z1866,(R u60 (R u56 Z2652 56) 60),Z4011⟩,⟨Z906,(R Z2164 u122 122),(R Z2832 u39 39),Z906⟩⟩,⟨⟨(R Z190 u67 67),(R u56 Z1195 56),Z2351,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z490 u90 90),(R u96 (R Z1656 u94 94) 96),Z2488,Z3689⟩,⟨(R u71 Z748 71),(R u101 Z1932 101),Z2677,Z4109⟩,⟨(R u91 Z954 91),Z2221,(R u57 Z2921 57),(R u91 Z954 91)⟩⟩,⟨⟨(R u7 Z341 7),(R u121 (R u91 Z1277 91) 121),Z2373,Z3318⟩,⟨(R Z541 u67 67),Z1751,(R (R Z2562 u58 58) u178 178),Z3868⟩,⟨(R u96 Z800 96),Z2048,Z2753,Z4151⟩,⟨Z1008,(R u60 Z2239 60),(R u121 Z2942 121),Z1008⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1094,Z2276,(R u57 Z3111 57)⟩,⟨(R u65 Z428 65),(R u91 Z1393 91),Z2414,Z3469⟩,⟨Z652,Z1822,(R Z2619 u179 179),(R (R Z3983 u29 29) u93 93)⟩,⟨Z877,Z2117,Z2796,Z877⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1148 7),Z2333,Z3186⟩,⟨(R u26 Z459 26),(R u96 Z1589 96),Z2464,Z3635⟩,⟨Z705,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u60 Z2656 60),(R (R Z4053 u29 29) u93 93)⟩,⟨(R Z915 u90 90),(R Z2169 u122 122),(R (R Z2853 u103 103) u120 120),(R Z915 u90 90)⟩⟩,⟨⟨Z287,Z1209,Z2358,Z3253⟩,⟨Z494,Z1723,(R u57 Z2499 57),Z3706⟩,⟨Z762,(R u101 Z1937 101),(R (R Z2698 u120 120) u124 124),Z4133⟩,⟨Z970,(R u60 Z2226 60),(R u57 Z2925 57),Z970⟩⟩,⟨⟨(R Z360 u136 136),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2377,Z3323⟩,⟨(R (R Z570 u28 28) u140 140),Z1755,Z2568,Z3948⟩,⟨(R u96 Z804 96),(R (R Z2060 u103 103) u120 120),Z2758,Z4157⟩,⟨Z1017,(R u60 Z2243 60),Z2999,Z1017⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1022,Z2256,(R u57 Z3011 57)⟩,⟨(R u71 Z367 71),(R u91 Z1378 91),Z2383,Z3359⟩,⟨Z579,Z1765,(R Z2588 u122 122),Z3960⟩,⟨(R u65 Z843 65),(R u57 Z2074 57),(R u56 Z2766 56),(R u65 Z843 65)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1123 u94 94),(R u101 Z2307 101),(R u121 Z3137 121)⟩,⟨Z444,(R u26 Z1517 26),(R Z2432 u103 103),Z3545⟩,⟨Z671,(R Z1843 u164 164),Z2642,Z3993⟩,⟨(R u26 Z882 26),(R (R Z2143 u58 58) u170 170),(R Z2802 u120 120),(R u26 Z882 26)⟩⟩,⟨⟨Z183,(R u71 Z1171 71),Z2342,(R (R Z3207 u94 94) u122 122)⟩,⟨Z473,(R u96 Z1642 96),Z2478,Z3651⟩,⟨(R u7 Z723 7),Z1905,(R u60 Z2662 60),(R (R Z4060 u29 29) u93 93)⟩,⟨(R (R Z938 u3 3) u27 27),(R Z2194 u171 171),(R u56 Z2863 56),(R (R Z938 u3 3) u27 27)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u96 Z1222 96),Z2366,Z3262⟩,⟨Z523,Z1729,(R u121 Z2523 121),Z3769⟩,⟨(R Z779 u32 32),Z2011,(R u101 Z2729 101),Z4140⟩,⟨(R (R Z996 u28 28) u148 148),Z2232,(R u121 Z2935 121),(R (R Z996 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z1073 u69 69) u93 93),Z2264,(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u1 Z392 1),(R u91 Z1385 91),Z2392,Z3386⟩,⟨Z597,(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2592 u122 122),Z3972⟩,⟨Z864,(R u121 Z2093 121),Z2770,Z864⟩⟩,⟨⟨(R u65 Z71 65),(R Z1128 u94 94),(R u101 Z2316 101),Z3167⟩,⟨Z451,(R (R Z1524 u29 29) u32 32),Z2439,Z3604⟩,⟨Z693,Z1857,(R u56 Z2648 56),Z4005⟩,⟨Z897,Z2150,(R u56 Z2811 56),Z897⟩⟩,⟨⟨Z187,Z1183,Z2346,Z3231⟩,⟨Z484,(R u96 (R Z1653 u94 94) 96),Z2485,Z3666⟩,⟨(R u71 Z740 71),(R u37 Z1910 37),(R u56 Z2666 56),Z4106⟩,⟨(R u91 Z948 91),Z2218,(R (R (R u56 Z2885 56) u64 64) u184 184),(R u91 Z948 91)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 (R u26 Z1244 26) 57),Z2370,(R u96 Z3306 96)⟩,⟨(R u91 Z531 91),(R Z1737 u33 33),Z2541,Z3825⟩,⟨Z795,(R u56 Z2030 56),(R u101 Z2740 101),Z4146⟩,⟨Z1002,Z2236,(R u121 Z2939 121),Z1002⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1087,(R Z2273 u124 124),Z3105⟩,⟨(R u65 Z421 65),(R u91 Z1390 91),Z2409,Z3427⟩,⟨Z626,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2615 u179 179),Z3978⟩,⟨(R u26 Z873 26),(R u121 Z2106 121),Z2784,(R u26 Z873 26)⟩⟩,⟨⟨Z158,(R u7 Z1139 7),Z2329,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z455,(R u96 (R u91 Z1585 91) 96),(R (R Z2460 u64 64) u176 176),Z3613⟩,⟨(R Z702 u94 94),Z1867,(R u56 Z2653 56),Z4012⟩,⟨Z909,(R Z2166 u122 122),Z2843,Z909⟩⟩,⟨⟨Z247,(R u56 Z1198 56),Z2353,(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z491 u90 90),(R u96 Z1657 96),(R u57 Z2490 57),Z3691⟩,⟨(R u71 Z749 71),(R u101 Z1933 101),Z2683,Z4112⟩,⟨(R u91 Z958 91),Z2222,(R u57 Z2922 57),(R u91 Z958 91)⟩⟩,⟨⟨(R u7 Z342 7),(R u26 Z1293 26),Z2374,Z3319⟩,⟨Z546,Z1752,(R (R Z2563 u58 58) u178 178),Z3939⟩,⟨(R u96 Z801 96),Z2052,(R u56 Z2754 56),Z4152⟩,⟨Z1009,(R u60 Z2240 60),(R u121 Z2943 121),Z1009⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1102 u150 150),(R u37 Z2278 37),(R u57 Z3116 57)⟩,⟨(R u65 Z431 65),(R u96 (R u91 Z1425 91) 96),Z2418,Z3500⟩,⟨Z653,Z1825,Z2627,Z3987⟩,⟨(R u26 Z878 26),Z2135,Z2797,(R u26 Z878 26)⟩⟩,⟨⟨Z178,(R u7 Z1149 7),Z2335,Z3187⟩,⟨(R u26 Z460 26),(R u91 Z1597 91),Z2465,Z3639⟩,⟨(R u7 Z710 7),(R u101 Z1891 101),(R u60 (R u56 Z2658 56) 60),(R (R Z4056 u29 29) u93 93)⟩,⟨(R Z916 u90 90),Z2170,(R (R Z2855 u103 103) u120 120),(R Z916 u90 90)⟩⟩,⟨⟨Z288,(R u96 Z1210 96),Z2359,Z3258⟩,⟨Z497,Z1724,(R u57 Z2503 57),Z3746⟩,⟨Z765,(R u101 Z1938 101),(R (R Z2699 u120 120) u124 124),Z4134⟩,⟨Z976,Z2228,(R u57 Z2926 57),Z976⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),Z2378,Z3324⟩,⟨(R (R Z571 u28 28) u140 140),Z1758,Z2570,Z3951⟩,⟨Z811,(R (R Z2061 u103 103) u120 120),Z2760,Z4160⟩,⟨Z1018,Z2250,(R u60 (R u57 Z3000 57) 60),Z1018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1050,Z2258,(R u57 Z3013 57)⟩,⟨(R u71 Z368 71),(R u91 Z1379 91),Z2385,Z3382⟩,⟨Z593,Z1773,(R Z2589 u122 122),(R (R Z3964 u29 29) u93 93)⟩,⟨(R u65 Z845 65),(R u57 Z2076 57),(R u56 Z2767 56),(R u65 Z845 65)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1124 u94 94),(R u101 Z2310 101),(R u121 Z3142 121)⟩,⟨(R u26 Z446 26),(R u26 Z1518 26),(R Z2434 u103 103),Z3601⟩,⟨(R Z675 u142 142),(R Z1844 u164 164),Z2644,Z3994⟩,⟨(R u26 Z884 26),Z2144,(R Z2803 u120 120),(R u26 Z884 26)⟩⟩,⟨⟨Z184,(R u71 Z1174 71),Z2343,(R (R Z3209 u94 94) u122 122)⟩,⟨Z477,(R u96 Z1650 96),Z2482,Z3661⟩,⟨(R u7 Z725 7),(R u37 Z1906 37),Z2663,(R (R Z4063 u29 29) u93 93)⟩,⟨(R (R Z943 u3 3) u27 27),(R Z2195 u171 171),(R (R (R u56 Z2880 56) u64 64) u184 184),(R (R Z943 u3 3) u27 27)⟩⟩,⟨⟨(R u71 Z320 71),(R u96 Z1225 96),Z2367,Z3263⟩,⟨(R u91 Z525 91),Z1732,(R u121 Z2525 121),Z3816⟩,⟨(R u96 Z787 96),(R u56 Z2025 56),(R u101 Z2732 101),Z4141⟩,⟨Z997,(R u60 Z2233 60),(R u121 Z2936 121),Z997⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1074 u69 69) u93 93),Z2267,(R u121 Z3039 121)⟩,⟨(R u1 Z402 1),(R u91 Z1387 91),Z2401,Z3390⟩,⟨Z598,Z1799,(R Z2593 u122 122),Z3973⟩,⟨(R u26 Z866 26),(R u121 Z2096 121),Z2771,(R u26 Z866 26)⟩⟩,⟨⟨Z141,Z1129,(R u101 Z2317 101),Z3168⟩,⟨(R u26 Z452 26),Z1553,Z2450,Z3608⟩,⟨Z696,Z1861,(R u60 Z2649 60),Z4008⟩,⟨Z902,Z2158,(R u56 Z2813 56),Z902⟩⟩,⟨⟨(R Z188 u67 67),(R u56 Z1186 56),Z2348,(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z487 u90 90),(R u96 (R Z1654 u94 94) 96),Z2486,Z3668⟩,⟨(R u71 Z742 71),(R u37 Z1911 37),(R u60 Z2667 60),Z4107⟩,⟨Z950,Z2219,(R u57 Z2919 57),Z950⟩⟩,⟨⟨(R u7 Z339 7),(R u57 (R u26 Z1245 26) 57),Z2371,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u91 Z535 91),Z1749,Z2551,Z3854⟩,⟨(R u96 Z796 96),(R u56 Z2031 56),(R u101 Z2746 101),Z4147⟩,⟨Z1003,(R u60 Z2237 60),(R u121 Z2940 121),Z1003⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1089,(R Z2274 u124 124),(R u57 Z3106 57)⟩,⟨(R u65 Z422 65),(R u91 Z1391 91),Z2411,Z3443⟩,⟨Z632,Z1818,(R Z2616 u179 179),Z3979⟩,⟨(R u26 Z875 26),(R u121 Z2109 121),Z2786,(R u26 Z875 26)⟩⟩,⟨⟨Z160,(R u7 Z1143 7),Z2330,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u26 Z456 26),(R u96 (R u91 Z1586 91) 96),(R (R Z2461 u64 64) u176 176),Z3632⟩,⟨(R Z703 u94 94),Z1868,(R u56 Z2654 56),Z4015⟩,⟨(R Z911 u90 90),(R Z2167 u122 122),Z2847,(R Z911 u90 90)⟩⟩,⟨⟨Z267,(R u56 Z1201 56),Z2354,(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z492 u90 90),(R u96 (R Z1658 u94 94) 96),(R u57 Z2493 57),Z3696⟩,⟨Z754,(R u101 Z1934 101),Z2689,Z4113⟩,⟨(R u91 Z961 91),Z2223,(R u57 Z2923 57),(R u91 Z961 91)⟩⟩,⟨⟨(R u7 Z343 7),(R u26 Z1294 26),Z2375,Z3321⟩,⟨Z547,Z1753,(R (R Z2565 u58 58) u178 178),Z3940⟩,⟨Z802,Z2055,(R u56 Z2755 56),Z4153⟩,⟨Z1011,Z2241,(R u121 Z2944 121),Z1011⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1108,(R u37 Z2291 37),(R u57 Z3117 57)⟩,⟨Z436,(R u96 (R u91 Z1426 91) 96),Z2420,Z3501⟩,⟨Z658,Z1831,Z2630,Z3990⟩,⟨(R u26 Z879 26),(R (R Z2138 u58 58) u170 170),Z2798,(R u26 Z879 26)⟩⟩,⟨⟨Z179,(R u71 Z1163 71),Z2339,Z3198⟩,⟨Z462,(R u91 Z1598 91),Z2472,Z3641⟩,⟨(R u7 Z713 7),(R u101 Z1892 101),(R u56 Z2659 56),(R (R Z4057 u29 29) u93 93)⟩,⟨Z917,Z2185,(R (R Z2856 u103 103) u120 120),Z917⟩⟩,⟨⟨Z290,(R u96 Z1213 96),Z2361,Z3259⟩,⟨Z500,Z1726,(R Z2511 u33 33),Z3752⟩,⟨Z771,(R u101 Z1939 101),Z2700,Z4135⟩,⟨(R (R Z992 u28 28) u148 148),(R u60 Z2229 60),(R u57 Z2927 57),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2380,Z3325⟩,⟨(R (R Z572 u28 28) u140 140),(R Z1760 u97 97),Z2579,Z3952⟩,⟨(R u1 Z814 1),Z2064,Z2762,Z4161⟩,⟨Z1019,Z2251,(R u60 (R u57 Z3001 57) 60),Z1019⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1056,Z2260,(R u121 Z3036 121)⟩,⟨(R u71 Z370 71),(R u91 Z1381 91),Z2388,Z3384⟩,⟨Z595,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2590,Z3968⟩,⟨(R u65 Z849 65),(R u57 Z2080 57),(R u56 Z2768 56),(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1126 u94 94),(R u101 Z2311 101),(R u121 Z3143 121)⟩,⟨Z447,(R u26 Z1519 26),Z2435,Z3602⟩,⟨Z685,Z1852,Z2646,Z3997⟩,⟨Z891,Z2145,Z2806,Z891⟩⟩,⟨⟨Z185,Z1177,Z2344,(R (R Z3210 u94 94) u122 122)⟩,⟨Z479,(R u96 Z1651 96),Z2483,Z3663⟩,⟨(R u71 Z736 71),(R u37 Z1907 37),(R u60 (R u56 Z2664 56) 60),(R (R Z4064 u29 29) u93 93)⟩,⟨(R u91 Z945 91),Z2203,(R (R (R u56 Z2881 56) u64 64) u184 184),(R u91 Z945 91)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1231 u120 120),Z2368,(R u96 Z3294 96)⟩,⟨Z526,(R Z1734 u33 33),(R u121 Z2529 121),Z3820⟩,⟨(R u96 Z790 96),(R u56 Z2028 56),(R u101 Z2734 101),Z4142⟩,⟨Z999,Z2234,(R u121 Z2937 121),Z999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1075 u69 69) u93 93),(R Z2270 u124 124),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u65 Z415 65),(R u91 Z1388 91),(R Z2404 u39 39),Z3412⟩,⟨(R (R Z620 u5 5) u29 29),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2594,Z3974⟩,⟨Z868,(R u121 Z2100 121),Z2773,Z868⟩⟩,⟨⟨Z155,(R u7 Z1135 7),(R u101 Z2320 101),Z3178⟩,⟨Z453,(R (R (R Z1574 u27 27) u29 29) u32 32),(R (R Z2456 u64 64) u176 176),Z3609⟩,⟨(R Z699 u94 94),Z1865,Z2650,Z4009⟩,⟨Z903,Z2161,(R u56 Z2815 56),Z903⟩⟩,⟨⟨(R Z189 u67 67),(R u56 Z1189 56),Z2349,(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z489 u90 90),(R u96 (R Z1655 u94 94) 96),Z2487,Z3670⟩,⟨(R u71 Z746 71),(R u37 Z1913 37),Z2676,Z4108⟩,⟨(R u91 Z952 91),Z2220,(R u57 Z2920 57),(R u91 Z952 91)⟩⟩,⟨⟨(R u7 Z340 7),(R u121 (R u91 Z1276 91) 121),Z2372,Z3317⟩,⟨(R u91 Z538 91),Z1750,Z2560,Z3866⟩,⟨(R u96 Z798 96),(R Z2033 u39 39),Z2748,Z4148⟩,⟨Z1006,Z2238,(R u121 Z2941 121),Z1006⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1091,(R Z2275 u124 124),(R u57 Z3110 57)⟩,⟨(R u65 Z424 65),(R u91 Z1392 91),Z2412,Z3445⟩,⟨(R (R Z651 u69 69) u93 93),Z1819,(R Z2618 u179 179),Z3980⟩,⟨Z876,(R Z2112 u97 97),Z2788,Z876⟩⟩,⟨⟨Z161,(R u7 Z1146 7),Z2332,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u26 Z457 26),(R u96 Z1588 96),Z2463,Z3633⟩,⟨(R Z704 u94 94),Z1870,(R u60 Z2655 60),Z4016⟩,⟨(R Z912 u90 90),(R Z2168 u122 122),Z2850,(R Z912 u90 90)⟩⟩,⟨⟨Z285,(R Z1203 u32 32),Z2356,Z3240⟩,⟨Z493,Z1712,(R u57 Z2497 57),Z3703⟩,⟨Z758,(R u101 Z1936 101),(R (R Z2694 u120 120) u124 124),Z4132⟩,⟨(R Z966 u67 67),Z2224,(R u57 Z2924 57),(R Z966 u67 67)⟩⟩,⟨⟨(R u7 Z344 7),(R u26 Z1305 26),Z2376,Z3322⟩,⟨(R (R Z569 u28 28) u140 140),Z1754,(R (R Z2567 u58 58) u178 178),(R (R Z3944 u29 29) u93 93)⟩,⟨(R u96 Z803 96),(R (R Z2058 u103 103) u120 120),(R u56 Z2757 56),Z4156⟩,⟨Z1012,(R u60 Z2242 60),(R (R u121 Z2945 121) u122 122),Z1012⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1112,(R Z2299 u173 173),(R u121 Z3132 121)⟩,⟨Z440,(R u91 Z1428 91),Z2427,Z3505⟩,⟨Z664,(R Z1839 u164 164),Z2639,Z3991⟩,⟨Z880,(R (R Z2140 u58 58) u170 170),Z2799,Z880⟩⟩,⟨⟨Z181,(R u71 Z1165 71),Z2340,(R Z3205 u122 122)⟩,⟨Z467,(R u96 Z1639 96),Z2473,Z3644⟩,⟨(R u7 Z714 7),(R u101 Z1901 101),(R u56 Z2660 56),(R (R Z4058 u29 29) u93 93)⟩,⟨Z921,(R Z2191 u171 171),(R (R Z2857 u103 103) u120 120),Z921⟩⟩,⟨⟨Z293,(R u96 Z1219 96),Z2362,Z3260⟩,⟨(R (R Z519 u3 3) u27 27),Z1727,(R u121 Z2516 121),Z3754⟩,⟨Z773,(R u101 Z1940 101),(R u37 Z2706 37),Z4138⟩,⟨(R (R Z994 u28 28) u148 148),Z2230,(R u57 Z2928 57),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2381,Z3327⟩,⟨Z573,(R Z1761 u97 97),Z2580,Z3953⟩,⟨(R Z833 u145 145),(R u57 Z2067 57),(R u56 Z2764 56),Z4167⟩,⟨Z1020,Z2253,(R u60 (R u57 Z3002 57) 60),Z1020⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425682 ok2425682)
