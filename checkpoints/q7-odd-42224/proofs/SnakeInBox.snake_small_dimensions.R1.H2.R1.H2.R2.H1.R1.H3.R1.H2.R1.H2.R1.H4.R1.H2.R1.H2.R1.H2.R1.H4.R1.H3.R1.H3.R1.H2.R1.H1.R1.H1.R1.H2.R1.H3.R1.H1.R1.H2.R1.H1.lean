import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2304816 : Store4 := (node (node (node (node (node (lf 155653) (lf 132503030833321) (lf 68725718556701) (lf 3326211)) (node (lf 1269907) (lf 105565599924380) (lf 15772442787) (lf 12214919222)) (node (lf 4228112407) (lf 15369609413) (lf 13429788191944845393964) (lf 117659019165736)) (node (lf 127005875298467) (lf 5839167571) (lf 2072821) (lf 15033172035))) (node (node (lf 1122439) (lf 3959840803) (lf 139103053717661) (lf 3195163)) (node (lf 47832447000599) (lf 69823216705591) (lf 4353927053985891008550) (lf 15436144742)) (node (lf 35736342732825) (lf 127557309071496) (lf 139104127393965) (lf 123156845821996)) (node (lf 101716168335497) (lf 50583441154116) (lf 16376463544) (lf 15301640271))) (node (node (lf 42334217805837) (lf 855785096552530086) (lf 123710025162911) (lf 3244363)) (node (lf 17593863946248) (lf 140200551833775) (lf 132506789404841) (lf 117657945423896)) (node (lf 123708011454621) (lf 7315497029) (lf 8855513644349823500462) (lf 16107618358)) (node (lf 59376849494028) (lf 53332287348821) (lf 16980598971) (lf 139652204838996))) (node (node (lf 1187857) (lf 1531963) (lf 123710025212065) (lf 3211631)) (node (lf 10404369013426501148690) (lf 869299194036617376) (lf 7315742763) (lf 116558702215196)) (node (lf 11544101026) (lf 909391) (lf 974899) (lf 12885450816)) (node (lf 16040452263) (lf 14698569883) (lf 572024230805094494) (lf 16108011622)))) (node (node (node (lf 1335443) (lf 106114751733905) (lf 139103322218715) (lf 3178765)) (node (lf 10537345171) (lf 1564735) (lf 59930430971973) (lf 12886007872)) (node (lf 14966595743) (lf 1630279) (lf 139104127639781) (lf 16107503656)) (node (lf 8486322024707295297670) (lf 14698586323) (lf 16980549845) (lf 15435874371))) (node (node (lf 1122313) (lf 12550824099) (lf 1826911) (lf 3195179)) (node (lf 84023517546408279781031942) (lf 96114251522628260181950494) (lf 131407143526567) (lf 16912539772)) (node (lf 35736342700049) (lf 1794253) (lf 69826438324327) (lf 138550008840236)) (node (lf 32438747504683) (lf 1761367) (lf 8523849851) (lf 1966159))) (node (node (lf 95118293082253) (lf 855784546461073558) (lf 140202699579551) (lf 3178833)) (node (lf 48380659310600) (lf 1581121) (lf 16175145189) (lf 16107372568)) (node (lf 123708011454609) (lf 14027432133) (lf 132507192107217) (lf 12482797626)) (node (lf 1433647) (lf 1794139) (lf 16846250171) (lf 16107880534))) (node (node (lf 5435957257) (lf 549473243359494170) (lf 123709957996704) (lf 3342703)) (node (lf 51129505521677) (lf 811075) (lf 16040960235) (lf 126454307012636)) (node (lf 1368103) (lf 1958095) (lf 811091) (lf 116561118134336)) (node (lf 35737416622121) (lf 68725987057755) (lf 572022031244836926) (lf 17047617662)))) (node (node (node (lf 872488965) (lf 7084346957107568115856) (lf 123709890928845) (lf 3211535)) (node (lf 14228324498) (lf 69823350956091) (lf 130307766132933) (lf 14228185172)) (node (lf 14966579351) (lf 8486466157489704943750) (lf 132507057823949) (lf 102266124582956)) (node (lf 57727112241161) (lf 14698569875) (lf 8523800631) (lf 16912449603))) (node (node (lf 9740061023700435124228) (lf 279253416822489110) (lf 69825364451415) (lf 3350935)) (node (lf 118208171548823) (lf 106115691372719) (lf 1071984270166769830) (lf 92369177608216)) (node (lf 87046200935750735069642768) (lf 1794243) (lf 132507192090855) (lf 13087719478)) (node (lf 10994736874783114616866) (lf 4353854988144777773078) (lf 8523833451) (lf 17046683727))) (node (node (lf 1433745) (lf 101717107875993) (lf 1843297) (lf 3342673)) (node (lf 12416458905) (lf 4362584096) (lf 15638241449) (lf 94568469331996)) (node (lf 441380254091886627) (lf 15906480325) (lf 1085498367919587536) (lf 116560715481146)) (node (lf 4228243499) (lf 6376087579) (lf 8389607532) (lf 126458870415456))) (node (node (lf 14026940553) (lf 16980123835) (lf 6778806307) (lf 10200743943)) (node (lf 1286299) (lf 1859779) (lf 68726792478821) (lf 94569274638376)) (node (lf 56628003282983) (lf 16174948557) (lf 2007251) (lf 126456722931776)) (node (lf 35737416572945) (lf 53332555767885) (lf 140204511707326) (lf 35737416572945)))) (node (node (node (lf 73735) (lf 417827) (lf 123709890863261) (lf 3326223)) (node (lf 30238247673875) (lf 69823350956079) (lf 4353927054535982596166) (lf 15033491552)) (node (lf 35736342749213) (lf 127557309087940) (lf 132507057627309) (lf 11543371820)) (node (lf 57177356419080) (lf 51132995625029) (lf 16443580601) (lf 14227767375))) (node (node (lf 11342651529) (lf 531458844581478422) (lf 105785658223678075989245982) (lf 3227975)) (node (lf 6715326495144419672198) (lf 140200686117023) (lf 15638257893) (lf 105563317338136)) (node (lf 123708011454623) (lf 1679437) (lf 132507192058031) (lf 117659958689846)) (node (lf 59926672416811) (lf 122060220809414) (lf 8255135803) (lf 125358553464916))) (node (node (lf 1433759) (lf 12953526441) (lf 436900847076180000) (lf 3318163)) (node (lf 32437673631771) (lf 106115691389105) (lf 1908905) (lf 10469531676)) (node (lf 15235113123) (lf 8707854109071898083468) (lf 1085497268139327664) (lf 126456320278586)) (node (lf 16040468655) (lf 14832853147) (lf 1139548161054703836) (lf 126459138850916))) (node (node (lf 7674638256168252833928) (lf 12953428125) (lf 15772459235) (lf 11275395112)) (node (lf 2214846491) (lf 55531042021381) (lf 68726792429613) (lf 13087604776)) (node (lf 100616656707747) (lf 15101206673) (lf 2056371) (lf 14227767363)) (node (lf 106114751783081) (lf 53332555702301) (lf 3195139) (lf 106114751783081))))) (node (node (node (node (lf 9518817198302440767492) (lf 106114751766673) (lf 105180088500219139439820828) (lf 3350935)) (node (lf 1466515) (lf 138551351525532) (lf 8634112179769926238370) (lf 12482723847)) (node (lf 6375596055) (lf 15369674949) (lf 132507057873125) (lf 123156577386536)) (node (lf 127005875364007) (lf 6107603027) (lf 2007269) (lf 15033983072))) (node (node (lf 1237127) (lf 12550856883) (lf 139103053652125) (lf 3277083)) (node (lf 47832446984211) (lf 69823216705567) (lf 131407277777095) (lf 1966087)) (node (lf 53328528777241) (lf 12175328519692063703106) (lf 8855504637150434525356) (lf 125355869110316)) (node (lf 101716705222793) (lf 14295916741) (lf 1900728) (lf 15302516836))) (node (node (lf 9887797112474236461060) (lf 855785096552530070) (lf 140202833862815) (lf 3260747)) (node (lf 48380659310614) (lf 140200551833759) (lf 1908967) (lf 123155503644696)) (node (lf 106113677861009) (lf 5167947789) (lf 9372026984762365821102) (lf 138550679928886)) (node (lf 11879686315) (lf 48934106603545) (lf 17114816747) (lf 123159664394326))) (node (node (lf 1140957193) (lf 34638576050203) (lf 123709958095056) (lf 3260783)) (node (lf 102815008776339) (lf 565315) (lf 7449960547) (lf 117658213859356)) (node (lf 15302197410) (lf 1712335) (lf 1007715) (lf 13087801408)) (node (lf 16040583343) (lf 9224371956933029675162) (lf 572024230805094462) (lf 138553901154406)))) (node (node (node (lf 1597587) (lf 132504104607913) (lf 123709890977949) (lf 3195149)) (node (lf 14295441555) (lf 35738356244535) (lf 59380608049250) (lf 1597575)) (node (lf 10671579287) (lf 12027664488512300269574) (lf 130307900350637) (lf 138549740404776)) (node (lf 1384489) (lf 14295916691) (lf 16443547861) (lf 15436636262))) (node (node (lf 22541666164741) (lf 12550824083) (lf 69825498701915) (lf 3309867)) (node (lf 100615582834835) (lf 106115691405487) (lf 1071984270166999238) (lf 17046683655)) (node (lf 53328528744465) (lf 1925325) (lf 69826438291503) (lf 139649520484396)) (node (lf 32438613270563) (lf 52232641470487) (lf 8389615723) (lf 1966287))) (node (node (lf 112711552966797) (lf 106115288719529) (lf 8265145767599913156766) (lf 3211601)) (node (lf 12416393367) (lf 35738356162593) (lf 16175145189) (lf 138548666662936)) (node (lf 7084274890716363292816) (lf 14832771277) (lf 132507192074417) (lf 13087752250)) (node (lf 3288719399) (lf 6376104027) (lf 16846119099) (lf 138552827412566))) (node (node (lf 3288604689) (lf 9224227823600260169882) (lf 123709823778976) (lf 3252619)) (node (lf 50579682598938) (lf 1614019) (lf 16040943843) (lf 16107405340)) (node (lf 30239321546787) (lf 1712209) (lf 549504032302579762) (lf 117660629778496)) (node (lf 35737416605737) (lf 53332555816989) (lf 4686022498755334094910) (lf 139654889193596)))) (node (node (node (lf 4630585349) (lf 8855234388183685070992) (lf 139103322218709) (lf 3244303)) (node (lf 14228357266) (lf 35738356211759) (lf 9003074085041039229124) (lf 14362001415)) (node (lf 14966841503) (lf 15637995717) (lf 132507057823917) (lf 105564659515436)) (node (lf 57727649128457) (lf 8043744303020015894674) (lf 7986798679) (lf 16913031292))) (node (node (lf 92919001391241) (lf 531458844581576742) (lf 69825364418591) (lf 3178821)) (node (lf 118209782161559) (lf 106115691372703) (lf 1071983720075411622) (lf 94568200896536)) (node (lf 123705863954589) (lf 1925315) (lf 140203907735787) (lf 12214460470)) (node (lf 10994736881380318601250) (lf 4353827965996922093590) (lf 8523833435) (lf 17047347326))) (node (node (lf 1695889) (lf 12416639145) (lf 53332690051105) (lf 3277149)) (node (lf 12416393353) (lf 35738289045536) (lf 1974505) (lf 100066027552796)) (node (lf 1368227) (lf 13758931085) (lf 1085498367919587504) (lf 117660227125306)) (node (lf 7449600047) (lf 8255135771) (lf 8389607516) (lf 16107962464))) (node (node (lf 11879587985) (lf 12550774941) (lf 7181492323) (lf 10201653272)) (node (lf 14832378013) (lf 1613893) (lf 59930565189677) (lf 100066832859176)) (node (lf 56628540153895) (lf 132506252353741) (lf 2007219) (lf 16107700288)) (node (lf 11215841098488869093392) (lf 68725987057749) (lf 140204511576254) (lf 11215841098488869093392)))) (node (node (node (lf 188423) (lf 417811) (lf 139103322218653) (lf 3211543)) (node (lf 47830433718291) (lf 69823350956063) (lf 4353927054535982596134) (lf 15301640199)) (node (lf 35736342749209) (lf 114362498449544) (lf 139104127590605) (lf 13892943916)) (node (lf 57177826205704) (lf 50583441154130) (lf 1999080) (lf 14228774996))) (node (node (lf 756688309946753158) (lf 105015777091751) (lf 123710025195735) (lf 3342663)) (node (lf 7895918115861830975622) (lf 140200551866551) (lf 15638257893) (lf 13087473688)) (node (lf 88521223381137) (lf 6241787981) (lf 140203907735727) (lf 123157516910646)) (node (lf 26391299309580) (lf 122060220809366) (lf 17114833147) (lf 126458065109076))) (node (node (lf 1695903) (lf 12953526425) (lf 436900847076114464) (lf 3342687)) (node (lf 32437539397651) (lf 12953526449) (lf 1925227) (lf 13087506460)) (node (lf 11611218083) (lf 663631) (lf 1007735) (lf 16107651130)) (node (lf 11745452199) (lf 14967070931) (lf 2089087) (lf 16107995236))) (node (node (lf 1204243) (lf 16980123821) (lf 15369789603) (lf 11543085063)) (node (lf 4228128799) (lf 11953868503918561476612) (lf 59930162339885) (lf 11274936360)) (node (lf 100617059377319) (lf 16174948497) (lf 1859795) (lf 14228676692)) (node (lf 132503030849705) (lf 68725987057693) (lf 3227907) (lf 132503030849705))))) (node (node (node (node (lf 1204359) (lf 132504104607917) (lf 105181121531399715726917660) (lf 3178761)) (node (lf 10403111059) (lf 138550948757660) (lf 1876069) (lf 12483354682)) (node (lf 6375858207) (lf 125908377247941) (lf 139104396091627) (lf 125355600674856)) (node (lf 6715398561535624495238) (lf 5704933395) (lf 2007253) (lf 15301640259))) (node (node (lf 1368199) (lf 12282388643) (lf 8265136760400524181660) (lf 3326235)) (node (lf 47832447049751) (lf 69823216672815) (lf 131407277777063) (lf 1966215)) (node (lf 35736342732817) (lf 1695949) (lf 9298226494919463764140) (lf 126455380754476)) (node (lf 128104984289417) (lf 14832804037) (lf 16376463544) (lf 15435874383))) (node (node (lf 9887797121270329483268) (lf 828762948696850582) (lf 140202699612375) (lf 3293515)) (node (lf 48380189523976) (lf 7084410014100092207262) (lf 15638257833) (lf 125354526933016)) (node (lf 123705863905425) (lf 7315628109) (lf 9372022478413690945710) (lf 139650191573046)) (node (lf 1417387) (lf 53332287348761) (lf 17114816731) (lf 125358687682646))) (node (node (lf 2214731785) (lf 279255615845777434) (lf 123709958095008) (lf 3285391)) (node (lf 981871590655615122) (lf 581699) (lf 7181459499) (lf 123155772080156)) (node (lf 15302230178) (lf 1695943) (lf 1007699) (lf 12885549120)) (node (lf 1450033) (lf 1810525) (lf 572024230804963390) (lf 139653412798566)))) (node (node (node (lf 1597603) (lf 132503030800529) (lf 139103053766869) (lf 3326221)) (node (lf 14295474329) (lf 35738356244527) (lf 57181383442500) (lf 1695879)) (node (lf 14966579355) (lf 12027736546106338197510) (lf 139104127639725) (lf 139649252048936)) (node (lf 26940786663433) (lf 14698602707) (lf 8523800679) (lf 1966147))) (node (node (lf 22541666230281) (lf 1499191) (lf 69825498701911) (lf 3178801)) (node (lf 118207768879251) (lf 106115691405471) (lf 1071984270166999206) (lf 17046757502)) (node (lf 53330676293657) (lf 1794255) (lf 13503516619794991923246) (lf 102266795671606)) (node (lf 58827831877675) (lf 47834326425623) (lf 8389615707) (lf 16912449615))) (node (node (lf 9961593105864873607174) (lf 106115288719513) (lf 9371954918371161129118) (lf 3244369)) (node (lf 101715631349911) (lf 35738289045536) (lf 132506789388457) (lf 139648178307096)) (node (lf 8265006124671624773776) (lf 15906513101) (lf 132507057856721) (lf 12482895930)) (node (lf 4228259887) (lf 6241869907) (lf 2072701) (lf 139652339056726))) (node (node (lf 10805715081) (lf 12953542829) (lf 6913040483) (lf 3187075)) (node (lf 414348759850500108) (lf 1630403) (lf 16040943787) (lf 138548935098396)) (node (lf 56627600613411) (lf 1513254010252525584) (lf 2056437) (lf 123158187999296)) (node (lf 26941055115281) (lf 68725718605909) (lf 140203773386943) (lf 26941055115281)))) (node (node (node (lf 4630618117) (lf 450611) (lf 123709890928797) (lf 3260687)) (node (lf 14228357272) (lf 35738356211743) (lf 1892455) (lf 14362402902)) (node (lf 1318945) (lf 15638077639) (lf 139104396091597) (lf 11543273516)) (node (lf 26391030841352) (lf 1744981) (lf 7986798647) (lf 17046683715))) (node (node (lf 10268844169) (lf 531458844581576726) (lf 105784551419033653416149022) (lf 3227973)) (node (lf 118209782145171) (lf 140200686117047) (lf 1908841) (lf 100065759117336)) (node (lf 106113677910169) (lf 1925339) (lf 132507192090799) (lf 13893025846)) (node (lf 1053937981860438178) (lf 4353854987594686316566) (lf 8523833403) (lf 117661971955796))) (node (node (lf 1302663) (lf 12416639129) (lf 436900847076180048) (lf 3211615)) (node (lf 101715631349897) (lf 4362469408) (lf 16175145129) (lf 102265050841116)) (node (lf 11476983971) (lf 15906611405) (lf 1085498367919390896) (lf 123157785346106)) (node (lf 11879702695) (lf 14967087323) (lf 68727664902236) (lf 138553498501216))) (node (node (lf 14027071633) (lf 16980074669) (lf 6913024035) (lf 10469212167)) (node (lf 1810589) (lf 55531042086981) (lf 68726792478765) (lf 102265856147496)) (node (lf 56628540137507) (lf 132505178579089) (lf 2056419) (lf 138551351017536)) (node (lf 106114751783085) (lf 53332555767837) (lf 140203706269886) (lf 106114751783085)))) (node (node (node (lf 319495) (lf 3959873587) (lf 139103053717709) (lf 3227927)) (node (lf 30238650343447) (lf 34638576148527) (lf 4353900032388126785574) (lf 15301927012)) (node (lf 53328528793625) (lf 127556637982856) (lf 139104127590573) (lf 116559775957036)) (node (lf 11879653543) (lf 48384216547396) (lf 16376463544) (lf 14362001487))) (node (node (lf 24740957921293) (lf 105015777091735) (lf 140202833862875) (lf 3162443)) (node (lf 1253401) (lf 140200551866543) (lf 16175145191) (lf 10201194520)) (node (lf 123705863938201) (lf 5436448781) (lf 140203773485287) (lf 125356540198966)) (node (lf 59376849494058) (lf 118211594469526) (lf 16980599019) (lf 16107864148))) (node (node (lf 1695919) (lf 12416524441) (lf 436900846807679008) (lf 3195245)) (node (lf 50031738724379) (lf 12953526433) (lf 7449976939) (lf 10469629980)) (node (lf 15369347235) (lf 647239) (lf 974947) (lf 138550948364346)) (node (lf 16040452267) (lf 16846151899) (lf 69827243663423) (lf 138553766936676))) (node (node (lf 1812127763) (lf 16980123805) (lf 15772475619) (lf 11543830572)) (node (lf 6375612447) (lf 11953940561512599404548) (lf 68726792233005) (lf 13892911144)) (node (lf 127005338443943) (lf 132506252353681) (lf 1728691) (lf 14362001475)) (node (lf 132504104607919) (lf 68725718556749) (lf 3252619) (lf 132504104607919))))) (node (node (node (node (lf 1335431) (lf 132503030833297) (lf 123709890978005) (lf 3227913)) (node (lf 14161240211) (lf 138551351410844) (lf 59930162520133) (lf 12885426183)) (node (lf 12819112095) (lf 1026937276964839618) (lf 132507057873069) (lf 126455112319016)) (node (lf 8486285992611741450374) (lf 14430150867) (lf 16980549861) (lf 15302418532))) (node (node (lf 1630343) (lf 12282388627) (lf 9298154428528259072156) (lf 3178785)) (node (lf 84023517438318590189256710) (lf 69823216672799) (lf 128108608413863) (lf 16912449543)) (node (lf 53330676293661) (lf 1679555) (lf 1957999) (lf 16107536428)) (node (lf 8560118009301034123400) (lf 1098999269653364932) (lf 2056315) (lf 15436734566))) (node (node (lf 9887797121271134814221) (lf 855785096552431766) (lf 140202699612319) (lf 3342667)) (node (lf 396334361072549896) (lf 9371810785588751483038) (lf 15638257833) (lf 126454038577176)) (node (lf 123708011454617) (lf 7315496973) (lf 132507192107241) (lf 105565599039546)) (node (lf 1941677) (lf 53332287332377) (lf 17114816699) (lf 126458199326806))) (node (node (lf 3288473609) (lf 549473243359494186) (lf 1013431976714698912) (lf 3309935)) (node (lf 1286173) (lf 680003) (lf 4501501009324950700074) (lf 125354795368476)) (node (lf 15302230184) (lf 1827023) (lf 1007667) (lf 13893107776)) (node (lf 35737416622125) (lf 53332555817045) (lf 572024230268092478) (lf 16913399932)))) (node (node (node (lf 106663500726406) (lf 132504104607889) (lf 121510733455517) (lf 3162383)) (node (lf 10470228114) (lf 35738356244511) (lf 59380406698052) (lf 14227767303)) (node (lf 12819095703) (lf 15503909063) (lf 139104396091621) (lf 100067101294636)) (node (lf 57727649128487) (lf 14430134419) (lf 8523800663) (lf 1966275))) (node (node (lf 9739988966106397196292) (lf 34638307581975) (lf 69825498701855) (lf 3277119)) (node (lf 100615985504407) (lf 140200686117051) (lf 1044962122311188646) (lf 85772107743256)) (node (lf 53330676293649) (lf 1925327) (lf 13503584176538449985582) (lf 105565330604086)) (node (lf 58827831861283) (lf 4353854988144777773126) (lf 8389615675) (lf 16913129596))) (node (node (lf 1302673) (lf 12953526455) (lf 9371950412022486253726) (lf 3260753)) (node (lf 101715094462601) (lf 4362584112) (lf 1908965) (lf 92369446043676)) (node (lf 2886000675) (lf 14832738501) (lf 132506789224625) (lf 13893058618)) (node (lf 7449485359) (lf 6241869851) (lf 68727664902236) (lf 125359358771296))) (node (node (lf 11879456905) (lf 12953542813) (lf 7181475939) (lf 3219847)) (node (lf 50579682598924) (lf 1728707) (lf 1941613) (lf 139648446742556)) (node (lf 30239724216359) (lf 15101206733) (lf 2007267) (lf 125357211287616)) (node (lf 35737416605713) (lf 68725718605853) (lf 140204511707358) (lf 35737416605713)))) (node (node (node (lf 37384200716293) (lf 483379) (lf 139103322218701) (lf 3293455)) (node (lf 1237015) (lf 69823350956087) (lf 61029808365607) (lf 15033171975)) (node (lf 18144022470681) (lf 15637995657) (lf 139104396091565) (lf 13087637548)) (node (lf 57177826205734) (lf 51133264076883) (lf 7986667575) (lf 17047249022))) (node (node (lf 11342585993) (lf 531454995955236886) (lf 105785658228184424664121374) (lf 3211591)) (node (lf 118209782210711) (lf 140200686117039) (lf 57731273498665) (lf 102264782405656)) (node (lf 123705863954585) (lf 1053962173398220994) (lf 140203907735783) (lf 116560447045686)) (node (lf 1417261) (lf 122609976533143) (lf 8255266875) (lf 123159530176596))) (node (node (lf 1433735) (lf 106115288604825) (lf 3579091739248066953248) (lf 3277151)) (node (lf 828750302635278472) (lf 12953575609) (lf 16175145129) (lf 105563585773596)) (node (lf 15235080355) (lf 14832738445) (lf 1085498367650955440) (lf 125356808634426)) (node (lf 12819243183) (lf 16846135515) (lf 8389492828) (lf 139653010145376))) (node (node (lf 14027202705) (lf 16980074653) (lf 15504023779) (lf 10470088732)) (node (lf 1302559) (lf 46734412128261) (lf 68726792429645) (lf 105564391079976)) (node (lf 56628540203047) (lf 16175079633) (lf 2056403) (lf 139650862661696)) (node (lf 132503030849709) (lf 68725987057741) (lf 3187075) (lf 132503030849709)))) (node (node (node (lf 581639) (lf 3691405331) (lf 121510330736797) (lf 3277079)) (node (lf 47830836387863) (lf 34638576148511) (lf 4353927054535982366758) (lf 15435874311)) (node (lf 53330676293663) (lf 127557309087880) (lf 130307497500845) (lf 117659287601196)) (node (lf 101716705222823) (lf 50583239802948) (lf 1999032) (lf 15033172047))) (node (node (lf 24740957888517) (lf 101717107859607) (lf 140202833862871) (lf 3195211)) (node (lf 18143619768329) (lf 140200551866527) (lf 16175145191) (lf 116558433779736)) (node (lf 123705863938193) (lf 6241755205) (lf 140203773452463) (lf 126456051843126)) (node (lf 59376648142860) (lf 122060220711062) (lf 16980599003) (lf 138552693194836))) (node (node (lf 927837191354318982) (lf 864792845495894168) (lf 436899747296051232) (lf 3309933)) (node (lf 10404368998033204142098) (lf 106115288670369) (lf 7315742819) (lf 13892812828)) (node (lf 15369347241) (lf 778319) (lf 974931) (lf 139650460008506)) (node (lf 12819226791) (lf 14967070875) (lf 69826975096895) (lf 139653278580836))) (node (node (lf 1237139) (lf 16979959965) (lf 15504007331) (lf 12214255623)) (node (lf 4228112411) (lf 14295867589) (lf 13429720636300764741676) (lf 116559507521576)) (node (lf 127005875314855) (lf 1728595) (lf 1126034062429536434) (lf 14362894422)) (node (lf 97318390276241) (lf 51132995575837) (lf 3285391) (lf 97318390276241))))))
set_option maxRecDepth 524288 in
private def p2304816 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2e00f830a8153006c05440a78036029a48fc4c1123d22861b488a0905b160c416403b804200ea05dc023017502e601180b8830f00940c3454186d215020c2c025030906260128188889b0d9c226439385de0e4a2a1c3690a85120e1788482889f0d9c227444b86ce112a188c2ed062115161b485449047160c411492183ba248244cc367113125ee49e80d692f30de402f4977856a0b824bac5a9102925ce21f846492e30c3c255496d870202841d847f980061fe44b646158c2a01324b6c3ed12d925be050823692db0ff4191484980e621224b5c40110a925a621f837708c5198610381f700bd012601a80488c7f0c8c296863f0cde19824b3c3bb0af612b24b2c1e300bd258e05b824292c3008c01282488aab14cc2f8443386960d542aa4431886610c44144627809a183c336862692bf0f94492495d8a7a17c24a7c36706c611a230ac6650c29229e29b88a7122901261bd8048928325044a7430785d60c1a4adc3e5124d256625f85370aad255e29985070aa911862308149101e0ae429d85f492ab0c3c1dc495386d20d9425849518c7a174a4a7c5570ab20d542748336929b0a2429385e2929700e406b42b3869e0d2c18c42b185660ac402f494985e60c624a3c2891015251627c88c6928709bc369494185d60bb418c48b9857222e249fc0f5127b01fc049493b85820b0c02f493987020e6a49bc0b301ad24d63fa8558884f0cac213493386d20d8c2ab4931861224be1c083b2925b13e43ed417d82fa14fc256492b8996124a494c55f0735249e2d485d2924b156c2e94923812e10a41dd492189da06d248fc56f02fa14e425648a98ade22a248ec56f123714dc25f84ac923316a42f246358cd618d2303c66b0c0d245e26c80390641245629b84aa9097092c425438d877a0efc1c6844c92271f942ca874492231f342cb8744921f13542d1490d87f6174a323c6470645242e1c088fe92130f1c06448d58b062352483c1690491241612f85a2920709644264901842a08da423c2450486077c42348ff87e60e6a47ec4d30b4523ee04e80990bf1209e26a87e882f305e441342038142165c11a41f5840607d402f46118c22013247cc25b100923de12e880491eb02343e048f38986166a478c169061212ba320c641064523be09082d091db02cc1de45a589b21692475c453018523a6014819a91cf0f1c09680c291cb07ac16a48e3891a15a41ce48e18b7615b446fc59b11bb134c3f448db8ada236612d859e91af02cc12148d5899e166a469c56d11a309542cf48cf89ae1562466c1790481190e32985ff864617fc32148cb82de0a7411948c982e61272463c5d50ac6122a409c137102523160598244918711dc18784bb095d226e261889a9183006c00e8236917f122c2b185d0917b12dc0b9819681cb15fc135838902160392317c583099216721ecc3d901c90aa602682a90c2a199431748bb887e17ba45cc4430be922de29988b58a0a1542459c215046922c61c483a6915f0f942e948ad88760eea455c1fb00bd03360668468915305fc25748a78aea17c2430c5bb10c107f610781fd00bd22961bd805e91470c3c1df48a180e6076402f45cf8b9e18f62b2839a8bef17dc31e8322913f131c188489d8b52174244dc30f10ba15ec2574899821a0f7c22645e987020ec22f3c5e90ab6179a44bc5b504cd22562b085670bc9224e2b1848c912314ec0fd8556911f0fcc429488d8b220a8411a488b8882017a444c3030925221e31f8322910b0af415f805e91071dbc2878772855b10fc2f942ab85560ab2440c42d0bc921fe15d824290fb134c2cd487b86de11aa43cc13d10650ae615b82b900bd21de26c887584b2168a439c25d10e313642d1486f88da1272436c5810b3521ae27781c090d311dc24948678586090a432c351069e1762431c5bb0bb1218629b85f090bf171c135485d861e0ef242dc5a910b313e42e84857851209aa42ac5af0ba5214e1cf85650ba5214615a85f0909f0bac176831c855b0ab402f484d8b021692425c17b0562091a424c1d7108f041c02f48458b061692421c46d09190d2618f831d06920c1a420c381073920e62c18838907f0ddc2ac483d88021752310c30f095d186e30d866f0c4120ee2c285a49073133c2d046298cde18a23bdc77b001d20de1bb831e906b1a443cd805e90670ddc235474b8e961a140074831828e035a417c20b034d125e24b85e2905b12e42cd4481890215fa415c10d01c920a602683230c2219bc31f48278482091408780ba904b13242cd482389721672410c297059d207e1c383bc903b0fd409384589037048416a4819871215fa40bc3870771205620085d29027051402f4811842a202a019c2b5006518161bf856a80630134018860f0cda181230cc63b0c07013430186188093012403c480f8272052402f47f589de1752019c2570572082c02f80330fe9202e2ca880a901b0854405c1730465202609682d0900f0954402c5850b3d119e1be8466900707ac166480189aa16722fec0ef01d600fc06d80d90bf3000c02685f90cde18422fdc0030bfa17ea3ffc04f00a20b123fec46d09151fee00183230ff317ec33586408fef104c2ec4427866a109a3fac1a702a606223f9c37d041a155a3f8c5af0ba11fbe02681f30c1e19b43164133827e04cc02f43338666003a3f6c303074d) (ReplayFast.packedGroup 6 0x17f41d483c7043a1eb435380e903da0a2414f829d0c0218e418584d311aa166c3ee856d0be214dc327c7e30c3716540b984b710dd07b640581ec8bfb1f2c0c6c0a107020f1c0c6454d8b2a05cc43742a789860c3c2cd831d0ade00a42578169033107b63f181a989860c3c2cd856f0ae212bc1de8169012e08c20c6c68d11d60e6a020c2a10b220874101880b111a08cc3e5878b0fc500f630d80410e8e1d4435b803d051206343af88e10be610a413e868d0daa1d4c4b981ed0ea906362c0874d0d061d3c15382a504fa1b540c687550eb606a42ec85bd0b7e1d2c131c37308d506a62cd854d08d506361e380e902460fd430a80c308b203ac311809908560382095c4c3095900f62c0827b0e2208543a6874904061d4c095875f11c2176413e84ef0daa00f44b98755078e048c1fa8909018624a4015889e8257202c3ac859112f903a6016812b019101062c085fd00820a2415088e10bb213bc07487c10be21ef428785370f721ff43dd40e98542160447085d909de0a7414f8289043a1fb413d827d0c9e195c0d480e90b0223842ec82630cad03a62cb83c3014203a411b80c5031a0702131c58111c21764277803d043a264c2ca8173046e098c0a8c1ab08ea0542131c59b04c612d4015819884c702643bd859a835308741e3812307ea242406180eb073600ac016822f0352098c2b481508caf09f427788e10b021bac28786e70ffa217a074c3c3070202841cd80e90185193e39586d10be610a4346871f055a1c840f6c3c702460fd422c40418b0208744c6864f11c201043e0880b0f7626143de40418b02238413e827b043a080c40586570f06217c0208992807b07b401e81c09327160447085d90b36221c235854d0f9225cc3f448878fa61e4c3e8477b8ef611ac2a6878d0f52213a020c3c702460fd44848459073600641af82e70081217e37586ef130a1ba232bc2030e561c7c368865712e61c8232bc80b0e4a080c38f83c70246130c443464f843a164432782031016223434e87b50f161eea327c5b50b22087413d82031016223434e85e50bc6025c0b4864f0e3e226c392464f8b221a740b7888d013a026410e880b040616d42ed889704d206b4296864f07a2195c311843510be037a4c8c71b0e4e14541b2485f878e1144091885e931f002c32e498d8b021fb611687ec93170e141cd4987801a002c33745fd8b02261c14482a10d9a23842ec85f10bfa1b224c4c4b50b3517f627785370a1e1b1c3fe86c4808303ac07780d901ba00f402086030bfa191c0d585b704cd261e10e880b0d8e1e4c3644985897a14dc2ce82d70be1186e164822d042a186c3ae828b10161f8c3f384bd1209186e2c0861b0ea21adc4c2871103d60b5409682cf0eaa0a2414b875f11c217cc15684290d1a1d4a4c2c27f0daa0484168829711c21d6c28b85d88c37085430d828b101625b439287930e4d186e11682c904be085430d827f0516202c47789838dd21e4c375461b8516160410a880b0d8e186c3644981809a199c296461b897a16721b2c00b001a0d92053c0df0c36029a4bfc57b077125f61018233046a1e2c3a9496d83d60b3a4a0c2a10b220874446889f84ca08ca3a5c00d00161d2a331c00d0016198a443c30f0192030c0148097063a2174179837f0739217e06480c3005600b442f83f508be0e841ad82e304ca24a4119485f8f021e7c3eb82650f0d1fb612f859e8d230034348426582de09923cbc2030d1a0a2421485f287ff0a743c1426582d6213a0d4c3f507420b8c22f835b0036099414e81a887a713bc245426587ea117c1d0835b05c6213a0d4c099043a000c42781a904ca099c1e985650b6e0e6c1ff86468f2716043c7c4bd0b351e2e04b816911351e1e2c882328f0708740b781a90466156c133477f87f6049c075477b8f021e7c34b85f88ec70df4235473186fa156238bc6030cb511e62c584790afd1be611182bb10bd1b6e01a837b00f1086e2c587ec8433086410d85fa8d7711c42b5469d842a08ca348c00b0cd900ce15b80328d1b165c4b6400f8d4a003a345c6990e2d19f635486f88cf319cc35d46778d021b6a337c6890cdd19b6348877a8cd71a5433646658d4219aa331c6770cc9197634e86628cb31ab432e46318cf219621b2c67d0c610cde1b2889e86231a3419b42ed804e0bb2186c36506210b961ae82e486170d7418542e585ca0c32185c2e506150cde3458336801b003419b400b80160cda007c78f001d1c5e3c1800e8df31e4c00746bb8d76003a36dc731001d19be3b1800e8cdb1dfc007466b8f16003a332c6db001d198e3c3800e8cbb1e5c00746598df2003a318c717001d0cc6198800e85db0bb400742ef85de003a193c327001d0bae175800e85e30bc400740038c62000a312c6310c491836318860c86471964191404d8cb20132327c6650cc51916332864e8c3b19ac30e46398cd618e230bc66f110d184e337865c8c1719bc305460f8cda183a191c6450645013630b804c8c1f183c02646018c260132001c601000523ee4998940909f006c47d463f86c218fa1a4c84f06911ff625b87fc80630064018496d878625b244fc2ed113d223610e888c9063096c418452f86c214ba1b6c35b06d90bf617182fc8a5b0d84296443986be10e221ac35f086910de1af843685f70b8c17d402f803200ba186c01f0619)) (q (ReplayFast.packedGroup 6 0xa5c51c875d0b2216a453986f50e9217442e985e312320f2e1a284dd079627ac31f480d82121cb440685970b2a1d4c3ac830f09861d6c515ca51122920365158a730dea04243968a770d6e1d6c26985a30b3615bc2b68a3b0eb205cc25b846d101a268424d4a77934e1adc53ac25b0b4529ce43986b6908b13444224a718b2216a42e98453123129be16782d5143e0a4c0978828949b07c45264a6d82420322400c253100104260848a6b8ea21d6c534c58510f9299e2c287ec90cf0ad40fe854b10a217d42bc811110cd29962c1825309a21672531c3f312a1042652f824f04aa1d1c35b89a70b36160c3ab875b021228e43ae8a6314ca079416a410994721d741f981090ea929962eb85d309de15942ac89fd06ee1d52531ca390eba0454096875510660ddc1f28469022e174c3a985a9087e1d7a530c3e50735297e4d385a293ab090429389d494bb0fcc4934a5b85320a6c4144a5987d2295e2d685d294ab27b4278889c8e2322bc10d46d5862e050c06b410987ca0ddc4198463021210a438886d508021d444d9c5850b351c463a78685026626cc2ab88ab0cc2075437a871114a61d64501c4b71405294e2568a518ade166a501c46d140526ce29385390a761d643af85a91365258e1de83b9022201fc05c4609842a0a5c101438d877e0ef41c6857d0226258a021c60f0c12010a527c381075d293609782d494970e1c1d34a4988da05cc24d4a47844e08941764a45852e2022521c1d1055129061f28116947f15642a881d90a8928f627787fc947714dc2f885ef095a044c50e82c4947326e43ad4a25842a289251bc0a1018528d62c08a3389b2166a518c4c50b3928be0468280945b09540b0496f92de1d4a515c8d50ead28a605088b2944f07ac45e480d84ba203437a4a25852e202a511c39f0ad21232510c8e10b0d287e14a811f05a1024e06b813b012524260968908943b077c0f085f0943710fc2cf85710771285e0ed8a1694330324009839c942b164450a48198b0a206250bc155036922ae10688aa942b085414b82349427134c3f3461981d603bc07f80450c1618420b8c49b093205c430c830a94230ddc19042638822098a4bcc46508d6110c4bc4a0f805603224d8c4f313612836112822705d5027e04f809b0bf1203e29d843f101e11a2505c43f102d2826214868d0ea610fc3af85a9052e16442f24a078b1e10b42f04a05849e268c2b98242940713e42454a01895e12ac4ffc1e103091896133826909c2037c312864692731c841c7c2790dc902d605a838f10b921061e18840822f0f0c49c40d981b2045c07549fd878e23fa4fdc21d0542202a4fcc5af13e927de2b8849293eb0fcc2e946438f3e190a4f9c30f0f8527b608e89ec93e310a448c40f9851e0b4407c82689197087446549dd843a02744ee45fb8c8211c42fd49ef8cea1b6441449ed93d620a408d829b05a127ae0f48299059d27a610e880a89ff13fc191865e93cf1aac3ca882893c31a8c3c688288c871a5c3c08828823b07c44f040c7823a027406344038c86100a460c2b5048519fe460867e93cb266c4e4882893c71c6433d87151051278609482d493bf0c2c24e43598aca16dc2dc85ff0c8d012e025835893bb0a7c11a479b8f5e0034005867c8d231e6c34845878b0e143c2ec498f93b2263a4edc5170a42275a4ecc50f0a36275e3d5800d0016003a4c7c7db0f461454006898e93ab05a424d49d3812e090a483c289120d274609382d0939f17fc20249cd852225b235dc01b0032031a319c2ef05e215fa2fbc6470bee000c31982210d760bf24e5c35b06be1172329c02b033517fe1cd833f073910162ff86530809272617382e30739271e01681290191271608d828f05a1270e0f4828d059d27061c183cb073526fe1b0835f0bc126f617382e90ad50a8e2da842f054500f601e89bb0e15064e37e81929377160443e87089373160443e4193801a002c31841618b02167a01ec03d02c21d0c3df86cb0eba1f9c4db87750fce134c46a859b0fba15b40c988330fa9064e3d686a7025a0f1c07482d5133e0b4406481e90fd60a2414781930c0617cc471865108520bd41b6845c936f093c47e49b5898616824d9c58d0bc126c6237848a92570e0c1f3839a85470a8c2f24301860224aa4d7c2f5105126b601480c89357134c3de49a18512149c2f841618f1626844d58161001202424d5c86d04f6134c3b949a982d2025c12449a3849e16724c3c767130d268643689a1134607ac4d2c4d30e4d268e26782cf13460a444d349a3896a160447085d909de134c4d149a18b02133c4d089a50bb223844cf89a789a61d6a4d2c4b509de145c4d1c7db091611b426187e09343048413f84d30dd5267e14882d0933b09fc28b86ea9337006c00c80c486870e7400a83430085227e44f83bc93331d544cbc12d05a9265614c829b0c01264e2da829103d9263604b80c4930b01fc05d497d825a048437248eb8e6a00340058676913f02dc22683b8910316d40f64543895612bc0f0854290df0bcc246485f849e134c2ce47ed849e167a3c5c5810f0721f4364477b87ce0fc432341ed8b1e2202020c4c30b4500f601e87bf0d4e1eb4365875d00821fac0f687d512e61f2c1e183810caf02842cb821d040608dc1d980c5053e0a740b9802d0bfb180431c82e483db1b2c3df875d0fce) (q (ReplayFast.packedGroup 6 0x1b2c24e84b70e160d541b5837706f60dc43ea8abf0e5208045608ac58d521ebc224844500be2aec561c53b0aa52afe12c8775025a0f1c129874308521aa43d686a70f5e1e4455f89090fd6112422288e71256115c455805f0f3602741f881c90a76136c2a9882909de07bc03181c086ab134c2d1859b0ae221743f188d50fba127425b870b07761aa43d78355115611042248ac286ab29a43df88d50fba134c2cd85a30ae20ef4184885d0fc62324365849d096e1c2c129874307762b1439482590eea165423687ad0f2215642ab84ef09d21494293848f06aa0d4425082f9064205d40bb802912121f5421f88330fd6045414b80c1059a07bc4274ac58402156455d843b088a2b0e3ea8ac1957e1faa24ec4d30b3629a43df88d50fba168c2b883bd061221743f188c90d9611b4560825904a61dd43a18595093a1264245852709de15442a9837703ca1f54473812d045e0b32560c4d30b3629a43df88d50fba168c2b883bd061221743f188c90d9611b41dd856d0ae61aa43d7870b0a9a1d0c12787751582163424687eb05e6112421f87d5078e04b4064802906420dec02f893b143a0922560c46d093a12643fe81690a4e13bc12485510aa6075c089837b0cc20842464c46d04ba09543858743096e16544644abf84ba096412986cb0eea2af6522874295771464283879a95730fd41c083c107352ade12e890e956b166c2cf84d504bd27de2bd89f69347160c4d14aa791c2162420685d894ef0144553480f86d2203a4bcc5c70b8617143a544b1804a009c25845f785c617da2fcc01d0bf1027e00d809e88630d7c218494f929e25e24f3c7b113cd27863d489e093df1b744f74847844a211a0bcc00702f11bd625d86f49457134c53b4151844205423ffc2530ffd276e12986de932312f451543018a220c023a7c74f132127662c288f28e9f14344ed471b8a1227621b2c71b06c91d2e3a7874a8fef17243fb4337804e0cda186c027061905560aa81869293121405e834900760e740388948956712dc4214ab1899e0c0c18c831d00e200ea557c28b11652ab625a85a293d30a2c4f44aab880e10440064aa98f6600340058658954f15041bc846908c604fc2134aa588fe0bc2551c07f05e105e6004817895430914087824091e315644788556953f171c15d85f0919b04444c244a3894617ba112c023004a09120bcc22502f1139e11288cc835f06bc273410b8b3a15b42f94085810a042a54ec26f0dc914ae2c682990a56178a54dca930ab12a66200839a952b19241b64a9386a20c1a113c225044e19f2485c3c7121529ae27b864694bf13bc1bd855894af085c2b54a3984e61aca504c0bf13ff16bc2ea49a7856e266629d85f092bf0da41b385ee91e313a42a248a9915222e43db83c50f6922e61e383c30f8522a635f86c307821b0206fc6150c4620a406f85b704d1042e08580ba911310f4437c5c50be5203620081168dbf13142d146638b5224322a1c6df0cc512ae11184770972160c2578543095606042e484ed0afe09ac04382ee8fff131445485a08fef17042e5879a87c70c44005800d05de0bb43a4866a87230e4404083e28ebb002c04745fb8b5613c42e8420988de17ea0fcc257041207e4158805f015e091a1f7c3ef14ad1d5e29f82b70be11d4e43783a68e9b16243fb4749887e0ee20e5c1cf0396126a23ec53108fa12b237ac477118627fc4b8468592b218b445246838b162222316c5370bde044c2f84109841e07f42a588b8817f1d5c37a880d02121cb4478862d0b22297c12c8747052e22cc05f82d08c5b1d7c316895f0e8d18b63ab86f50d0a1d343a4868314721d74084872d0eae1d4c478806703e6202440641f385260a54301860f0c5a1ffc1f483f70c8e07cc4b2c5ab09ea17423ffc60f0c5a174c2eb85ab0b5a20a427e81f28ea71d5c37a880d132e1a163aa8a9305921d5c37a8a33101a0424396874f0d0a15b42b882150f2e1d4c21f87ff055923c63ab86f502121cb43a7868511e2257c3a38999152a1d4c410875f087e28cc2b685710be61ffe2f783bb0ffe043c4b24999901a23c44af89990e8d257e3ab86f509b21d5c43a86f491e32a543a98a990eaa29ac40681090e5a08543ab86f514721d744d388750e8e166c2b88a090776025c4788115059611944af8234953329ac4068a390eba2a5e1f983c712a12a56535880d02121cb453ec3c314f92a4e3a88a918b0a28ca547c59114512a3626a859a95170a5c48c4a898b0a1692478c0c11019195632a84368eaf1d5c3ac84c311e12a0e1f483f70c2d17e60b7816b0bf129f605080c491e3166c084872d101a2a0c050859714fa1d5c3ac856f0b0a1d441e1823711e224ba541c7570eb22034084818b017a1d4c541856f0ae2130c543c30f10ba28041dc8009150b044405c4a838eae23cc3ac496f85e60e9a3abc96f096a12dc3ab85830b3525be4b7875a950315a424d496f82121cb410a81730b2a20344b784d302121cb410a81730b2a166c46a85710eae11b453fc237093a025c18483bc94fb042410a872c94f70b944974a79814224ba53bc377063e00ec036806f106611a4453c3d511f5061629b88a7122a12c423f81df030929ce1c3896294770fb4414480d947629dc3a3880d0ebe04243968a73144a1bd2528c2970b221a7251dca770e8e0424396880d0ebe) (ReplayFast.packedGroup 6 0x1f8237ec5910b1e157c37e8767016a1f223b3c24f0e6b12f42d146fd831602f439c87410e6e12f4187864b11aa1cec39e83c71291116e2c188248003116c2c680010f4a1e2434f83c90f76249c46a83fd07da29543ec43c98b0a0bfa000c58f00020f24326c7c50b06181e43e87c88793164400082c9031602f405a825f10461cf205ac4c3016a0f242cd85a30ae208fc42e43c9861e130c44d84af00462a92000c45b0002163c2c885db113a249c2fd84f70c0e1f0c34b87810f3e1cec4f989ed07920fb444f83870f6d181e493858f0c0e1df4349879d0f9227b453483ed0f69181e0c580bd0c0e192e1878a2a8c0f249c2c887410f521e3435189ed016a130c18783ed0f7a207c41d800f047e11fc25744ab861e208c461823b0955177e46a87d88b97267c05f445b8b1e116c266c7cb098302c43f3445b8b1a107e2c0840f8b36130c17fc87d0fc1000620f83c7099a2294266841f078e11442c785910b1a176c17f83e50002103c22d83870f961084371440f866a1034207445b8982181c21087cb0b961f8a000c8090bbe0a6c096858f0b220b540f581f101de116c19e836d0c9a192c30e860b00020112303c4c10dd21b8c2e5c30f113d0bfe22884cd025a02f417f858d0b1e13341c386fd0f8d0bfe2c2858f0b1a176c10d83a705e60bfc4cf80bf0fee181c2e586fd8f961e4c3e445cb8b0a217418789b514e608f42e546078aba1f8c3ec848f09de1762266c41f078e04b4228858f0b2216342ed84cd124a0fdc1f483fb133e0b5408e89eb101202fc0f582890536181c2fd89e304e627ba303c73d0fb21f143dc830f0b95133620f83c70b1e163426687c70f760e1c49383e50435133620f83c70592062c2c780bd104612e423b825f113a13bc34187b5016a0242260c7430e6e1084369441f825a0b5420f812d1012177c19dc4590676117220fc1f103d204b435d89cb10120a6c2ef860f152a1172207c7bf0dda107c207879a86d3088c122436788fe15ec42e802315450d8e262825d0b410cbe12985a0865b095441c4325930a090a16cc275017d014e02987ab06c60da42698550805f00bc3038600838f25fc259412f83d6265a02ec12f0c05016e0b9823080a7016c0c584ef0f560cb419781c70f46263c289849d0b0613243d9805d00a60d8c1b383690bea16742ab82d90421071e02d81c7090a062c0b3405b8f561bf402d820109aa24ca02dc05b0df906760f7882880b7016c3d584d5033a24ca02dc7ab065e0c94260852515ae160c3b384cd00ba016c1b383691266257c53281e50e6a0b1441087a68f6722743d94adb8c2e079c0f786108f4f17d43d944c18f560cb4197898f09821e9c277846d0916254e25a886c898313044a94ad983d606f24afc76700ba014c49981e50422200439a882112bd2b5e266820b1265257e3d985c712bd087e10f8099046d1e1e10e878695ab0f942314ad385120b3a2b0c101018508e63de86c9152e1f4a118c2390ac208c2568c307063529e61e18a78959f2854566c9230bc9231612a88c486370c8418d84c306192b2e2d481ec959308541014ac78e7a1f64512876e958b1c243ed8ac1896e1f823c3c2a10f0d2afe206841d11d52aee2ab834d0aa5199e1f9849283a717940e985e0809b0134333499191fa096c51545558b861552249c4f913fd0e961d2849291d3185430f80a891931f7c14b873c8b97088c1c3881f102e227c01188990b9620641358159154522963df86278b0221f43de4001800200ac05480c08c43188409687790f321a3c2d785ab0b5a1d444cb811d03d207ac38e862710521ebe27b83f70bad189e07f86270c9f09cc370462787f603aa310c7790f321a3c4cb811d03d207ac38e85fb0ba2174c27b83fb07d21b84414828f04e61d42288c5a90bf622742e984f707d220a2281c4d31075127628885030f350ede12682428263189c098435585120a2c2f985c7017d02e644a880a8163134c1aa859b0b4615bc2c187dd016202e4129823f0e1618843f1836b896e11b43fe848d09de0bcc2ac832103ca23a205cc0b10b36160c3ee85710ade168c1aa8743076e096c12c870b017204441b583b881731c2c35487af017207f4004855909de1ff43f1830f14010ede2cd85850f7e168c2b68355076e032c48243b78eea1d0c04b825d0d96285447387eb0faa0ab445d82890a6e22cc2ca87e28163166c2c287bf0b4615b41aa80970d521ebc058825d04b2094c36587750e86285447387eb0faa10fc45240b18b3616143df85a306aa025c0588255049e1b2c3ba837711ce1f52058c70b0b36160c3ee80b10e52168c2c2856d06aa025c35487af0e86127412d877503d622f43f18a150fd626441db88a4893b1d0c38587dd06f600ec1a4836b86120c3c32740b186aa1aa43d7836b0402081433080b7016224121b5c59b0b0a1efc2c187dd0ae215b42d183550d521ebc1b583b9114a12722a6c273017d12761848097093a1c2c1bb830f0faa1f8c46484b70d9615343a1824f11ce1dd2452c5f30bde043c29d88a486d7166c2c2858306aa0edc1b58445158a2aec1ba85530a661e6a1b5c1110d521ebc45285a3093a1fac04b8051157e1b2c12d825506d52afe05e803b069112763f5809704b2094c1b5c775142a1d0a1aac8d514d2134c3ee87bf0b36168c2b883bb077a217418487e31192)))) (q (q (ReplayFast.packedGroup 6 0x16043ab87e68343000443b81a0800312c40be80b70b0a15c42b6855b09b2227c53980010aba22142d1825301e62a5c4f6837711760ab421f846308d20f9408388a11269221644f8001016e15c4539817d0b0a16042b68885055a10fc49448858aba02dc2c280bd0471157625884d902fa02dc2c0855d07a50006258817d00021f9444285950e8a24ee129890e913f12c426c817d121a157612985a28963227c25884d3034205f405b85830ae215b405e89050b4624ec5398a6506f6157437b876f06d61dc22aec4d30eae05f405b85850b0615743e7870306d61f42539c023004e0ef2532c8130be617c422489ad8a76017a2aeca97025a157244fc4b10eae05f405b8585017a0c343108a2b152e151a3abc17d016e1604058875c896306840be80b70b0a16042b8856d0eae12c42cc889f055a286c21f802712530eec2f7810f03c629dc02f489f82fa2522258c1a10eae05f405b85710ada02f448285a3127625220d0c17d016e16142c1858100021fac3f2870d0fbe1f044428a9709a61f5c0c2c37706d505f60be86df030905f605b856f0b0616140be8185098a067e18784af03420d220c2c04102fa02dc2b8856f017a16640c2824f150d06160be80bd016a097a0bec185098a168c0c284c5016e15b42b7800104a624440be89250a6e2474258819f0d0906160c280408eaf02dc2c28581113d061605b856d0b3226b40c289ad016e16642b680bd04be299429b89ad0eae29cc05e825f016e166454285850ade1ef43e483c312520f9420086eb154208ec1608a53095e17b4013813308c92a862b685730be2258429f8a958266253a542c0b70b021f9a539c0bd04be02dc2b687d3123a14dc52a4757935a02dc2cc856d14e606161278757124a0614316802703fa1a12539c0b70b0a02f422889ad0b3216042b6825f113e14dc532ca5314ab08ec2f849ad816e16642c285810002157c3f587cd0f820f0c3f48a9712520e743eb83e505e620cc5088115135927de3da85970e6d091e0118246884b13a42128862848f0094123455d8dfe15743dc40b7816e167a4f7c7e50b261f3205bca33016d27b63e885950e751e9e2f785f50aea08ec25646218f76164c3da40d98a6e12b205bc0bd016e097c164859b11e603621e9c7e30b2a1d0a079c7370b2a1eea05bc59b016e130c06cc4d313d902de2cd80b709a61c2205bc59b07a61e9c05e84c301b2173412784d30472252421f83b9062a118c23486210aee0eec05b823d0bea29dc079814a8c43009c21f82ad0bde29dc409455d8c420b421dfc3e512e50ee621f83b9077e15dc11e82ac81b3166c26184b50f4e23544f784d30abe15744a487e10fce1f6c3fe85bb091a13bc17a886307ca0e6c1e387d3087e0ab420d85ef05120aec16086eb017e150409082cd01d6036426d81f103d203744f049ef914a0f4e47983d293db1f843b9859512ff093c3a043d387a6166c4bf89e389a612424bfc24f126729a43b9490d921a24ca4afc76d049e1cea1e9c8d50b3612d41e988f314d2257a1b3c55b06cd257e2ad87db12920d9e457836692931f842c987c8927710fc156823d0775151e3e885930f850f4e16480bd07a6094c2a3490d8b2a2432499c73f0b2e1f1a492c7410b2e1f222a3c59b156a1314248c7410b2a1f821e9c9030a8e1e9c2dd859b092212d4534855d0fa61f6c1e9874c8923132441687d30fc2104c3a685930922292c3e4490394d21f9a3aec9030f95151e000859b096a1e9c2dd812d017a0b541688289039a17c446a85470e1207ac08e89248a8f166c2dd85330a8e1764553841d08421d72492c5bb0aba1ea435187db0e4e122c246827f09de0d0437585d907ca186400a80ee921b164c39c49038b261f8a455ca850771227e05e82390fcd226e2fd882891170c0c4fb821a910b00043f448678ab62432424c3870435014e0298aaa83f3014c0fc475d80a61d721f1c05307c51a160298684871b014c1c6484780a6219a084c0530211208602988aa8017014c00541f580a607d2006c05300190ac602982b0903f014c424481380a624ea3ffc05311090ae602982b888c3014c230466180a619823d9c053108d07f602981fc8f57014c40942ab80a60aaa019c0530065017e029805e8267014c09947a78b36000446e464b84fa023a16cc2d90e1d07fe13a870e82f304b42e5400180a600042c785910b1a156c32581790d021cfc39c86f30e6e13140ff886d0e862054369892707ca1d042cd891f026611ac232837d111507fe2c8864b02f21cdc2af873b078e07fc47f874283ff164432581790e6e1cec2c6873f00021bcc26289030e5e04b40ff899f07ea02fc13b86d282f300042c681790e0e094c48787e08dfb093c2d14179817a16342c8858f000202d40bc41ff878e24a20bcc0530e021bf412987ff098a05fc2b785730b0605e4013812b04822a840f1805f006e05940ff81a68c9716342c8858f0002161437e80bd0c951e8e04182290ced192e1c3864b0e7e0c3c4b1464b8c961c1c3b3c2531511192e261864a8dfb1c043e38739098a0cba1eec3dd0afd192e11f883a86cf0e1c2c2855d0ea508fe1b3823e800316342c880010c96276439f8a670ee108fe187881f047e12ba325c0010b1e163437e87710ed61da43b987930eea062c05e855f0c9627f43b646fd8b22163437e873f136e) (ReplayFast.packedGroup 6 0x2974385483b846608d405185f8904f0be4246471194ba1d0a342c29705221cb2226c82710750da654186108127024c12a88dd0b450cde2d78a568307060c29c812a829b053406b40938126276c049803901260944544809304a221141b4830d066d0da612888450166035c26c85a10ae615c43d983bb009e01d4226891706520c1a19bc4d906910b1e2938336848f022c337405789ae1c4202ac023004a015402b824706d20b1a049c6850eda28b43ea870304aa024c41187cf0b3e16143db88850d2e1e7c05e80e710b61c84139806b0ea9024e3428a2d0faa1c0c2d482550fa2167c2c185850f9e1edc04984b703f211b43e187210702295c3aa8273110b25d43724685900e1a12433c7dd0cc61b9a428c2750e4d211e13a88e50e4d1e9e13b86e28d0b095434285a28e230dec18f46d58c421b82342ca2d09a61ef452e87e681270954049459382020ec21f0c3e1072516364f5858d05a2164c16a44cb8606132c18c465184e61bc231fc5c10b1215fa2beca5d0ee9076e2be8a4711d905560ed815482630b3c16881f102611886139871c8c030194098406b8b6a085c4cf89c301f204c4148806b059d17f601089128b2707c44ca458d8232049430044b384e61c82248c2730ea90f4e22c833b07ce185a1b3c65106d90cae1ae85fc844b006c00f892f0d25074e0e9863f0bc107e627c88be82a716d410b829104d103ce07985f2828707940cb4135801a0d9a085c37b12b104262e1895c81e7112402f40b582fe07e40d34041828604d402f4001816a000402080f30216096c0a98a75028e0424486843f1436061618a84688213096c2cf85830ada15cc0a38a7511f20ad42c98977044a0edc428810903b202bc2a0805f06f20cac01a8ad082a702d4085825b00020104079859f0b4615cc2b689e3056a08941db8851048217cc05980af03c2112c02f83350286150442382e08217000402083d3049e18842d140f382a612cc442858d0166167c2d185730ae208941db88ed0daa0ac2020c4c314ea0104000810b04b2093c07988f30ade15c454340f3800203cc085c4bd0d9103ce000818501e6093c15a8a05119a042a0c2c0010082054e12d824f125102d60c28001016a054c43983d38d6a16543634367801619e20a9c185016a054c262882d11e627642d1856f033d054e000887301e71ad42cb86c0819b002c006865c816b02d40c287110d0a054c3d383d3092229a426985a30b3603cc2b8836713da10fc1bb80cd07751e9e0c2815313c621b20a9c0b5030a1c44342815311861bd20a9c0b5030a1a1438881530deb0c3c26185a30b3627642b883bd019e0d220a9c1530de91a16342890d0986249448e859a8d0b009448684c30f4e2354492859b0ada2874316868500be01bc03b831b152606823d3c9d912191c4600086b504be165438886c68ebb16ec2f847118e6a23d209dc377028a11a2024c207027601222adc55100ee154a1b3c55b13e906164838184865b00e41a44185816a0cb41b381850b2710fc2a3c2550166167c251c5710775061625188d500021ac436386c511ea23f443e85990309128e21f854711ea10fc12a886711a6128c2d145478a6e12f43d385a286cf00044f7859304aa168c2698948865b02d44f785470eba0cb4388836690cf095447685710b3d1c4643385730e21219e40380b304aa231411282430582204c45081868e231d742a3832d11a20d9e000855b0d621b0c36386cb0d8a12dc1b38866865b0cb43ae854700021b0c36580010ab6219c2ad83870e211d760008a2d0f15188626986c888f311e418245478002156c2a3859314aa1d7440389f50c4129560008a2d0b271b042c986c693df130c05a89ef0a6e166c2b7856d095a295439a49ef91ea252e12a85a2922700d402f48f580021b22433c9f50d7d02d605a886690f3131412e85a290cf000449489110b1a219c43c84c30b3615c43f485a3061e0ddc42e80cf063d21e62c68867000224a42ad8591098621b42cd87430b0a1cdc40a89270e821b4c1f288788b1b244c2c685910e7d219e000892912961f5c261859b0b021fac2ad88670ba61bbc1f988f49297000449485910e76130c2cd8581129526ae13f870e92971d0c49383f307f61cdc04686d2922324442c8858f0e7124a636685910d6905ee0bd87ab1295169612985a4920f094c43844a794ba1b2a1c6c2cf120e065218bc127133d02d605a83170b46167c2b888fd0ae61fa42c6858f071a23f43f0438d897a1f2446284a711d90c5e00084b30e6a1b2205ac00104aa1b34259858f016a1b02049c0b30b3e168c1c685730ae2009c462824307760c5c0ef818702260024049805e9143002401a8092913f0234377488593de16342c787c689671b342c686c6866f12cc19b84ac80a7101c029487f8576088c12440538822014c00582ed102d203e005800d0cd51d5e005800d0d15162e1f289fe860b0c14188800b001a0baa28dc00b001a199225fc58b083a146c43144b188f615fa113c22310fd068629b84bf0aa102de2e380b682fb089c3a140b7844615fa000c00110ee00040d0817d016e16142c085710ada12c43ab8a73055a10fc15c85ef06f2203c53b4757800205f41868991129112c6000817d096227b4127855f91fa1f4a258c4b1000205f405b85850abe27f4079824f0abb26ac2d144b1816e)) (q (ReplayFast.packedGroup 6 0x62427884f705320a6c08e85d307da27821a3c839068d0e9613986e2868f1c243f38ac5046211443ed897503f20d1639386eb0f521a8c139806b017d0cb62ab85590a0a1512122c84509b20cb20bdc5a5016615cc0bd8244862f135c41b42e787da174a151c08104d508c62ed8395059201f20e7c1290c21067600d88e882a7273c31e40438022010a045c2e905c6123c3c2407d80b601f435c876d0ed20f1c0458a630ee9022e0a9807d80b601f404586bf0f6e1efc4048291017e0a6414d87990ef21a3c4cb8663124e1b841fb83e90c4202b64b2819c811701f404580ad0faa073c14b873b052202fc1118289046204a408e82d50e06019c12989d3018108c649384010dca0fb444e8345052202fc14c829b0c86259425941cf8b52178c16882cf113a249c0e7812902360d1426e83ed0c8506262d485e305a227ac08e889d124e046c308834509ba056e1f68616815b01f40458a97025a267c05f880905120a5c3a18223015a1c2c1298243012e239a056c29b052e2a5c3d686a7078e056c376858d015a239a0adca97025a2394394899f0a99022e02d84a70d8501f602d807d0d7e1edc09687bd0b961edc096858104ea1c7447286ff1002291439b407d80fa02264dc87d280fb160402d807d078e04b44cf80bf02b60a5c14d827504ee0b5404488e70192272c03389950c3a022c37586d30da2239440086ce815b1874045c08b07ea02b20adc80900f9053617a83a080fb016c03e82970d6a0a4405f858104ea09dc35986af024e23940a6407d80fa016c13f82750d5e0c5c35b407d80b61acc4e886af04ee1adc4e686b10b021b24400807d0d6905362d286b0815b262c054409385ce0b8c1ce87788113006c34788e70ce1016e118805b01121fac04987d705461ddc3a2815b0e5621542e985d70ebe16ac2d680ad0e1a05341a382730dde049c077414d943e1ec43ca86ab0299056e3d887950d5625940ad83f707d2287c1d2415b92ca1ec43ca86ab0ba6175c2d684fd015a1c340f58a6e829b091c53740ad84ba1132044c05b0f821f5c1d683c10f9a024c11887eb0fae1d143bb8a1f07e61ec43ca86ab0ba6175c2d585ad07561cac1e584f714de1fa40f2824709a61c3412e803902b6069c43c865903120224056805100b205321e5c6ab0f2a1ec41f985d30b5a0eac2d585d709fe0d04429424783e2091a1d6c05b04621f5c3f58a630f810eae50f83f30bae259427e83a595b629ba163c4f90bad0a8e1fd889e848f07a44f3423180b608a62c088de814f16a414b80a711660eac48c41ed852e29442f18169058d071e2d480a7842a0a5c2b5849714a1016e439805a80fb16d40f685b5042a0a5c50a82690546179403e83d1014d056617c839c81730854302852c811710b41e0881c80b7016c3b6870301261cec14b878101161f542d48a251516227449383cb0bc5022e02d876d0e06024c39d82971022221a02ec581104a1f4a02dc0b900b601743ba85a9011a1b5c1fd842e80b7056402d80b901261cbc02e81c705421d1c045847f048d022e05c80930e5e017402d8159038e0a843a382150ed61bdc3b88173011619bc114861b04620eb411b42298b8216143b7847b0ee6220c26483a50b0d071e3b586f70e5e071c045866f08fe22043a3415980ba02e437b80930e5e056411487930ee508a62c28771085608a43b7442b842a0dfc118c4b708da15ac2ee8a4882b3024c05c805b0ed610b437b872f02b208c2114c8250ee505662bd869d0bce05a4293812a80b7017405c86f701261cbc1c3805b05120a843a385c1011619bc114845308fe11ec0ac87710ede09ac30d88990612205a02dc0b90dee024c02e83870e5e022c337805b0e8e16d40ff405b870e11fc02d877083ff2b3445940b98172024c21584e3052e024c05c842b09c627440ff86ec89c71d0c240c6630da507fe53882d08173024c05c805d0de60a5c04689d10d9d02e6240805d017207fc05f829713261a743e481730f261f1a0ffc08d04ea0a5c4b689d10da102e602e809309c61a1404686d3024e23940ff405b8172248c02d452d852e2b3a240c09300ba12040468a25118a260a23fc47f08a512c6267868289030e1c2c284e30d0a12c439e84810e7e1e4c3a044818b8211b425b8753157e022c3d184810ced12c62e083870b0a022c3d184b10ced138e04689d10da5114e114863e8857023402ec05d0ed210ac2be442f8ba61dd2215c05d02a716040a942d991661a742f1809702d2149c4b3423181721dc20e3c8110ee1054e43e877280bb017437f88851376017602e88c500ba024c0a986630e85054e093899f11ca0b6202ec71100ba054c214842d0dc60a5c51281c70dd1054e02e87110dc20a5c52e823112da1bb405f82750da10176388829700ba054c3df89190f7e0a5c493845305a1054e02e871102a610b452e87cb14ba28943f1882d0de9054e388805d15160a5c4b687290462153202ec5cd114a2254216842f08560d7c3888297017a085413b80bf0b6a178c450888d1196202c02e856b070a029c0a9405d89c614b4334805d133d2256388829704ee08c405f471181261cdc36980930e2209dc05f89cd135508c62da85e4838f0c3c4518097046208d40b48567112a178c2148527038d0b4e0f8811f824a0b4a02ec11f00b9231614b89d09143006c00e8230910b) (q (ReplayFast.packedGroup 6 0x1cfc34f87a500d502ae38485850f521a8c3f0806b0e8209544da400f86560e340078a690719003e23684950b5216145628709144a280c3a0872704aa003c05588af0ea502ae50187270d461e34236837f070e0b8c3e4875b015609cc37540ab8b5200043fe85fb123214ac27b82d30861003e2ed82c908da1254000805b05120a443ad82230486090405780ab02aa03943a98407082210541ec800f001a172413540e58af615dc13980e4871b0cac1c685830002000c41287bc871b0004001838d0e6e1ee41d687bf07560a5c000800310221eec3c987bc875b0004001838d0e6e1e6434783ad075601ae2d48297000217ec0358188875b00040018a2507571bfc55b87bc871b000400182550ab90d8e000805a868f16a400083870a59071e27781c68657000400186bf0b0a1e0a18bc00100050bde0738094810f021c1f042e9801a18ca0f3c2f7074102b60f380ac85c7000419b40438032010a10cc59504310b662cb883a849700042b5424593960f4a118c00114ad02d612580b48087018c02140a78b1e029a104c2e90411086625b8a4883ff000455741ed800224020e7c01f0655015e01b8056838f133c445419f90ee26420c4c001116505ee000869c82b716141b141538a1e1272098c569073d035609282d4817315940a9405580321802001c8d50005006e2c085a48007006c51a80028037000c2ed801b156e135402a87dd0d8a16a449d873d119228a43e2859b0ae207fa02ac00300362adc02a86cb01aa24ec304874280ab000c00d84d5072a16a402a893b0172166c487856f0ae214b40cf873e817308c400180b9127616a4098829712ea28a41a286e282631a0439f873911e60f0c48f881512a204c4369405590b616a400184d504622adc2ed82c9092a01540ad859b0ae20ddc296870f040215642ab85190a0e1514475805100b210ec23484630816052a0adc00309aa243c24a8231072a0c341bb8319062e068c54d40b98b52000c55b887d0ade15c405c86c71276062435a40b990fa15c40018ab70b52015435a8297038e0e040ff86c080ab24ec001401b800602e42b785730ae21f9c3ed85a900aa056c3a0817b00361f820adc297145207fc3e4401b8b521e343d486a3039e14ac168889d124e17ec00d84f702b5073e2d48291017e20540bfc85b01fb0eb4375405580061b2412e80550dbe1f8202ac0030d92097411887db0bb60e54164849508da03f402a874082f71314129817f04822534256405580aa05ea0c4c52d03d905ee0bd830d048902e600187e70fb616a40c480b90fc213142d28741052e28a43e489f105b102e62d4846d039e1d0414b8a290171073e2d2800283131f6c00186c904ba28c43f0846d01fa16943a040fd8b52071c1c080b981721f2200dc11b039d000e00d858110fa1c2446a801b0b0221f447985cd158a03f405f85b50522085c3ed89bd112e1a8c3d487e10ffa11b42708a57104e12341c1838505ea191c19180030cbe06ac28040fd803603f42c0887d04ee1bac090884681fb235400d858110fa006c2c088f301fa02fc14882170d921f84468880b0e8103f63ed885103d6160436487e111a222f43a0406b94a205bc14b82cf0bca178c0f881031301006e11880fd003601ac36580d506ee28ac18483c307020ebc1cd811f88522b5206ac0b10f9501ae00d870b046203f41ca845b0162035418688fd04aa1d0c14b837709a602c43e586a90f5a1e44353869d116605a40b780a508fa294c29385390f5620cc23483d508521e6c47d85eb067210640f285b10b6620a408f86ec803703f400d823111aa1c140358975068a1b3a035c5a9052202fc40a885b00571944367401b8b5208c407e82c911fa134c1bb845b00d602f443e8a2b04be15bc4df801b05c61e141b588410f120c3c3be401b804e0c24118802b061e060c00d87c512ea0f0c3738951026304cc098401b8312006c349838107860eca015c23106ee134c015818906d61a7a035c8fd00d61af412a821883b309cc342406b846223f41ca82c900d6097c06a802706ee134c44e892709de0f942ac8551106607643d540d586ee134c47e8319063e035418382b3106501ae2698451129619c4035418983120a6414d8927023a17ec1fe8a3a80571f6434d802a84330d7c10c406b8d8a25d4035885b0d5e28e405f434585a20bf408a840b10650bf61bb84d3059e0b440f2811511f620ca098c3e5106503f63f381310e121a8c3d4878d01fa06242ed8291052e0a6414d8927017e1d041fe83ed0302160c25c889d09de21a4179884105fa1f220c0c78d0f521a8c38487db023a226a07ec7a90d461c2411884510d9225d40c08345104609543a080fd15150d1638487db10b60d120c0c28905220a5c05f8741044609541208243030202ac00742fd89560094461421995161cca098c7e70e120d1c35187a90f1a1f84512874104aa1b241d5848500570624118845105220a6414d80bf0446249c1fe83ed005607c4165899514b6180c31a85290cb616a42f084350786210450782fc8057249c1f683fd05360a6409882d50252265452d860308e6196c2d4823108a2178421a8381078615ac10c802b131a0e32098c92707fa14a42d482d502520b9c52d40fd93d60b4407e8130868f1c241a387e710720eaa1d6c2730e4d0eae2d4878d0f521a8c56287db117e) (ReplayFast.packedGroup 6 0x17c1ba8061047e054c12f862f0f9d029e05f85c7046215942d585ad014e0a242f888890a66088414181aa84430ab42f88537061a14cc444817911d60f0c1b9839d05e6134c18c41ab851217cc21482ad05260a54119822103550a0e19c83fd07c60f0c4a841ab8d1a1e740d54263878628da11fc821119d08c605f85c7014e0b2405e823104be23f2053c2890e820ab41aa80a70f9108c614480bf0b8e0ab42f984290ba213bc118868104670014003868d0cd508c62f9844303a6208426a8730844301840e941d986ba293c3ce41d38be617c422189ac838b0f7c41541ab8efa1a4c414417587fa05d20bfc4ed142d05e6156873882eb13f42eb415f8e420ab438f415380fa17ec41480f587fa13dc2eb40a788521a3203ec5ad05cd01ae11081ab112d00ae119823502ee05d44274003805616045198002801f097c402400380560b24001807d14d201ac0078179001e04b4423870880d700ac2c0859b0006134c3e9402b8006003c01584d900d61f5411f8585065e2af2035c02b0592029c0358153109203d40af828682a7003c00184d90b0a0cbc1f7812d068e1cf42e5885b0e1e09cc240406b814e01ac01584d9014e161419785db1222003c001815304620f845228acb0cc6216c36981d90e1d054e3e186090e7500ae001800f017a0b2401581d30faa1f9c11f81531072212407a825f05060a1c37682230a2612c40e28575011e23bc040885682a70c0c2678583001e02f43e58993148a02fc3a1822302fe0c3423b88690602054c3fb8818847f0c5c3df41d3814e01ac01541c78712086a0bfc30309960c741bd803a8057000c00780a7000200ac3d686a70faa1f7438587e7025a134c522899f0e8602fc281817f075208fc3f1846d096e239439482730dda23bc40d829b053207c430887fd091a05c430983410a5214020bfc00f025a267c05f86a70f5a1f2c1e2842d05a20a6c14c88e50e5209cc3768a6d005a180c22e833b06cd00ae0078003014e161405e82c903a600ac2cf825f098608fa015c003001e029c0e98395038e05fc3828809052200aa0bfc00f025a0e1c2c2817f10ce2024148826282ff003c09685a910b2267c05f8663052e05fc40442978e3209cc36e417f85320a6c2d488590cc605fc14b82730cf60eaa14bc6e908da12dc1d641c7801e1c0c3c0879f0f9e1f4414b846d113a12dc50188ef09ee1c840e386e483a70b4c0e987050e02264c015c85b017e198c01541d3801e0b4c09681d30f8a219c4c98263817e09cc472872283a7003c09685a9000221644cf80bf068a0f1419586630d76174c1fb83e902fe2b2c0e9849504c5074e2d481d284c716a442c83a504e61c5439284b7023a098a1d2c6e90db212dc5268262868b1c7c33183a485a716a400787030f9e0a5c4b688ef0e421b9413980bf042e249c08e89eb138a09a444e85fb079e13dc32142978f3e1e0434b800f0522216c05f872104e622742fd82d30dc908c62ed88c904621f12053c0030bb60b241e5400391aa029c51a80a70b0223cc000800310fa2b1438487bd0fb61f84209846d0ea615dc51e874c814f10ac2c280a701fb21f43f340a7885601ac21580a7076610ac2c280a70b4a0b2407e82830d0a003c1a287410c120d1c3e440fd852e10ac2c280a70b4a003c1e9885b01f90a5e2158585014e169414b887d0e810f4e39e83470c121f1207ec0fd04e623bc369834707a503f63878609068e1c7a053c42b0b0a21f405380fc82ff1b64139871481fb003c215858510fa1f9c3c686a30f521c243ed85a901fa02fc1488217124e04744f589c50c0609a444e85fb079e29aa07ec0fd11de05fa07ec78d0d461ea442d80fd113a17ec169442b8002000c00787bf0f7a23f4217842b04a61cdc14b88ef0dc2235413987b910b61c72215c42f0002000c3df87bd001e116c37f842b0f7110be00080030f7a0b2405f828305220d12215c42b10b623bc36a442b8ef21e64347885b0e3a09cc44e85fb0dc20b4e27b82d288231f24564874080fb000403e440b84ee25f203ec5db00f9100e27e84f50c8d0fbe1a3873a87c3291439c43d38da62a3c37143cd85920a1a1e5c00100f90ece00787670e860a5c10a820309990eb64ad875287570474288438d8a321562195c5a9137d074e2e983f707d210b42d48001140e074c26e889c84c7296c27888be838f071c13142d3903607c41f78a5a84c70b8c2a64231885a2462025c3730a32012a0e3c8bf124e13c41e6840281ab07c406a415b80ca0652072c5b50461029e03587e6801f2354007406b913a256c0e3400f8656003c03588730e0901ae007838d00d627643ec406b86560e34035800f801e0cac0538ab704ba05843f340a7871a029c055c58510fa27643f040a7801e0cac1c680010bb60b2402d858508da201c05387090e1602ac072874d0a2e28ba072c5bd0b7e20140c980d104c502ae20985c10e9a13bc28a850503260e244b7848e814f0b2423680010bb6016c2c284b70156039425b846d10221d0c0538413017e1d4c2da837f0461039640887408157161414b86850e82029e3a185c108261d343a985150a0a0e24475400f86560e340078ab702b61f8455b87670e820d1c05387c8801f0cac1c68585001e02ac3ec878f0fb502ae382806b859212544038ac6801f0cac1c68585001e02ac3c788070e0e))))) (q (q (q (ReplayFast.packedGroup 6 0x5f447085810eba17cc293842900d20ea41c083c3044a164c049803d025a239c1958085003602fc146839b1432032455c83e507e20f9c1d781d910c613bc0218087005a267437840878786180c04f8829039e0d6423a81ae807b01a41e183810752000c144817d11c2029c1ca80bd01520454195808507360f9400d803c810b17cc3ae8087010a044413a86f90176002449040a9872a01a41e18003051205f447085f308520e040008593075216041d880970656021c05f828d0736286406483e500520ebc0ec88410bfe218c17984ef008602a439085170fa502a63ae84e909de16044448907015205fc28e8193019a271c3fe81ce81530d941a6831a80870b240db828101ce010c0e0806703d600c2043c5f30eba1604111822710fe094c0ab8275048a2484254808681130b241924069851205f40538395017a0cac0548069022a048409680890f861b8c20d81c8811304b43ae800311c217cc2c082ad088a25f43e98533052e1d5a034c0a9017e0a3c146832b045a000c144817d11c217cc2148581072a02241e3890911ce266c049806907ca0fd41f8886309de26740a5871f0f3a006c021870103d607020a5c2890eba13a427780bf08521604222898f0e36052c005800d0a46218449d86650ffa18c20a5c14b0e9d01a64c5845706b601a40ce414b86720a3c14682c9036e0a04073829708461ea4431804309de052c0df8067035a057a044c00311c2022411087c282ff105c29088628113000c47082ad0111052e07383390846010c435886281530cac0be800311c20a24197827501521c7c00d88e50e0102a6164839500060a240be88e10656052c2c0822304ee17cc3ae844501520ce421281d081530a240be832b052205fc1e3800311c209dc197822d0be610a437583f513160a0c47380c908ae02a4034861f0c8a0db20bfc00311c217cc22484450b02088c13a82770eba218449d853b0a66074428a85d911ce025c43f817f030e1be400483d88523000c144817d11c20b241ca832b0112052e2c0822304ee17cc3ae80bd055a2224221829103a2105c432886310f60d340a5806d06350cbe090840b055a1e9a195c2c902fa0c9605e816110da0c5626c825e82fb029c0be856d01f90ba621f83ba8393241c01e417d8392029c174817c83930c5414480a703920e041748743072a1f9c1d480010be617c421485270a6e0ec43f180970486092412981690e1609142c187dd08da12dc24d4315814e13320e4c3c707860722174c0a705120c540e483c705d20c5610a879685d30a541498003014e1eb43538289039204b4495890905aa019c30786030c92196c21c845d06760db214dc75505161cea14bc5150846218a122c5f3048a09220e8c31103a1091650e818702af00240ab857f07b60e4a119c889101e145420b886283a3002c174415182da05420e4c7cb055a1f520afc2450c21029e00180a70d561ec43ca8001152e1f5c0e485af051a0a3c14587450fd206ec3e683810786295c2ff85af02be174426f829a8393000c05381d10fd2000c0538a970fae08cc3a2893b0e1a00041c083c3052e1ab43d886ab12a2271c1f2840105521bbc0e48133106508ce00180a700020e041e18297152e1ec4355829301420e6c1f6868d018610dc094871683a3029c0018a970fae1f340e881bb0fd107460538003152e1f5c3e6874505260a543f4845b10fa0ddc26987df0ae2000c3ca87b10d56054c09482d503ca07bc03385590aae1cac06084e90a32025c4568aa88377000c05e845b0fbe24ec38683771456134c187836b0fc9057e0a9812905aa019c06440a78466029c2b68a9710fa1f4a053c2330512057c1c083c300022a5c3cf8697052e029c2d7828d14ae0e6c1f683fd10821f4c2f985f1085214dc2f487d1013611cc2fb864302522862053c233152e0a24053815f07520e041e187550be20c743818001052e1a5c3c0879f045a000c4a889c708020aa437281cd03a212cc4a8840107da271c18a84030c1a0d0c0dd431d817a094c2738227010a2a6437c86e504e6248218ac00311ca2b6408d81291485057e11980a7152e1f0c34c8289072a02f411c85f10a6e14cc2f98a650fa211143ab893b0e06134c18a815f14060c5e22d87ce862b0dd4103838c85cf23543e74299943a017a110c2ad017a08843e442338466171c05f828d051e169c2e380bf0ba2174c1fe83e5042e00044de829907520e041e182251082295c26f848705360b4e1af81d8853701f44f284ff025202b416a42998aee15b4303843f0b361d2418a8462844b0f0c1d48224852f04142c9429189da13ac043c6f9010e02da141c0fb0ac108ce00080a7051208cc15685f30f9210a41c083c30b2625441f283ed07fa241c46a81810392073414682d5017e04541118961129d08ce0538289017a088611082ad0be214dc18680bd145508862f98443055a094c4008573064905e6186805780ae28aa053c289014e0a2c118874102f206ae2b6887c82f31d040bc83810441029e0538231052a0a4c05f85c7051206ac2d685ab0ace0e5405e82390be617c4299853b152e1a643cb87c3088a11243ab805f0672018432141ab814e06ac118ca970e7506ae05380bf0b8e0a241498295017a0b241ca8239152e08543cf86990f021a5c2f985f10f2e1744299853b0f8613bc22284490eae) (ReplayFast.packedGroup 6 0x1843de85c70be617c4224853b1069021e39b82c90f6e10fc1aa80fd010d003e007870914d20222007c0890ece003a044c023001e00f637f893b0f79006e07f877e801f02241e68023001e00f400d86ff0842059c2dd85810bb2008c37f84bf0a12071c0c9403d807a008c00786f10ece1c7201ec03d0e16235438284f900461bfc4d984b5117d021627c87b8807b241c007c03d059202f40428a35001d02160118627007b00f43a0802314d21cda01ec03d0e4e008c021ca690e3900f601e80430046240c3df4043825a0b440428a69132e1e343d486a30085021601187990d1e1de44cb804383de07ca01ec023059202f4042809b022a008c01e80bf0116008c02187b70b0a2a343e940438516008c021871d082a25cc564871e8087008c02180a9013e26ca054c5af043a0a2c01187bd08b61ee427c82030baa0efc3da403d804600f4021c0a90f7d00f6011808b00460b2405e8043007a1c72021c5c704c2010a056cac90f69010e01180ad00861eda056c0ad0172010e02189b2817304540118ac90f6a25cc26c859b07ca160c16387b8815b04a408d8023059202f4144829305960ab401e87990d1e1ed44fb8611042a028431488d50f7213e411b81bd12ca053c0d940a9936613543f3409f89aa010c393408580460b2405e80850137003c37f40858046022c04280430b3616142c187990d1e1de43df87b909f20b1c16882d50ba20a542b185ad091e0cfc05640858e3a0214393408b8e6e1d04042c4d5136501a653487d2808712d426a84d10fce1f6c49688be807b1614043402b887e128a011c02300061fa40018023005601a43eb402b8056008c00180bd000206ec3e683c312760ddc5158309149e047c08b402b8006008c01e802b10121f5a015c003004600f43a28ac90f9a062404b887d0ae20eec21d82fc804700ac04585810fce00f404580230056010c2c0808500d21f52042c08b0b021aa42b6856f017a027c02b8178808702e456485810f9500ae1ca80bd005608e401580010046022c04287c907020f0c11280bb0086125416980a9057602fc2d78217066e0e6c4de815908de0fb41fe82090c82026c31c8a7a81530f0c1c08583000215b42b9839512c217cc2f88429088614fc1d88a4f0152025c18482430b320de418c831f060e01b4159894e808702ec00080230f920f0c1c0808b0b06241c562804305820aec05f8337073611b41f284010d422a54374404387860e04000856d0be617c421485270fc211b42b980428177022c2c187da810b00ac011803d082100ae54b80010046022c2b7803d005622e405d87c30f3e1a5c2c1838102ae021415d80bf066e0e6c0ac846d07da0ff410484d30fa2026c4988914810b00ac045858302ae2a5c01187c3070200f405d88b9000215b42b985f30be210a429385370fa211b419b80bf063a1c0c25b8043876226a424d402b804600ac045856f0ada010c02bc53702961cd2021c0bd061a05da015c08b0b06008c2b6856f007a0b2405e817f0056010c1c08ac90d02015c29b84bd0c5a12b448287f30531015e3408001017a0c34042846d066e02fc02b87fe8087008c045856f007a1ce40bd81691236008c39c803d010a008c01e88110f3a1df43498042805702f42f88537061a00ac564868100ae074a015c5f10a6e021423688890a6605d41b985f30886000439c879d0d2a1df410a881103a61c04030823f005613bc17c848e82ff1f14564873c82ef241c515410f8b02160c3ee40fd8312025c25140b98b021d0a013c05f0ffe2662011c023011616042604023872a02f401182390046173404585710ada0e5421f82ad0e920eec08780270bde078c02f80fd14ed008e0118177017105f629d85f10aa60af42778a0882ef022c2b6856f007a12f429b84ad0be205a42d1823b02f608c205cc08b0b06055c1d4856d007a02e454b879f0d2e1a643e8800114ca11b403082d1059e046c0f284d306f6168c2ab82530a4e1c0c25b8170817300f411880b9152e20443c0879f0d2e010e0bd81770085055e54b87ce8047022c2b68395087e22ec156853b0946043c011805f0b060df423484d3103e01b41908a930e6103f62b88954817705f439d4085810a1f1a05cc0690fa102a602f88130a7e17c204fc81303a5022e045812102ad022e01e808b013e2024372409f81fa022c13f803d13721c9c3e9812d100628cc384408b811621f4375408b81fa000c13b8451013e000447085cd007a02fc10b80a901161e343d487c907020f0c0c08116811723840548277017e085c20d886309de114400085cd144205fc1c083c3022e022c2ff82d3017102a620d80bb055a25cc01380a8830317fc05cc0b90ad6099c13484e5079e101205cc5b70b7202e20bfc41b10c6141414b8695101e08cc409843d027e119a0becac90f8505361f8814c82eb23ac564880e82bf085410b872c829717c411d812a820f041c16240fd829603f20abc03d05a1052e1ca80bd029621f411c414b813e21f42d2803d05a20b3c08a811b02961f241e1895107da0ff446a870903d206020a5c59b087e061405dc3b90b3d02a609f8812814f0ddc21f8468813f0b2405e80878b360c542cf408595921cfa021c03d05a20b3c08d812900861fba034c03d1011010e0ba807d015900f601e8003014e08a43f5403d8512000c1ca80bd0002)) (q (ReplayFast.packedGroup 6 0xaa0bec62d005505e6529802a82ef2804015417593e600aa0b2c2a7005505663c9802a82af06a4015415592b200aa0a7c91d005504fe42e802a827b20b4015413b861e00aa099c539005504a6252802a823f14fc015411b8a7a00aa08ac531005500ce24a803281ff131c01540fb898600aa069c4bb0055033e24a8186819712542a040bb895a00aa04ac4af0055024629b802a80ff1254241407188ee00aa012c4950619008625e802a800b001c0028071004219bc00186ac804300940108007000a062c26a80710cde003c339825d0c5e02ea038c4d5004a008412c882e805703ec04a80710f7600ac06540718fc6024403887590b5e0254015877114ea17444b586e904f21f8439284c909f21f62038c09500fe1f44015877114ea096c1ca81470d4209bc06782e1055601c449e8830819f153c3f040918fc6025403f87d100561dc453a825b072a051c23583e501fe034c136809105c2033c0d2806f00b203b4109409180561dc404885d281a701fc3e8809500561dc40a3846b07ca034c3f140ff80fe1f4404a802b0ee2051c235893f1061033e01587710d4207f43f0402b879201fc3e8809501f61f8c01587590b5e1eec40a86e9027a1f8441983e510a900ae06785db0fc2025401580ff059203ec14386a100061f9415f87ff0fc201fc3e88095028a1a84330837d02761d8c4ab85ed087a10cc28d40ff859203ec143809500fe1f4435087e100061f942e381d3111217c40a282070a661d8c28d83570db5033e00187e4814f07dc5614095812a033c07d87e300fe1f441e487bb0fc2134c0cf88fd10660c340a082df014e1ba441f84010fe9025603f87d1012a10543dd83e5019e03ec3f186c7022e1f1c05388d50baa1f643f084ef09f2134c1bb8559040a1c9204ac7e107ca033c07d87e300fe1f443508a69084e134c0cf8377061a029c04a87f5147d033e3f087710d8e008c06740fb8b020bfa079c039016624dc425804081e30a3c146836910a9034e42a8758819723e43b8407f8fc201fc4dc87e280ff01fc065875880ff01fc3b8826f01a503b612d88fc81a701fc3b886e904e209b43f187250bbe13e447e83fb00fe1dc412d86c714d217543dd83c70c79034615c80f280ff01fc067ca690f7501fe22d87d900461b1c03f86e907ea049c3d287890d3e134c47e887310da095438387e30e7e205416882d510a616ac2d68295052607c44d7407f80fe1d644dc87e3019729a44fc87ba80ff032c04680030fca032c03f87070d8e09cc097872480ff062c47b807e81971eec01186c7000600ae139802a814f169c2d48091055a1f9204ac0a708c225a2048c5af0b521d6415787e481030024078808e80571c943f2845b09a61f64436859b14d21f8c3dd84f901021f4401582f3091e158c2ea83e5080220cc09e86e880570ddc26985a302520c64067802b061902061f982c680ff003c363407b81fe03b2032c353060d015e13680be80a7161421f82ad1496170c029404b8622003400582eb05de0e9a01ec1c304d500c6037805106f623c2014c77309a6168c01486b904aa1cbc43986f701a6032c534859b11aa1da41a485710b021dbc18487750c361dc442e876b070200c41bb876d078223fa018c77309a6168c06980d106420c1c549834f034211ac1b14029806223543b7877310fa15c405e8a69012201fc42e877108da128c04a87690ada15cc4dc87750002134c2d1868900ae0ddc21d844100ca017c03d85570ab223ec29a81dd03c62a4c2358987007a04a408a804b0e8e00a4389833701920e5c249407b83f607540eb824904bd01961bb84d3027e20cc20c88fb060e01bc09440578ee600c443e80bd14d2024403f84a30ed223543b7856d13721dd426986890eda046c1f9844900ae1d1c33385af0e2619840be85d514be017a02bc773006221f42b880bd14d2024403f885d0946046c22480810ada134c2d18689004e0dec02b814f0e5d015e3b9803110fa02f4534809100fe128c08d84490eda1da44dc877509a61a241168905023e13bc11f403180ae00c4499811a80631dac499876907020f0c05e80950ee6015c3bb84d30b461a243b2887d11aa15bc3b780310e5e094c515830d030604cc530883280630e041e180bd045a29f41318ac9120a056403280fb054a062c01840578ed602f4000877309a61a1c3b2876108b621b4534876f0eea1da404883c3070201ec0aa80570e8e0cdc1cd815908de11c43fc40578ee60ddc5348091010201fc3b5876907020254269859b0ada15bc2d1868900ae24144488a611529015e1298057017105563b98a690ed2134c436877512161db20a7c2530171050e0b485f1051205ea06cc0d90a6e05a40a185528253134c508411f87e617542b2887313fa1ae208dc3cb0eed040e12a88fc81fb0dec2ab40c18012023a05dc1a70402059205cc6f902aa21fa054c0030f82008c366409f80ce066204dc329066a1492045c1eb0e1102260818188810f0514020805a809b0d84026852e801f008c00780870dfd003e51a8061001e021e534870880c32a44007403d84560a8a007c00f004600f2007c00f00461efc39b80610f6a02840ff80bf010e008c090864e810f008c3da80a115920a54149868f0f3206dc16a80c100ce1fba030c0230e6e1de43478799017a021c096899705a20a2414581f3017e) (q (ReplayFast.packedGroup 6 0x8260e88558840f017c04781330aad00b625b802c8407093c4bb408780a2021a0ffc4510895001e234800683fb119400341fb88c6001a0fbc46b000d05160a28006829305240034137826e001a09cc139000d07d621d800683e7102400341ef880e001a0a3c147000d077e1bc800683a30ddc00341cb8882001a0e4c443000d05de21e800682eb10fc003416d8832001a0b2c417000d058e1b7800682af105400341438826001a0a0c141000d045608a88b480cf04ec04a405d89de1fc2029c0670d7a014c02e8765004602ac3cc405d8286093c03386bd00ba014c1af835d000202ac3cc80090f3a0f0c527400981f6166c2b785710011019e033814380a61ea407fc0210b45019e12a825b0e661d9400187b100a61ea4030c0210285017602980ff00ba1eb4426825d0d7a062c12c87650006003c3d8405d8316173402e825d04b21af43b2800300c21ec202ec17500a71ea4029805d156e1bea02ec05d096e055a02ec7a90002116c02e405380ce1af4029800702ca26cc0b1879882cb134c3d4416386be0d6c1e383f308a9014e35e80530b0a160c3cc87a100461d940b188770df5058e011876506ba186c39989b70f51014e1b0835d0002014c3f687330b3e166c25a82590df605cc24f40538d7a1d9401180030f321ec42cd880503a6097c029802514561ea2029c805070e282c1748313047a014a02ec7a108da0172033c00100ce0174236815791aa1e82033c9530f59010e021872680bb0d741b0849880931c9c22d8722800f1f4c53487d300ba001c37281570092124202dc46d096e019a024c1ef0eda072c3818261009223f412a81c880931b940ab81b71272055c000816300b60124207805f0ada05f20b1c021026603b4207817900b615b40ef81dc80bb001c3db8157036e1b0c01181f2805705b431b89de800f1edc0e5870300561b0c26980071152074446a859b045a1f3c2b78571001212dc0fa4009827605dc0048162800f059400387b700ba00ac361815700461db4102800103961c0c0fa89a30a261cec2a981730a4e2a0454c41f583961c0c3cf86970f9e00b40e84165800e1edc02e802b0d86072c381813d0f9e238c1798165101a1f0a003c7b700ba10040fa813d0f9e001c24483a083eb072c38184b705cd00ae02e81030e760004200802b01da016a015c1cb0e06116c3e7802b096a12dc0a1c59b012215b40a1814e8057116c3e7805d118e13bc51181cb0e0602f43cf869705f200bc269840f0ade00aa0f9c9390ed907be1c781568397072c43b876c83b3269c06841cb83961f4a05ac0ff007202d20abc1d902ae1cec12a855e83b3055c3e986c309a607462cd85a30b0a07444af417b869e0d2c19041578e42055c3e9805d03b21c0c0bd81ef0992008450187ce82f70764381817b051208b4000876d00b60a6c2e381dd144e0c5a0f7ca7502f50766439817b91aa1b0c02e87cf02f61c0c50180ab0f9e1b0c02e828909f205ec3818a030f6e008c3b681a50ada07743eb82a10b521d5441e8a9c82f7076426a88750ed9055e0bd8169042a055c00187d70fa6072c381880b012200840bc41cb83b22adc36141578eda055c12c890f0fa505d607f85a282af1c840ba87cf00ba1c0c50180fb02ae29d43614157842a2b240ab87c282eb08540bd81690b06072c381880b01a601c404a859d04b61b0c564817483bb02442f841d980061f5c0e9c18b001d074601187b6839f02442f74119851e046416841858be217bc2a9855b0226069c0eb81a9058901a606185f2800b095c002405d80d21edc3ea818500461b0c02e872110e61c0c0e787cf04ea04f451681c983921cea0e7c0230b02103c36186970f3e11b425b8827005e28b439d405d80d21edc0c280230d861f5402e87cf039e21cc38141cf80461b0c2c08a2d0e76289c20741cd84b605820c2c7d50b02167c46a876d039a1b0c3e786970f3e257c12c87030b0226e420781850059073607687d28397096442241c9853620420e3c18b04b209743b986c90006003c3f441018e121ea43518185005a1c240c2846d0f521a8c033c827005f05cc10a8001046e204408088bd03320734033802e805b05cc236800103da186c0cb80a1013a0c2c31d81cb033200b430141c3861204ec53c87c881e702843e44005800a03ca068c00501a1021e0028086804f001401341c1800a08fa020c005008102d600280b4837f001450641bd800a07d20ddc00505dd06ce00282b0835f001440f41a9800a204a0d3c0050ffd030e00282b8816f0014330408f800a07f2019c0050065017e002805e8097008c336804b0cfa162405e81a70842023a025c0050352000c32c80230cda161405e82ef05e20c9c198833305da012c04783e5082a1a2c09688550e9602dc061867702c6028433541a9800a000c32c80230cda161405e82ef05e20c9c198833305da012c04783e5082a1a2c1e2866b10aa258c05b874a834f001419383310666069c3378023009619b20d3c0bd0c95058e45583bc81b314ec15b85f4800f10042e74005800e00143524007800e23540b14031892a00c205cc495017100ae06c802a8297052c01541a58f1e00aa0d0c4950659042e085802a82130424015419f90d200aa0cec1a1005502d605a802a830f228c015412b825600aa0c2c4951581060e24a8ac4830325c4015417f88fa) (ReplayFast.packedGroup 6 0x22608280888083010417040b38d92031436680030d7202cc064c1d1045623f2063c1d10042081a059c1d10166141406286cd00061ae42c082710d6e031c06486b10382135410580590341032642f89fb0d69031e0108114818b134c06280b303a222da062c0c50a2a141409a817703f61454282813502ee16ec2a485ee818b160443140b383e6059409a40958a26010a031c25d07d6037407540118246032407780eb08b2117c0318011067a0f441284067850224ac0f38256808f0dec01a8320803b0744059401782e604f404a80f700ce02f40c88173045a062c0b680f70236019c0c8816f003a05641e3892b019203140a68093018e03a4091809904ae08f413b846f0c160be4247801709e6011a0b6c7b914fa00243e24095823603dc0ac81730002019c25a81690b3615bc04a85a30546070a0acc0ad0f79046e03380bd023608b40c58029026e02a412f8502826f1fa4099c003005104963ef80030edd03de0b980aa80cf019c25a80f700061b2453a802881ef019c08d87e880cf05cc08d818f096a05a40bf82910052000c3ca86cd000208540ac87eb08b6166c0bc87df0ade161409980950f820c2403387cd07020ab40e88137000e07dc21483d5089e0f941da8aa901ee08bc0b682cd0dde049414182f9073d0ab60b7801d149a287c0a9429182e612d453a829102b21b2a148c11b02d205cc25a8a750d9a08b40c581790b46149c00486c1054616a4503427f914e001a13dc5a909f217520b1c27f008505760ae8042829f003400582ec80d317140bb8068823705cc0c784b502d208b44c4856f0ada16140a780950176019c3de83090236047c3e4892514f21b2414d802904f610a452783c1026e05dc0e489d70bfa058c0bd81f684f72b4c2f942738f8a0634362413f84e6010a09dc0230d8903c600085af137a03c204bc13b01f604fc04b809484f3165453f4275801e1ac20d9c1470bfa25ea059c137000d021e0598573049a0edc4608087006a06ca0ffc21d0542225a0a4c14903fd08162fd825c83df0814021407582ee07bc03a81a90be509b6136804284a31834122422184ea010a0ebc53b0aae075c2f84069844201a211ac2790085089e13d804283fb1f9c3848581038e1672035c5b504d201ac06d41ed8606034a0efc29103fa07dc0e481de82070a5411a406580ca0c82024c41d0bb1010e11387290092040c54b8042833f05cc0f640d381a6067a113c9b90e4d089605081ec8093089408180bd0cf61c9c024871f08b61c8c14c86f109a6168c127870f005a0022024c225009221dc378404980921c9c113870f09a6089408181d104a202ac103871d055729040fb4251820619ec016422789a61bf4112c103017a089c02140cb856a17cc2fa85790b86032c0f0824082071c9c112871d0d6621cc378825102061c3c15580210b46096c389800300c21caa155c6b30b061c8c081870f0cf6014a128c87d0e4d08964d289b283c710344584149866a032a0a2c145044a0b820a2c14905c102d62ff89c10073092432a4005816a094401c800509b22a2441c8025069104de0a2813700bd06ee1c581ba83bf077c02f41078bde17cc0d481a703c6041a154c14503be001a0c3c067030e025e0b4809703d90a7e23687da853b07440fb429b81f629d2098c2f90262209a08bc3e5022e1f3214bc1d111f5021e49b80b3010e1eca0e7c8490049050e2c481430bb1027e04f87bf11c2073a04fc7c1013e1d442e381cf8e6e1f0410c89a11021027e3de84b70f821a3c0e78737043220440b987fd09ba0a7c14e804d013e22f20e7c5af042e1a3c3bc82970ed21ff427784f709e2073c0f281f103d2082442a80f907d20972104c4d30411073e08186bf132e0a6a0e5c1cf02fa07fa09cc1390396001a06cc1d102ea088406c8225000d036e06d80dd050d0a9e16181c90be5080610088ce852304e40a4805e815b0a5c3e088fd049e096439b86ff015a27ec3a88291114a235450187b88063074418f803100750a6e26981d106d502b647e824f0e6e0a5c3e0829b0542096412d86bf001202b214dc75105360a943a882970f82198c13786e0854b23f4151c02103a2081c00381f707aa0b6c47d429b84e21efa14bc2990dfe0a5c15a87370536149c04882190f720b5c317429b852e03f6061820f09a603f214bc4d30536171c2e285c30b761d4434882a31576081414b871c85470a6c2e185c50d2215b42ba88fd049e1cdc14c86ff0a4e024410c83010f710a6e47e824f0e6e0a6437f81dd0be2149c10c88d50f710a662698874852f1efc2d788d510b21ee2148c26d0e390a3e3dc87fd0dfd076e0ba85f281af02cc126814701ae076c01a81b311ad081e0a48139040d08de1c481ef0435016e17d8635046d0046008833d0089014e029805a805f014c017402d80a600b2078c05301e10a360298402850f014c3fd415380a6054a02ac05300a90a0e02982d88503014c3bd40df80a6037a13bc0530bf109960298a6e84c7014c312426180a618620b8c05302e10976029882884af014c4f2425380a60c8a124c0530c2d091602986468487014c301423f80a6185211ec0530c2108ee02986568473014c132423780a61902119c053128108c602982a884570b740fb422987b60f72113c6b300461c4a112c13900bd08860ef8149000d01d60fe807503f5)))) (q (q (ReplayFast.packedGroup 6 0x9ec1f2829c803b116c55b801d000e03b42698029024a000c386886d0fd6134c07680290006001c35580bd14d2166c3e0856f0ae2014c04b87cd0002085401b83810bf601f407a8027006900de0528102806b1e543558249048e00e431b82cf05aa0b9414983b5047a08bc0ad40278bf61e543558a1f0f5e091c132402184c2274200ec00701da23f4014825500061d12006c8e5001d001e269800d10da001a006c00d003a0dc41bd8021005202fc4bc81a7004d001e006802114d200a401b8007003a0dc41bd84d310fa15b401381a9006a2412013c5550be217cc005853b088e017a006c01d06e20dec2698a69000e23f4439825508b621f4436856f0ada003401380bf0076017c29d8a1d014e02ec27787f1009500ee2b685db02fa00ec08985ef0a4e013c4fc86ff013e1ee201dc56d02fa15542f885f30a4e111c02789f90d21009e2b681a7004e15542f9813f088e11242a1880f15721a42006c87d0ada15cc2698a6910da23f412a8873003a0dc41bd803b017e069c01385550be60164086844704d6003409e403b88b6001c010802900761c2c3a189e900c100ee4fc80850fe100762698021003a26e401e803b017e010c47e887304aa21f42b681d700be05940be85570ab2149c27787f1009d010e0108029137200ec05f8a69000e00dc021803583a600d2021c0210052001c53489b9006e00f401d80bf04ea04bc01a403b803a171c0d381dd004e17cc2248025008600840148555088e002c26985a3063e0c641a8803b03461562021c5c7003a069c0ee80270be6112401284d303ae00f4534802110e6059422d8a9b063100f600e84d314d200f404a80430b8e069c01381dd0be611240128046808700f404a84ef14d226e400e84d3000e02fc021887310fa15b40eb805f02fa012c4fc828e8097043c3fe870a808702fc01089b9007a13bc53480290fe200da01ec4d30b46134c2ac80b70aa2149c021819d14d226e400e80070042012c12a845b10fa00f405f804f13f201a2027c10f0e1608643a1403d8ada15cc05b81a70079012e0f28029006e097c0d489970d7e27e405f85c7044600f601e813f0be6038c0e240378d96008c3df403593f21afa00ec45b09a629a400e806d00e62a6c190401d800e134c027845b10da21f42b7856d003a01445348021005200d42ac84ef00ca17f401b87fd009501960328078806f013c02885fd006e09d2023ca93063100d600384d3009e116c436887d0ade15b400e85a314d20084014820d016e01bc18f8321004a0bcc26080350a4e011c12a888f00d31bfc39b82190f71011e0258a0304e900d65498184803b02440c08155033a072c04d80b6800f008426981d110fa168c2b7856d03ae007401a800702ea05dc02381f711f60834037825f063e0094048814a808f01b4039831f004a0552003c02103a221f42b684d303ae00d422d8a690be6001c0d7806d04122a4c190403580be07240838006803b134c0e8887d0ada075c023803500be072400e4035806a0aa418f81750049011e26985a304aa21f42b6856f08b607445348021012204ac0ee815502fa28740d782c5004e17f40fb804702f60c1a020c4f903dd00860d582c90082149c0488021041e023c105854b018607642f981c90222281453480ed015a01a4317884d01a209cc10c802c81a3176c0c7874280d30b6c010402d8e020634358402191fa29a405689a700d203b4010824f04b21bcc358802d031a1c02010c9a700d200844db84d30592176c0c7886d0e8501a626981df00d20a5a010c0410122149c10c845b0041010607e85f0806708d4367402d89a621f44dc80d90ada1c2c1e383f3134e03441cd837b0aca24d200fc61b003e00b2010c021021e21f2010c0410592176c010818f0e7a093c3f681450ada269a010c03305321c1453480ad0d8a0004020855501fe0334010817309a60dc447d8abb0ab2149c29d835103be0c644fe83090ad21282010c09100422aea07fc86f02ee111448587c48083010414c87048083030c08582b50e7a0abc05f821d128d00ce12d80ff00820a2401982b50e0a204439e403384b603fc26a80328083010446d89a68083096c020418f805226dc014829908b61cf43a28029031e064407686b483231bcc05e84d312161ce443e80090ada0dac1bd81d8831f29a40ac417f870e161409d840f02f205cc13c41798b0a103c46a829e8277015c384400b801a002a025c13b0f71002e005804b0cf104ee09d876e80870804021403d807a010a053c0a70085026e0db809a82df06f402140b7816e010a0b6c50d0085059e285804282cb06dc108414d836e084a09ec1b7036904de28f8042826b1484021411b836e059a08ac1b705090416283804281ef146402140d78a2e010a065c51d008503162a6804280af071c43840058ee6032c3b980c504b6039c06580050fda058438485830fce015c3ed40cb84b6168c06584cf0fb5032e3a0825b0b4603ec439810080af096c2d1839501ae03ec3e4846d0702032c3f485a91406092c021821700ad032e12d85a301f6167c2b98147056a032c1018241039207540d940c580022ae43e4808711b101ae2ed813709f21f9c13e86eb0bb604dc27c87e704e202fc10b84fb09e61e3435180c50e12058412d824f0d921d04150878703fe01ac00b81b90ca503160c584d903f9) (ReplayFast.packedGroup 6 0x660058058802f01440148017000e009c00d801900fd006e0c1841f0fcd00660f580690fce066c00c841f145a006c3a04027802e001c01387e6806f00dc040401780d2001c0148039011602f40fc84b50b46095409d8741059e005c14a8293008e015201cc029000e00ec037803904aa168c07d803d017e01a4236813b15660b8c1cc885480731d0410a800100d21e34007840f0ade15c404b80f500fa17ec3e482490702005431b803905ca0ed4051803d017e16bc14582630fe1013e127804f000e0a6c46c85730ada021c1db824100ae020c05781e10291023e127806d0b3e15b4041408d80da061a02bc04f00e500ce0368032809b013403982e100ae0532026c04d00e5021602782e08107013c0194081809201ca03fc03b00dd01e63fe841e80b715b402d80338be600ca039c5f10065019e0e4803280b70b0c0194057823e00ca029c2af0065013e15a8032809b02440194049857600ca01bc5c7006500764e480b48037008c02940158b2e00da007c057020100360038056801702f4011806f000600cc00a85bb001a050c00784bf0a1208dc005400f802a000c0198049009e003a006c12d000600cc00a800d0091005603a804d00ce005400e83fb10aa02fc030805b0035019e026812d000600340194015818a019c00a806880cf01340968075000600cc033800e802b01d400a8023060601ba034c0070fb5019e0308068809b01d4026802300de16142cd84b5000e005403987da809b01d4011806f002a000c01982c9017a003c0c5804d060a170c402825f037e0e8c23c404d8b8a0132030c0070d4501762fd8a1f00cd005600a807900ba02fc00dc003006604b400788e5004601bc003818b017a265c08e8a5903d201843ed85fb0f5e04fc4f0801b0039017600a8079025a001c351802300de16140018033001e01a43ed805d01a501e609680070d46000c019800f0316008c03780bd00f201a442a87db07ca073c5584079825a000c019800f11ca02fc01e805b800600cc0078001132e202408e81e9003608c411f81730c46296410f80e10efd006e00d8808802b000c011806f0b0a00cc007818b017a0b24402859b04be005405f85c705762a7c15381db130a21fc50e8129019e020405c4015800600cc011806f0b0a166c25a800700c6003c46a840f02f21f6c3fe82e3091a13dc278837f074e0f940ab801d024203ac07780dd002a016a03ac0070fcd01ce179802300de210c0554049804601bc05e85bb002300440018aa701961e2c0018033001e062c008840d066a1624164804902c602ac0f181610182097c32e81bf00fe08a41c8404d900a01d412f404989de000c0198025001d00462c48011001604d402440118442058c05f801d0f1605b40a180030066003c09384db0002206c0f881e913a20464144806300220f142aa86a3009a21b40848179096a05c2031c0070f19004635d801107f2018a033c7af14b2019a01fc0eb01de00fc06d407181ce0452037c0070f7901b60ba803280d3085c2fd8a4d01e20b42033c26503d20972032c017044901862c28ab100e207b40ae813702ce06ec176814f0436020c1eb881880bf08640cf80a10c99012e133826903620374025404182e62acc020802e80b3001c364405581160b52028c0070275013e0c5811a8097094c315404780aa0652021c235003901060098198807b04fc00e403b811a007201ac27d003900ce00387e8806309b442a80be805b1004463402782c60072012c7fd015500763758007803a00d4534802d004e00743578007004a05641388a970dd9009e1378007817e001c00e88fd004a093c0138159005a00c4019800100761abc37786750db20f1c150818901320274465878701d224ac06f823907e2079a01dc00104fa08d433f803b13f21b2a01dc3ff00020f1c4ee80e90126090c01d87eb046607fc0d68066807724ac1f9828d0b9d00ce369826f04fa02fc4fc8742806308544a1815e805b007417b402791aa29a447e82590e0a093c379801d000e1c340128159005a26e405885a910b620540194025807a009c01d81ef09a6074410484ef01ae041407b80470062010c012870b0082064a023c1d109a6009c01d81ef018e09fc0234043804e00ec0f78209012a035c26981d101ee0414277803d006200943fe80b1019a010613681f5017e162c0fd403b803a00d6003803a804f0074003803b004e00f415284d3006200944dc80b0804f00f401388fd003a001c01a8041015200a412781590086002408b80468087216c0214047800e007402080a90052031c14e404391fa00d4013803d08b60104003801d015200a40ac824f0012074406382ab0f8901062c281a4806b00d401ec8fd003a001c26a8259005226cc054403591fa00740038035049e00ee0148a69015100d6269801d11fa097c22d85cd006a074409c808f0412026c47d80c8806b0094018c01d000e00c2013c01d004e23543624027803a009c35f8585034a23f400386cd000600a412c86b101661b2c3fe8041003a23f400386cd000600a412c86b1004e1afc2c281a5006a1ff2013c007003a1b340018029004e00ec11a86ae8077007405986cb000e1b340018029004e07bc2d4883d006b13bc1044027803a02cc36580070d9a000c01485a908b61b1427c8027107a05043574027803a02cc36580070d9a)) (q (ReplayFast.packedGroup 5 0x11b4364806300c2048c4d8848b09de13ec13885d9017e0f940a8803e801b002c004800d00d100460fc87e6801f00d4005400d8002001c02788f9001e01ba005c00d00a2002c08d8013002a01bc01488e10022004c0378007044202fc516874113d202aa00ac01300d201645168581000e103c007c00f0e81002e00580288027005c03a802900360024034801500320024034806300c2004c05f82170b5e21541fb83e901f229344e18204802701a403180090446012400382550b0a168412084b502d207e401e812707f622fc27b84f103f229642e98245112618340cb8199149a27440f48013008a01ec4f0401580c6018400a801d800e1d0200dc017005201bc004806900ea0fcc163806107e6215405f803d024e223c16a82f505f207a40f88020802b293402e4009802a05840044015802a093c004801b003a02cc00387410012238403985270066001c20f805f0275007600a81cd0011006e16b80148013005443b800900a2005453380070e82006c4d984b5000e0854055817f01e6067a00dc01511f20162004c0070fce002400e8015003e006c00380268037007400d8008803f001c116801b027601a427c87fd00de02f40038036803701a427c801500361bfc358802d04b62ab200dc06909f200543fe8059028e096c2d1859f096a15b44a2807107ca014c0fb804d00ee0b82004c01d002a008c3df80090e86093c50985a280131a9c385801500d208b400d80bd003e09b405f80090f960e041e1823a803701a4385800700361a9c00a86cb053611b4413802e8047005401280070046009e3a087bd011e009a011c0070592008c002c00500b1008e35f8737028e09344688085004605ba012c22d000e01a401280bd0f7a003c01bc009004f20343e44025800e00541648059000a1ef200ec01d004e001c034813b000e1f9c27c8024803b001c09d8007003a009c00a87e7000e01a450180fb12fe168a00ec0070fce00dc0378069004e001c09d84f9017a001c11687fd00121f24032838107861a344d88089003900de00380270fce016403484f9000e005414d846d0306122a013c043002b009c43980148047019c02d4015802a014200bc0070e1100560148019002a01a405e80070b0a201c2cd8741096a018402080aa802b00a4037802300b20054037806d00d2001c00b85470e81005e007840f01f615bc0464015805201bc0348017002a01a40038037145a1f9a01bc0070fce1d04007841e802b01bc00080070f920e0400a874104aa23442d18573096a03ec23682e3017e00dc02489d4802b10041c0839f05f201840318215002a03540a982930505005e00b80278052) (q (ReplayFast.packedGroup 3 0x1440078401000227fc031806100b213c427b8013101a007412785a3096a03ec098846d01ca0e0c1c280108027087400482a10b2216d400588cb0f0e05ac0254011850e0924015400d801204cc5338051003a004405f800d01550046005826c801f002400180290016089c03a400b8012002c42d8068801b27ec004400b80ea01a4004800700a201ac03c400980120044006800b001e0fec018401180ea0034113800a801f0034021800a801b0034004800f0b020034207400f801e001c02c87e7152e02ac3de400f801a0a6c005400d80d2014400684b7000e0042006c051001a002c004806911c2003c2c08007096e) (ReplayFast.packedGroup 1 0x2354006806f0016002400180290002001c05e80050085000600480030052002c0218009000600a4005826d00d200240018029017e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2304816 : (runProg 6 (evenMask 217) (s2304816,get4 s2304816 0) p2304816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h26 h28 h56 h58 h60 h64 h74 h82 h94 h100 h108 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2304816 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1221,Z2348,Z3327⟩,⟨(R u74 (R u65 Z418 65) 74),(R u94 (R Z1547 u90 90) 94),(R u121 Z2532 121),Z3906⟩,⟨(R u7 Z722 7),(R u100 Z1750 100),(R Z2777 u56 56),Z3991⟩,⟨Z958,(R u57 Z2067 57),(R u124 (R u121 Z2973 121) 124),Z4089⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1253 57),Z2374,Z3443⟩,⟨Z503,Z1566,(R Z2620 u179 179),Z3930⟩,⟨Z770,(R (R u100 Z1870 100) u108 108),Z2799,Z4010⟩,⟨Z1004,(R (R (R Z2143 u10 10) u58 58) u170 170),(R u124 (R (R Z3102 u108 108) u123 123) 124),Z4120⟩⟩,⟨⟨Z267,(R Z1389 u123 123),Z2415,Z3665⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1597,Z2680,Z3952⟩,⟨Z800,(R u37 Z1911 37),Z2855,(R Z4046 u56 56)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),Z2224,(R u121 Z3138 121),Z4139⟩⟩,⟨⟨Z334,Z1447,Z2465,Z3820⟩,⟨(R Z625 u5 5),(R Z1657 u128 128),(R u37 Z2710 37),Z3971⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u37 (R u7 Z1974 7) 37),(R u57 Z2922 57),Z4065⟩,⟨(R u71 Z1174 71),(R u101 Z2320 101),(R (R Z3232 u64 64) u191 191),(R Z4158 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1225,Z2358,Z3372⟩,⟨(R u74 Z467 74),Z1553,Z2553,Z3910⟩,⟨(R u71 Z740 71),Z1765,Z2784,(R Z3995 u56 56)⟩,⟨Z969,(R u121 Z2096 121),(R u121 Z2978 121),Z4093⟩⟩,⟨⟨Z141,(R u121 Z1279 121),Z2382,Z3519⟩,⟨Z519,Z1579,Z2633,Z3936⟩,⟨Z775,(R u101 Z1891 101),Z2817,Z4015⟩,⟨Z1025,Z2170,(R u57 Z3106 57),(R Z4124 u56 56)⟩⟩,⟨⟨Z287,(R Z1393 u123 123),Z2427,Z3689⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1606,(R u124 Z2684 124),(R Z3956 u56 56)⟩,⟨Z804,(R u101 Z1932 101),Z2888,Z4051⟩,⟨Z1129,Z2276,(R u121 Z3149 121),(R Z4143 u56 56)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1470 u30 30) u157 157),(R (R Z2486 u108 108) u128 128),Z3825⟩,⟨Z667,(R u37 (R u1 Z1678 1) 37),(R u101 Z2729 101),Z3975⟩,⟨Z917,(R u101 (R u71 Z2000 71) 101),(R u57 Z2926 57),Z4070⟩,⟨Z1187,Z2332,(R (R Z3236 u64 64) u191 191),(R Z4164 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1229,Z2366,Z3384⟩,⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z1557,Z2579,Z3922⟩,⟨(R u71 Z749 71),Z1817,Z2791,Z4001⟩,⟨Z980,(R u121 Z2109 121),(R u57 Z3012 57),Z4099⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1362 u28 28) u155 155),Z2394,Z3613⟩,⟨Z526,Z1584,(R Z2645 u123 123),Z3940⟩,⟨Z780,(R u101 Z1898 101),Z2833,Z4037⟩,⟨(R Z1046 u5 5),(R Z2193 u171 171),(R u57 Z3116 57),Z4130⟩⟩,⟨⟨(R u71 Z321 71),Z1428,Z2435,Z3696⟩,⟨(R u74 Z584 74),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u124 Z2688 124),Z3961⟩,⟨(R (R Z833 u18 18) u145 145),(R u101 Z1937 101),(R Z2906 u128 128),Z4056⟩,⟨(R u7 Z1143 7),(R u37 Z2291 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4148⟩⟩,⟨⟨(R u71 Z367 71),(R u94 Z1530 94),(R u57 Z2497 57),Z3895⟩,⟨(R u94 (R u74 Z684 74) 94),(R u101 (R u65 Z1704 65) 101),Z2758,Z3980⟩,⟨Z924,(R u100 Z2049 100),(R u121 Z2933 121),Z4074⟩,⟨Z1199,Z2340,(R (R Z3259 u123 123) u128 128),Z1199⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 (R u26 Z1244 26) 57),Z2370,Z3390⟩,⟨Z496,Z1562,(R Z2615 u179 179),Z3926⟩,⟨Z761,(R (R u100 Z1865 100) u108 108),Z2795,Z4006⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z2122,(R u124 Z3093 124),Z4114⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z1366 u28 28) u155 155),Z2408,Z3645⟩,⟨Z540,Z1589,(R u124 Z2675 124),Z3945⟩,⟨Z794,Z1905,Z2839,Z4042⟩,⟨Z1080,(R (R Z2217 u108 108) u123 123),(R u57 Z3124 57),Z4134⟩⟩,⟨⟨(R u71 Z330 71),(R u124 Z1438 124),(R (R Z2458 u64 64) u176 176),Z3756⟩,⟨Z602,Z1637,(R u124 (R u100 Z2693 100) 124),Z3966⟩,⟨(R u65 Z856 65),Z1957,(R Z2911 u128 128),Z4060⟩,⟨(R u71 Z1165 71),(R u101 Z2311 101),(R Z3205 u128 128),Z4153⟩⟩,⟨⟨Z386,(R u94 Z1540 94),(R u121 Z2519 121),Z3900⟩,⟨(R u7 Z707 7),Z1732,Z2771,Z3986⟩,⟨Z945,(R u100 Z2055 100),(R u121 Z2941 121),Z4085⟩,⟨Z1213,Z2344,Z3319,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1222,Z2351,Z3328⟩,⟨(R u74 (R u65 Z421 65) 74),(R u94 (R Z1549 u90 90) 94),Z2537,Z3907⟩,⟨(R u7 Z723 7),(R u100 Z1752 100),Z2780,Z3992⟩,⟨Z961,(R u57 Z2070 57),(R u124 (R u121 Z2974 121) 124),Z4090⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1274 121),Z2375,Z3446⟩,⟨Z509,Z1569,Z2626,(R Z3931 u56 56)⟩,⟨Z771,(R u37 (R Z1888 u5 5) 37),Z2802,Z4011⟩,⟨Z1013,(R u74 Z2152 74),(R (R u124 (R (R Z3103 u108 108) u123 123) 124) u128 128),Z4121⟩⟩,⟨⟨(R Z269 u5 5),(R Z1390 u123 123),Z2418,Z3666⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1598,(R u124 (R u100 Z2681 100) 124),Z3953⟩,⟨Z801,(R u37 Z1912 37),Z2856,Z4048⟩,⟨(R u94 Z1104 94),Z2227,(R u121 Z3142 121),Z4140⟩⟩,⟨⟨(R u7 Z335 7),Z1461,(R (R Z2482 u108 108) u128 128),Z3822⟩,⟨Z637,(R u37 (R u1 Z1666 1) 37),(R u37 Z2712 37),Z3972⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u101 (R u71 Z1988 71) 101),(R u57 Z2923 57),Z4066⟩,⟨(R u71 Z1175 71),Z2325,(R (R Z3233 u64 64) u191 191),Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1226,Z2359,Z3373⟩,⟨(R u74 Z470 74),Z1554,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3914⟩,⟨(R u71 Z742 71),(R Z1787 u36 36),Z2786,Z3997⟩,⟨Z970,(R u121 Z2100 121),(R u121 Z2980 121),Z4094⟩⟩,⟨⟨Z155,(R u121 Z1280 121),Z2385,Z3524⟩,⟨Z522,Z1581,(R Z2641 u123 123),Z3937⟩,⟨Z776,(R u101 Z1892 101),Z2824,Z4016⟩,⟨Z1028,Z2183,(R u57 Z3110 57),(R Z4125 u56 56)⟩⟩,⟨⟨Z293,Z1425,Z2430,Z3690⟩,⟨(R u74 Z575 74),Z1614,(R u100 Z2685 100),Z3958⟩,⟨Z805,(R u101 Z1933 101),Z2892,Z4052⟩,⟨(R u7 Z1135 7),(R u37 Z2278 37),(R u121 Z3150 121),Z4145⟩⟩,⟨⟨(R u7 Z342 7),Z1499,(R (R Z2487 u108 108) u128 128),Z3854⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),(R u101 (R u65 Z1692 65) 101),(R u101 Z2738 101),(R Z3976 u56 56)⟩,⟨Z919,Z2011,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4071⟩,⟨Z1193,Z2333,(R Z3237 u191 191),Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1231,Z2367,Z3385⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1558,Z2588,Z3923⟩,⟨(R u71 Z751 71),(R u100 Z1847 100),Z2792,Z4002⟩,⟨Z989,Z2112,(R u57 Z3013 57),Z4100⟩⟩,⟨⟨Z184,(R (R Z1363 u28 28) u155 155),Z2401,Z3632⟩,⟨Z529,Z1585,(R Z2646 u123 123),Z3941⟩,⟨Z788,(R u101 Z1899 101),Z2834,Z4039⟩,⟨(R Z1049 u5 5),(R Z2194 u171 171),(R u57 Z3117 57),Z4131⟩⟩,⟨⟨(R u71 Z322 71),(R u124 Z1429 124),Z2439,Z3746⟩,⟨(R u74 Z586 74),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u124 (R u100 Z2690 100) 124),Z3963⟩,⟨(R u82 (R u65 Z840 65) 82),(R u101 Z1938 101),(R Z2907 u128 128),Z4057⟩,⟨(R u7 Z1149 7),(R u37 Z2296 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z4149 u56 56)⟩⟩,⟨⟨(R u71 Z368 71),(R u94 Z1534 94),(R u57 Z2499 57),Z3896⟩,⟨(R u94 Z694 94),Z1712,Z2760,Z3982⟩,⟨Z926,Z2051,(R u121 Z2934 121),(R Z4075 u56 56)⟩,⟨(R Z1205 u56 56),Z2341,(R (R Z3260 u123 123) u128 128),(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 (R u26 Z1245 26) 57),Z2371,Z3424⟩,⟨Z497,Z1563,(R Z2616 u179 179),Z3927⟩,⟨Z764,(R (R u100 Z1866 100) u108 108),Z2796,Z4007⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R (R (R Z2140 u10 10) u58 58) u170 170),(R (R u124 (R (R Z3099 u108 108) u123 123) 124) u128 128),Z4115⟩⟩,⟨⟨(R Z188 u66 66),Z1372,Z2409,Z3651⟩,⟨Z541,Z1592,(R u100 Z2676 100),Z3947⟩,⟨Z795,(R u37 Z1907 37),Z2841,Z4043⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),(R (R Z2219 u108 108) u123 123),(R u121 Z3132 121),Z4135⟩⟩,⟨⟨(R u71 Z331 71),(R u124 Z1439 124),(R (R Z2459 u64 64) u176 176),Z3757⟩,⟨Z605,(R u94 Z1643 94),Z2700,Z3967⟩,⟨(R u82 Z891 82),(R u37 (R u7 Z1962 7) 37),(R u57 Z2919 57),(R Z4061 u56 56)⟩,⟨(R u71 Z1167 71),(R u101 Z2313 101),Z3211,(R Z4154 u56 56)⟩⟩,⟨⟨Z387,(R u94 Z1541 94),(R u121 Z2523 121),Z3901⟩,⟨(R u7 Z713 7),(R Z1734 u36 36),Z2772,Z3988⟩,⟨Z948,(R u100 Z2056 100),(R u121 Z2942 121),Z4086⟩,⟨Z1215,Z2345,Z3321,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1223,Z2353,Z3351⟩,⟨(R u65 Z424 65),(R u94 (R Z1551 u90 90) 94),Z2541,Z3908⟩,⟨(R u7 Z725 7),Z1755,Z2781,Z3993⟩,⟨Z964,(R u57 Z2074 57),(R u124 (R u121 Z2975 121) 124),Z4091⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z1276 121),Z2377,Z3449⟩,⟨Z512,Z1571,Z2627,(R Z3932 u56 56)⟩,⟨Z772,(R u101 Z1889 101),Z2804,Z4012⟩,⟨Z1015,(R u74 Z2161 74),(R (R u124 (R Z3104 u108 108) 124) u128 128),Z4122⟩⟩,⟨⟨(R Z270 u5 5),(R Z1391 u123 123),Z2420,Z3668⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1600,(R u124 Z2682 124),Z3954⟩,⟨Z802,(R u37 Z1913 37),Z2858,Z4049⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2230,(R u121 Z3143 121),Z4141⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1468 u30 30) u157 157),(R (R Z2484 u108 108) u128 128),Z3823⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1672 1) 37),(R u37 Z2719 37),Z3973⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u101 (R u71 Z1997 71) 101),(R u57 Z2924 57),Z4068⟩,⟨Z1182,Z2329,(R (R Z3234 u64 64) u191 191),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1227,Z2361,Z3380⟩,⟨(R u74 Z479 74),Z1555,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3920⟩,⟨(R u71 Z746 71),(R Z1788 u36 36),Z2788,Z3998⟩,⟨Z976,(R u121 Z2102 121),(R u57 Z3010 57),(R Z4095 u56 56)⟩⟩,⟨⟨Z158,Z1341,Z2388,Z3545⟩,⟨Z523,Z1582,(R Z2642 u123 123),Z3938⟩,⟨Z777,(R u101 Z1895 101),(R Z2829 u56 56),Z4034⟩,⟨Z1032,Z2185,(R u57 Z3111 57),Z4128⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1426,Z2432,Z3691⟩,⟨Z578,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2686,Z3959⟩,⟨Z808,(R u101 Z1934 101),Z2897,Z4054⟩,⟨(R u7 Z1137 7),(R u37 Z2281 37),Z3158,Z4146⟩⟩,⟨⟨(R u71 Z365 71),(R u94 Z1528 94),(R u57 Z2490 57),Z3866⟩,⟨(R (R Z676 u30 30) u142 142),(R u101 (R u65 Z1698 65) 101),(R u101 Z2742 101),Z3978⟩,⟨Z921,(R (R Z2034 u36 36) u56 56),(R u121 Z2931 121),Z4072⟩,⟨Z1194,Z2335,Z3257,Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u57 (R u26 Z1239 26) 57),Z2368,Z3386⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1559,Z2594,Z3924⟩,⟨Z758,(R u100 Z1850 100),Z2793,Z4003⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),Z2117,(R u57 Z3014 57),Z4101⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z1364 u28 28) u155 155),Z2404,Z3635⟩,⟨Z535,Z1586,Z2647,Z3943⟩,⟨Z790,(R u101 Z1901 101),Z2836,Z4040⟩,⟨(R Z1072 u69 69),(R Z2196 u171 171),(R u57 Z3118 57),Z4132⟩⟩,⟨⟨(R u71 Z327 71),(R u124 Z1430 124),(R (R Z2456 u64 64) u176 176),Z3752⟩,⟨Z589,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u124 Z2691 124),Z3964⟩,⟨(R u65 Z849 65),(R u101 Z1939 101),(R Z2909 u128 128),Z4058⟩,⟨(R u71 Z1161 71),(R u101 Z2304 101),(R (R (R Z3183 u30 30) u58 58) u190 190),Z4151⟩⟩,⟨⟨(R u71 Z369 71),(R u94 Z1535 94),(R u57 Z2503 57),Z3897⟩,⟨(R u94 (R u74 Z697 74) 94),Z1729,Z2762,Z3983⟩,⟨Z932,Z2053,(R u121 Z2939 121),Z4077⟩,⟨Z1210,Z2342,(R (R Z3262 u123 123) u128 128),Z1210⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1248 57),Z2372,Z3425⟩,⟨Z499,Z1564,(R Z2618 u179 179),Z3928⟩,⟨Z765,(R (R u100 Z1868 100) u108 108),Z2797,Z4008⟩,⟨(R u82 Z997 82),(R (R (R Z2141 u10 10) u58 58) u170 170),(R (R u124 (R Z3100 u123 123) 124) u128 128),Z4116⟩⟩,⟨⟨Z261,Z1373,Z2411,Z3661⟩,⟨Z546,Z1594,(R u124 Z2678 124),Z3949⟩,⟨Z797,(R u37 Z1909 37),Z2843,Z4044⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),(R (R Z2220 u108 108) u123 123),(R u121 Z3136 121),(R Z4136 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R u124 Z1440 124),(R (R Z2460 u64 64) u176 176),Z3811⟩,⟨Z609,(R u94 Z1644 94),(R u37 Z2703 37),Z3969⟩,⟨(R u82 Z897 82),(R u37 (R u7 Z1971 7) 37),(R u57 Z2920 57),Z4063⟩,⟨(R u71 Z1171 71),(R u101 Z2316 101),Z3226,Z4156⟩⟩,⟨⟨(R u1 Z398 1),(R u94 Z1542 94),(R u121 Z2525 121),Z3902⟩,⟨(R u7 Z714 7),(R Z1735 u36 36),Z2773,Z3989⟩,⟨Z950,Z2057,(R u121 Z2944 121),Z4087⟩,⟨Z1217,Z2346,Z3322,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1224,Z2356,Z3353⟩,⟨(R u65 Z431 65),(R u94 (R Z1552 u90 90) 94),Z2547,Z3909⟩,⟨(R u71 Z739 71),(R Z1763 u66 66),Z2783,Z3994⟩,⟨Z966,(R u121 Z2093 121),(R u121 Z2977 121),Z4092⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1277 121),Z2380,Z3469⟩,⟨Z515,Z1572,Z2630,Z3935⟩,⟨Z774,(R u101 Z1890 101),Z2806,(R Z4013 u56 56)⟩,⟨Z1021,(R Z2164 u108 108),Z3105,Z4123⟩⟩,⟨⟨(R Z271 u5 5),(R Z1392 u123 123),Z2424,Z3670⟩,⟨(R (R Z571 u28 28) u140 140),Z1603,(R u100 Z2683 100),Z3955⟩,⟨Z803,(R u37 Z1915 37),Z2886,Z4050⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2236,(R u121 Z3144 121),Z4142⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1469 u30 30) u157 157),(R Z2485 u128 128),Z3824⟩,⟨Z652,(R u37 (R u1 Z1677 1) 37),(R Z2722 u181 181),Z3974⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u101 (R u71 Z1999 71) 101),(R u57 Z2925 57),Z4069⟩,⟨Z1184,Z2330,(R (R Z3235 u64 64) u191 191),(R Z4163 u56 56)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z1228,Z2362,Z3382⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1556,(R (R (R Z2566 u18 18) u58 58) u178 178),Z3921⟩,⟨(R u71 Z748 71),(R u100 Z1799 100),Z2790,Z4000⟩,⟨Z977,(R u121 Z2106 121),(R u57 Z3011 57),(R Z4096 u56 56)⟩⟩,⟨⟨(R Z163 u36 36),Z1358,Z2392,Z3610⟩,⟨Z525,Z1583,(R Z2644 u123 123),Z3939⟩,⟨Z778,(R u101 Z1896 101),(R Z2830 u56 56),Z4035⟩,⟨Z1041,(R Z2191 u171 171),(R u57 Z3112 57),Z4129⟩⟩,⟨⟨(R u71 Z320 71),(R u124 Z1427 124),Z2434,Z3692⟩,⟨Z580,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u124 (R u100 Z2687 100) 124),Z3960⟩,⟨(R u1 Z823 1),(R u101 Z1936 101),Z2904,Z4055⟩,⟨(R u7 Z1139 7),(R u37 Z2285 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4147⟩⟩,⟨⟨(R u71 Z366 71),(R u94 Z1529 94),(R u57 Z2493 57),Z3868⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R u101 (R u65 Z1703 65) 101),Z2753,Z3979⟩,⟨Z922,(R u100 Z2048 100),(R u121 Z2932 121),Z4073⟩,⟨Z1196,Z2339,(R (R Z3258 u123 123) u128 128),Z1196⟩⟩⟩,⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),(R u57 (R u26 Z1242 26) 57),Z2369,Z3388⟩,⟨Z493,Z1560,Z2607,Z3925⟩,⟨Z759,(R u100 Z1854 100),Z2794,Z4004⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),Z2118,(R u57 Z3015 57),Z4102⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z1365 u28 28) u155 155),Z2406,Z3644⟩,⟨Z538,Z1588,Z2651,Z3944⟩,⟨Z791,(R u101 (R Z1904 u69 69) 101),Z2837,Z4041⟩,⟨Z1076,Z2214,(R u57 Z3123 57),Z4133⟩⟩,⟨⟨(R u71 Z328 71),Z1437,(R Z2457 u176 176),Z3754⟩,⟨(R Z597 u108 108),(R u94 Z1633 94),(R u100 Z2692 100),Z3965⟩,⟨(R u65 Z853 65),(R u101 Z1940 101),(R Z2910 u128 128),Z4059⟩,⟨(R u71 Z1163 71),(R u101 Z2310 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4152⟩⟩,⟨⟨(R u71 Z370 71),(R u94 Z1536 94),(R u121 Z2516 121),Z3898⟩,⟨Z705,Z1730,Z2770,Z3984⟩,⟨Z935,(R u100 Z2054 100),(R u121 Z2940 121),Z4078⟩,⟨Z1212,Z2343,Z3318,Z1212⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1251 57),Z2373,Z3427⟩,⟨Z500,Z1565,(R Z2619 u179 179),Z3929⟩,⟨Z768,(R (R u100 Z1869 100) u108 108),Z2798,Z4009⟩,⟨Z1001,(R (R (R Z2142 u10 10) u58 58) u170 170),(R (R u124 (R (R Z3101 u108 108) u123 123) 124) u128 128),Z4118⟩⟩,⟨⟨Z264,Z1375,Z2414,Z3663⟩,⟨Z551,Z1595,(R u100 Z2679 100),Z3951⟩,⟨Z799,(R u37 Z1910 37),Z2850,Z4045⟩,⟨(R (R (R Z1101 u18 18) u30 30) u150 150),(R (R Z2221 u108 108) u123 123),(R u121 Z3137 121),Z4138⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1441 u90 90),(R (R Z2461 u64 64) u176 176),Z3816⟩,⟨(R Z621 u5 5),Z1649,(R u37 Z2706 37),Z3970⟩,⟨(R u82 Z903 82),(R u37 (R u7 Z1973 7) 37),(R u57 Z2921 57),Z4064⟩,⟨(R u71 Z1172 71),(R u101 Z2317 101),Z3230,Z4157⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u94 Z1546 94),(R u121 Z2529 121),Z3905⟩,⟨(R u7 Z719 7),(R u100 Z1749 100),(R Z2776 u56 56),Z3990⟩,⟨Z952,Z2064,(R (R u121 Z2945 121) u123 123),Z4088⟩,⟨Z1220,Z2347,Z3324,Z1220⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2304816 ok2304816)
