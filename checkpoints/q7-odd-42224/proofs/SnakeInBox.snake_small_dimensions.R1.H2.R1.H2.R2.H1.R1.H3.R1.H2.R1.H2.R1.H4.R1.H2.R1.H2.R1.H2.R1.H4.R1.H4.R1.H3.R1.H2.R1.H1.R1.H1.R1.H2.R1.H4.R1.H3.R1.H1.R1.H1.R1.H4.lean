import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s2290328 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 126456051843126) (lf 286727) (lf 286727)) (lf 128105521160359) (lf 414377900465750036) (lf 1007699)) (node (node (lf 3288604689) (lf 139653412798566) (lf 3288604689) (lf 3288604689)) (lf 1466419) (lf 105181121517887267174711324) (lf 141304358887647)) (node (lf 88520954929289) (lf 17114325175) (lf 1892455) (lf 3326271)) (node (lf 53328528793625) (lf 1925327) (lf 7584194637) (lf 11543969816))) (node (node (node (lf 188423) (lf 1695811) (lf 188423) (lf 188423)) (lf 15772000427) (lf 531476438915268630) (lf 1108019663920054450)) (node (lf 3025491222364862709779) (lf 531458844581576742) (lf 140202833862815) (lf 3162371)) (node (lf 1269787) (lf 5167980613) (lf 9076843046387410583718) (lf 3178833)) (node (lf 123705863954585) (lf 663631) (lf 62129856929839) (lf 100066027552796))) (node (node (node (lf 13490266249) (lf 139651399532616) (lf 13490266249) (lf 13490266249)) (lf 7449485359) (lf 119311441666201) (lf 17114783927)) (node (lf 14295474325) (lf 9076653868811560468630) (lf 123710025179345) (lf 3211535)) (node (lf 88521223397517) (lf 126457663258823) (lf 7584161833) (lf 3342687)) (node (lf 335909) (lf 101553310987325458780586000) (lf 140203773485287) (lf 11274838056))) (node (node (node (lf 647185) (lf 123159530176596) (lf 647185) (lf 647185)) (lf 62125695688745) (lf 122060489244826) (lf 140754468897004)) (node (lf 118209782161559) (lf 8389140509) (lf 811043) (lf 3211559)) (node (lf 6375858207) (lf 128107668971721) (lf 1925227) (lf 10200743943)) (node (lf 100617059377319) (lf 5704933395) (lf 132507192107217) (lf 1695916)))) (node (node (node (node (lf 1155209) (lf 548928) (lf 1155209) (lf 1155209)) (lf 128105521160329) (lf 972894631594852500) (lf 679987)) (node (lf 11879456909) (lf 3691405347) (lf 69825498701911) (lf 1153061708850118846)) (node (lf 119309428007063) (lf 140200551833759) (lf 61029808136231) (lf 3227973)) (node (lf 53328528777241) (lf 5436448837) (lf 139104396091627) (lf 109961363914776))) (node (node (node (lf 22541666230281) (lf 15435874371) (lf 22541666230281) (lf 22541666230281)) (lf 95119232770189) (lf 122609976533143) (lf 1040503)) (node (lf 46730922074131) (lf 101717107957927) (lf 8265145767599913156766) (lf 3227907)) (node (lf 10671595675) (lf 117111747322053) (lf 7584161895) (lf 3227987)) (node (lf 123705863905425) (lf 1712335) (lf 69826438324327) (lf 10469629980))) (node (node (node (lf 110512261243017) (lf 14362992726) (lf 110512261243017) (lf 110512261243017)) (lf 7449600047) (lf 123709622395033) (lf 8523849851)) (node (lf 47830433718291) (lf 12416516248) (lf 141302345490593) (lf 3326223)) (node (lf 87971467575444) (lf 40136939708425) (lf 7584161865) (lf 3211631)) (node (lf 25841275035683) (lf 132506252353741) (lf 8855513644349823500462) (lf 116559507521576))) (node (node (node (lf 9961593105864873607174) (lf 139652204838996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695639569) (lf 68725718605909) (lf 2089087)) (node (lf 117659959279767) (lf 35738356211759) (lf 15705358563) (lf 3195179)) (node (lf 12819112095) (lf 8560262138234951729288) (lf 4501501009324950700074) (lf 12214255623)) (node (lf 100067236446375) (lf 102157552558725185994768402) (lf 141303419314353) (lf 15436447846)))) (node (node (node (node (lf 1220749) (lf 14227767360) (lf 1220749) (lf 1220749)) (lf 8560118005452542083208) (lf 1098997070629994644) (lf 2007251)) (node (lf 11879587985) (lf 417813) (lf 69825364418591) (lf 141304359002353)) (node (lf 119307817394313) (lf 4362477601) (lf 4353927054535982366758) (lf 3260743)) (node (lf 53328528744465) (lf 7315497029) (lf 139104396091565) (lf 117657945423896))) (node (node (node (lf 9740061028098951421958) (lf 13422420040) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 8707655931444491223180) (lf 9076770979996205891734) (lf 8523800679)) (node (lf 1946361877) (lf 105015642742935) (lf 53332690051153) (lf 3293443)) (node (lf 1286173) (lf 116561924391109) (lf 7584161895) (lf 3195229)) (node (lf 1008894837687255184) (lf 1712209) (lf 110621361578709332567638062) (lf 123155772080156))) (node (node (node (lf 112710479126669) (lf 15436734566) (lf 112710479126669) (lf 112710479126669)) (lf 11745452199) (lf 1008925627771322520) (lf 8523833435)) (node (lf 30238650327059) (lf 12013887643) (lf 1013431976446263456) (lf 3277079)) (node (lf 1302559) (lf 468418346611163204) (lf 132506789404873) (lf 3309935)) (node (lf 56628003282983) (lf 123709085524113) (lf 62129856946225) (lf 131952670539816))) (node (node (node (lf 1695903) (lf 138552827412566) (lf 1695903) (lf 1695903)) (lf 11216124835161333678096) (lf 53332555767837) (lf 69826438225983)) (node (lf 18143619751945) (lf 69823350956063) (lf 7315726373) (lf 3244337)) (node (lf 14966579355) (lf 876621) (lf 16040943787) (lf 14362001415)) (node (lf 26940786663433) (lf 119861130461395) (lf 9445818464107209818288) (lf 12214337590)))) (node (node (node (node (lf 1613973) (lf 16107044928) (lf 1613973) (lf 1613973)) (lf 163830319898658) (lf 52232641372183) (lf 2023603)) (node (lf 1543675923) (lf 34638307680279) (lf 140202833862875) (lf 141304291885296)) (node (lf 7969822190145161576596) (lf 680003) (lf 131407143297191) (lf 3244363)) (node (lf 87046200935750735069642768) (lf 15906480325) (lf 1080994218401956012) (lf 138548666662936))) (node (node (node (lf 11342585993) (lf 123158724870216) (lf 11342585993) (lf 11342585993)) (lf 1433647) (lf 119311441764553) (lf 7986798647)) (node (lf 10182981046451145187346) (lf 9076653869361651925158) (lf 53332622934096) (lf 3211529)) (node (lf 6241394717) (lf 98531217785703672605851654) (lf 7047274537) (lf 3211615)) (node (lf 1351717) (lf 62128917192777) (lf 132507192090799) (lf 139648446742556))) (node (node (node (lf 13758734477) (lf 16913129596) (lf 13758734477) (lf 13758734477)) (lf 16040583343) (lf 8255168603) (lf 8389615709)) (node (lf 84023517438318590189256710) (lf 12752076954) (lf 1153045214162190496) (lf 3178785)) (node (lf 2080595991) (lf 468418346611146760) (lf 131957033582792) (lf 3219847)) (node (lf 56628540203047) (lf 8855446076609906966672) (lf 508967238281003056) (lf 1409088))) (node (node (node (lf 5435957261) (lf 138553498501216) (lf 5435957261) (lf 5435957261)) (lf 97318390276241) (lf 68725718556749) (lf 572024230268092478)) (node (lf 17593863929864) (lf 11732696719620923834398) (lf 59380608024612) (lf 3277117)) (node (lf 1318945) (lf 12175328519692063703106) (lf 7584194667) (lf 16912449543)) (node (lf 468400752277372936) (lf 51132995510293) (lf 974947) (lf 13893025846))))) (node (node (node (node (node (lf 286739) (lf 131953610063926) (lf 286739) (lf 286739)) (lf 128104447402121) (lf 50583239688212) (lf 1007667)) (node (node (lf 5436088337) (lf 138554572243056) (lf 5436088337) (lf 5436088337)) (lf 450611) (lf 1826911) (lf 141304358887615)) (node (lf 101715631349911) (lf 17114325167) (lf 61029942616135) (lf 3350935)) (node (lf 53330676293663) (lf 1925339) (lf 68727060930637) (lf 100065759117336))) (node (node (node (lf 319495) (lf 14227767363) (lf 319495) (lf 319495)) (lf 15772016811) (lf 122610110881991) (lf 16980549845)) (node (lf 1220629) (lf 531458844581576726) (lf 140202699612375) (lf 3187075)) (node (lf 1270031589472165906) (lf 5704851525) (lf 9076870068535266164902) (lf 3211601)) (node (lf 88521223381137) (lf 647239) (lf 69826572574823) (lf 10469507100))) (node (node (node (lf 92919001391241) (lf 14227767375) (lf 92919001391241) (lf 92919001391241)) (lf 4228243499) (lf 123709622493385) (lf 16577781975)) (node (lf 1237015) (lf 101717107875993) (lf 141302345490649) (lf 3244303)) (node (lf 86322065875085) (lf 126458200178887) (lf 860233) (lf 3178861)) (node (lf 11611218085) (lf 101553901283135817486237712) (lf 131407411994799) (lf 109962437656616))) (node (node (node (lf 385055) (lf 126458065109076) (lf 385055) (lf 385055)) (lf 62126769446959) (lf 53332555817045) (lf 17181942004)) (node (lf 118209782210711) (lf 1024029) (lf 7181492323) (lf 3227943)) (node (lf 3468267126628559306774) (lf 8560262142083443769540) (lf 7449976939) (lf 10469212167)) (node (lf 127005338443943) (lf 6107619411) (lf 141303419363505) (lf 14228488276)))) (node (node (node (node (lf 1220745) (lf 13422362688) (lf 1220745) (lf 1220745)) (lf 6789194545579406164104) (lf 1098997070630109332) (lf 549504032302579762)) (node (lf 10805715081) (lf 3691405331) (lf 53332690001951) (lf 1153061708849987774)) (node (lf 101715631349909) (lf 1144019320927797406) (lf 4353927054535982596166) (lf 3260741)) (node (lf 53328528777233) (lf 6241787981) (lf 132507057873069) (lf 10201194520))) (node (node (node (lf 40133852274697) (lf 16107044931) (lf 40133852274697) (lf 40133852274697)) (lf 130303739125925) (lf 9076798002144061571270) (lf 974951)) (node (lf 1946329107) (lf 105015777091735) (lf 9371954918371161129118) (lf 3252619)) (node (lf 14698127515) (lf 13758963909) (lf 860263) (lf 3277139)) (node (lf 1008894837821505688) (lf 1695943) (lf 69826438324271) (lf 13892812828))) (node (node (node (lf 10537279629) (lf 15033172047) (lf 10537279629) (lf 10537279629)) (lf 11879702695) (lf 1008925627905638600) (lf 8389615723)) (node (lf 30238650343447) (lf 12819259563) (lf 141302345441489) (lf 3178773)) (node (lf 87971467575436) (lf 57729796874311) (lf 7584161833) (lf 3244399)) (node (lf 30239321546787) (lf 123709085556881) (lf 9372026984762365821102) (lf 117659019165736))) (node (node (node (lf 1302673) (lf 123159664394326) (lf 1302673) (lf 1302673)) (lf 62126769446929) (lf 51133398294557) (lf 69827243663455)) (node (lf 1253401) (lf 35738356211743) (lf 7047241765) (lf 3244331)) (node (lf 14966595743) (lf 8560262142083443769480) (lf 16040960235) (lf 524295)) (node (lf 126455515512999) (lf 14430150867) (lf 9445818464107210014928) (lf 16107536496)))) (node (node (node (node (lf 1351821) (lf 14362001472) (lf 1351821) (lf 1351821)) (lf 8560118009301034123400) (lf 1761367) (lf 2007219)) (node (lf 14027071633) (lf 303125) (lf 105784551419033653416149022) (lf 141304359002337)) (node (lf 119309428072601) (lf 35738289045536) (lf 131407277777123) (lf 3342663)) (node (lf 53330676293657) (lf 7315628109) (lf 132507057627309) (lf 123155503644696))) (node (node (node (lf 9740205143287027277830) (lf 13893173320) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 1062946280693907596) (lf 9076798002144061472918) (lf 8523800663)) (node (lf 46731190542357) (lf 135802505322647) (lf 53332690051105) (lf 3326211)) (node (lf 18143888236565) (lf 1630279) (lf 62129454243913) (lf 3244381)) (node (lf 2617548835) (lf 53331750395977) (lf 110621361574202983892762670) (lf 126454307012636))) (node (node (node (lf 112711552868493) (lf 16107044943) (lf 112711552868493) (lf 112711552868493)) (lf 12819226795) (lf 1794139) (lf 13946306041455445885018)) (node (lf 47832446984211) (lf 104465551409306) (lf 1153045214564909216) (lf 3326231)) (node (lf 2214846487) (lf 3837283095438648967176) (lf 132506789404841) (lf 3342703)) (node (lf 56628540153895) (lf 132505178546321) (lf 62129856716849) (lf 138549740404776))) (node (node (node (lf 1695919) (lf 139652339056726) (lf 1695919) (lf 1695919)) (lf 97318524526761) (lf 68725987057741) (lf 572024230805094494)) (node (lf 17593863946260) (lf 69823216672815) (lf 7046996005) (lf 3309873)) (node (lf 12819095703) (lf 745551) (lf 15772442795) (lf 15033171975)) (node (lf 26940786647049) (lf 1744981) (lf 9445818464106941382832) (lf 12214362166)))) (node (node (node (node (lf 1613989) (lf 16912449600) (lf 1613989) (lf 1613989)) (lf 163834346455083) (lf 531476438915366982) (lf 1859795)) (node (lf 1812111379) (lf 30239992635415) (lf 123710025195679) (lf 141304291885280)) (node (lf 7969822186296669536392) (lf 811075) (lf 9076870068535266394310) (lf 3260747)) (node (lf 87046201075363972919820304) (lf 15906480269) (lf 1957999) (lf 139648178307096))) (node (node (node (lf 13490069641) (lf 126457259802696) (lf 13490069641) (lf 13490069641)) (lf 3288719403) (lf 119311441764505) (lf 7986667575)) (node (lf 10537345173) (lf 9076653869361651925142) (lf 53332622934048) (lf 3227913)) (node (lf 6241361941) (lf 98531217821735768159698950) (lf 57731273269289) (lf 3244383)) (node (lf 2751766563) (lf 53331750363153) (lf 140203907735783) (lf 11544100904))) (node (node (node (lf 112711552966797) (lf 17046683727) (lf 112711552966797) (lf 112711552966797)) (lf 8781505959783715651750) (lf 4501428942933745877018) (lf 8389501021)) (node (lf 84023517546408279781031942) (lf 11946770586) (lf 1859683) (lf 3211553)) (node (lf 6375596059) (lf 119310502125765) (lf 131957033582760) (lf 3244411)) (node (lf 88858040197222780681601030) (lf 1728595) (lf 508967238012370992) (lf 1409091))) (node (node (node (lf 2214731785) (lf 139653010145376) (lf 2214731785) (lf 2214731785)) (lf 132503030833321) (lf 51132995575837) (lf 572022031244836926)) (node (lf 84122774184073) (lf 11732696719070564040734) (lf 57181181870116) (lf 3309885)) (node (lf 18144022470681) (lf 1695949) (lf 68727060930667) (lf 17046683655)) (node (lf 468400752277356552) (lf 50583239802948) (lf 974931) (lf 116560447045686))))) (node (node (node (node (node (lf 548899) (lf 138550679928886) (lf 548899) (lf 548899)) (lf 128105521160357) (lf 119311307530437) (lf 811091)) (node (node (lf 5436219409) (lf 139654083887216) (lf 5436219409) (lf 5436219409)) (lf 417827) (lf 53332690034775) (lf 141304358756543)) (node (lf 119307817394327) (lf 17114325151) (lf 61029808365639) (lf 3178821)) (node (lf 18143888220177) (lf 128657491869900) (lf 8389501005) (lf 10201071640))) (node (node (node (lf 581639) (lf 14362001475) (lf 581639) (lf 581639)) (lf 128654538801323) (lf 122610110881943) (lf 16913440980)) (node (lf 15944596496403) (lf 531454995955236886) (lf 140202699612319) (lf 3195139)) (node (lf 1270064574955225115) (lf 5704884293) (lf 9076870067985174806694) (lf 3244369)) (node (lf 123705863938201) (lf 778319) (lf 62129856897071) (lf 10469531676))) (node (node (node (lf 110511187435657) (lf 14228774996) (lf 110511187435657) (lf 110511187435657)) (lf 4228243495) (lf 123709622493337) (lf 16577781943)) (node (lf 17044108140563) (lf 12416630952) (lf 141302345490641) (lf 3260687)) (node (lf 720662262378037388) (lf 1646665) (lf 860201) (lf 3244397)) (node (lf 11544101029) (lf 132505178579145) (lf 140203773485231) (lf 11274936360))) (node (node (node (lf 647199) (lf 131955623329876) (lf 647199) (lf 647199)) (lf 35737416572945) (lf 68725987057755) (lf 17181941996)) (node (lf 100066162573463) (lf 173731159212060) (lf 6913024035) (lf 3309863)) (node (lf 10805829787) (lf 7969930299079227113608) (lf 7449960547) (lf 11274616839)) (node (lf 127005875314855) (lf 5839151123) (lf 141303419347177) (lf 14362706006)))) (node (node (node (node (lf 1351817) (lf 647232) (lf 1351817) (lf 1351817)) (lf 8560118009301034123428) (lf 9002984002601856041108) (lf 2023669)) (node (lf 11879456905) (lf 1499315) (lf 69825498701855) (lf 1153061708313116862)) (node (lf 101715094446217) (lf 4362592305) (lf 4353927054535982596134) (lf 3211591)) (node (lf 53330676293661) (lf 7315529805) (lf 139104127639725) (lf 13892780056))) (node (node (node (lf 40134926016521) (lf 16912449603) (lf 40134926016521) (lf 40134926016521)) (lf 792728653582860428) (lf 8191327264458147414166) (lf 974935)) (node (lf 46731190509587) (lf 135802505339063) (lf 9371954918370892693662) (lf 3260675)) (node (lf 14698143899) (lf 14295834821) (lf 7047274569) (lf 3342675)) (node (lf 1008894837821505680) (lf 1827023) (lf 69826438291503) (lf 116558702215196))) (node (node (node (lf 11611021453) (lf 15034081376) (lf 11611021453) (lf 11611021453)) (lf 12819243183) (lf 1008925627905638552) (lf 8389615707)) (node (lf 47830836387863) (lf 12819259547) (lf 141302345441441) (lf 3211543)) (node (lf 86321998758028) (lf 44535120453641) (lf 62129453998121) (lf 3260783)) (node (lf 56627600613411) (lf 132505178579089) (lf 1974385) (lf 123156577386536))) (node (node (node (lf 1433745) (lf 126458199326806) (lf 1433745) (lf 1433745)) (lf 11215908654132681310224) (lf 53332555767885) (lf 69827243663423)) (node (lf 18143619768341) (lf 69823350956087) (lf 7315677253) (lf 3178801)) (node (lf 10671579287) (lf 647245) (lf 15906726115) (lf 1695751)) (node (lf 1384489) (lf 14698586323) (lf 9445818464107210014896) (lf 16912842876)))) (node (node (node (node (lf 1613965) (lf 15033172032) (lf 1613965) (lf 1613965)) (lf 8560118009301034107016) (lf 52232641470487) (lf 2023651)) (node (lf 14027202705) (lf 3355738132) (lf 105785658223678075989245982) (lf 141304358904033)) (node (lf 6789122479188201341064) (lf 565315) (lf 131407277777095) (lf 3162443)) (node (lf 53330676293649) (lf 14027432133) (lf 139104127393965) (lf 126454038577176))) (node (node (node (lf 9740205152083120300038) (lf 116561655005256) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1062944631225090188) (lf 9076798001593970114710) (lf 8523800631)) (node (lf 5704458261) (lf 135801968320663) (lf 53332689952801) (lf 3350935)) (node (lf 6241361947) (lf 56630687899719) (lf 62129454243881) (lf 3277149)) (node (lf 6644097059) (lf 62128917192781) (lf 132507192090855) (lf 131951865233436))) (node (node (node (lf 11611119757) (lf 16107823216) (lf 11611119757) (lf 11611119757)) (lf 16040452267) (lf 6376104027) (lf 2072701)) (node (lf 47832447049751) (lf 12752142506) (lf 1153045214564843680) (lf 3195163)) (node (lf 4228128799) (lf 468414498119122952) (lf 128108608430249) (lf 3252619)) (node (lf 30239724199971) (lf 132506252353681) (lf 62129722499121) (lf 139649252048936))) (node (node (node (lf 113261375897744) (lf 126458870415456) (lf 113261375897744) (lf 113261375897744)) (lf 132503030849709) (lf 53332555702301) (lf 572024230805094462)) (node (lf 13745371906056) (lf 69823216672799) (lf 7315431461) (lf 3326257)) (node (lf 14966579351) (lf 876623) (lf 1071986469458690218) (lf 15435874311)) (node (lf 468400752277372964) (lf 51132995625029) (lf 9445818463007429755056) (lf 109963377180726)))) (node (node (node (node (lf 882795696851353736) (lf 17046683712) (lf 882795696851353736) (lf 882795696851353736)) (lf 11745468587) (lf 531476438915366934) (lf 1859763)) (node (lf 3422740499) (lf 34638307581975) (lf 140202833862871) (lf 141304291786976)) (node (lf 7969822190145161576584) (lf 1613893) (lf 9076870068535266394278) (lf 3293515)) (node (lf 88521357631641) (lf 1062963875027648652) (lf 62129856929895) (lf 92369446043676))) (node (node (node (lf 11342651529) (lf 131954818023496) (lf 11342651529) (lf 11342651529)) (lf 3288719399) (lf 123709622509769) (lf 17114783975)) (node (lf 117108525703317) (lf 9076626847213796245654) (lf 53332622835744) (lf 3326217)) (node (lf 3394345040695296950284) (lf 127008023060679) (lf 925801) (lf 3277151)) (node (lf 2751766563) (lf 62127843385361) (lf 132507192058031) (lf 100066832859176))) (node (node (node (lf 253969) (lf 17047347326) (lf 253969) (lf 253969)) (lf 1450033) (lf 14967070931) (lf 68727664902236)) (node (lf 100615985504407) (lf 532509) (lf 843875) (lf 3244321)) (node (lf 4228112407) (lf 128107668906183) (lf 128108541313192) (lf 3277179)) (node (lf 88859811084653856798556166) (lf 5839167571) (lf 508966138500743216) (lf 13423181896))) (node (node (node (lf 3288473609) (lf 131956831289446) (lf 3288473609) (lf 3288473609)) (lf 132503030833297) (lf 105180088500219139439820828) (lf 141304358953183)) (node (lf 101715094462613) (lf 12819292335) (lf 59380205125668) (lf 3326269)) (node (lf 53328528793629) (lf 1794253) (lf 8389501035) (lf 85772107743256)) (node (lf 101716168335525) (lf 50583239802900) (lf 974899) (lf 117659958689846))))) (node (node (node (node (node (lf 1161964990027153414) (lf 139650191573046) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 128105521225897) (lf 1098997070630109380) (lf 811059)) (node (node (lf 10805715085) (lf 139654889193596) (lf 10805715085) (lf 10805715085)) (lf 417811) (lf 69825498701915) (lf 1153061708850118878)) (node (lf 119307280507017) (lf 140200551833775) (lf 61029808365607) (lf 3195205)) (node (lf 35736342732825) (lf 1679437) (lf 13429788193594314408012) (lf 10201096216))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (lf 130304007577771) (lf 119311441649815) (lf 2023543)) (node (lf 1677893651) (lf 531458844581478422) (lf 140202699579551) (lf 3219847)) (node (lf 1270064574955216914) (lf 11953868503918762827842) (lf 1908841) (lf 3342673)) (node (lf 123705863938193) (lf 909391) (lf 69826572574767) (lf 109961632350236))) (node (node (node (lf 110512261177481) (lf 14362001487) (lf 110512261177481) (lf 110512261177481)) (lf 7449468967) (lf 119311307448473) (lf 16577650871)) (node (lf 30238247673875) (lf 12416630936) (lf 123710025113761) (lf 3293455)) (node (lf 720662262378037388) (lf 44535120453701) (lf 7047028777) (lf 3309933)) (node (lf 1368103) (lf 114912724066449) (lf 140203773452463) (lf 13892911144))) (node (node (node (lf 647215) (lf 138552693194836) (lf 647215) (lf 647215)) (lf 62126769446953) (lf 53332555816989) (lf 16980541676)) (node (lf 117658348617879) (lf 1564735) (lf 15772475619) (lf 3326247)) (node (lf 10805829783) (lf 8560226109437932765320) (lf 8255299691) (lf 1409031)) (node (lf 127005875364007) (lf 6107586579) (lf 141303419314385) (lf 15033794656)))) (node (node (node (node (lf 1613961) (lf 1695808) (lf 1613961) (lf 1613961)) (lf 8560081976655523119240) (lf 1098995421161226388) (lf 2007267)) (node (lf 14026940553) (lf 417829) (lf 69825364451415) (lf 1148553160883421374)) (node (lf 119309428007061) (lf 4362592289) (lf 4353900032388126785574) (lf 3227975)) (node (lf 35736342700049) (lf 6241755205) (lf 139104396091597) (lf 116558433779736))) (node (node (node (lf 40134926082057) (lf 17046683715) (lf 40134926082057) (lf 40134926082057)) (lf 1062946280693907620) (lf 9076798002144061571222) (lf 974903)) (node (lf 5704425491) (lf 100617327796375) (lf 1843297) (lf 3285391)) (node (lf 119857371906203) (lf 14295867589) (lf 7047274537) (lf 3178845)) (node (lf 1008894837821472912) (lf 1958095) (lf 110620845065368920025317422) (lf 117658213859356))) (node (node (node (lf 95118293082253) (lf 15435874383) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 1008925627905540248) (lf 8523833451)) (node (lf 47832447000599) (lf 12819194011) (lf 1153045214564909264) (lf 3227927)) (node (lf 87971467526284) (lf 44535120437257) (lf 7047028777) (lf 3285391)) (node (lf 30239724216359) (lf 132506252353737) (lf 62129856946257) (lf 126455112319016))) (node (node (node (lf 1433759) (lf 131955757547606) (lf 1433759) (lf 1433759)) (lf 11216124826914795094032) (lf 68725987057749) (lf 69827243532351)) (node (lf 13745439023113) (lf 69823350956079) (lf 6644342821) (lf 3211569)) (node (lf 12819095707) (lf 745549) (lf 15906726059) (lf 14227767303)) (node (lf 22542605918217) (lf 14698602707) (lf 8892402629997261095088) (lf 17047060606)))) (node (node (node (node (lf 1351829) (lf 15435874368) (lf 1351829) (lf 1351829)) (lf 1400875) (lf 47834326425623) (lf 2023635)) (node (lf 7674638256168252833928) (lf 1499191) (lf 123710025195735) (lf 141304224686305)) (node (lf 7969714099905612644488) (lf 581699) (lf 131407143526567) (lf 3195211)) (node (lf 87045020344130017658339344) (lf 15906513101) (lf 1135039063399416012) (lf 131951596797976))) (node (node (node (lf 10268844169) (lf 117661166649416) (lf 10268844169) (lf 10268844169)) (lf 1062946280693858444) (lf 123709622509781) (lf 7986798679)) (node (lf 5704491029) (lf 7010591510958326464662) (lf 53332555735073) (lf 3178761)) (node (lf 2214830101) (lf 98530627489893313900199942) (lf 7047274569) (lf 3342685)) (node (lf 3615787041520735256611) (lf 53331750395921) (lf 140203907735787) (lf 138548935098396))) (node (node (node (lf 13758603405) (lf 16912449615) (lf 13758603405) (lf 13758603405)) (lf 12819226791) (lf 8255152219) (lf 8389615725)) (node (lf 84022336846697872777953286) (lf 12752142490) (lf 9445746397715736690848) (lf 3244315)) (node (lf 6375612447) (lf 468418346611163144) (lf 132506789159081) (lf 3187075)) (node (lf 56628540137507) (lf 8855378520966094717072) (lf 508967238281003088) (lf 12215222326))) (node (node (node (lf 1187857) (lf 131956428636256) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 68725987057693) (lf 572024230804963390)) (node (lf 17593863946248) (lf 11732417495893667069982) (lf 59380608024644) (lf 3244349)) (node (lf 14966841503) (lf 876635) (lf 1941613) (lf 16107044871)) (node (lf 468396903785332744) (lf 46734814781461) (lf 1007735) (lf 12214460470)))) (node (node (node (node (lf 73735) (lf 13422362691) (lf 73735) (lf 73735)) (lf 129204361732267) (lf 531472590289027094) (lf 1728691)) (node (lf 5570224147) (lf 279253416822489110) (lf 123710025162911) (lf 141304157569248)) (node (lf 7969822190145161560200) (lf 46734412161093) (lf 8781695141208057757862) (lf 3342667)) (node (lf 123705863954589) (lf 1695823) (lf 69826572574827) (lf 11544002588))) (node (node (node (lf 13490135177) (lf 138551887888456) (lf 13490135177) (lf 13490135177)) (lf 4228259887) (lf 123709622509721) (lf 17114783959)) (node (lf 14295441557) (lf 9076653869361651826838) (lf 53332488618016) (lf 3162383)) (node (lf 88521223397525) (lf 117661570236615) (lf 7584161865) (lf 3318163)) (node (lf 303139) (lf 62128917192721) (lf 140203907735727) (lf 11274813480))) (node (node (node (lf 385041) (lf 117661971955796) (lf 385041) (lf 385041)) (lf 35737416622121) (lf 14967070875) (lf 140754468897004)) (node (lf 118208171548823) (lf 1024065) (lf 876643) (lf 3326241)) (node (lf 6375596055) (lf 128107668906181) (lf 131957033337000) (lf 3309947)) (node (lf 88859811120685952352403462) (lf 6107603027) (lf 141303419363565) (lf 1409103))) (node (node (node (lf 5435957257) (lf 138553901154406) (lf 5435957257) (lf 5435957257)) (lf 132503030800529) (lf 105181121531399715726917660) (lf 141304358953151)) (node (lf 119307280507029) (lf 12819292319) (lf 59380607778852) (lf 3277119)) (node (lf 35736342749209) (lf 1794255) (lf 8389533805) (lf 92369177608216)) (node (lf 101716705222823) (lf 46734747664404) (lf 1007715) (lf 123157516910646))))))
set_option maxRecDepth 524288 in
private def p2290328 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18141fb84fa921f0aec15c80dd121d2676314899c944f030c20e4a258c3e10ba511c3af075a1fe43e388510d1a0b9c4574a218c5e200245cc8b90a9e14dc3e748b991721f0a50fc0b713750c26183830900e928761e884d69437038408e4a19851a0b5a50bc60107f528561ee841e94270ee42ee4a1183c6171c28e4a0f8186120c2174a0d864615244d34a0b809e00e40e18097045a0f2c504c2210709281e306860f03c616f428e49638c1a183c4b14a058c1a183c2dd85510a39280e1f184850835233e32486768e13013c38447198c2624f44a187098346053a312c815101a20243b588190afe233c1dc83b50c5a14f43128a030cba119425887090eaa1c641bc84df09f213dc0df828f064e182c38283e50d431d5c35080068e1318b438786a90e1228140df8007064e0f9427b841b09ba0ce2502c62d12b213e419c86050835280e2ff864d0c9613dc1bc8719064e28063aa8708919f20642bf88150caa104c34f862d0a7a175c2ee859b0482280425c84bd08ee11cc23280810f4619640bc859b101e2034404876b0fb2280c40e859f0cee0de40aa88ce94071834343868902ee0c0c03a84a9009e117c0a54a018c1a120c24486871039189632a83f30c491aee3aa86ba93ff11bc4ec89fd8cba0a4c4c249fb8c7a16ec28d49f98c22198a4fbc43108660fbc25548cf919e01a24fac62313e7103c20483eb089d27c616f881c8e3f1c7c1bc49ef838215040fd49ed8aee199a4f5c283054927a630b840693cf188c1f58439081527961dd835691df0af415d825711dd278e30d8524882302d407c44098812184420849e181f20a5401381b90415277e06180f293bb0c8c1ff49db80920da24ecc46f07f9275e30083fc93ab032c06388a693a7070445249d1864626ca4e7c3b906b1273614a860907f9272e067863b0545272619a850e938f10641ab46ed84da1bb403446c18d8201a24e2c3351387137428549c180d21c843ab86be937f16544c549bd83ca0ae24ddc3dd07f926e61dc84be936f18bc40349b58e320de24d9c4dd09ed26c60708430935f12cc07949ad838e07d24d5c19301e526a605b84711345269e27d860507fd269619188d693470c8c20149a185ce0ae24cfc02f01f1267631588809337038416182ba933306e414a499780b6053a4cac0b507fd264e05a829493230e6c0a7498f8aae17d24c6c32b00220e7238dc7350d5f0de4357871a9317016c11b498983a6143a4c3c02f01e926162ff84f89307176c1a8859b066614924c0c221046922ee0d088ba915f18e4457497f8042008c152497d8a5e074c0fa497b80d20bec4bcc6c50e9e1bfa4bbc16b0d97024403a40b9800e02e435087570d9525d61f6840e92e7125c4b8c3ef085525be14182a292db0fb4203496b85da19da13bc27700e925a63db896785be1e8a4b2c6490cb9258e0f28520881b02fc2064961807e0cb41b447158022005408b842906c91a8e351871506f1257e30583f509ed2576070833d0861256e2d184890bed256626e84f892af0a8c15080d303b2075c45349558eb21a924a9c26b077e17724a8c3430aaa0cfa4a7c2d708be1a3a4a6c56b0b96096412a82d483630cf447c861b0a4106ae0d5806b0361252e03e807b062525262b1856509ed251e0b8845f095519ee1ee841c8cf30d5403f83508bef19ec2fb8678928b17f430186769287184c027893c9283069440a493f84e6082a495c449125524f649b892700e924de10e893692630874498493b867a10d249cc71706f124de17e82d4926b155440b489d86062272499c693124b127431f868a828704a40a1892500e924c60948074925f02f4496c62307d6102a495c1a5022d24a6146892782520bfc16b492584e608b235ac6b50e3d248e311840a9243122433b491f82ca241e16b82db02d2241a48ec60d0cc5246e18082ba9233078417e82b6922f186c2054915834a0f3c22484d892271ec43db87b912231a4c473490f83c201d2486c2df0f31242e16f87ec92130b9c16b490784a601d2482c62b0c5a1f3c19e87ca920709ec2c885f49203079410848ff88c20e1247ec5bb0d1123ee16b86130cc51c463a7871091f30cf4321843091ef146434748f58c5e23ce14182a0857f186415f48f1849a23be0b4807491db0ea41d5836a91d7164433048e987da102a473c6230cc5239631f842e8dab1d6436a48e38a7a13ea470c7d904f6206246fc47108051ba63ac86e891bb137429584fa91b7211403a48d9879e136246bc3dd07fd2356349881491a705c409745a58b4a1674468c06906f2233e36088cd8eb21c5a465c3eb08612326238818d0975231e0b680e4918b0fac21748c382de1182460c5770cc122fe1f5842a917b0b7c41f48bb835201d245cc539107522de03480350d7e1d5c35b48b582520b5a459c04f046d1b2603486b50d9122c60278096915f074c15048ad863a0ffa455c3010fe922a62bb8664914f001c03486a50eb21b02355c0070d561aa2452c2830529228e00383790d521d5438c48a187aa09fc2f9489f800e1ad4359489d860a01d244dc06904de1bb635f87570dd922661678232912f069c0cf8074912b154c0f282128d4f1b0436186a70d561a9436780070396035a449c1d90b4a1432448c0d509160bac447c41d0c120a8a446c3b508ea12fa445c53d0a5621f2444c53d1005) (ReplayFast.packedGroup 6 0x2264ff82d3049a0b9c0a1880f0caa0c0417f881d142201d43148699011202540a780a3119e120c26a881508de28e42bd42d385c61e8c1698143101e0a34354846f102a069c49e46b38c0e13e2354c1430d661e1417187a30d5229ac14682d3101e297c0dc88b100aa0b5c095813f070a0e6400e808b12791aa616981690d661e1417187a30286203c18082fd103a01d444b8649010e20542378a3d14bd0b4e0a1880f05c61e8c505828d14d61aa447f805b04520e1409582d28d5322c402a86a89417050c40782fd05fe01d40278a7511ff005c0a748f791ee0b02359c6b3028627fc146880f034624f2359c1f113fd195e27c84ed8c0e0a520f8c0551491050e4ff87f103e20b1c3c280b509da195c02a814302f2203c02a80b50c5e104407988a503721acc40c88ff046a087444b8815126311bc4ec860114c923fe048880f044e0b640b2807504e607043df46b38196033c0bc80b50506203c40688090ed609ec13a87bf112e00a40dd81ef102a2754150846f09760bcc3594143901e053c0a581290256005c00c88a5028608d410e822100ea0e1404a839c8287203c11381c10f7e09e40a1457b901e284440c880d10121dac23789d90c0219742bb857b0b0608d452c821d0f7e09e403a46578f0a02d440788a5037222c42bb8055045a1aa410e8897102a11bc32b89d88d5324c40a7814b045a04ac2b7838500160e5c04b44ed8f0a02d440784ed049a1aa403a827913a61efa276c2e70f0a13b40bc80b5050618bc1508411114a071c0f789e10f7d13b63c282e7016a0a0c317880f101a20243b589cb05420a8c45280cb018e06e453a805b009e227440e8649119e120c47f846f09d923fe32e83fd0aee0f6c11782cf044223fa276c1b308d2124c355873a83e31fc40f8880f141601545248941012206742378075142209cc40c87bf0a9613b2524c0bb029d284613e827500e9282e4078a0b1282068c0ce846f00ea087416c8141046615dc32e864909da0b5440e85270a8a14ac30e86190f7e284440b4a0b8506203c51b8a490372282c14a4a4980aa24c60a58931045928de05d87089417028c4e3c055029d22c602a82368e9b011445841f183e21fc4126880f0d5201d413c87090f7e1c5e05189d28d5305a40b7850780aa052a0f8c7f103e2203c32a8507034a068c44e869a8a0f1c5c3f881f1101e282c4e382e70a0e1fc22f3c4830ced141e32a86990b9a207432484af01d60a0c317880d10121dac15082a3119e19d432e80c30906057c12385630bce141c3df88af039616bc3a5874d0eaa1d3c35486cf0e7a28dc24980d906de02bc52c4a3781a6001a505c80f0caa1a6c4e3ca3711391c5e38b87f092bf0f44268471788de250440a847908d207c417382830c5e203c40688090caa0a841518a370186227440e86990c92233c33a85cd0906091c2f3880b0a0e1efc457854f0d4e158c2b2895e8d4f0de42d787170eb21d222f3c449079e1342283c59b038e203c283843f085a13441a085e70c8610bc30d851c8a0f166c0e3880f10260cfc1ee860b09b6141c40b85530a3d07c653882e70c5e203c0f88179128206940d1889d103a192432e8675097e173c524881883e329c450587bf05ce03ac141862f101e20344048a4b05420a8c51b889d103a233c24184d3089210fc40588130a9e271c0f886a6949729c4173880f146e227440e86490cba29242bf88189493205440e86490cba15dc31786551492292a538c46f1282205450587bf05ce0a0c317880f05420a8c51b889d103a233c24184d309aa112421f83b11016204c2a78419138e0d440f783f9114928de027870914ea028c51b4a0b94e229cc2578a0a94e729cc173862f101e205453b8179034605a425f889d00ea0ec440e82590c9219d432e85770b9e17c440c4a778386015453ac14b059e08b2538ca7305ce29c4141862f0542070c0e38a49041929ce2378a711417250440a82e70c5e203c0e18a73090605dc467881d06061264505807494e7134c26a8449021e1c240a4814f02560b3c02d822f070a162c1eb4a719282205417382830c5e203c15082a30386071c105820d004e010c02485271016271c467889d1039271e24184d309aa10fc1d889c7102529be32380e3057529b6070811694d70a34534c22105a9299e146893c94cb15fc32e4a6383821dfa530c0b501e5297e05a89cc94bb0f7c3054a5b8ad615bc344861905a9290652081fa94b327341fe81bb07c20f7c4514a578922123c46846a78c5e0a0c4bf83dd145226ec057829303f607d40168349039e107c06a86a700d129561fb83fa8d6b0de435a86de8db31b6403446b3939a0ff40dd83e107be001c24a86b30e061d02529c4b9068e106a528c63f0d1d293e2cd8524949b01a40cb86d98d7e1d5c36c4a4b903a1a6c33a859b0bd9292629384ec88670eb41d484d6885b10b430b8432948f08dc2b7822c948b190c19e8432948702d41fe4a41804e045a17cc2f912f325e403446c58e9e1b1251fc4190a1d28f632e8a3b837215dc11b4a398372273251bc1b9114926de31489b6946b0a0c4574a338c5a18bc3fe48b187a622c2518c5930be128be2a885bb0be528b60e089589457009c1b54a2987ba0fea4ffc2e30f4513b6317828309da229420183fd09ea195e300865c89db0a4c1fb89ff07f6195c276860a87ef)) (q (ReplayFast.packedGroup 6 0x16a42854b7b8c0a143a5bcc1f5038e0ae25bbc9b509c21aaa5bac7630f4a23425b9c9b50e1e234424883368e8f0de43a34b7187be0fea5b7c72307852db612e85d88e37167c33a447d8e3611f25b5c02f06ad160e2c1865c96d30e841d284b881df03bc0fb4b6786320c541fd4b6592fe1da25b1c72107812d861d083a70bad2cce2708b32915b028c4564b5f832200ac07c493b8c8624ea5aec59d0a152d6e1508a9d05452d660c786b096af015400e4b5583f606cc0fc4b53831203ca57bcaeb15ee2d462c0872c969f02a406280f2969b16042bc84f50e3e227c1f08b4b81520ffa4e0c5d90bba091c4e083c0969321641c24b47908a0e125a2cadf0b1e20625a1c5910b2a2d0642a8384967f18b433d4b3d8abe146a59dc1c105292ce613387d8966f0bd417986c0966b070432b4b33837a13e2598c15d01e52cbe014818f01f12cb61df85da9657062c25f4abd8bba2af41df86c096532c041fe8b1196262c42593c02f03ed2c9623184ba9647008400f80f691ab235440e4b219642221434b887a96431a4c3488876963f0e841d385da963b0e2c1c484029637099c189426184c2091412481f5163313d42ec46fb800e1bea58bc3a1074a12f258ac3b508da12e2589c3fd071e0ffa588c6af0e6a11fa587cb010d7e1b14397873d09260f7446b83fd071e11fa586c13907f92c2e18c831507fd2c2640e869110312c1e35287398e72124a582c265031e0c4a581c17f02be03ca580c3df08aa0ff257fc48901b5116e1ef8463090e116a57ec3dd07c225564aa80da95f705540ab867683371b640cd4af9874e0e943394a0b8632282a55ec5dd0bb20ed455e4af795d613fc192872c95eb0c7400e4af38f8e0e12527c1c7149d2bc62c089b495c72b8c1e14aef8b4618c43394aed897a174c2fb4aeb8af2137c27c4ae987be118c1fe4ae78bb612d42fb4ae58b3e15e42ec4ae38da61c9a570c18101e52b7e407838495bb008400f80f495b700bc4f74ad9863a0ec41b34ad785de0bc43584ad589ba14bc27c4ad387861a8c3904ad18ad61722567c2b9057a05cc0734acd8326061c3d84acb8ff20e12564c0b308e20ff2563c25703d52b1605788a295870c8c27d4ac1913e2afe231846d0e3d2af62cf872c924318cc4904a398c6228e255dc6b10e1e0ce255cc547156f0c8c4d34ab58b221992559c487091a2342558c029032203e2557c02f0a9a07ea4f1c9e308692ab63f087eb0b1e0e12555c3e107f92aa603487510b5d2a9e1da88d0954b0ccc2164aa38c3610aa54ec1cf15392a86241868a953f033c4094a9d83961c5254dc57709f12a6631e85c10a352a5e2a287cc952b013c1164a93837e209c4258773114d2a463648740951f17042738574922f183c48b4a8d89b21a142684a8b84f209cc03a45978036165c11b4a89851a2a1e15b82bb150b19140f54a77885a10bc3218340941b01141e9809684130a1414386aa8407080c10482b894130e6420749d5851a0c0416a49518072025a49cc4df0c151d7e30c82d68ebb121c244871f0d5e1b0c44f84e10c151d6e08f8115087603a23acc6130c3e103a3abc1c10f39147e28f86150a451d564228a088e9f08cc2c583848e7f203c504400988820022398c63b14ed1c0e1d5895086870eac1a1433f87560cfa1a0c3ab06810cee1d1833a86730e8c19c433787460cda19dc31706750ce618b8338866f0c5c19b47018e061c0237ec7030df91bd638186f48dcf1c0c37346df8e061b7a369c7030da51af638186bc86f31cfc1bc40698e7e01a2003c73f000d1ab63a786ac8e171d3c38543e98eaa0fa2371c7550dc51b3e3aa86ce8e1f1d54387472d8eb224e2352c7590d491cae3ac87308e0f1d6438346bf8eae1afa329c75f0ca51ca63ae86528e3b1d6c32943e98e520fa2363c72d07d11b0e39583e886f31c741bc40698d8e01a235fc6bf00d11ac63618068800f1ac400346ad8d5a001a4abc63712ad243e161890e8e2b00844ea400980121c52448c63b1121253605a8a0c8d4f0e9c353491f875e2532038c071123d22de00f88b68363190c0d848938c72224a541c3ed08c125862238960930316344c049598a56256249bc28d126d2466146891883bf008c0ef41db8046076a06bc02101ad077601181dc87d30c641f445b1874e16c21e1c3a1078516be1d385ae8b670e9c2d94495874a1252249c3a509250c9e18a8326806b007c01a4033803e00ca018c01f00610cee012833a8673009419c4337804a0cda1e0c3a10781036e01080da81b3008406c4a078aa6281a540c30114e525de1d6897692eb188c4ba43d787520f5a1ecc3a907b117261d785c889570eb425545cb875e172a254c3ad095112b61d684ac928f0eb44a34a7f87a201d253ec5a314f713742864a798c860cf428d4a7787ba033c20e49db867a276a53ac6d10d8b1b140344955800e25543664a738c821a3a538c3e10c1525e64bc82f694cb033c1524a5986ce20ca525c1e304b523362498379119a1ce2352c6a5000d292601c820a947b192449e4a398b4619d2505c31b0c1527fe241868e927b11bc32e48ff86460d42478c5450d530c8c27f457b88de2732044c08913fd0b4e0ff82c882870244478408985a602240488143101e299a044c9ff02860224535880f05a601540a5812b070a053c146801914ce02541ce822705a9) (ReplayFast.packedGroup 6 0x1a43a84cd3843a08b2668c12b05ad333e2b782d4999b012c0a74ccb83761aaa664c4890836303419c8033198f1af43894cc582a6073c36cc6d903312a362218a8c998719d42cf8b28998327fc5ea4cbf928a22ba655c2db02ee32aa65ec30d12f932ee2c9858b169132e6095814c8b6b08842c585b50ae932de0958460996b14f42ed4c918b221fba3aeca0b0eb92f361d08bcc9383008c4e04b2996162ca25b9c31716e5165e1978596982b0c5c60a4a2d8c1e28b257ec31915f92576323895c98a30eac1d7851e8ebb0e943ae4bcb89122f2a5c3cc51170d270658f89c0961f0e9458745a5963e1692594c3a516512dce1d28b7299070a0c4c942618a8209822cbc0150b2d320618a8c82987b17ec61e4c038c6632025f1c3a717c52a9e1d08aa697ef0e945fb488f8c76223a5dac02318052e3e31d8bb494ff00845c74a57874a295a219c43314fd2ace1d28ab2982b0e946484a2d8c362e5a29ac53514591c1618a870497270c645c94afd80422bf25bac7a916e92576220895c938b14a44e24a498b2630524e8c279149114b629689d0982318fc60849b18c8e26c222dc65108b52ab65a18aac80e301ac0384b438b1a2d0a54cc4e7153132ce3f08384996321741c24b5d87be0f8444f87130e3e0cdc5ae4caf8a6a32b613381f49957094c1854ca9843a0b52653c4dd0a5a2b0a652c22105b5328e0678b5299430ee42998350993f0ee41a84c9d8a4e147264dc58d0cc93266026801b04560e7222ec17708ba12aa64bc43514de0fac2284a498386292264ac64702d9324e21a835d085d324624484871741323e2aa851c969b06fc5a64c8d851a078417e82b89917187c2154c898a66168c62045e383ca147c2f1820c990f0eec0ca84be990b0eec25e49c98a5a13744e44c838642228a640c4891242180420d4173857a05cc15c4c7f8f3231f616f878498f719243394c798186285263bc3010d1131d6007820a98e70834006821298e309e401c81c3042931be1e9836698db18c417785ad0ce931ae3248a3898d301fc45b4c678b36147a632c6f50e3d318e19e836898c316fc3444c5f8c6a2cdc3608c5d891a19da53ec63114f9316e2bf893c98b30ebc1d6868698af137462ac5290a19314e024821498a30c6418a8400989f011c10a4c4d8326267a0b6c16d01cd312e05e84470811312624c868a988f0464005811c97e3151c5f846259026189440d408d841a02341084c4585c60b7440d4c43908226a443442bf8f560e1215bc2bf056d310619a86330912142c2ff867292d718a44b54c3f8c462e5a542ca8503d11b2e0b286ca8a47190c2aa833d0a4530f61ed86010bce118246cc44311b130ee4eb865c9873070414380a7052930de1ff8c358c0a13da5a6c4f5169a0f7c1ff46c3936a1b0c619c64f0c1530c61dc84b896ef137c5bb4c2f81c2191c21d88ca985b119c24384b8985727b427c44ed880e102c18e80a309da13ea382c6a10e0a0c9a614c9df058124061618900971b0cf45c64c278586037408e4c25823e059c08d4c238dc61ac2610c6230cbd307e120823d0a19307634888fd8c7a23f2481c6971205306e0df86aa9833163c3334c178b6a139c28e4c1584f6262a609c07d00fe17725c8c33d1721304624e86950d0d303e2dd863d0d0e05dc3444c0d80fe01ec25e4c0b84f617b2604c2831395301e19a8420980b064407b4c03839e072c45340e5893a10b407281730d153006304841e837b15f40de88a297ff02a43524bfd871223425fdc2ed0c6a23ca5fcc0bd08112fde245848511a128b62bf8a2c97eb2e8c27b4bf38412182a5f8c32317392fbe0e084fe97db099c5f5c541038207d25f4c2190ad12f9e17782f111a12f9618e840e97c7169c2cf88d097c3002c00b821097bf0ecc4684bdd8132035a5edc533066a0d5a5ecc5290c62168c4e14a7d8a5229f24e2c6330b4627125ebc33914052e8e2ff865c8c2b186c30a89b0929b1524191894d037e265430283df17452f561dc84bc97a710c4215817501c92f4625a85da979f28e42ff850a979b174c553864f0ce92f2e18985f71242060c0ca85a70b3e19444688abd154e0e4c25c4a6f885a10c44fb861f02ee29ba5dec64f17792f26389870f0d922b5c2d385f6978f0f7420d4bc5928a0a825e1c2ef04c60c4a578c57915e12f0604e80d6977f0fac2034bbd8ca223425ddc02704ba082a5dcc4e70c412ede3288672881b0cb42064aa7877e2a9a5dac0cf1396182420e4ad583822b52562c46308da2b125d9c3350a1515361dc854d0bb52ec60c98312975f18045c446fb8df60b925cec0b517392eb644987148a770cd429d4aaf84ce2aba5d5c0c3090629da5d4ca0b12fe0a9415086ad02ba1b4406c43c5878a0e725d3c25104492e9631a8ba484ef09fc13b4ba585060bb41514ba3969a13da5cec1c109da2e724d0c1c713412e8619b8b9f8e1e26d25cec1c109f52e6e2c0857911452e6605e840a972f101c00cc019081529fe26984d9094229fa5cac6030ce92e4e1f183e511452e4632380e111952e3e06680c9114d2626144828b0d4914ee29d89890c0e22ba4c4c639131128c613e83cd14612e3624e88be971717143444b898c6612243394b8788062ba418f88d08b4b17742ec83bf076a16925c2c3e107fd2e0e0a9815f09752e06123824103e92dfe26f84f696fb))) (q (q (ReplayFast.packedGroup 6 0xc8c419804106ca007405d844c98a30f743e3822910421db41cf80a3016a02dc057878d0f560a4c3f0803d00aa070c00e831d07f6053c0d2884d0a7a2bac27d8abf09c2227a595c3bf1655308e37e82e497ff071c06182b696c7227c3894b55814e227a3e3c0730f8d2cf603987c703ca3142586c07b06b12af619a841a80e7348403948cd80aa05322f4c31d09fd0e061d683af0c5218bc695885c86ff04ec09b84ba86f702dc1fe41218572325415b4073901e21642f487f902422334173828d05ae0dec18780eb03da01cc1648a89018605b40798d23016a21121bdc1210f1a0dfc1c0837b0fc2354c4f1c1a503e1233642c85e90ff20484257822904ce152c410839f07520eb41d78a8110ba18a44f1878d163605e40bf818f09a22cf44228abd109210f4419802f03f22d5458686750bb2176c2fb864f0ca20e344664b0d84521db41cf8b0c967b08a42a5876d073e188c2218667106615dc01785d903f22d54586c5a30b4e308c0ef4abd87ba0fcc42c85e90ff2278c3c682291636061c2a5818f02fe0ebc1d68a8110ba18a413388210eda0e7c55e8581038202d45218b4d16c6180c68b4abd8bd21fe4114854b0c52216409084af04ce20843b6839f0bb22ccc2d38a7f0d8219ec5ff8b0e93c70ebc1d68a8110ba0484114854b03da17341d58b1b13c6111421f8449108a2124419855f138a0c8c42886450a36136c3078d3909ed29ce09b8b0c93c705e41d483ad09a1048611482670a9604844f1884d03da1734410876d07560e7c1d683af150221745738bcb0b46212442880e10c8e10b421a84410c362cf2090c2e71446217414682d702420bc417782290b9a1a742a5884d04ce20843b6839f11ce211422d88a91579288e1d683af14e5278e114884d04ce0eb41d7878d17620b9c539822904ce21343c6819317620b9c0f685cd00e61a741648a8911ce030c53088448bd30a5c42c81ed050617a442689e310ba1a4c51149e3845218bc141826706fe0e041bd82ed13c60c4c16e878d02f21f840f882be8bd308a4317826710420e7c0e089d317d627bc4be88511aae217431e85e9163635444b74d578452274c13389ef17d620841cf82ed174a0c4c6a8c94b0132060c5da4d438c022bba69cc2290aee15fc33388589a6f2ccc0ef4d2f8912232262cc4e1036d278e4f189cb10912966061842090ab07040fd42298452348442c45e9875a0ebc6974229845234dc42a83a9075e17bc12e83ab0fc209ec3e386670c1e1834311851b108a21442a281c111ba07ec18e8323004e2962114cd2110b208a469b88550d2e1992114c855101e348442c87e104521fe469c85e918b134e61d683af05ce0bb442e86910d1931663c6828310aa34e469b896f1396030c4248d430ccd17a669088591a6e17a4571c6230ccd17a669088591a6e19941bd837f0702203c42a8d2110b234e416e82bf0fc208a43fc82831a6e17a4348885d05da2e940618055017608dc0e1800d0f8e0b1445789e3023621442a8844a8453216469b82290cce21346a1862301860384422878d069b02d44d542299aa221544268c5910ba0a5c4248489045212ec0c98ae28453215462c885d091206e41468d390a4e34dc1bf807307020dec333860d0c46211416e83dd167e0afc20d80c31aaa0b9c16a82c1057608a40e3820103d6005c3e38551029e07dc4198179069a12f26aac489124225142ff829507f213ea571c84d1092122442a8d39097606540c18ae30c020c3c33b4ae38972215469c8d37083a199c0dc8623108a27345148323064a2b8c5ee4d5385ba0afa6a8cd3706fe0e041bd82dd057e22c469b88550bd219926a7c1c114bd31663208c589a9b00cc35d86b09a470eac1d684371a65288e6918a2295472a8c2924d4b832a1b226a4c1d3053d351e0e188b09a8b070c00882369a870eac1d6860d0c2210d220bc4170a1d350621d88be93c70eac1d683af115e0a841518851038e030c4f14d3f8b521cb269ec0f301862a2269dc23d03ed34de3f0880f10aa0dfc69b4d398c4e18a462c885c86931224490841d08360a741a481f681cb18fc0724d3796860b7c65d4d35838207da699c647117d34c604c82a491db01244764d2f85ce1a3a62cc69118b134b6334830a9a572a043fc4d298516031c1524d278182053a692c0c307560ea41d684d1085a069442480cf0f19348e31e8c589a430b7c40749e38c86278a68fc173191a01d268eca110b2608ca68dc17906253466094814a854f074c657429f854e17f414f4d178cee2bec22a8be31616208a2bdc0b50af5345605a89d29a27181c2fc82a0941f283c33b4d1196ce02bc3524d0f8d421ada573cae706252d8e58f8aeb0c52176465a867515ce16042ff865109f60c5419186a316c5343633b826706262fac0fd85dd01062bec1a78389096a2702685c2df0fe1342664087049a0f08cc1168577037213e2682c1c10fa1340e3e98d0185be1efa67fc2df102d33f64f8888699f7274c4004cf98f9a099c43b4cf78c92248267ac313032624323a7c2330b261d3a679c52f0a8221f2678c57f09fd33be194840699db00b44f24b4d816a2d3414a4ceb81522aaa674c651090e19cc2e784b899cf30542854ce58be60e5c2f64ce385ce233a670c54319bf0c8c61b4cdd8256052a66dc129029133662c4866499af19dc124867299ab) (ReplayFast.packedGroup 6 0x26dc075862710f6064c5308bc3108211442a7802f189a03dc05180b1014e33f406183f30caa27d418e835906aa0ecc199833b13ee1c3438984830e561b4c25d848101b6114c0a884aa978718a4316887308722eb6383886894c318a440e887b032618b44398a61108200bc6268411014621a44968cfc94c318a440e887b032618b4439899d136e189c19e89b301862eb45308868975b18a4316887307d607043f0862305be221a5d4c3090d161a2425385bf00e910ce44b84329743057407b4b9b8146003a59ec1c705ce0ada580c16d05ad2a861f68af2951707043dd4a6f95422f52533c7410929288e25f8455092901ce0398d1e942301cc68e49f780e6325a3a7c0730e9d1b2e03986ca936701cc537427780e609da1c2c073070925a60398a8a828701cc0a1430980e60c2244ec0731139243e039890e92c701cc50848ef80e623ba4a6c07313ed1c660398718928701cc4a148bb80e622ea483c073120d24ae0398a6680eb01cc03a489780e6225a476ccff10fd2176020832b18c52166685880490a31634658484d92161f62424c0c1108b0cbc2044833988a25a2410c07314d60e12007c31d0811002e0e1820f001e002c204480f8aaa0cf44b147f9863a27d23f0c5fd0816028c14a47ab8bfa2cea3c6c4970edb0fbc65b4707838217f44c945b5906e2fc442f45418a8213e2268c33306a90ebe34e8664875b139c2da43ab89760e2c25e43a981860e7e14682bc87030c8c4ca42298aa61a72039c3810fc208a469088590c4601cc33342298a7a08a2039c57700e6213426883450756348442c87e10c460fcc407822912a60ea42ec85dd04920ed42bb880f05ce08a469088590b9a1db41cf83ad075e198c34e8a230d1e1fe431e82eb10a21b0426e8707064e13da1d4c30d101d01ce26883ab0fc2203c1148d2110b201cc3b6839f07520eb422184cf0d2614f442e82ed05de1fe4422885112b2168c0df8c570bb2076c13586e315ad134669088590fc2188c4f6878d09a21eaa3c6c2dd101d134611488330a920eac17387e1101e348442c83ad075e1e3441084d110ba1a4c34648218fc2348442c883307560b9c31182290b9a0eb41d7884d0cc61a74580868f1092113c30b863d017a103c428831d0f8f0cd4650478d845220cc2a483ab0fc2203c3c6884d07720c342ee478d9a4221641d483ad099e1a4c42e84d185da20843fc43ab9a4221643f0862307e6203c11482dd0f56239c33385770a7a13443fc82830546030c1d58849019e03543c687c7106624ac42684451a491f1e3e38447189623b418e8555136524ae114853d12a634843b6839f07721774188826313722f54360848508321cac1a8832109010eae11485cd07560eb421683eb086e10d431f869c89a308a46908859101e1f8416e87ab0a7a188c333857711ce17343b683a9075a0ebc540885d0d3a20841a2844309a205e41898bc304d621144288a390b462f6426e864f0ca217dc2eb84f707122dca422c7c70aaa2cf2410cd2310920ebc1d68a8110ba348442c86230cce15dc47387c704520eac41989c510a20794322852509b6186c27b8c3f063a133420780111a4d1f86422880f0f8e08a4410876d07560e7c1d483ad0fc2212449582e71602217417687f90c8e0a344cd878d016a0c3c20880f3004e030c21a82bb058225341ed820110660ffc18e836696030eb41d78a509337191c146899a92571f84422822910421db41cf853d12562c041ff86090c0a0f7c1f0829509ee06fc5cd4b01908a1f8449582290a7a21244078821073e0eb41d78323064a20cc580828f09de06fc27a8ba90c1631444288bad0ff22a0442e864f0ca22e845ec4bad845220841d5839f075a0a8c061842d088210f43c6884d12a62eb2628c7c7075e148c0e381e511e61fe25d4c83310921f1c11488210eda0e7c1d683af07b62d7442885231276071c0f280c3053e1fe2580c845064a08a429e88210eda0e7c1d683af114a0a5457587f90c06082454089b510ba2c0433b492b90921f1c1d583a9016a02bc14982910f1a24ac18e8323106611040248364925708a429e88490f8e0eac1d788dd09f6214426d85ff09c2190c29281c703ca2ea43fc47e19a422114114885910421db41cf83dd0fc23144057892b07f614f41498aeb09f613fc2ff84e10aee0e4c44f86ab0cca26d455f8455109a19dc349885c936726cc428492b98a20c7405b87ab016a1e3405187c704520eac1d483ad075e0a4449587f915022174191883300920d9c1b28555089221444ad884c9257203c15180d501860c743e3822910421db41d5839f07520c8c419804906ce24ac2aa884d10a2255c0ca8c9584d60c4a628c3dd1a42203c3e3822910421db41d5839f07520eb41d783fd16260ffc18e82dd0a7a0c8c4198c5110ba2a043fc8283114a0a8c4e584ef037e13d406a80d30f1a182c356804908ae1cd41b3847f0aaa254c4ab885098a30f7458983fd0452348462886771242330a628cd21045220841cf864f0ca21cb4357870d0e6a11fc4ad833918051f8642283dd0826203c62883ff0fc20f741ff8323106608a429e884d063a1f1c03983ab073e0ea41d683af00820d9c1b28555089221443c6830f061a1044079815d019e1fe4540885d05de168c45b807f0bb51f8625782dd0f561f8418e88450f8e0eac1d480550386)) (q (ReplayFast.packedGroup 6 0x9fc007862901d6276434985b518a1276640e82dd0f721fbc49581a704f2013c0a5812b038625444c083cb196109fe3178a9b001e09fc3ff881505ba0b7c3d8887913b21f9a13fc62f0c562a6c007827f102e200447682dd0f661fa44ecc30113330a3453585fd85ae24ac09581c304f226fc1c2427f8c5e003c2fe885903ca09fc61480b50c5e216454d85fb0c4e276405a899898532044516c2df10cd17f6317827f1536003c07585fb0bfa28b416387fb0fae30a444e8ce58aaa31c2516c5fd06022a6a2fec62f04fe003c07585fb0bfa0b1c3f887fb05ba1e843eb8a2d18530e043fa45fd953603ac0078c5104fe33942fe85fb18520e044054c29816a003c0f28a9b0c4e26660c98c288bfb003c0f28a9b0c4e155419e8523153214842e3861d0582038c03a80390bfa09e411289d48bfb02d400785fd1332083a672c81105ba1eb43f1828d13aa0b5c095892b03861d5413c8595116528b60e18555008231c410a8211049601d409482d705b2184c11386668ff318ac316886c884f0794639427f9536003c313862b0c5a18bc13f87f9102e204c3f881e506b6202c67285530b76147c28e8d1d084e28b2672c8150a8618bc3f886550c4e206434f857f0772175c2cd8c768ff30b7c13f435b87d610e419e855508562a64251885d07090ca6205835b081d09fe317862d0c562a6c00786270652205c40987f1103607943fc88190aa616ec60b827e8ff30ca40078a9b10362054313862b102e18bc3f8862d1026188c0f287f910160ee42a486670aee175c2cd87d90b2a163456f84a315011fe631183eb08720cf4291842b0d02198a194ca9b001e03ac3fc832884ff1a445d4868704fe128c67283848ff318bc315862705ba31441f58c210ff207942a985bb0a3e34742148a8098a318b43158c50922714f42a1883c865333bc1f5862f0c562a6c314862705ba30843fc832910f2244c3f3862306020a34537c66705ae29ac2ca812b07091fe668b887e86532a6c6778329032618bc16e8c2107d6003c075862703ca348405182930ff2220c3da87eb0c4624b468e8667084a32dc5a147f98c4e1fe434f883f060229ba3fcc53d0bf21fe2610c3eb100a1e843eb86230cce16542c68c21159534860c981e51851347e1c783509a3b0c04685c28d058130a6180828d18510ca60c983eb001e189c21c8d1d067a1554685842b1532028c251840908160ca43118b489a3b0fac317862b0c4e21fc4008d178fd2188c1808a6b09d227d2685c3eb0872277c47c4cef8c5a18ac54d800f01d631463138a3310da0794180828d171b2e3416b4c21894632da5c6c16d05812a6e314881d10f6064c54d8b8d10d13046061834c971b02d40078629133a26dc0f285fb0bfa1fbc16e87b9052a10441c0892b0372009c42082790aaa083a54dca9b0c5227c256dc3eb087233ba54dc629110e188c33186290c461a746488666951b1654332497780a2053a48dc3c309712416424838481b70a34401400f801e1efc16f800f120a036c31687cb0c5e1ef43e980e58d2616d2007c90501b603940074707851a246a007c00f0e0e2042007c62d1026127431588170c4e0fac21b88bf11ca0ccc19e80c3101600bc2a789870146003c1aa45b586022492219c2dd0f65039638380e4860f163c1c240e585be0394316862b120a036c21983070b6a21fc438888311b316ec60845b58c56189c46c862d0b6a21bc61085910fc90c1e219862d0c56189c183886710fe21c42218b8c860f18ac313830711b3127434388e715190c1e316862b10be28cc436886f088630741e788d9060e28bc4bb84ce951b218c2dd886488671a4c34a888281cb0b7c2a582670c5e18b448280db01ca10cc3498a9b124a2b6c455443395b620fa072c54b05ba099c316862b120a036c075862718a21a4c54d849d124a1a1c173859b163603942ed817910c60ec454640e58d26249421e849d067a22fc072830708661eb254dc6930bf2217c61081c1153531466288866920b24146858861016a1eac3e64d0b920a342c40887070f7d27664ec881a9a1718bc48280db01d60b2431381931a161f243de80b5051a277c48d4d0b9a16064c317890501b603ac16482df1216216443380b51a2d342e4828d0b0c561c1c4314d0b81b618bc48280eb0592189c3838d0a9a2f0c0449b8d3c9a171fec1468301183a0ae44328c97838e2fb2482c905192e340a661c2df0fa5325e48280db01d60b242fc86270c5618b43178c971036205c40987f1038215143d580a309f613e418e857f10320a3418085bb05761a3c2128408992f241464b8ca185be21e264bc0db01d60b240c98c510c5e189c16f8859107e00bc14683010576030c07b4c638aa227ea628c62d05be21c43d58439014631361968408975b21e416f881493ef0304207490581b6188c48289f70f7e1f343e1862b0c5a18bc3e787cb0f7a0fac5d687d117870c0460e4bad83262f5424182dd0f3a199c3dd85950b1a32dc57949f7920a27da5a2c8190b122d12530c6910cc51fe63fc84fa93ef03ac2a285f903821eac27d80a30ff127d61468620920b189c4fa87bf0f9a18b448281930f960fac21c8431018603cc051892c93eb188c2fc81c10a8a30aa06dc0eb059218a43ea8bad0c52036c67e86290c5a21cc21b845187d630fa06dc6290c5a21cc317862b103a) (ReplayFast.packedGroup 6 0x1f2421d862311ce12b4333869d0b12163c4ce8af298c7188c624c8e7136f199c2c8869c82130a3432281090c2a26dc07080ff060e112a4dbc0bb136d04261468927021e044c08487f918920c1e31188e70292199c34e812b0b120c1a624c8db0e121f8a610c545157128de05d8a36958b16441194a9980ae053a51bca3702260fcc22580e115312ae60e0832309f62f0c55c84df09c22b125e1c32314aa268a54cc28d199a2392520c183097528de1f9844b01c226de14686450c2a0af415d811503ce0bfc4db4a338f961f24697879c8c2b041430a49b7806e01d24cec3ed196d2666167814891ef068c66648e58ff2249c03a47f98c8a079c17e82c08c4f044c30ac1a311dd151e08988ee884f003400d8366801f109c3fc862b0c5e2004007879501c22674313854705861c1a2a3c4270c56205c213862b0ff218bc400800f0f2a03844ce862705ba1ecc68e87e9125601b40f544278c5e151c21388588a8f151c30a88f701c223946b148f7884e003c63f4547884e151c68147e186aa19e401846158c5a109c43882df1025109e31787e10fe21f843178627084e28cc2a387bd001e1e0c47b87f50a86003c31787831466266430a87fa933310ec497897185ba1e8247bc441067a01242aa89db15320dac1ca8acb094625c2472c301084d1f8621383010fc2239407085471ac61efc16e879d107a1eea472c7e1084e0c0431685470f96079416184270c4e358c06e8d2b13a21f923f0c00f0f0a109c180800f0a8e1f843bf48ab86a20d6419d8cc700611f8616e87ab8efa26643c045478fc21eac2a3800f0f0a1104405843b1aba20423f0c62f136e1f84426883310b220f651b892a8fc31eac2a389b7088210ec31787e10ff635743fa47e183821eac2a389b7088210ec21387e1178634923f0c9b70f5603842a284270c4e099c6b047ab801e18b43c88d751025151e213862f0c5a189c4db85470f56204c3f8849d01c22394216861f060223da3d5c9b70c5e1eac3f0883d10b11f863168d768f5726dc2a384270d26189c3d5849d0d0e171c45d84d28f571a4c316862714661f9464d83010cca31242fcc5950709151e4db862f0c5a151c40987f101c217e46b887f08bf3151c0e085450fc220442fc880b0c2b0c8c6ac45f98a8e20540e08545136e18b4409862f0fe2038421385f9067a291430a848318c620643d580a31ab213e41fc84bb097205e42ea8a408fc318b440983eb0c461f822a3c62f0a8e21642a38d7b136e20f60708d708a8f30846bd89b703da109c31785f9107a0b142a281c10f56028c05b87a109f2151c2bb87f50fae345c44e86670c260b5416b821d025201d241ec0e1084e189c455883d1ade1f9a455c2dd03da1d5c1808d1d0a8a30740e38cad0f6920f607084270c5e189c6bf85450382151c4558d1d183a071c656883c9b0302ec6b34d7f81c229142a2848303821eac6ac80a307f212ec0bc8311148135f61e3839c984326dc3178c21185221644198c979ae62132610c6551af6109c31782dd192e30843fd4c97936e0b742138c971afa2f0c3da4c978c4e109c4db80e104ce325c5f54d7d925e1f8c3d580a30b6935ee4db862d1aeb28cc6ba885f0f56028c05b87af1af316d43f24d7785be21c26baca330c5a0b743d787e51ae702f42da4d71906621346b7c92b1adb02ec6b5c0371acf068c08b4d6183ea325e0e38d1c936f003c317878303da0b243c284270c4e31fc180828d183a0ae464b8796884f18a440e8427001e1e6c4db82dd0e061ee2213c6290c5a21cc007879b136e358444284270faa359c21d844110d23574420442781c2109a6b3c6291ac22214314800f0f3618b443989b701c2359c3ea84278aa6109a6b3c629103a33f431481c1001e1e6c4db8d6710d21eac05b87b90a8e21043f78d698e9a24aa6b3c6290c5a21cc007879b125e359616e87b89ac318a43168873001e1e6c2fc85cd1ac210ec220843f10d2210434e85491aca0c8c45484f69ac318a440e800f0f3618b443989b701c235843ea82c3188d35861338d609acb18a467e4d638586079415b4d618c52003c3cd862d10e626dc07087ab0146045c01389ee945f0f4c5174d5f89461a3a6aec1c10a8d302e2a98c0a9ab7068c03a4d598bf617e41ff8d57852613ea6a9c221151d35463f38d3d8b1a0e1269ccaf70d81225613b88949a57079418480750c3a349e2e3827e8e9b09f40d1874c8bd717ac04a85ec8d6b1ad40cc43098612243a692c8650a8e20f2691c0bb1a4300dc08f4d17808a319a677c04500e9319e0d1811e98a312a4347454d84ce1532213c03d0586079415b842717c2050c08a4a9b807a311c08d81431443005c10545478bf2151a4ecc1c70666319a2a3c3230a8e13ea381c7ef034624aa2dac70912550d6e2ca83ae84ff1494381851c81cb17042738524801f003c072862b14410396007899d0ff209fc31580e511d9003e1ad800f0c5e2162007c35b136e09fc00780eb0c4e1a4c3178c510fe2127416e86870f421f5c2e086630cca18442ca8cb715950d6e13f800f0c5203ac31385b519fa31441808833109a0d6c614849d0d1e17042e3889713b20b7c04449d9909a20cc146892b05ae015401c82790256025c1e58b4886b7127421b88bf07d60d6c0f28a7701c627643478309055627424ecc5c70a2a01d413c800a8b6b)))) (q (q (q (ReplayFast.packedGroup 6 0x1efc04e88170a721dac404880d01d6363c40984891b26204422380bd0c46202c19a8c410842280c20d8ced0b5216b41ed8601081e248418e815d17be0d426c9c815103a12240988297167e030c0cb87d91ab2364a6d7cb890a0a182a6c9c7bf102e0a346c682e7038223744a283f90529065e4dd84bb09722e0c5ee80830d9e1b740cb4d8f902a1efc3b58809101a10ec22088111572202a56cc19d028907460e880ff15b21d342da87e695b32b646b281d101c22b640618cc71b4e122459f8dac95b3074408280ff15b233e64e387ee95b3074406e80e101862b643e58489167e12b256cc28d03a203fc07080c30b6a3674112c7e3190a1f920e8c09d03a208943a6c2dd0f61089643d87cd10ea14e41468927044a0d0c3f389371256318c2258cef0e9a21dc67c85a30ab6176c0e08ad911b935d603d86d8844b0a343f38647126e07ac15e810f1b1d07461128d65044a364c3ea809d11021fbc631844b03a20b9c49b892b1aea2a220e8c7ef12560d1442d877b01d601dc3a6888504ce2c6c0c189ef17d607446a64225851a08946cc82251b2602740758daf198f0fcc6634db7891234bc4908c030bee193c32883a314de36940c68db58f6636ce19a87a69b63008401284209b5f112c1a28dab1b5b0b743d64dab852e36546d38d2b1ade163c6d4c489167e0a5c66682e71ab23632666c3a3062e0f74244895b124217dc32786510b5a33346d24da785ba1eba112cd93044a318c3dd8d9d8c4602f433386630d3a17342c88c190b12367417382d7025632ca6cecd2f0fca12244908c030bee193c3288da502f236726d2c3a306260eac1f8825f066a1a9a6cec149025636826acc60d136d33360c18195056f2ef43628b130da22f72112cd930896027411287cf0f961eec49b82b715120b9c4ad8d690fa10ade3dd810f0226271a112c9271b26112c1a2809d044a2b4c0f58cef056e0b9c6978d9d1ab233326d1c0bb022936763f28d59817612244908c03022a193c3288025074605e453783f095a70bf415b825105a90fc618983ab097a09945694225813a364c0878113044a1c641f84a6f84ce152c5e543f187e229ba4ccc5f90ccd0fc6156899907e13336436853919990fc616d812b07e21884333858d09d133364368d5904ce168c57342258226043c04e8927044a18346668d8c844b044c0878d9d05aa0b5c0958da1044608926d0ca991965089616a8225199e199a6cfcb6905e212244dd8b3f09762f740ca86cf15ad36764938ccd85fa333403a4d93851a364c04e8647158f0af456382ba9b330b743ce4d93851a366416e8d930f39366604e8441117210ec6c98d989b3716543334d9985ba365e3d287630f521eb455c87a69b2b0b743cf4d93821e02746c74d91886a251c0a44d8f8c8e249c6c682fd11ee01d26c6c2c105aa09440f54c8589122cfa2a3c6750bee19242448870813b02741618547103a205464287a319ca360a6c5c471143d360e409848903ca19141d4c9010c020ea420e4ce58876110440889a9101532162a38815103a0274672881309120b0c0f28645051a0e7c15c81730186041c17388950d3a32142238b3f1021339616181e501c2358c05d803d022a050c10581c30fb1321640988150896239c67b881a8a8f02746c48547013a0b0c6c18c850fce112c672892a8a8f02742a38d898586079432282dd0f3e0a344e88072920312240f28645124219cc173859b0572187413f4547813a0b0c0f285470fde27444954547813a32146c48c8512020b0c0f28645051a0e7c2a388e702e6041c44a869c9203112c3f180490aaa24026c4c501052e03ac1f9844b068a01242aa8d251203070c4804c858586079432280e1073d04260c58c84813b042440a87bf013a20cc3d187d918c620446c3c471016e189e0e089cc813b042404e862710211cde39b875309020ddc2d746278c8a0a346c381050c4d361e05e8c97168b188c47381490d3a199c0958a378b9a2d1204ec109102a20743df8809101a140414b809d146e0d142208813091235bc59f83390e1a1c4c6b087010c9e248466b815d05ed361634e8662813b205440e8501052e03ac6c283450882204c2448d6f167e0ce40a987130da62f7406b809d1675361640a880b0a9e20243b5880d157104260848d7a9b070b7c43c8d7f98c61f9a6bdc2dd0f6220f43f34d75821e1c226b0c4bb0756118c39641098212111c22083450a020a5c0758d610b1f0b743d687b90f3a1e943d487af091235bc59f83390e1a1c4c38786d30b1e12ec1d584630e5a193c3ab8b890a8a137c6b8c56309f135be2448bc695770e8c55d4d618212358441e87ee9ac3111c6b087e3051a249c49b80bb0e12236a6b0c0eb052e14041a28441107a34926aec28d05ae04ac5358d59070a17341ad4d599ad221ba697c31718062092695c021004a28543b84b9f891224846018a290972193c328833907122e7a692c7e50fb61f7c24483dd167e106c19c870d0e261c3c369858f178312ec1d584630e5a193c5c489210aca0bc45e0860a8b1f0f740c1830f17ba24845748b130c9e26d2084c109106604242c74d038d622b5c12f83128b1f163c663c2dd0f5a32b6631879e936f26dc331458f85ba1e9c3ce87a50ec61ea46104109821228dc2a3c28d0c8a30a448580bd00aa1c240a781050a8d042651b8108895b) (ReplayFast.packedGroup 6 0x4c4a6833305be0b740f587b7020e1ed41588117035a0244043837b0f3d0ac628080e10c8e004c4a6824b807e0d020e2c50101c2191c009894d068200fc08b8179038a07ae16e85390f39071619981b9020e07aa06bc01301ae071204ec4dd0a56143a037c06f051a0bfc04e41c58026140407f803f038a004c0708117033a068c323807505fa0a34160824b04a205e41588a8b0a562f640f5437b8b2208da158c05504590716009850101fe00fc0708117034624ac0e240d78a020384323833301ad07ae26e82df12b2142c28788dd162e16a40118315064a161c3a2874304121a8c3288a5c820f168c323850b0a2217fc0e38a390ce60b9c2418a25058103fe07086470682035e4d8894d085a187c037845d013b07ac16040138026207404e80d701fe21cc1588427110221a42238841066a14dc16180c301ba041c20f86050a1e071c1bd820b042209dc2ac44279aca376c43442b18026207406b80ff07e60b7422587b901760ac21bdc1c30fdd0ac6024837b01ba01241618be70fde31c40e1807503c20842157c0dd00920b0c13b8213042a0ac4157842707a6243a5f3c35f0fde2d5e0e18b5686f70b0c08a89191b8903fe16e87b90176038407f436189123632183c1e1041503fe1618dc28027004c40a80d706f6038407f8105020e0c1c3a682c30fce24ac0278279012e0d846384307902a112c16e82df0f620c1c43c437b86f62f9c05d874c97cf0b0c5f38049022a24643a68dc59b8a28ea5f3c44b1bb61d32506c6a50dc2076a1bdc28d17ce1d32009c0d7013a004c50684830912204c32380e1087611044088341086a187c1ed8be706f52836009809d102e283406180e11026377c4088447180e202a6efcb3f10252836009809d102e035c1618ddf0f4628344098de51022111c4058537066a2cf620d86010c0a19dc59e850e9bcb362c4094a0d887628344084ddf81ae0b0c48c8dde96df193c15b8b8302a611b46b08b6f0979283606b8a0d05ce266a6efc03d0176371408a8a3b833a01d2506c09d08820d0432380d71b9e28ec1bdc7a308e20dea12bc5a91711004e12b809d0026377c50680c301c222f66f288ed1aee108419a88bc9bbf111c6144a0d8026095c06b8a0d1bbe112a6f2c4891aed377e6ed883298cb0bfc03a4a0d9476377a009c25701ae0b0c04e8c650186038406e80ff020a041c6f2844710be218c244841d0c0219dc577828d05ce21942ab8277042a084c15a890f002628326f2c44b060e378c2448da69bc7369c2108ddd85ba36d2632c25701ae31942238dad0586246449488db01763712632c25718ca37742448ddf1b4d319612b80d7013a319443184331bb70b0c6ed4c6584ae035c6ee8ddf089602fc6324de18cce1ed42c8879e9b930b746e487ae98cb0a3431182c301d6339463282e705e20bbc15d8617007a04540bc8b17097a0eac207831d0036369c6d88de100e206b26f0c1ed00ee024435f8bbd042a1adc3908aef0a4e00c46e383c298cb339416181ed0cee17dc3278651074e168c2d6803d022a05e418984bd075602146324ddf887636b26eec0d7058628ec2258ddb817a370e6e28dc29b8f0cd41aa4dc39232370a6e2c0430346045251dc0bb1b8d095e12b8a3b088237646bb84891b8a030c59f4dd985ba375e16f87b69b8b035c02482c3123202ec08a8c6f833a356a5f3c0bb1b89095e12b80c3147611045f38c851b4d2f9e06b8a3b04ae037404e8441018637340828be70566183430c80ff0586375403a8c6f1b09375616b82d50256088c54c83849b9b32144364be79a562f9c24483a500920d14161828d191a01d403b8c6f10de168c2988dcd05ce2b5c15c870f038e0cdc2884dcd8b4612241618a3915ce373412e87e5038e070c1054be785862f9c6e9cc8d00e92f9e03b8ce51a562cfc4238c6f10de168c5778b150bee193c3288be698df01242ab8277141a004c10a425784ae31bc6e8cd591b29368e042831298df035c1618a3b0092368c06b82c30c2b068c0ce891900e9095e51d80d7013a0a34220834300920b0c0f682bb057a0b9c12b86151b4e10cc2448dd1022a028c46482ff00ea256c46b87b5063a155c6374dd185760b9c244817911de12ec03b84711b9312243d287a912b619dc2fb83130756193c32885ad18cb319413746158c2a368a51dc28d07e6027406b8dc9058628ec051844b01c2191c15d82e71b970d046e589dd1b9f0f6c30085e7086928ee1468a3a9b9b17fc335850c9477035c16183f30896038432382bb013a0d046e4803d022a05e44778143010e10cc51d8dcb85ba1e9a51dcdcb08e20c8c46e852d14761e7a6e5c4bb090610d41ed832307f5372605d83f30896371e1468dc581c2191c16182bb057a185412b81150086370e49480749b8312ec5398dba958713745614d8f866a35ba6c6c46f1b1d2b1e1468ac698830a346c640d781ae310440d82e3109a20f43d14dbf926e36f605d870900e936ee66b84bb09722bec6dcc0831499310606b8c411065363e4678ced861e12ea620c0d71881339618b8319104a122420d4c4185be2f7e41e87ec83a32ef430540d7813a0a5c07581d1101a1dac40e87bf102a205c29c8bdf0f46339440984891b162044223880b066a31040848421083616b430083e51242057436286d101ad33963d18ce510292f7e0e88815103a)) (q (ReplayFast.packedGroup 6 0xa34390cc8d124e01d402181a30176047a37fcda705860a342448de301860aec1738ddd1805109e6d382dd084d092e16180bb0495079e29b833503cd109e3d68db51add079e52c8b3c838b0f6c20d410b8b46315c4d0895a820f03844d9406f820e042c03787bf038a205c0f387a3084e163e171881a884f004c2138813091207042a2837f0c4627b432b44ed82ba1072213c62307d62e44405854f038213b20f3c8170026325c05e828d0c8a188c5fc8b450cce249c331840b03460e6403a869d07da2b7c0f385e5182d0716085881102161efc0e28d870f450716146810b00de205c00981c51026122459f80c31ada23920e2c7bf0ed6202440686ff021b3084405410b838a042c08641c5821a02fc0e2810d014601bc07580bb1b5a369c2448db119ca35bc1d183dd07fa07042a28ab91aaa332412bc30d03f5071608680bf00de0714219801305ba1c820e2c0bb021b071466181c5002604340e282570f960a3424487c10f8a01bc3e78013052e03ac3e48a331ade0f7433d80c3124e1fe421387c3067233bc3868713022e1b4c0bc8bc0884f12243b287c10f8a0ac423684630646150c46b80af16ee355a158c3dd14a628a212bc1c50026095c6cc41c585ba01bc00980eb05620714419841319ca12246d88297084e1e7c3d4828d12460fb42c7812f05fe2114410458f8c460b5c1738a6f06c1109e31383450b1d0716158806f002620dc4768489084e030c59f81c4921f01dc495483780de20f414684131b3a0a5c07587e31ade0e8c2098ce5091236c46108d24856301bc00982b10f661ebc419892d0e43189c37fc0e1051a2574522894708bb117416b46278f4e153c6cb42b180260ac22f3c92b0722319a213c28d0ff2242c02a8d6d00ea0dee0948ad8856335e412bc28d124e038407f87f91ad601d2037c06f020f35ec40a406f84ae041c0378813056202fc40842b18176362c3d1406f80de03843238501158d092e32380e11366092c08d410784ae109c12b87bf002601bc1468107102612241bd828d020e204c59f80c3023205e425d84710f4624a42da425784ae02fc15842578562095c41983f30389095e00982b104ae04360868d98855715dc5f7425780de0a340098107056236741f9828d020e369c2448db119ca365449b8257051a041c1558a8885630ac42f382dd01761eb22f3c50100de179c15882970c4e02ec519462781d6089405d8da68bcf191c0708ac685630b74009806f051a0ac43d687e3124e24dc46d81a31a410ac6009806f056116d6146811b02322b4c288c08b00e90ac6146810705621e743e58927091235bc59f833501861f0c08d8ad319dd0ac61468107052e03ac1128da70562047c3f28391806e24aa083c64701c2046c08c808b11dd01be0378107102202fc0838391084f311440d86490ed62024406850100260a5c07587a3084e204c2448cf71712335c5778dbb0b5211cc23286a30d5e1c8437f82f700ba2bec0ae84bd08420cd41e1442781c203fa1c8c1070f7e01bc1bdc8110c46199c2bb8ad486c32d0c33342b787221c12083c06f020e1f2415b80bd1b310ca63118620856f041c6cc806f020e1f24009810d19850ab604284bc821b188c5fc88e70cce102c34e858907322a82083c06f020e02ec16e80bf0f59041e0378013021a0384083883304af030c6d38489083a0f6c16e89230f59041e0e28013020e16d43f1410d821a20cc086801300de095c6ca89370a02004c6d38ce5091236c41558d5918810aae244850105ce0bfc6db892112b6300c2fb8cef0c9e19446d28179022d095e280864718820bfc4a6834105ba1eb431183eb06510436037810d038b242c6b98c2881ff191c07f81c51881043614689270026041c3f189371ad6236a083c28d125e3672037c06f020e1efc05180bb0f4611c4313410780de041c085c2dd01761e72083c06f0216043407e850100260a5c07582dd044a095c3d7864718820b7432385390146140417382ff05fa36546e5894d0666041c03a87b512c60f4c008809684af02ec03741978c062a2c14a406f80de065c06180e1190a204a0cbc06f0a0203ac12b81970f46362c1558812832f0a5c09882ab1026122459f8d93032e11bc40d42ab8c8e310212bc01305ce0ab412b87a3016e11c46c583fd10260f6c30085e7085d095e2808013038a03fc4058d8f1025071617f82fd00ea33bc6b3406f80de12241ee8a2700de03ac0e2848908260fcc2808dd91ade232419a828d1b561e720e2c06f038a0d8414b80eb044a1eec6ac87d2844b35bc1d18489167e36c42098ce507ba333417882ef1b3e0c342368463044a303415b825711a1089629c8854838b01bc6b783350746122459f8db1082633941ee850100260a5c07581c50f861eec1468c41124e24dc1738cef1242256c2fb81170b5a05e45b781eb9b4612f20e2c0eb052e35bc2448b3f1b620d842098ce50a020d0c0098ccd0a720b9c17881c5061a07ac08b8179097a0ec41b2831d11ae02bc1498bdd03ea1b340e686a483d7009c0fc81c71a15071619a8501107e1f741468da880df0fcc03787cb108e1dc441285391aee07ac06182ab038a369c6ae822483d7369c0f582b1834624ac3f241eb904a1dc442387cb0026045c01f81c5957220da0d6c713066d035e2438b2480df0384323850101ae01bc0e280e10c8e) (ReplayFast.packedGroup 6 0x1c3c3a586fe821b2024406876b021a2042037c01300de140448083450882256c3fd876f1046210c42f848912d629bc327865111e622441f881cf032a109a4adc441124524b65b1833892470d14280801301d6156c3fe88470ee22094472c8f3039e072c47249018262004c07589010ff61dbc411896f123323cc0e589d30173026405c49018a8a004c07f80eb050623cc5b281cf039622e440f883111cb07044e983a9015e099413383110d4a2ed406b8c5f091a22f632783f09173070419189d3178613ec057846d08c617fc18d8af916ed225600d839c861705a418540ff8ed21fcc3fb8c210fe901be00980eb00de0d1422080ff107605cc431483b82e6156a07fc0ff10d901be00980eb0896104c44a88b9107601bc431483b9172004c44a844b082603ac03787751052213c55c883a8723321c5c183910d8122563b487f30fee1fec3fa88b9157121161928a29106f0e4c27f482182560522390c0830db11c0e0e98539197e35246898a3e855b020415646ff891224844a285f70c9e1944150872d039e2c542d74615864613fc5e184fb0726118c2ff84df09c2344c4da8675048e1b8c0ee45e386722aec3868713032a1b4c5e045b585420a8c0698bb48ab7104c6978d6f12420e8c19c864f0ca22e7c386846d0e59109e4b589450bee193c5b283a715510ea62a2831303ea07ec0c18195039e35321c8cb670d4a26241f082a301320ff21aac4fb0bfe25aa15ac3230fb90abe305866d0a19096624487bd0f920bb44b58603054235bc125c5090bed05ce2448db11242300c4a28601115e107466687fa81ff03ac07f84410ffa1f2c085c53905da01ba07fc7f50f860bb445c806f83a622bc6a48d130a1e0a2c4a28021062e123406c89890d99004e03787ef0026318c67e401380de004c434409d8d7200ca009c09d058601bc43d885b105e1dec009810b055e21cc07f80270092210419f8543064626945148359015e11b4237846307722ddc4438885192213ec0b985530cbe06e42f1410b80de207443d82dd0f720274161885b0ef6004c14b80eb1102092c43983dd01fe009c02488410a6e0cd420d8a1506ae122c06184b107760ff40518bdd02321b446e282390d8903fe0378013013a207416e87b901760b0c381811e813b01bc40e887b0faa004c16e87b9013a042c07f881d05ba1ee41c887ee81ff21cc07f82dd0f721fbc2a281c104b20d141ee850110b620bc0618b3f083e121419c870d15ee35a4442425981760a3408b87f91b0228ea085c64510f60384085833d129a067401f80bb022d042e3ea80ff90b620bc3bd80fb9842210204ec06f103a1f5443d888105ba1ee4009809d01f6210407f804512561fba07fc7d5110203ec4208343103a1fbc16e87b90382237418e83691ad2156a07dc77b10b614e44178ab8813b0b743dc80e1017603fa037c06f0026027407d803d102a362432280bb058630941d440fb813a2054650809d01f6041e3d882dd102904066a1841c81f702746bf801300de092c04e886b10ea0b0c07d87e7104224aa07dc01300de027443083dd107214dc19a841f0186041c013832306a9027603782c30026027407d8259103620cc40b86490ed6203403782c3002603ac1258343102612240f3880b0216204408084268217122432483dd08de370207dc09d00de004c07d82af058635dc08580c30569042e0f282c3021503ee04e8833002620dc30686171732027407d806f0586004c2da8043009222f4061891900ea179e0ce80bb023116d604e80fb1aee18540618489167e30a21d4c11f0346374a07dc06f0026092c419409d80de0b0c00980fb013a09661578d82813b01bc0098817013a0d0c40982590f460b0c24481e71016362c40883a9018610740808601084f2bbc40c43a980920b0c159c0bf02350966161848903ce202c024810701862cfc20e881107b6188c5cc4107858602ec08d409d902e0b0c32380e100260e7c0e381070666027207dc259056603ea15ac489083a180448042b39b1201ba12cc01300de03ec15782b282e70b0c32282af03ca183c309827f02e60ae412c80750086225448f83ae8567079432282c3056612241d442b3907a1f92157c1e505860384085ca9b1ac503ee07d86230c1a184c03782c303da004c08582af084e012449642af81c2041c15e8333038e2112085c0fb0c1a184c037801305861c82080c55712c103ee07d8dd1021503ee085861700262e64323806f01f6012416180130202218c6e680c3055d040607d8101091201bc02486190586185449380c3056a2cfc20e860115de21942ab827704250406323806f01f6012430a82b31aba1f9207dc64700de0b0c00980fb10c621b441d83231b9a235c0618929014616d207dc06f0202122437f80c301f61852080c64700de0b0c00987e50176179a07dc0430c320b0c493807512320bf407d81011ba9185603782c30026185408e46ff967e108419a8834855f1864493811d15a6356a085c01300de1bfc41b88e5068610cc02482c303da369c16e828d0216248c3da8557055d24b66d3848908660b743d68b3f051a030c491c11d11de0aec0bc807705ce3722472c06f058620dc0708013073e071c0838333108b0274219483780de1bfc00982c3051a32344938075104302ec68b46ff80de0b0c0098341020e1bfc03780130586))) (q (q (ReplayFast.packedGroup 6 0x1c0c5fc8c63063a1f94545854509120d52381c0131341042e1768703021502e6009803f0e8e330c42c82df05ba0fcc075882d0ef207044528ba501722fea3e0c0bd10651d1e037803f125e331a37fcbe3177a19d236bc5f70cee169c58a8bbc8cd72bb418945e787ba0f8406c42b1815e2aaa0b9c2830c162fec0ec8bbc827b05bc097410d91e635bc4ec85f680f326041c2403f80de004c01f880d10121dac3f887bf102204340b982f505e60ac42438078824f087403a407988e202dc51d83fd0dae1ac41f0818b024e12fc03c813c8563004c3f8817305e60bd440884710ed6202440684bb031629520b9c8110262004c3f8876b101220342f384830912204c158881702e6289a2f3c4710cee251425d84b90c02193c32882a1031605f41fd81cf17f9043601f881100261efc3f8876b1012203403780eb021a0bd417985450bce178c243866f0cd51bce0e98a7a8cd70a0c0e089d3015e0fdc1fd860b064a2dda2f3c5450ed62024406846d08c612b60e089d3015e0fe45bb84fa821b204400987f10ed603ac2a2810d0906122440982b1102e05cc45c880a821b20443b58809101a19dc4a2864f05420a8c0e781cb021a034c06a889f157e178a086c9450546030c65f88171026117408640ff810a01a45e686f304dd00fe16e803f0f3a03fc03787ad05da004c0758a35174a1ecc06184ad068a117441d87ae8a771374295848711ba0c8c192842d0cea28e42d4853a885b193c3358ce68563137429781d31a92030c21683330a1d096600d836882e70cf4522811b8186246201fc0ff05da004c01f811b0f8a1f043b287c90f96122412c855b12d6193c32888f3056217dc123846d157e1a9c5128bd482330a0c1768ba50186035408c85b502f20994189411b807e03fc00980eb02360bb44b88d2f1086217c2448891180624840b98a6f1465046e07f803f01d6046c37f4225848e0a8208dc2ed002603ac1a289231076042c436403f807e330c07f8013058a1d1c075841302160bb403780130dfe046c321833d1232030c2f3894c807f03fc00982c505da01bc47287c9174a030c11287c3017600fa472c0ff0826004c16282ed00de03ac08588e50236190c19e89190186291447c84830c3625142fb8a4f05412466321829f0546071c30189450cea120c2cd8aa288bb291447c89470c3e117208dccfb174a028c061803f807e046a472c0ff0e8e03ac37fc5450dfe0bb44b888b8903f02ec466474785da25c4075882312322e9205cc1cb01711bfe1768971103e20c447240ff802603fc16f880481ff004c3d080ff00260b9c3de806f058a1bfc3eb803f0176309468b8075043a0b5430989b68a77256446e832506931d1c2c341078c32322a07fc0130f7a01bc16287d701fe00fc05d8055184a345c08f807502f2087458d83131006097456240ff81fe1ef2037c06f020e0d24037853b147e1e8a52cc1b912f928fe17189b1103514ee00983490876111c03782dd0f421e743b187a90f4a1ebc3d382ed091214ec537889118062484519c9450bee193c32889b305410d261a4881500de1d321a4c06f06921efc00988110f4611c43f8876b1012203451982f505e628fc4058441102612241ee8a291ade12ec25c83fd0712062c0998bbd166e2aec22d8d3f0ce528fe00987f114660bcc17a88110f461dac404880d14b2062c51f4a5990221e8c238876b1012203425f83bb14ab1ac451dc0b7139a28ec1fe4a3f8d6211c405b8a73139a28ee1f08cca9467004c40887a308e21fc4404880d144e11044098489097625140c5817d0b69289e405881113521e8a1a4c06f06923662512c1831a950d26037834892e30084011829e8c4f2d9c411434986920bb400980eb0c4e104c2258345107636b2313cda7088212b616e86268693004c4b8406f8692205465083491afe01ba1a4c06f088e10ec00984ad0fe21efc4098a251016153c40d80eb101a1224098876b0c9236ec0e0865b09fe13e43028348944b01bc25689b18c4626dc3ec44ad80de10ec00984ad13620fc63de87cb0fa612241f849b190b226c421d82ed050625fc244896b0c02192432786511a5e1c0c42b8bfb1122106c2fb8a6f1367073c21381951b4926c621d8d76895b01bc05e83f3136212b40ce8cda9363004c037843b1342188c4d88489136e199c545857712d615144c249b1936e1f924d0c623136e1f5a037c06f102a004c3ff87cd05da209c425828312de2574220886b01aa2a5c0e085b504ca252c0fd495d902a004c3ff877310c2209c42588390a9e070419186a913a613ec05785ff12d629541c9845516ed240627084df158101be03787bf1202330a4adc8dd0c292406009806f0f7e256c3de82ed1201256e3de82ed0f920d1422087cb04b2156a480c0130f7a25bc06187c908961f0c112c7bb01760c8c2a187bf00aa26dc6ac8709029e05343088179033a251c095831300ea10d412e821d06661d3c1a883b90fa101be112806f00261fc417982f510221dac406813101d604341a284411026122459f829d0bc60f742a281c113a634d41fc88dd1991178e25d8db909710896037801305da1fec3fb87f30ed20bbc17880eb0dfe0d1422087fd09120f741128d6f0bc62cfa37fc2ed01ff03fc3fd43f18c9225aa037c01300de203440487f1102228d408683450882204c6b783390e1a) (ReplayFast.packedGroup 6 0x24f4426857700aa070c11b857f11c104166eb890b017601540e181051bae271c485410d8256207a003c03f0b1e001c086881105da2e9416e80c30f5a1f8c089c0bb007a070c02a8d6d022e05e40ce831300ea0974669410d8226163c003810d05ce18546c585e30fb11856089858f000e043417982e705061dac404880d007e07b407587d90bc611c405b82b1114a237c57483fd0c0218140df832509ea1d1c44f86ab0d4a0a9438f86eb0dc208640ee85698b5215a22f1c7a3017626dc40f87090c26049e094812705a90d7e29589c28497150c5e1410d8ed62024406803f03da03ac479896f06be12246c58d6f124203542fb824b021a142432782471016149c2f18abf0dce1854268c1b303b90d7e4b780c311e61dac404880d007e03ac409835f09a211c4158874689a30a0c3b58809101a19543a380af07c20ac443688a509de182c32782e50dfa2afa1afc1c7050606cc0eb84d1102e0d7c405426f88c617dc123826e80c7118c031848d04dd1a9e1898391097d043e1768489021e2f121adca4906b519ae2468a40885b0c4c25f824101fd0e4611e80fe86bf15540d841eb8e8e03640ea8a748227163c1768007007e004c5d28bfb0186044c697810f0fca369c05d803d0386015408b8981029a05e40958313070a09744df410f85da1c5c4b88489076e043c4488d6f0bee065419a82470dae109a089c58f174a030c00380130226184c3068611085e251c0f5426f8bee1c5c55f835f0dea28942d18313055a09ba1afc46d0bee1c5c55f86a7144a19aa0f5ccab05ad044e4db811282e706541898085097d044e209858f174a030c176871717f625c41418007007e07b40758113068a1f6c22e87e90a5613740eb8747015e0f840688b1302e6182c0ca842d03d5044e176871717f62e9415a87db0fba150c4368390821f0bb4244855b1ade17dc4a285090541001e2c7803f021e001c408876f1046210c5d28bfb05ba030c0e387ad017600f40e18055003a26041af844102260cac1db8b4702f220821afc1c3007a015400e8711138d001e087858f007e0d7c003844b102601246c587a3038602ec02a881f003a2604095832b15bd001e3b58809101a0a0c01f81ed01d6104c220880b09a206e42a18323135206fc3d1886d000e1a943a386e512de0a941798b3703ba0eec33c852d06b214242bb807d00aa176c470823690db02bc5c24747913e1ab435286d101b2018c02e8b8318be193c55f44d18ed620244068295015e150c1918bc3120213ea1afc03f09a2112c1a2858f05da0a0c4bf810f1a5e2fec38b81c706be044e6d380bb02250d7e1db855b112206544ab41138092369c0e18055003a26041af832b04220e1408988208e23044c6e2833104e626fa268c4410826163c087803f05ba2e945fd80c3038e13443a387a701761c423a3cbfb174a07b407588490e8e02bc1f089dc90930a4c585474785da1c5c2a1839089a30bb438b8bfb038e2e9406182dd0882104c1418295014602bc26887108e2f0e9c1d285f68e231e9c01e81c3138e044c49f8dc489a3071c0f680eb09a2149c489827b007a177e0e1820e89a30e44211c315063613ea1c8c2ed12e20e44031805d091a060c5c1896b17aa0c4c327826f0dea2afa1c8c0d90d9a1b4436786a50e2207540eb833b0d62252c4f2410f821e1f8a125c48911e617dc08685091269043624488f30bee0434284881684530c8c38b410f8b1e00fc0f680eb0fb21f6c3b387df05da2fec0e3824b0826110408787dd0452183c30682b50a861c5c0dc81bf07221fa421185530fd60ee44c1826b1155108e1088521004e13421c8cba501862fec17682830a0213740ec83410722373c1ff860b015e193c56042298fba1f641768bfb0496071c16e879f0e8e21243f4837d07060fbc65b86670cc6108c2cc82290bbe147a125c44b0fca0d142448d6f0496156a087c7d905ba1e7c2c7810f022620845fd81c7174a0bb401f81ed01d6104c22087dd056a150c424860d0c2221b43f488b90fd60ee4455894b06b122e630688210aa6305c6d0486d818614041a08d909093071c3a387e90c86361460c8553182e32ca3a3c9ed0a591c5e2a1895a8b1f004c3f8803f05ba1e843eb81c3017601540a78709033a04660378074820b04140898dc500df09cc669403f807e2054650806f007e35fa037c03f0f9a004c3ff8717007e004c3ff87cd102a0bb451a8875058a209c425806f174a0464061886b08ba257208dc489186102e6507896e807f02e408d803f0b1e1e8a01fc03f017226c208dc01301721efc01f806f017a1d1c08d881308120c74075880d1036192424481310ed636ec2a281c10cb613fa08dc7bf0fe20fac40d811b05ce1f0c309884d10770b5416b8221025624123e1c3eb1731046e1418349146a046c40b47478c462e641f686230cc6199c51b869c8e07187c1f682d5109208841c24547905a192450543f18c3e0fb409e82210cce165415f413d85aa04f416d43b789120bb44b586030c02193c32882a11122106c2fb84bd048e14241aacaa70b5e1a9c3a983b70d910d261518bab119d046e47c833d0235042e1c683488173004c05c835507e203ac42c82ed02160b7c416877910ae21c4244896b12de1804327865101aa29bc5fd841b1366151a1aac03f06aa318c3dd4355807e331c037803f0172)) (q (ReplayFast.packedGroup 6 0x1e245bb84fb0a4e070c020821080c7118c2368063032f064c58b80b5069a10440858295037e065c1788afd132a05cc2778c0d0cde182a0cbc0b5052a06fc0c98b17069a10444a581730c02317457e41738702265401a84ef0d72182c327872c82171824142828707021a9435c86cd006a017457f8c0c80c7118c2368655000e1e2c3c187810efe35644db860f02e60b9c08581b9051e0a4c0df819707c221b427784f309ea182c495864f00ee09e4459872d0b221e5c03186c104c62f8c2ec41978f162ddc35589b50c9e19d4305859b0b52158c1fa8795186e079464e4173851a29ac16b812b070a070c1ad410b8f16118c2368173021621b45bb41738f160fe419182950f12112c4a2410b89f623742a1855b0f2a1e24407879081ff004c0038319069219ac19580ff052e0bb45fd8ba502e6065c0c9878f0562043c08541978cd62da4353410b96d207aa07fc0070cd603fc3c181970ff503fe003832b0cd62da4009831906921954146892704961e3c3e487e3032624dc25f84bb11b60ec42418279136e184465b839105ce0c4c08580ff0372098c5a188b287230a34493893711b629ac16a8b470b2a08ee64c88b28217064c25f866b16d210b41898675072203fc30185ff0c9e098c11d8295021606dc05384fd07123422125c66b000e109c0cb800705620a34493832b16d219543bf89b704960a4c0df89a307fa100c44f86ab0f1218141ee84f3064a1c4c3c889b5066e203c5be879484970ac45b489cd0496028c3c489c702f206bc25d80770912112c3c88ad70ce2203c38786ab0f2a0cdc270852b0a15112e244853b0f22203c3ca44278f02065e1a68a5f1486041e0df8afc80270b740038319069207b416480130efa1eb43d4879f0326104405a80d70052041c2368d59136e1d5c309854513a6195c14a81970c06082412f82658cea158c4da4107832619ac67584268027001c18c8013020e065c1768bfb174a1c5c18c844b0f1e2ec41328a9c88970c641a4846d08c61514256419786921e0c3fd87f70326104405a80290382065c14a442794be332c68141078cd62da418c810705da2fec5d2817313a602645da41078f06353c3fd4013852e041c00941978412340c56b848d1289041e003831903da0b2414681971ab207042a2825f0e2e041c1d4c651090e19da0cbc7df032d0c6618c8315104626543c34107800e19541d481c10a8a101416e8481020e1cd4178848d0d5e193c33b4405871e20da083c54503820d2408380de875315140e080070692195423684631572037c2bb8107075e0bc424681830b9a22f433b4197800e0d240f687810fc61f6c54580b508da118c0cb829518722ac406f8285113e082438f8ad70ac619d2009c00706560d245b4862700250d26010876f069a1d82195c651090e33b433b4013800e004c0e0854506560ea427d84ff0c0a0e341fd834887530c941c483498f1e064c25f432b8a8a0704335800703da0b2432a80df1ab2041e146892b00ee041c32785630cea097e173830d16f1041e35188d10e86097c1778b8115ce161a06fc5450382195c27c8b77187202bc3c740138f021f8c52f81bb069a290c3358afc800f001c0098cfc805b00b45da40138026001c40e82dd01be1ee207dc0490656007206fc7ef038601544c0810d06b632c2009c013000e00fe63187ee8027004c16280070faa207443d880710b620bc3bd886901f6220401f80df10e630841a440df90f60b743dc82830fde216c417877b017615140e08ab913a62104057833d1a2e117406180df12de0a9403a82e705d60c345da821d03f6303416a8483020d00fe003887b002621a401f887308960d141a4c81d100e03ec42d882f0ef603ac2a281c113a602bc1a4830d03ea0a740e5892d14290d260e08891050616d413283a881f720744038a35038232f201fc00710f621a442d882f0ef6110407d4007800e00fc5d641058b462f3a01fc0071afe001c08288150e9a001c01f87e7009202ec0e18055130200741958cb9070904160038815007e0b743d887e7017600f40e18055003a0cc41cc8a49075d001e00981050fe2001c01f8427103619243b5880d01d61f04202834909120b8c6dd847308ca1024196881b19ee0bd4324848919ae2e24405858f0bc50d26202881306920b9c40d82e30f461f0c309883b0fb10d2640983eb103619241a4860d01710d26141881b10260fac2068348880b1f0440d86490ed62034075843b088e0b8c409880b067e1e8c2448dbb19ee31ec66b847308ca0bd42c7859b102e213420285e3081e183c30686250aa6146a2f1c76b1012203418e85430bc60d544688b0d09791016202803d16ad185631188e88bc7150c4a4458f8a6e0cd4210841b053a2dea213c1051362001a08bc89f0d8d04160828013022e001c0098105084e00fc42c83eb1066213405e803d0386015400e832d174a030c53b89470299109e21d811790b20b7c08b8870876f200c3fe8c890fe9044e00c8bbe820b0edc082800700260b74656892f02250ede0828007002610ec089c113022f1224176828312fe34bc5fd8717076e224460185f7032a0c442848247084e2aec2a48bca8227188c62487e4820b004c4d08007800e30a4003803f0026041440d82e3022d0416082885912160bb44198ba50186044a082cc45020a045e40d86490f46) (q (ReplayFast.packedGroup 6 0x1d422f895e83f7109c25781fb05be1de44168857110619bc05a87470dba0b742f1c67b0cee2c0c2f14747884e0b9c1768805051a0b743db890b061e29ac208857b004e016c49b892b112e09e41e580968e8702d418780f28e4f2624151466f85be109c3cc890b13c620ca249c5f7020a180c32882a30832124a080c5a305ce17fc337850d17fe0402388c27300e91bf63c0899b0fc91b760c78c9483f7109c25782df0fa61de441688571106099c16e86d7062607ec05a817f031e178c33dc64f0ca20eba2f1c6750cee169c58741fb8fa61de442b882d0a960b743db84270dae1e6405d8267062605e425786fd0c9e19441d780af052607d40fd80271296178c40281c902ae054c33d8871087e29b20e4c6c70332072435586dc875f18041d746fd884e1b5c133831310ae0b74257867515f6169c36389ee8daf1de442b882d05ba1b5c05a86f9965e2b5c37bc20916751b5e1768805051a0b9c3db8799034a1fb453580bb132e15ea363c01f1ae91a9e1768a388cd711e42c2865c81530c8c29f8c3709ee02a45bb442d82fe10b2313c595159518960bf8b58880313bc20045e391e633144b745ab862a0c6c27b458f912e052a2bdccd11691156e2ab8277189e01d229dcc35080113ce2248a1c895b15dc4ac4317862e0c6c285445d87ba2af2225c645137910b60c786c0884f19a41f98012878700bc2a781fa875f2c444eb416b847a226a009c013000e1e1440a881102d60ebc40d80b508de192449e84f508050ebe00388150f0a15ec40d432b8d922acc393891a82d7004c40a8811000e05ac40c832b03721e141d787bf078611c43d187d911c2164445843c3902a02d467583c2875f0704195435b848a14320b5c013065605ac40881c10b9a1a74173881506b611c43d18663075e184c16b8ccf0fb204ac1c8c59515bd0d6e0038785102a02d440683fd19d626ec1ed881307221e8c0c480f301f212fc4dc84bb018605741df880b090619c449d88b7102e091462b432b8026204400388150f0a02d452f847106b60a52172c471139905ae0098811065605ac2138819102a11c43d181b90caa1dac40480070f0a06fc3ec82e50b2208bc37b87f10d56031c4b74427800e1e1440a80b519d607041e1c3c303120e443d143c3880612fc07c807f163a0d3c1e180350d7a1c9a1c8c6550ed6202409881bf0df505ae00988151022001c3c2832b02d6173434e86550cca15dc147881508e211b40038785016a2ba4404880d0a7a0b9461b86f909de0fd461986ae82d702d4574876b101220341fe89bb07b6180440986770cea28e4241848d0b4e167c40b8355097e06445c3816b101603d4061893a8657004c40880070f0a0cac40a435b8caa1dac404834985ca082437b432b816a1dac4048a5f052a22943018285050e2514490848d09662554079426f99a22d1a132cc0d01ed092e10483e90c1508be495827d116507ce1c280551301065e2c68221045d05ae05a83fd080618041ef86750b4e2f8c0e0831f116d043e0b58cb682170c9420140df88da0ed425f40638cce16542c683850256141a009c0131852004c0038c7f05be02d443c882d0ef2215c0c989ab01f2037c147806305da0a840878cf480c7064c05a80f905be20b43bc885701be2ba44d5806305e20bbc085846d0382065a085c0b51486100c25f8afd069e01fc0dd88b680c70b7c05a8ae9032603e442b8779105a33d40f9806308da065a031c0b515d2064c521866b0c02018a06fc0b515d2064c07c89ab114a297c14a846d0c06042c06f802904122b5c1324229806a031468740ff8c120a14143838101af1a9435c803480c710b433a4013802621840038793016a209c425865505ba1ec43f38063136e035c0dc828f037e07043e680ff058e1ffc1768bfb174a071c0b9818f0e2a091c33a85f70c02193c594417381f22eec18940ff83821f340dc80b5104e212c495894300ee09e44c088b30aee16542c8838510ee114c095853d029630dc0bc83f5071e05cc07c40d78f6202d43b988271096229414a87ff0c0618244958b1300ee08243998ad708fe115433b4063800e1e4c05a8773104e33ac52f8a43137618041ef80630ffe2fec5d280cb12d606cc58340638fce0b743d88773104e212c0038793125601dc0df86ab0e762b5c33b8b030925004e003831906920b7400980630efa1eb43d4819308220d3405a80d701fe11b40cb82ed04962fea087c94b045103fe3d6834d018602d40c984110f5219ac52184bf097626ec20183db0c0201fc1a784831b4e1e9c45b893b18da10ca031c01305ba001c18c834901fe018c3c787c90fc6064c4db8613021e0b1c3fd82ed05062fec18981c704ba09bc05189e084df01544e8814f00e206ba087c6110c26210c32a8937124e236c03b8279009e0cac173810f070e0eac1378483037232dc4c08b4686570b5c16a812b0eaa070c4df410f8752043a137c38f0756101446e84890a86218c42f880f1069043e24087350d5e193c33b8675091a16ac362406380c60bb45fd8ba50e2e043c0c98411016a092e189894b114a08a611e81eb83661c52087cba501862fec0e382ed0e2e001c14b82c7021e0a0c3c0877f0f2235644db861103d606e40df874707c221b427783230c161e24327804104de08442418c9283d71dfc38b846308da229411480af07f2) (ReplayFast.packedGroup 6 0x94412f8a6b11162c7c33d807f0bfa1eca12fc7df0fd219ec298807e84a319140f282c080ff168c57785db00fe2c3a090c063016a2b7407583f306320bb416481210fee1be43de412181d60b9c14682d505ae04841288a850576030c3a141d1862a0c6c471415b80c62b7458580630c521b7438b8427095e027432a85e282af15cc27441058c6a2e544e54101887a0d0204ec5cd0c5207ea031c62900c501ce677836480c714f42e681d1084e018c0d2815b02020274257807304d6098c5fd815713c6071c3b2810502be035433b85f70fca17fc2cd85a30ba21fa429182b509ed04163ed876505061c5c4b88104833306cc452415783e21eea039c5cd03f6040421384af05ba056c0e887170caa0c4c0fc807300be169c0cc86750bb2176c36d86df0c9e19441c6872b0e3e11fc5b340738b9a040421384af05ba07ec039809d02ae056c0fc871712e2018c0d2825f0e421b1c2bb85db0cce166c307860d0eca2fec06181c70522278c3f4827f0a4a148c19987dd056a0d4a148c7cf058a1474292855f06ba311a0e8c53d02b6109c2e6810105ba02745fd8765050612bc0e8826b04c6071c3ce87a50ec61ea4082815f01aa19dc2fb87af0bfe166c2d185d10f6613dc29183230f4d07460ad84270b9a07ec08082dd013a1e745fd81c70f4a1ea4257831303f22b9418b84af02ae1ecc0fc87630f52097c39086c70aee176c2cd86670c1e1834292827f06660cf43d3832306a5018e04e877f02b6109c2e68101095e14f4141876517f6071c031826b04c607440af80d50cee17dc3c885ff0b36168c2e8879509ee148c191878883a314f43c3878b0ec2041603486c90d8a1b943a086d1020a179c0ee8003036606d406c884503a1018e0ad84270b9a07ec08082dd013a1df43c0877f17f6071c29e87870f1612bc1898ae502f207e40ab80630f2a183c3068291062f017c2d381990cea176436d865116a10a463c587610e421b1c2ed859b0a3a14942aa833306ae1e2212fc1f90e4217720adc42700e60b7412f409d85ba1734080815b0a9625c404e41f982a62bec30182a282b7173416e807302021da42a5809c82b3056c0ac89450545072619285810a7504162d18493147101ce21385cd03f604040fc82dd039214f438b829104d6098c0828073126e0af44948dbc857b36243d9407384ba0a3416187e90ece1f6c32281e5057a01cc06180e100861f941058b3f092206e42478d38820b1c5c32a84af0b460c5c0824291884e17340fd81f905ba0724080853d06261954257871702ae0a444948dbf051a0b0c3f487db0c8a079415e80730186038403b87e507ba2cfc2488ae5091e2ca40cc829315ee1b6a0abc7170b4628e42ed85d9062e17dc3278651071a020c0ab86b485230b0c3cf87190f6624dc17f807503ca27420e4c5cd0a7a07220fcc53d0b9a07ec16e877d084e1e1c3c58655095e040414881f904d6098c3c08937020a1e540f288b90c9e194447287870f1619541d748b98efa12bc33a86770b36174445c88e58146225c4e348b98ec2337c3c485230f22124458741058b46137451c81050bee193c32883af052613e46538581117117ee1ee85fa8d53150c3544073851a01ca297c6390a5d0c26320830890bb155442e4397872e1992195cb69065517ee2fd8b5c8dff1c5c37f40ff803e03fa05cc00f017116d631d85b491b725c44ab467b8c9219ea1aac3a706a922f658b8d60917717ec6e748b9804a2dca390c3a10e410416318810491630c6c5bb46f38c822ea2297c52f0de518ce3198d6e91570a34569485d8882276a41dc55510b920de00789ea89e706a4279445d8c6e1172410c02515751036223840c8ff318dc4e447ab8c8227d23b2c00f12dd1d1e14687f88e0f18fc6af46fd8c82347236cc6410e0d039631e80e48847164465d41e984a207a20fcc77d0caa1e04213878b0f0e1d84257831302f2271c051867b0cea2bec2d3890f0db1072616e8101052207e40e4809d107a1e7204ec1c1084602720e4c10105ba07e43dd87db013b099c1898717084e12bc0e08beb13de252c37e8295015e072457d85ff0ca213ec57b832301391bf6301828715f60722148c427095e1d843c5877d0efe099c18981790f02271c53180a313de0a544a586030cea2bec2d386d88203109c17682dd0202097e3c187a1034a07c43eb410184be0b740fd853d05ce109c257830d0f561c6441e828d05ce1eac161844b0caa1bf43f48ae507ba13740808aef0c160a445944719851a0b0c225899b0f3e1ecc3d78bd91b6a11243a3436f84f2262a12fc2dd05ce07ec146825f0efe1e743dd8cd10ec9097e173828d0a7a07e416b830d10420dbc03b830d051a0b9c0e089ef17d601fc0e385db0bba19c42bb86670c1a097c16080c301c2037408180fd167e01d46ea8da686df0c3458f82f105de2b5c36086e3061a2c7c14682f105de0bb41738427095e07045f581c7106e0dbc41d85770cce183412f82c101fa1c6241dcad51a6d0dbe0e38b1f0fb62bdc1b7883b0aee199c30682c1018603843f2848f167d20ee47889c0906f0a3416b87a50f3e2bdc5358453057e1654333860d058203740974821859204840e38bea8ecb29ac57980bb0e32366a0fcc01f00461d94133854b03f11f0e2ec85db071a0f023e0c0e300e91d1e024828d126e0b5c45d8c27025e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12a203cc30f0bca02d417380eb00f2369c3f280f30186043c3fe8641051a29ac3a08cd10bf1043e02a8825108e0ba445289d3123606e40df87cb0c26187c4c0871500de366c03b838500ea043c66e407981b6179405a83f301d623c418682dd16460d84208831915d20b9c49280f30186238c31f80eb00f21e843da879f11ca1b6437e8c4114d624dc2e487b303fa07fc34787070a62169425382bf0aee01d4029823680f30b9c492863f121e0dbc1408613051a0a543eb81b900aa366c03c436f81d60b9c07980c31246003c16a82d7025224fc11c8249048a251c110894d17d60dba4a6c2d504420b5c09488e50db21bf462081fd03fe01d42fc88b286df2b2c3de859500ea070c1b749478fae239462b87e8927f0b9c16b8b1711c625ec558893e9247200c3f588e518820a345a187198e320b5a3a0c28d11ca0aec37e8c4103fe351a1b0c8f116460b7418682e701b61794499863f016a0ba41758901114a104457481c1124a251c487894d0c260d843a088b70a7a248a1b0c3610fd5253617582e905ce24fc48449478f6a1d0445b83bf0a7a24ba49fc2d519a204a449f8741116e01dc60684830d1e095403a493f8fd61f445a18718924b18fc2e686910d161a2425185b7155a199248dc28305d20b9c48482d50252087403a80770e2a06fc14a48f185ce036c2f28933016a003c07587731096246c14b82dd0f621f9c494892b14d60a3403b8cd111c603cc1c2897b018623c4124824511ca21dc62b887492370b9c2f28933016a1ffc17482eb0e86031c16e87b10fce229448d81b90c26366c48781f292370b5416b821d025201d403b8a928e832f54015891a84770b5c09482d5043a01d4668842312c60f3411d45e58e820a343a0861f0c320b7c05a82e701d6201416382e90e860c3c42688a50822070441987d3004e06e40678871018601544818879124a1a7c13d82370bca0852492c82d10ae1a2c2418c0d037e1c52481c925093a1a3c21a842f087a13341a0814f0a2a14645f0474190660b7c3a080b501b6240a49ec2c90575240e320829710ae1de400782e701d60c3c4268a6b125615ec03b88e301e625ec0618249048a0aec47282c910fe070c5248c5711051d0641982df100a1d0c06782eb05d2215c3bc80b505ce036c49e88790326213416a82d70442087445281290af601d40dc81c100ee1f4c3648a490e82240c441493d85be201405a82e7109a0b5416b88a504420874094889700aa07042bd80750fa624ee1e5827912a124d61df84be925f176c25e859b13fd0bee187897b05f60efc4a98701097e15e455f49279322199a491c9ed12a5246e5488494923315c412a85c8922b1a4c331491387be0ff2487c4a30ed92416362873d12072ba407c849517aa22da480c84b11e7064c58b410b88da042a1d7c3cd04fa0eba478c051079a09f45088593047523a62098d2a91cb0a3412882c90db113b60b084ec91c705545984745908e1d12469c62d178d22e622f88d28ee3166c54047618c822a044a788d28e8b20943b888d08e6715c45d3421b8436316236fc7b90f621ed43d988d90f5d1ad657c864910ad163e45884fa8b0f1a5c33141bd88d222c427d81bd09ed10b6123842c846b015411a447f8cb6100a0fdc14d0292013c48340db85ba161c3148427095e01fc1f980eb03f6195405a831915ba1ad436f88530f6a1fac33d858f168604ac23f82e705da036c16b458f8f6a199c309871905b6087402a858e8e3304a4381c9691a8d1b7e07583f3063202d432a84af0c521a5c2f1879f0fbe1994331867b19b2184c5568cd102560b9c23f41fb8b0e18a421384af07e603ac0fd890b198602d416f883306322b7442b867b0dbe108c095847f05ce0bb4668828d10b111fe22980eb07e60c6405a8677187a290c5898b2908fe137c5f987328dbf09ec6a345d1851a33422c3c1ed0c52109c257807f07e603ac2e88655016a0c6456e86d70cca1a5c2a28d05173a273414a8657064a0824399874508fe0ddc2c346d78aee151459a45d18c52109c25782df10ae20b42a280b503821b5c5ce867b139a195c33a867707ea158c59442f18ba20bc43c782dd0f5a06940f887e28d6b1f4434b8ab50f75178e34b8ab488d311a45b842f18db6178c2e886df0e060b743b08719079e1ad43ce82f10f3d1d8634b88a90646150c3548721852630da381c69705ba1c0c38c86b5156a1e7a38cc697156a1f72381c1c10df322a435446df8ba201fc36d82dd0f6a278c3f546db8bc601fc2e887970d2e2ad43c046c78c26334456546b58d2e2452337ccd90cca16445568cd10f3d17f616e877c8bc718a433745d18c5219a400384270f1d15ce15082a303b2075c38a453b89122e3a271c4e30a150d4e06783528a67003c0094493838e29f21d7c5930be90e363818b9686bb006c4fb43539802272a18dc3e308390c5e22a83e308350bc62ab890285df02fc62642918b4614cc285425f806206fc687415b851a29ac090ccd10709009601280230a1d02762c284f680ff018c16e807f016a056a03fc62900c6109c16e809d01d617341f982e705da0bc417780b506322b7409081ed061a0c3c0798411018601fc3eb87f70f42222412f8281169a177466f8c6884bf01540e1898105aa0b5c668821d02522b2c44b80750b2a053c13c8d4480ff12bc32a85cd051a) (ReplayFast.packedGroup 6 0x7045f8853d1636099c14a82090e4a18945c087c2818b036c05487ef05ba1ee467e87d501ae24ac076819301b602a467e82dd0fde1f543dc80d7125603b41a6827900ee02d4417885b0ef60144189841101fe22cc2bb8591110a14f467082630cae031438340ff816a20bc0dc80ff052903b613c87b9009e21ec0d38cdd0386351c4c081fe81af02a406d87ef19fa02d4417885b0ef60144403828301da05fc0c78193062221ec2f180d7110903b607582c701b602a440380b500a205ca062c1bf045102a617d80a90c820a3418082d7018a04040768acc820303140c9817901520a3418082fb01d633440b589330fce29ac4958385009e165438c814f05a60f1c4c640c585f602a4146830105ae190402880c51b2a24dc535818702022c6c07682dd0f621e741a680c304a217243b040ed8d2603b20c3c28d06020b5c320869101db22e434540c581520c04146864105f603ac66880c5126e03b44a640c580a202a406280eb01b60bec0b58413060224cc58d82970fce1d9c3ef800f016a0c4c36e834d04c6030c48286fd02be071c25e85d3128d05ae146830105ae05b40fe40c581520a341808cd105f6190414b80eb018a080449180ed816a277a062c13104c21faa054c0db00a202a4062818702fe063c0c983110f4a1d8c3d487a101da02d460488f50506076406b86de818b02a4062816b05ba014418982630dba17e43d0416b8152365417d820102030b743da40c58152014406283130dba098c16e80ed8f4a1ea43d08765016a23d40f588a4818b0bec34980a900a2198c16e87a10f6a04043b240a985f60144054817f031e064c18880c50ffe209c4258773016a302414185d1114a1f9c43587cd0372243c0f98a4910ee035e5a680d6818b02a417d81930d26245433286110aee13b406280ed151a326c1c240ed8622064c0c7817f00a21f5c31789710a7a2c7c2d585d9079603b414f8727085903165a180c481af14f41e540c58fd62984308858f0fcd02a607582c705f6014406d8313164605ac2e68b1b0dba098c2f2866f0fe61fdc44480b5082203cc05486110d8e1ffc38380c502be2f5425e85d50cae06fc06b470796461afc48286b7134a00d2363c69309da2a3464d8aca815303cc48a8d9b0ffe02a406687fd121e199c2c68aca81532ba406f87f70fe62c8c35f86b70cce15dc05480348cdf0bec2fc8693122a2a343088c9b09da0e122fccb2300a20fcc0758901016a1d9447a88a50632032c06381b3114d179602887d70f7602d40b9416b9646014418985e5100620ac429816a8bcb0bec10085e482d71d9420888f50ba2032c4a5816a8bcb0bec3f58a610c22163c3eb85e51a2a1eea2f2c901016a07b45918051062603cc07c80cb1296226c11e88f48b1f1a4433284ed07010bee17d88328203030c06787af11b20402226c46d08c60fe42c743cb8bba18bc6708b1d08990bee07582df10ae20b41e58cc305920bec43c85d110b2304436c42fb81d60f2c1648cc305be213405a85e5051a0c0449b892b0db20b5c44b80c302da127417d8987107d17961e58cc305be20b442b88590ba30a0c0078051160a2d6a1e5c2df109a014407583cb10f2064c67a834d04ba030c2e88641051a0c0449b8a6b04a233441c28d4704762b4434f86888ba302d402880eb10b20b1c0b9c8f5114a071c0dc8172879721341e5828d060224dc535892b19a2225c1c2804f12750f2e426805101d6216416383cb113a23d40e389d0879703ac1638859109a0b7c02881c300aa01bc3b28c0911ea030c43881c70c7e240c4e8861f079513b624c8cb682031274080444d93820f0415089890e4510d60a6808702910f2e45a807484ab0c0c16a82550d1d0e065a18aad0b121faa1b7cba309f10d9e01c81c300390d8603a889d18c10406308860d02010d4e1e9898e820310d4080842e85f710f44af42d390722fc43e642bb8c760d4a03cc04706cd017e18082b880a3036c07582e705be017c443805108260f7416986130c1a01e440382dd0f721fbc15d8cd1128629ac4958995070232c418e8d7d10810b4e16e805f01b6014418782df110e0b9c3dc80b50cce03cc3f7858d0b2a033c65885d1100d0aee66882d705aa333c0b68cb1058216545d3407980a2033c3a1405181b60b7c02f882f10b60b9c075807905f6184c30680b505ae0b5418782dd082203cc3dc87ef004e030c668812904420874658807500a208ec48d869d100e225c1e582bb05820b4c04b42fb80be036c16f888705f621cc16e87b90fde26dc2c685950f1a32c217dc05f01b60b7c333888680f3017c06d82df110e0b9c17d80790c260b743dc87ef14d633445468cb085f7017c06d882f10b6201c03c86130e8602d416e87b912361fba0ffc595196101e606d805f05be198c443405f861e02d403c800f0bca0b9c16e841101e6235c01380c3019e0c7402f864108260fcc075828d11ca1bf40ff8343038e0bec0fe87b50f66269462b87a70b360d9c1b4868f0d12131422642fb8b9a0986348866e80bf02d400788d701d60fcc18c82dd061a0f7427688e901b6179417387f70f421f5c100880311120d8434987ff05f6017c124826101fe2d342ec43618cca198c64d85950d8d08063488ab483ff0aec1608201059107f64ea86d905921bf40f0828d0c8224a4668894d0e661a3c087c6890d26)) (q (ReplayFast.packedGroup 6 0x275453585e5129e2662153c879002e1e4c16e87b11b3601540868385130206e40e182a70f992006180884e8fa321b445847779a0a320c3e888011a0a2b0c3e888011a0a214c3bb81d30506003c1528a3502ba25f469a823f00fa353243fc645058121f61f586430c410b4e31182d290ef0cbc1ce487580422552435c48d15f612ea431c43908550f4e0588b5280f3155c1e980788a03154c32281e50a41055e28081568bcb140448c40138bca004a0f5c1eb0025061e0c3801289db1404276437d86fa004a108c211002521762808ad084a30944009444b8896004a427c50118811d1e3a3801290972ee4009483b9aa6004a41cca2f002520ae605801281cb0394009482991b2004a413c85d002509fe13f8012904b20ec009480f901e004a40bca45002520062808cf2875b0eb400945238a46004a3f4ca7900251f3e47e80128f67305c0094795983a004a3bacc0f00251d0654780128e4f281c00947259496004a38cc9fb00251c465028012836306c4009470791f2004a0f1c1e30025146628c8012867b0cf400945bd8b7a004a2e3c5c7002517062e080128b87170c00941e583ca004a28ac515002518f631e80128c87190c00945538aa6004a2aac55500251576280855c8c8b191400945518aa2004a2e4c5010b91149629280128a3f147c009451d8a3a004a290c5210025146e28d80128b7716ec00945138a26004a28bc517002513a628084e889cf139c00943438a020d0a2acc5010ab10d06280834080a3183402842658322099237bc60d0815177e0658ae0886700e42ef40138026205a0bec8b905b1004e21987e902fa004c4f1887482fb209c0be886288ff02d4191847f19c1152e2a288a90cad05f667f817c83ff13bc1fa860a802733fc009886302fb1c9c3d9872510fe188c3f486c715c6366c69e41198aee2b8a009c71110fa222c0be887f07e6004c08c417d88de15fc4fe893082331c4444588250232205c0ff817d0f2907fe057879511021c4443e84af109e20a43ba87cf0a96099c0e08c2113de2fac4008aeb089a072c0e78d110d721d2401985b3165905f639387b30e4a1fa4383814f18de070c0374119904a1e54440871110fa1c9c3d98725109e20a43ba8ae9023215dc57887e90dee1f3c33387090c26227438c4119904a1e54388888b0e4e1ecc39286570fd206e40e087070e1204643e7411b8d621f2c4684109877230b408d848908ea12f4084817d17c607fc2ed411986f60462392c7410e4a218c05d88278f2a209600b88168027003c257866900251f2e60d8aea8f8712dc2ed478d983626d23b9cbe303fe17623a1c44114351d063d9872785ba205a392c817018210ca2e8c6130c1a1742391c3eb0876102a125c00f04951c46257800f11da1fa42c88ae310c6109c10088808e0f01543f446bd8d7a1d4a32fc6910cbd193632684650cb905ee065817b01e51b7e2bb85e88a9719043e7887d0a96099c16e87b30dbe07d40e38301051a24a416089d519a2038448c8c508dbf07043e745878c46161a29fc57f0a7e13da062c84d04f603121aec089103508d606089c683e307c442641df8382151440d87d9046a1e1415588110182271c2a281c10556204406081790a8a07043ec8055029a05941ae84f90bfe077c32e435d825601542bb857f1032258c3a78237043a1cfc03a83cd1931077e0e085450556204461c876b101a2024202865b166613e44ac84ff0d4a1c14458831d0dc200bc1e18465081207dc07b823d102a10dc54f81de855702d452f865b0cad08d640d800f0a8a1f6405d81f102f206944a08c6f000e0c0c10e82d905aa04ac30c8235102211bc25d84830d161a3c2df869e846b187c309875906ba0c7419782ab046908460248555042108d639f82348567012421d82c301c20aca36dc6551099022632a808910991b5e00783ef085625cc25180068d8f04ac466466f8c1a27a22fcc5f91222188c3f786670b2a34f21c8c3910fb117e622184d187da30fa0f7c1ef09a117962dd8c768bc7120c60345d5805630122e9c0b119450e462c68390883f06e44708214856f033c31785450382274c05382a50396074c352870d0672107c30284f9056e13ea2e8c89d06c21a2c2d8c17105ad16ae299881c818b030406245978c9615f432e458f94021c92276c2d512321a22216c4e30cd210b2271c6db0f1d10b63c08c6318fd017e320805e87971674271437d8c7a323a1a6c53d19e10bee1be83830b310b4e21b8bbe84c30f7459f841b01a624b2114c41d0836035441041ff8ce617dc11f8bbc83fb1f8c09881930c46195431487df0fb6199c1c0845307da04ac65b848309760eac24087350d5e193c4b586770fae0b9c50c41f38646150c4d380af089a2f0a0f5c55313f5061e0f18d26828f05b40a3416782ce039a0bfc30f149905ce0af876482d706a400341018c5a0cd429b850e81ff05545d040ed871e13da06dc3a719aa16c206bc1c300aa01bc19783670eb2053c0388074818b070c02a8d47149232e42c583848153015400e8a470b2d023604687110419014630b840e802f036c054882f10b6014407580b505ba1ee43f780c503da0b242e88807051a24ac49b804f01ae064c5d8834d1636097406188850dae2a241178899002e07ea06bc05101b602a467e87ef018a2c1405a882f10b61dec43d85e3110a) (ReplayFast.packedGroup 6 0x1b2234bc0610d891a5603086c080d30184034469380c21afa31dc061153918e603089b4882b018435843c980c21c521d3c06112f50e9603088da8747018445b43a18792136214dc6070536143a1bac3d106c90dce3c080170fb10db619b83ca80c3203403082df10ad07f61e7842d067a0716196836282270fac089418d8792133a06bc33d10c5019e2698093099d018606b806080cb0f3c2fa406180c207144184061901a10541f9801705e220340c687c5082a005c3c5837500c2019c032836d06e60e8c3a2885b0882190c19e86d7074e0e843ef81fd1686214c003870887470e941d188d28c632d843b942618c7609822b9c6390ae5079e31881e6845318ec114417f82aa05fa0f9c1c503e51896180876083f305540fc45f9838a30822d5c0231419056631a8158857b0b7415e45878c6e2af2148c63105210bbe22382ee895f12bc34d41af895e06ba227c4af089d14ce257869c89af12bc34f43d9895e0f620d5c4af035512ae25784aa895312bc254412789ae049a26ac4d5024d134e2698126899f133c09344d989b2049a0d4c1a9024d067e0cf8126834306840934497892e049a21bc437024d13362668126887f10fc093443d887a049a224c449024d1306260812687ab0f5409344c7898e049a265c4cb024d0f461e88126879f0f3c093449f893e049a264c4c9024d1316262812689431284093449b8936049a24cc499024d127624e812687930f2409344f38d2a049a0d2c1a5024d069e0d381268987130c0934445888a049a256c697024d110e3498126885b110c093441590862034311818d0f8a0e9c1d081fd10a608ae33180078d221a5c00341fd84ce32d20c6c1c5106207f4093880d01ae001c1d383a104561054429853d0bae1f7c2bb8b17031a351c3d444158f2a1a4441c889c84570e9c1d0825d196a214c3ca830504ed07f606b81c5106215541d283a3001e08ac40681fd15f21fdc300864503ca106c423833d087a0b4c4b984e7104a0e12169c643067a1482115c1c5106217e442183a5074608ac46988468457071441885f91086203400b878b10b61a4c24e893309e622720e2c1c50a922d842bb822b082a210a115c3a3074223fa0e2c22b024e07143e2834501ae214c2a982d310b616ec34a88a110520cfc28f81e30eea01d2169c1c50f8a214c1158127074a0e8c00786b5101a07f43fb8af90e2e1804173841b108e266c3c580170b0e210a115c4af045619a4003422b8a8608ac18e83a307420d42115c22b10860e9c1d0854305a6214c2eb8577082b15fc571885685a70e9406b81c50f8a154c42d822b10860d141d1800f101a23cc3c582d3108e0cfc20d871907b6183c20a422b87460e842a188fe838b0e8c1d0854f078e1e2c1a881c50646210a0e2c00f063a10b409381c5045510b600783a507460b4c423841b07b610b442b8623082b0e941d084b9162e04e420a840e885b0e8c1d2800f05a6211c20d8605074212e40e0865b09f10b4e1d283a108760b4c42b84b908ee102420ac0bd0f510b4e21d8623177d071631183a5074611141698847038a101a1e3c54f16d5035e26e80d68457215c16f880c81af003c29580d683fb0bb438b40d787460e9c28540718b1a20ea01fcae31b36214201cc8211405001e0038039103626c42d5403b91c63172003c0071aca001c2998cc71065001e01c803f001e001c20a8887002e219c3f68055018232e401d861303fa2d2411a80d7065e01c43e981af038215140458093003a21dc11585770b260b545f7898511060b9c68641fd807200fc20a801710ce003c00387ed024e064c0fe403b824e003c0c987ed002e219c060805519722c5c591803b070a07f611080c100aa08d40a68129035e024454a82330386006c2c587d30eb2220c53482e7163500ee00b886701820154093832f046a103c3ac89f300e206bc1ed83eb068a01dc1e3803b10e221dc00e84890aee164c0dc841b083a220c4ac8339019a2f2201fc415002e07f401f886883fb14cc31189b7024e1054299801703fa173434e88e6882b003c003842d0f3500e616f8038818b10543054039801e001c256865503be16ac3df87d9018a030402a81c300de08d40a681290d9606bc01c80a8895b1954419427181021bc43128270824f049c40a435386a612b441c48618c860cf45e94435886a241c0a444ed851a0c0432084ec8b1f155c629412785be049a1e0c389064e163c1e0484f851a017a3ffc1c70a411f9e2dd86868f9b098c17483128f63154c28f47ab88721c1a093c1271029061607c80f5030a1c523c9c0a312e9145e3038c2a85670acc1a08c2e824f049c43c87e705ba2b8c3d8858d0b2a145a3a6c31d17dd145e060874c844f18f4310894f05ae0b5428b85c7025a089c219807482af27540ab87aa824f21e4093866510c2205400b879305ba1ec43f380bb0f9917ae2dd85530bd51f3643c858d0b2a1d3636383848e1315442dd85eb8d1217ac44e4427838e1492093c12710290a9e161844a824f2184153812710f2003c213887b002e1e4c16e87b10fce366c3f3810d070a354441d4127801e109c43d8017024e1e4a108c2c303ca0842153c861001e109c43d80170f260a9c093c6130fce1d3405d870903f6227409342a790f221840078427164221ec34887e710f2003c213887b054e1ffc320828d0602))) (q (q (ReplayFast.packedGroup 6 0xb4176881a84cb120438c84ba83df0a5c141862f16ca04242a3802d05e60bd424481ef18f60b8c2cd839306721e3c0678265053220dc20e842100d20a9418d81c70c0a0f8c19985090dca1d440f684730a3e07745f181b30a090ce60f7810909120dfc1c78338872700b41768785075618bc24481ef18f6166c0168413019e0a6441b841d08420d1419a81c707b60ccc2278392875707bc171862f052e0a0c5b281090a8e00b405188a50766033c1d581b3106d0ece060877c8757122420e83e504ca1a9435f41ef852e0a0c3178b65021200b417982f50912104c3cc80cf0e62099441b841d0842219c03481c707b6180419986e51712166c14c8509068a113c1c980a3114a07bc07a43938816245c3068524855f077c3d142998912033c132842109120a6417982f51042105c2818509055d0e3e4698a29068e12e21bfc73108de1e62152c62f091200b414c841319ca0bd43e4878f019e099420e82a507ca1bc218dc02d05e60bd417684890c5e259425d84810972158c38c83b3019e0c6c35a434b8c5e12240168299082e14ac157829d0a12108219cc649005a0bcc17a84890c5e0f7423782990c6636bc46984811041042601682ed021219a40af8819156a1f62156c48107ba0fec529822883170524008814a821318bc0c586790a7600b417982f505da19a42e68109055a0efc2ee85770a6619920c5c02d05da062c31784890826339429d86690c5e36c42a181bf04c220440ccc6230331062e33c853b005a0bcc17a82ed0912104c3178ce51b62062c5c485ff0c021944327841b069612042a183390e1a0e3c34f434b90421d141a583aa831714ec317802d05ea0bcc1bf853d03150d562998662831712246d8841319ca19542d7874b0e921d4c387872b0d360d542a1848106722f1c20d8a03031618141c7c393071e13f21aac7530d361d2c387835507762f5a240c81509750dfe016862f091236c433c82f305ea0bb424084bb0972020c1bf8718890300b417682f30c5e12242cf866d0532159430583dd0a760dc4240837f86fe2292240c65518461cda084c4891b62104c6728109104208a45018baf08eb167c5f18aa707570eac25c84750e3104262448db108263394084871917a9062e25c84bd0316120233cc02d05ea1224209862f019e339414c841d04ca0a941f286f10912033c3178421066600b414c82a5038e14ec20e86011712166c28f852705e60bd46d8826500d21d44372882107c618142098ce503ba06cc2828bd50cf203c445245058a4e35c42d742998c120a6420e42af855e0a9220bc4890c0a141420d42af882e0aba29dc53b07ba00b4244862f167e18cc14c829d0a0a14ac15745058bfe14145c4453b805a0bb429d8623102114ee334819982be198a02ec049088e047a016c53b0912104c317897119ca223c49085f7128a035406986010ca2193c2cd82a10836071c12383330a12147c1aa85270972017434982290e8a1adc1c78359005a00c202ec4890c5e24843288971082633942fb864f111e03544a282a1048e180420d850906aa12e425e81c70b360ccc28f852701a633dc02e8c0d03160d641c786af0c721cd424083f903321aaa40ac0830971017602e84890826339449085f7055a1804328864f08360d5419c84b90e1a1c3c34f874b072617742d74679877230c45f1838f06b10ab624482ac80f703cc03d80f48b9f0c943b0445d834a112426c4351800e2ad43f7415f800e14ca06dc33509ba0c8c22e8a150ff2142c296867906a2057c12389490b9e036a3a1c74301c205ac47743958a860c8c27b8cdf16fe181427080ad07f6227c235847b0d390dae2a981e50f650da61b5839506d1203627f83c10bb91fde29b8bb28e5f120c1d884ce8d47069c03a41e78912079a31dc33f0a35141e4b185f0861715fc32e85ff0a810b2e0958cd103f71f8c35187fb1852207c3c782cb03f6141c05187fb0f1e0b2c16d821d05ce208c0bc8907061601dc100876510ca0c4c4528263037e0f22165c2e71046184c16586631b36001c02a88650eca23d436e863b0f92070c4c0822d168e050c66e46a385ce0bfc146830105fa329403a804f10d20b7c61487f70c221a8c5a385950cca052c0038533034d1a8e31481311046114c66e8cb702f2069c24186770bee12ec1d5856709021a8c39747f7809e198c6cd8007070a14cc0d38cdc8fcf110c33140658aae01923efc63f093a1a2a023c047041d16c62d8868e8fa308743aa80750126022c64c801d073208da365c14319521b2a3e2c12b086907f62a881fc8f53001c47347938c7a1f9a06bc64307d6035a3c6c327140218e2313c58d0c4d066e18e879280f701ec0cd478b800e14cc0d2406180c21e32138c06104e1061603081848eeb01843e8410980c2042208dc06102351dce0308af082ff01840bf444d80c211320dec06103791d8603088a28ae701842b9402d80c200b233dc0610cf51d160308bbc8e5b018445845b580c216d238fc06112f11c660308a4c8bf701842fd471780c22d32376c0610dd91b0e03086c28e2b0184640470980c22afa378c06117691b260308b9285f3018417c46c580c229fa0cdc06103351b060308b5a8d7f018459b46b580c2234223ec06108f91ac60308af686f301841bc46a380c21a8a357c0610d5d1a7e030872c8d3b018438f469b80c2) (ReplayFast.packedGroup 6 0x1f6c02e87d715c60b743cf82830ada15dc29e8623199e0b9c3b288f5038e1344194847507d613743f284f71396035418e8781074a2fe44a9844489a30b9c47386230c2e19fc0af8b9700ba1f5c22284370f0230243f244b7802e0bc2156c7e7034a1994306838109320dd42f086868133179c25b84b5055a0ff404c80d888df1f740f68a8b00ba1f5c45280a305061f6c3b389930fc60adc3f284391899114659986fa889f175c12086ec884f165c32e85850d3907be39686c282731b8c20a4109827604e407941058212188c3318667000e1fac2cc839903de110c20e87ef020a1f920f7c39902121e0402e87d70aee150c1a287db0ece0ee42eb85dd0b3609040f783eb1412028c4e988a50bbe06fc20d8b5f0dd9106e0c98953053f0f2407941ef8f0201743eb87e5089e07bc604866f080e1fbc173861b0c3e16c4281410580ba1f5c3c080cf0c5e1f6c3b381ef095a1f643f5859905da1b741c3888f020a0a7c2478491048e1bfa1edc0cf180d042642681090fde188c20d87eb0a9211443f280eb00ba1f5c31787db0ece198c33384430aee0ee43ec889112a6284c2eb8b3904c6105434a80690d761d442378427063a103c4c4803107b62f6c2d984938ace24e2213c4f716fe13742d9410988361fac2a4834508a20cfc3f2805d0fae042422289c50fb20bb4213846f817a3652213c62300ba1f5c48b84090c2a102c333831d0732185c2bb84f71966344c2b58426883711443f2805d0fae173442686230ac61fbc0848445095a134420d4451909a10ec228444b8cb2182a04ec09d03790a2e1458d3084ab176412a85d683ff07fc61b4417851629c21e0c4f51149047e35f86c0823b153c593404587ba11240368045023a22b408f4355885a10dc2af863a84ab021437641038896124c15c40fd87da26742618b9680bb01743ec854507822ce45f581c7121621541aa8781051a3654494834f0fc60bc43f7864100be1bf44ea84170186038407e81030fca2cfc2418a8104aa15c403a897719650d3e2a28ae30aee2fbc2ee831d069e312c3ee43c18fd60f041aa87d907e60b74178879f0fde1fac146884d082e001c20d43c187821f8a1aac7d9002e1f8c1aa87eb07831ea442643558fb2005c3f1805d03da03ac1648545051a070459c8aaf121621545f586230052071c02f8ae306aa15dc406405d80ba2132073c1c714f6079202ec05d0f021f6407387dd0a860dcc3f1828d0f76188c6ca8ae311ce15dc00387eb07821fbc299891f08de13742d18bd909ee0d1c2eb446f8c8a079423a85990732107413f861b0182282220ec437177d0f063f3819317aa0ee424187710bad039e02e83730fc60a343ec86db0fda188c6ca8ae312520f043f78301082e27546678cb3174e2b6c07386fc87831b6c3f6805d06e61f8c3ec87811b2a239c00387eb0f76188c571853d068a15dc20e86dd051a19a4299891f085a11bc26e85a309ee0f042eb446f8c4619140f2855508de2e5a20ec57712520a34173830d19a2333c16a85d919662e9c56d80e704a21bf42d187ee85231f8c311829115c6239c2bb80070fd614f42ec85a704921fbc18981930fcd0a463f1862304c608ac3f5410f8bca0b5202ec2910fba1eec159841305860a343ec884d1b2a24a402e864113aa0c0402f84170e66043c540405d8fb2365442680eb0fde0bc405e88e70f160172148c7bb05660b0c075828d0fb221346ca841d09ba1fe419a81c700be1fbc178829111ce159600387ea883b0b0c075828d0c8a0794646805f18de1fbc1788339017a2b8c23a87c508390d562e683548ac729843f541df864a077a1f4c09f019e0fa22adc01b18e9139e27385748a8f09ec2c74375893213520d4c33f0a49047603a8cef03520dd408e833318f114ee0dc85e8873f1b9c34e407980f2006c2ad42b38a7605ae2a3864701c20b0c007828d13361b64646839f05fe0b9c40e81e500ea0acc021816b10221d0c08a83411016028c45d89dc8a8f0b7432382c301c20e7c0f282b313360bfc646807500861b64007816b022a02ec3d683e50f7114ee40987e5107a369a284c301051a0b5416b88b90a110c1e13983068a13179454045058586079a281c6210d1e0fb4254447589ce15ac43e827e88df186c28e437f88de0dfc432434b85be220c237886505ba1ed41a5880311ce2b8c1468381082e14ca0d0c1a9034201d2237c0170f2e0f9444282dd0f6a1fac1a5880312560c041468a6b0346105c5a080bb15311076493838488370e043324417860233421f2c01707e60bc21d5c43f0fbe019c44e43938352049e1e8812686ff1fac16e82df0f6a0dfc441434b86960b7c441434b8fd60b743da837f10ca005c3cb82f1110a02ec086805506960e146cd8a990c26068c637889d19510dfe571838101821b1a1a5c0711302070c3bb416982d201d219cc62305e10a9621683cf09b10a66031877d019e2e943d141df98461a72031c83301d6018c3d187b5000e239c1784063805a018c3d684450c461e7c1f88b9680c703ac03187a2805b00b417682f505e618bc14181090a8e0a5c5b281ef01d60a6424482e304ca11cc232833902f212f41528c7b0b360b9c3d1881903be213463787bf04f608741a58724867304240f7829905c600b417681f10f450c6e1f280d308390a9624483bf08ea1d145c442998212)) (q (ReplayFast.packedGroup 6 0x11642c3439b866a161c21083e3019a1ad21cbc437117d0dde1bb84be8727121c5db437d990e0eec1bbc45509790dce0c181950d290d6e34d8a668623118c1fd42fb87f60f841ef876085a709241ad41db848a076a15ac63d0bd50a860cf86a28523304c018400980121f62145c717044b02d467041ef8e760624141862f111a08945ea846703de1252144c293014e0dbc27c84730e5909a6242826084532fac145826902b9032e0c082f5019508960c489b883d70fac43041d388be06b60b884a882c7173447085570bd9047e352811e82b30fac32180b8820b0fac21b840a8013002448540e58726227202ec5310b49002608282d302c615dc0ac807f002e14f44a980090a5a284c19183b904ce098c5bf83590bae16cc35e8030801300241c382d302c615dc0ac853d12a601743eb81050c5e1f6c3b380e506ee137c0d685d903a6159c2d08417023506b608281590a7a058c2bb80e515d61f74169895300ba1f5c1b9862f0fb61d9c13382630f760a0c0df81eb0d4a0c3415180d301a20df434d81ad079507ae0ac82670f76098c07287dd02c600241cc82d30aee14f44a9810506e601743eb862f0ece1c3434a88910fca0cdc1e5882681cb1f740b1800907320e1c169857702b214f44a9810500ba1f5c1b9862f0fb61d9c072826704c61eec141831103d61a5444882eb059a1f9415082a30e12209c06881d7113d07ae141869f117a0f7c574846308b202bc688860b036a0572072c009070e0b4c0b1857702b214f44a9810500fe01743eb862f0fb61d9c2ec828303a607ac34a869b01ca1c4c3a9846f0b6507ae174822483a7060c175831281cb091c141869f15d2118c1668d110d360a42004c1590b9a058c17d810505a601743eb857700fe1fbc3ed8767196615842b5856d0012074c3f280e5038e07ac3ee87e90aaa2fb43dd41eb8a7a254c3178ce114260a2c131815c83a714f44a9889103a6284c191826314521a6c38441d38a7a012c51481eb09ed012e1ee853d12a618bc192804b0f9a0ba413185d90bba091c25a82a105120982025cbf7045100262b082d302c615dc0ac853d12a6041402e87d70c5e1f6c3b3852d069e256426e81b909ee0c7419280090fca22445fb84150636306a004c7dd00ba1f5c0ac834f05a6058c2bb89530c5e1f6c3b384130012143c19b870d0e26262434d82eb05410026082815900fe1fbc31f81630ad615bc169805d0fae17341b981d30f76012416e879f01760074025889d07b20b6434781410011039629e80e506660cf43ee82b5193d0b4e02e87d7020a058c0ac807f0fde173431787db08860bec1698cb30ad615b452d82e7113a0a0c47a876500ee071c3f3860d0d0e120c24e87e5178e035419983a50a490b4e0b1810502b201fc3f784430aee0dcc1cb839b05ba1e7c0d2845d029e1f740518ce082c704140ac807f0fde058c221866482c701743eb828302c6056408283730c5e1f6c3b386670c1a184429e82d31122060c17582cd0fca037c47a876508c6110406180d10e0e10c40eb833307961d82169c159020a01fc3f7805d0fae18bc16e86670c1a14f4135828302c60d143ed876705a60d3c34a869b0daa1c4c23781d70d4a0e0405783e108c61c2409283cb0142034c19b446f89ba20dc2878c57066e1674069815c85a70564082807f0fde01743eb86670c1a14f41358163068a0dcc00b87db0ece0b4c41b88f505d21a4c20a86b7006634d43dd837d0f9605721bec05d0fae21b4069831d104e1f92169c159020a01fc3f7805d0fae199c306853d04d6183c0b18373038e0b4c057886d13a622943dd81b909ea01241be8555041e166c5b6426b80ee09ac0ca83bf113a24ba169c10505a6118c236805d0fae199c0ac853d0c1e058c03f87ef0fb61d9c237811b0b361f3413187c285a7071c02e87d7020a0b7433386110c26183c332879f02c6056403f87ef06e61f6c15882ad0de211bc3dd85c10b8e1a04341855518de32dc16b82d3196604a43f280751376028c4bb446f80ba1f5c3ed81c70de20df43dd438185621a921a7c89303b20ba468942cd9706086e17582a282bb0a0c41b88f502ba1a5420a86e90d4a306c10d42ad832a24d20b1c1630fb90a463a981d70b65058e08281590a9201fc3f787670646058c27b860507f6199422181eb88da118c3ba416382b216042bc8105064601fc3f787db0ece21b4332844303e606fc44f87610e122dc20acc10506e6005c1f987db0ece1fac17887ef0d2205643ee82b50a860b74436879f055a17e40f987bb037e1a9435c87e1066622a427b852d09b607aa0acc7eb020a0fcc00b82f10fde1a441b98159055a36520acc7eb020a0fcc00b82f10fde1a44332805d0fae0a0c08282dd0f3e1fac1f9801705e21fbc34887db0b120e04487812b0cc61f9430985d11122242416d8077074a2e9c38841058fc6239c08285648197032c0ac848d02c504162e687e311ce188c02e87d70a7a2b8c2bb82cd0b3204141cc87dd05060b743cf8adb18961f943c089cb019e11bc14882ed05d61fbc187844301ee254c1d142cd9b2a0b343dd826715c615bc2bb805d0fae14f423a82e70626274c4f7834f01e21e0223ac2d517de030418e8758859b2b8c2b588e70b9a188c16e879f08ea186430f8b9701821d6419680150fba053c0a68179099a0b34660853288eb) (ReplayFast.packedGroup 6 0xa0c19c87b90c561e943b183af0f4e01744528aeb11ba0fe4057815d03ae344434a821b059a1ebc22181a1087e1274093405d89ba14ac3d18893050618ac3d28763052606fc242832509ea117430583fd08ae13b402e8765074a035406886a50ec21c341b643a58c561e943b1841516ea0e94387836c80bb0c34175805d138113b6449850d11ea167417586b4890b13742958c3707fe16042fd43af89ba14ac4498345194e14b41918559037215e4436820f038e0572184c96702d70dd43db407992ce1edc29587a3002e0ce43dc86130efa0a6c315876302d60b0c159859506120d0c06d806b0a1201e43d3429b92ce1edc14d8375800e196214dc29b0f421e8c00b877d12ce1edc14687b500fe1ee432084ed0602200422180e103550a6e3ce8a350a5e166c3d1853912ce1edc3d2876305ce0bb418682e905d60c3c3dc83750f6a0f5c221829b075e19fc306892e8537259c3db87a305da1ee4297859b05ce0f5c22183750f6a0c3c00b877d08c6121425d89b90f5e120c3d38441053519fe4f6805c890b121459243d7923a1a221bac6910d12183433f406584f60192022cc27008a01d214dc52f0b3614e4315829b05ce0bb452887b8863f1a8435b845306ea1d841d883d7063e0d6403b80308dbb02042ee45af851a1e82268c591057d0e4e14a8b9b17dd0186007886b00c20ea424383930492134424080690d4a1c7c3a8815d03ae16ba030c6390412003c435869f09a2018452f875c8b3301bc2cc46db8c260b5a052c0c9014a03ca36cc9f106a2221a2f5c5e90241086e06a821a846317ac2b6822104611b4e3cc801710cd1b2e438864910e51b1e196842d080d02b61f080ad07f91b063f887fb002e1e0a35ec1910d7d1aee57584ff134e13ec2c0844d09c20bea126c253049a08b223ac3910cc9002623a8008860f0c1c00445478a8e0022351c6cb0011189e31380088a0f141c00446938fa20022340c9c7001119fe475800880e301c40044227844e002201fc03f001119e64b48008886710cc004466f94d200221d6c3ad001119b64158008846b08d4004466b937e002232fc6c7001108ee11d8008815302a4004436786ce0022037c06f00110236046800884030804004465d994a002232ccab5001118ee6a380088c6b366c0044197832e0022086c10d00110fc61f880088017002c004442388460022319cc9b0011180668380088bff326400445fd8eaa00222f6c73f001117ae4b180088bd329ac00445e1928600222d8c9810011165649b80088b2724ac004404f809e0022026c04d0011087e10f800884eb09d4004427384e60022110c221001116362c6800880ab0154004423184620022119c2330011016e02d800880b30164004405380a600222c8c595001108de11b80088b172264004456d8b16002229bc5930011070e0e1800884f309e4004427b84f6002214dc8af1a92030c552829a89c7009c20844ad8876044a22dc59b04b7096c10ec21d00111096123824911e905ce0b08172845b08b40044133867a15544b041238fe20acc3df409b890e1944314845b10d6134457484bb0daa04cc04d81228767193c38d438d871a00221d7c59d154d0d863be80cf0f5d0d4e1ef85e70da61a7213eca23097909de40d82e3055d06b66d987ae83570b5c16a85e502eb253c0d6868e82b713742d1863517b2224c1c983370e261c3c37a87730bae17641df826c80bf138c3c2401380261e12023ca8d001100ce35c80330d2a34ec4f7401380261e5c00484e30f360c0416e877d1252056c2ca87030a7a138c3cd877f0592298c13389ad109d004e271879b0d22138c3cd83010d12166c3458013051a003c0d5852b09ba1e2428681c70dfa017c0ba82c904ee0d842ab83530372011a00cc27d08861e6c00c8784868f034c05042c1892e134a13ec7850cc61844271879b05ba1df40048c9b0cca16541c28499196d08be311896c8407160c256866483570c040d587990bc216c43c280090b22190434586890906166c1af83350f221bcc13e82030ada1df4464878e84072b8c02782370f1e06e465341ab860217842d883470aee00242f0800f0c8216c429b834509ba0a3463b868b0b3616fc2db850d06be071c19a82b905821e4407187c10946258c1c283cd075e014c2ae8203040a025c11781aa868f003c320853709ba14b427b878f063a0a3463b868b0b36120c286835f038e0cd41a382c10f2212e42128477076610222f0c6410b620c0434487df0b361e442e8c33506bd16c632080128b4f28c400445a589e612743c945a1864a285c33544e398fa1e6400c84e30b1f19a40cc4019921a138c00483390cce16346cd838511ce138c1f683390b1e00644b6458f8986163a2ccc95100e9163e271899d0bf9160e2c880088adf00243338d9b0aee16341c284f7063a25b2120c5dd0482175a1afc62b06bd0eae24e83aa8adb188c32f456786fe20620f5c43903d515963c8801710bd158e2a48a1285ef1a7438082f68a9f1194674864c895311cc2c1433b87721a7c35a870d06760d5c03e84a88a07227434744d199ae120434a44b5810203da254c57f1425123632485d70e5e19ca23ac9630e9d11be18182d481cb0394345446786061a242cd852f0b8d0cae2408cd70655117626e8323064a17ea1fdc555008d020e0158357010603da1ddc3e30c16)))) (q (q (q (ReplayFast.packedGroup 6 0x188c5f287c680c71e8c008852b000e1eb43d280a312ce1edc311822b07e2198c3da80590fce055c3d088a5037e199c2bb80d480b31ed400387ad0c46004426e852b0f7214cc2b78bd9086e10b40d64043862e11f41c58d1e8023001c3d680430022001c3d689670f6e1ea41f887b50a7a145c14a80a30cce1b7c207401180221e8c00387ad05be1edc3d4853d0f69004600387ad0022010e3118832802320cc00885af00b21e740df80110c3e0a0430e87a3000e1eb414980430f720a643d7866302be10dc5cb40438ec61e9411587b50086003c00387ad00e21f9c3338635172e15dc15f895308a601f43be84ad088e1ebc3d3821b04be0ee40e385d70b3609fa008c0430f46001c3d687a500221e84419829300c60fc43da884b065206fc26d86670cc618d42bb82bf09ee0c744ba840700f2110c06ac07d017e1df203ec1930f9a106a03cc7a3000e1eb43dc815f174a111420e8360802300443da8063845620ca008c0590f3a07940dc80430f46001c3d685cd10660af41f8859510960ca426d86670cc618d42bb82bf09ee0c744ba840700c6172c0af8437085a130c26684cb159e0cfc541851f025a0044103859880c70c044a78513044d010e322804280b307b43ab404380b21e8201cc3eb0f55001e0038832806702d459a865b1399001e3d180070f420a3402186450f4a1d8c00b877d07ca1ee418087950f6a0a9c3ab879d0a7a099c5f58595038e0b5c37e80c301c203743d78075117204bc3128b3f00ee1a2c229859b08861ac42a6848b0065001e1f980390f7212dc03180070a8a19543d2876313a602d405780d505e60bd403e8079106d01f60e0829d01b234d40fa86d100fa1a5a06ac8f500f3072c37d403980c61ebc021805900721ed400385450f4a1d8c34887cf0b4a0b9c44e807713a6070447a8765015e11345c186f080c7010c02c80390f6a001c3d282990f721a443e7879305ce22742418077167e035414185b480b318f432187b905321eba01cc00713a602d43be854503822bac057862f00861e943b180590f5e018c3dc803901b6211437c87a704c201e4224848301c9036e0e0828309c2072c47a81b7048608a203cc2690ec100e600389d3015e070414185450c5e1e943b18039089a1e8c13382ad059a1bc45f54059800e07040f6829700861d8c06d803903e601643d3861b0c3e18441f7833d027a07a4292857100f1036e00389d3016a1df40e0804313f2016406d86f90f4d036e21f89f9050618bc19e87070856030c45c82a305ce23ea02cc9d3016a1df405781c10506151431780430ec607cc22687a7067a1104383842b0186120c41b82a3097612040e7817e8073110c3d1807f0f71001e3d1879d00860fcc25b87b90072001c2c182b480731e8c02183f3096e1ee4038863d050618bc3d287630f6a14f406d87af0436049c0d5844304d601640e388f504be0ba401c40598f3a1e8c1f984b70f72061c02c8171113901663d1804307e612dc3dc80710f6a036c0c382bf053606ac221863d05ae05d43d180170f3a1df402183f3096e1ee40388187057e1ed429e8283024e1e9c2aa80db0f5e0f742cd80490386016407d820f0146097414a8b1907fd0a6e3098634830f1e8c3da853d07e612dc3dc80430c7a06ac221826b0f3a18bc14181270f4e155403880db0f5e086c3d2876308a6097c0e3829b0666234c24181870d1e171c18482d70c3e1182184c12d0cf210cc03a429b8c7a148428f8683044d097e47a883705d2034c08d837102b9089e307861b0c3a089c33341ab8f46005c3be879d024e1e9c02480430aaa0fcc25b87b900e21ed406d87af0a7a18f402382bf0356097c345845f11f5097e31e82e7113a23d413c81c7041e14840dc84db0c1e230427c41ab808618f419988d309061a1c3458519030f227413c843282fb098c5e887cc824f010c1f984b70f7201c43da80db0f5e14f431e80170f3a1df43d28763068a269419180af024e110c33186650df2183c2bb8591037e061c5bf82bf03420c7a06dc04307e612dc3dc863d002e1e743be87a50ec6036c3d3832310da049c22183aa824f0c8c29e801704d60ee40f9825f06b1036e2aa804908820cf436b8369057d017618e882680871e8c4b387b7008608ac3da807f0f72049c03b80db06021e8433385770a5a017206dc9670f6e010c33387a312ce1edc14d804304561ed403f87b9024e01b41b681ab061219043d0817d0f5e01dc298862b0ec615dc06d805c86db198442e83d68357259c3db87a30536010c11587b500fe1ee4093817d0f5e0f74241858700ee110c33e81ab0cce0a342bb805d0f4105f6036863f0612128c0b8c279038601340cb84d1046d049e0be81710f46259c3db804304561ed403f87b9113a01d418486190ebe0b54096812686131a3c42e866682fb05c43d180170efa259c3db829b008608ac3da807f0f72227429887a50ec609cc2ca821d0f420b5430c868b088600f4333826b075e15dc02ec05d12b105c63d189670f6e010c11587b500fe1ee444e817100ea08740be41718f46259c3db804304561ed403f87b9094a05c416c8127844201e631a82be80871e8c00b89670f6e184c30683390f720c24021889d05aa0b5c10e85e500ea05c4281404385361e8c00b877d12ce1edc13c804300da01dc03c87a109ba14ac18487b51126) (ReplayFast.packedGroup 6 0x19a40af86630c26219c072866902be0bc4023819300521f241658103062609741c281c3032d040e07288670052040c334815f0596198c1d887c905ce0bb416b82d50ff604a42fe85e10cf2164444a866a8207059c08188670cd2057c072818b90ce00a43e481c304ba081c3358b47025607ec16c821d0542062a103c58d0442199c309816e82cf081c43386590ace14f401487c90cd2198c332860f0c2618342bb858d123e16442eb8b470b46059c0f2827f092e1db4072420785e2219c0c982dd097a001c24184890c66199442f85910eda2d1a081c0290f92219c08182f10a8614f429588350ace080c0c98313097a0bb424487fb10be203c11541038206219c1788193062612f433885db040b0dd42b3410380521f2443382030ace17742ed85770b36168c333860f0c2618340b7821d04360b9c17687fb02060794128827f0a3a1f041028207009a08da10dc8670cce184c01487c905ba0c4c0038179059617f402d814b0252074a0b7c2d505b605bc16e867903eb18ec00340f18442139a014c66905e203ac0f688670592070410d86130c1a00a40af80f104ce19642b340f18a8a07d45d881c7043d00a62a28c3903821dbc101837f04ce2abc4f78beb0052071c4068581043e0c4c07882950c0e0a1438284fa843f0b9c17682b90ff5086e334854503820bc4433822b06fe099c55789ef0cc600a40af89ed101907e61f789f483ef13cc01f40d788720fac2a880d7067a1c1c24180c3097a03dc1d88a2a803f007c01181f683df005c3bc882d0fa62014438854503820a0c15b89cb005e095a0f4c49d007d074e33c863a8137118c04d41cf99a2001a0e5c14f000d06ee3248b88835b087c2ba41ab8d66264a0d2c49b1185059e17884b701d61fec17682dd1812001c2b284970ed9051e0b38146831f1914128893c82e312dc112880a825f0c8c097817081d31104074405780aa02ec02b814e822319e40e1822c80af31bc0c7811100ae184c08681318c6a0e1202bc1a518de04c40868c6f033a04441c2805703130874004411183120eb46378111031f01540ca4111822231bc0d2813182f20a3442c84d70262063c0ccc2af0f7d063e30c834b1986099c233831305da00fa088cc6f04461874088858d0ae9062663782230c3a04442ba858d18de088c0d18189007e22740d2861902222e2c30e818f0ae906560e1806e831f15b426b418998de088c30e81110aea069407581890b1a15dc178881b147a20420c4c383033a069433484ab18de088c30e81110aea0a3430f86190c2610341a08d410312239c2c48532831315b433483b7005a204c36586a710dd044663781a50c26166c2dc856b049e170c2e2803f0a66198c088828d031201fe3f887fb00fe200a0c4c52f0ace062431d87be831301fc51641118cd2069429986130cc6184c30f80bb172e1d64088801b0151054e0a982a2830f209c3fe417f801e05cc0fc8bd482eb0694003416185a6058412a4127824e20ca0abc31d08ee04f620480bd817a001a093c38d0182015411a84090542006c12640a9818202a2025c58d070900fe025879b007e005c40e40fd82f601640c28c13074500fe67e812710d2188c33188d505ba001c07e803e806b0a0c14a818901f20f4c06385d30bbe06fc0778c1b0d4a1ab439d81ef0d7209f41df8034824f012c4f88127110d03be2ef8283052a0a2c38b81bf00b203541e483a301e903560c88c13082101e60dd81cb114a03bc41b404b809627c4443815f0279012e4f888870c6627c44438351110a19942bb85911962114c02587d50382055c03c886901aa20bc3bd88a5015e2bac59985cf17dd055e02585450fa901e602587d5038227c444380d5114a028c40e82dd033201e4003404b809604f640e82dd000e069405d8cf8809727c4443815f115203540f686d90ace14f409e886902ae001c40e877b105e02ec0758031108201240b5817515d60c744ac804b104e21ca0bac31d0372015400e4171837e0a0c0078c1b113e1a9420a87130dc20bac166889111ea1c2419b83cb03b905ae29e886d0d7606fc44f87210af2160438482fa806314f419181f3139e21b40df8c1b0d4a1ae4018819506fa1dcc4a94157827a21a406a86d90ace14f4417877b016e11c46c588df188622941fe8873063a06fc22e8826827b27c40cc8886825f13d402c41278f36207400b819910d1039616e8006808b1124024804481ab201c06a881d01ca1e6c00b8869000e33f431180c1051a1f1401f40e5900e035400380dd8b26036e05d88f681ab0b7440e407d816e2ba203cc1a519f1018e2cf833a80b310942ec823d047e23d2008c1d305ad001e3d182df0f6e05ac00880070f5a188c33187e700b1004603187a1000e1eb43db862300220fc4331815702bd018e00387ad0f6e188c6f080070f5a1edc31180630b9a0fc433180590fce036c3be87b700f20d14008852b0f460d3c3d2876300fa0d8406a818f106e03cc1df895306ee075c5aa85810af21a7206dc063000e1eb431183f10b9a198c02c87e7081a01e206ac7a3002218ac14187af0436001c3d287630efa0d8415b8193074603da03ec7b700f2001c4f387ac80f319a43b180110a561e8c3d2834f0506001c3d686230f4e01e43d7863f04d601f4391877c80fb0ee40c9857317aa0ddc175835a80f31e9c00880070f5a)) (q (ReplayFast.packedGroup 6 0x18dc3fb409383e220ca048c549139d01c618a878c80db0f7c188406b8c9219d2034c6230d8d015e0268366806f19141b5401d896e0072018c01d102100a630b860d09822e5a00bc2a1000d004e24c803e801b191c071849f085d0026311863480030b740038009001a00043118ae3002618d402540138182197a000c01d002e000400c400d80120b7400380eb001a163457182f100d5003616e8007001a068c027800919ba03ac00982dd000e02ec0144021888600fa006c0eb00120b740038057001a19bc2c6889d15c60bc401f400d85ba001c02b800901d60034095812900ea0394009c03f067204c2006c2dd000e015c07582d7120e227401f823505e1002616e800705be004c05d80570012003440280310042036c21a812900ea015410e81108063015c05d82e705da15ec01f805b01ca31bc0a7402199860b7c010888304ce002416e80070026015c05d87c51692016c68d814e8043002400982dd000e0b7c02b80bb0f8a23dc21a8b490252016c0c48074801b2f7c003400985ba001c00980bb11ee0b7400382df0706088400980570cba04a402a81111986002444182670cde0b9c05d80eb00ea164c44e824d007e003417882c5062605e43ad401380420b7400382df0da6030402a8c7f046a0534018808b0126024401b80c100aa32e411082d1059e2d2400985ff015100de16e800705be1b4c060823518fe0084018809100aa05340b28cb9045a002401b888280631b4c0608055029a08d40b28075032a00c201bc2df05ba001c36980c10036070c6618759046a05e402a8021028e31fc03682c903de2c6c1738a868063164c0f7402185ba001c16f86d30182015465c8c7f07d608d40a681650062103c082801b065e06bc1c2809104620082018c0c100aa053411a8cb90c261a8c01084230b16004a010c0c100aa053411a81651106008411680a9043a1442010c1b90036070c2048cc308722abc41f4013847619bc09040058042008c41b876880030264009801d00e2001400082dd01b200c401b800f0976060c1418b65002e0a4c18783fd11ea1d942f381b307021b32018c00100e2004c04c80d9003a0b74002800f002e118c23682010ace00dc14181bf038214f45b2803102d613d427783f512a60164097831b01be23d43b280d10d3601a435a87130dca124c19b850b03b9037e18682eb0bb2124c35a40d99092007204cc013003a01c40028001001e0b740038017006e0a0c4528b65014602643c3802980ae00a204cc01d015e0a0c007801701be12ec24084b9059a0c3c47a876501320e04366837301b207641c78260813307540eb84150d9e026206fc01d000a0fe4100816b0acd03765748295041218e2009c01300e30b7c038400185be0004038c01d002e1e6416e8007096e01ae05d8057005200fa000c0010027007416e8007000a005c32080dd0025000600e800505be003c16e8007002e00040358567006e0a0c5b280710f0e2c2c02b80a30053039447b802880e30074002866902e60b7429e816b00e2037c156895307f20f0206fc283082a1a5434b86ab0daa0e0439e83e1015e118c24a8125068d01c6212817c806f001c3f986c10ed2015c07280bb00aa04340148c6f06f6189c01e80370f7a0b142fc81151a4603a43fa406b803a0804002c3e5007d00061428005003a003c33482010ace01ac0d981b5052a01c40b981d50a7a0a1400180050002003c0b58aeb089a0fdc19282ad0c16116435a4071911213ec57583f7064a182c22c86af0e5101ae16e80070402159c142807111121b0402b80e5037e13846378029036e13e405d8055021a2a6403582170aee0e143a08111195e1ef2038c669050a000c002801d0906003c00b817311ea20dc187830d05d2037c081863d0a621394038850f0b3a10641a980d90c161b3c22c871c820723d4173868f0b36000c00280010a7a06fc65a8aeb077e0572038c4e518a9014e029839d0a7608da01ec06b0cf200f2023c2cf009a044201ec04d038608da014c075113a22d200ec047003a00f42b382dd000e30a43e482670f1e00a401f805701761f1402a80e518de2a6403840e5843a11ba038c5fd168e275403885b114b21fea01ec029007e0b7c1008866803b011c3c780e505ba001c05d8055007a070c1bd801d03a60e6419840e585ba001c05d8055038606541bd80fb18de04440a2812b0bf9011e014803f05be219c1008867005200fc081844301ca227416e8007008e18cc0d3804f19ba2d1a072c029007e039422187e7008e18cc309826e8207219c2b38193005200fc08182dd16360c4c00387c904ba01540e1822d0cd617f448782cb10be0a3460487fa820700a401f853d02be064c0b3810304c61f34122824905ba1fec5f585d9000e24a43e4857703a5059e014803f05ce054417588e30ff6028c058828d13aa165400385eb0f8a01d4340805b01221a4a081c02910461dbc1d382dd000e015408181bf05260a7a081c76f074e14f457588a5014e040a0afc95304d615dc30686668207208c3b783a7082a057445286ab0de20a7405184e10f9203dc27d81c3004e2bd2014c2df01ca219c08180290f92070c0af805b0cd601bc33c82a11a31057e433815f059600a43e485fd070a16340b7415f8206219c0c58613051a18d433387fb0b1a0bb402a8b47062605e466e410390ce) (ReplayFast.packedGroup 6 0x7040d0803101561fc408c862303821514004813f051a2b7c1f680ff09f102ae0e081a10062046405540f182be03c2055c1c1034200c44738545038206843b58b09114a04dc055813b13722ccc5f7888d0e09068605b82e482df011c2a2878502de00c431180bd0cce15dc1c8874d12e905be3c2816f031b0a3405d806482df1e1432a816f0aee06343098666831b1fc44e980a300cb0194118416f8a8a1dac3f889d3015e2024228414d825605320b3c64d097e165c1038bf4829f19341b784ff09f211cc26f878c824b186c1f581a8808f000402340ff89b61374082862081cb06fc22e40658316006a023c2770f7d011629e856680270004009402183420acc16180448037053c10d8074802b05d400a401380ca206c010801b0cc61994023860d0722004c0b7406585c6019400d822d0f0a039440c81f70402202c07f8813067e06bc092818d0fe104960078283139608d406782e7038e059c2f187b081ff07dc0f48125042d03963c286550afe14f40c682c701ca202c21680f78296049a072c18d0fe20164141876b01ca204c4e58235019e071c0e180f7004e00ac10582f902a219e207bc0f701fe0be41de86dc81cb0d140c687f10ed6040c0f481fb01ca0ccc1a080c301061d9441b82e705f2071c0e1803f02a21454046418d8b2a0a340a78075009e067410f4149868a14f43b589cb046a071c0e1814904ba19e42ee8151077a0be20a4c2e70b9a07b4106820b0ab2009c08280ff03a605aa037c36f17ea06e418e80c100aa1d6402b806f047d04be316862f024501961718031003601940fb81490acd019600d81d511c22064018822d0f0a11fc4058557079e01942f9856d0a6e04bc56f8013031a068c26a409382ea024a0eac031003605260f7880b0a7a15fc018809702921e1405a82ab187630dc27783f502cb003c147844a829305d405d81488037059400d87be82cb059400dc2dd003505960b2801a836b14dc1ce41a782d2169c1c2419f8a6e0e120b2c2e3103600840b288e70061059601080b70382152a00dc01b005300043df401b8002006a00cc0190f31006e2a282430f0a006c010866511ce15dc01881c10355006e40d816504861e142a281c1055600c4100880b036a15dc1e1825d0052067c0ce81d5003500a60fb8029086e069c11084d507620f1c19a8105045100a60fb8028840307dc15283cf085a067c0ce84cf00ea004c09781690a0e14dc56f41b583ee1e144ac8105024205ac0d2820105ce1fc4604822082cb090c3c2876b103215fc2a281c1061625640828c3900660d3459984f9080a00c426d860701c610dc2168705067e157c3ff811c8053136426983d502ca00a40da8074848708b412187d300421994331858d0b221844579801302561182121c22d000205d440d80210cca239c2bb83910062004c0e084d30d521124405423f829e01d2118c14f043608c40e5409d8c0a0f8404e422d82ea195404941b582ba06d209fc10d0bd1006e03a821d04360b640a0813f0eb2006c1164015888a02f400a423b8c921194243822a80b7016c0e5407b80f62bec07942358c5e29920a7c14f0469086e0ae821a846b04a416b4231809e01d2052c0a50ec103b6248848f14ae1a6c2c280ed084d08ae435832a845304840b942278012184c06080550cce05342c6812b0709088e02a80c1038609ec11682d1029908860008812843f03040e5421b843a0b5209ec0011035005600a813c842f10dc089404b8012012a103c38900e1005600a81ca840307a4081817283f707a40818396834b03a40d241f19032080c40d41ef864615fc2a1876b015211a43ba84f683ab080c40d814f02ba01d4171819c81cb0fac21b810303d2039453b4047804211d40a7815d00ea004c3318611008e1182045c2e711ea071c14b814f00ea04c4622804f000e062c0a6814301160b1c51081988263188c331866702622a0c1c84007809e001a0e9c59b04a90696086816a821f043408781a4836f15fc254864d0a52175c1df85290bb21374007805918ae09b40eb86ef0dd22fa434f41a5821a00fa0cac3c90eca238c03d414b8c22184c04b86db05b6094c0ca85ed00b6052c003419588c206946968012812f04a433c804100aa065403a819d07a2025a033c4d300ce068e0cf8074831b067426a41698ada141a092c1690c1a05cc2cd812502422b7c26e818d085a10dc0d1880a82d31834009816902e610b421b859b0242202c2e88812836b04bc0b541a7885a13042f881a70be906be2cd85d1024105a6306817300ce05bc269812f02d1069e2ae812083470264409414b833a241a07ec0b101f9001e0a58006829b053400341498292001a0cfc19f000d06760d3800683270674003404f809e001a02ac055000d02ee05d800681830304003413f827e001a0c5c1a3000d016e02d8006825704ac00341298252001a0a0c141000d062633484ae830719a434c417d8cd2172a01fc68f007d05ce343803e82df1a2c01f416b8d1200fa0b3c68d007d0596250803e82bf170401f415d860600fa0a7c305007d051e251803e828b129c01f41318d0a00fa097c5bf007d04962db803e824316ec01f410d860200fa082c63d007d040e31f803e81d3190401f40e588722312071c1c10725037e6d8839a80f72b7403d40db8c5219ca06cc637077502a623c85a08133))) (q (q (ReplayFast.packedGroup 6 0x1c9c093400d801201e4314856704f6003401b81e500860cfc28087b10c3a166c03582e7160221fa021c1e50aa609ec21b800a806f0a5c004805f0c5219241f984dd0a56009401b82210002202440582e301320cd42d685a9008625942c2805b091e03b431c80830412031202dc3350c52233c2c3842107c6033417b4037806e0024314805f0682192421b8647119634cc0618483092e233c66b82e700020b8c03d85e90146016c1c240378a56002431484dd004a0d0432484cd099234cc04582e705fe0bf4110806b0cee01d400b85ad0b5201dc170880901d9003600480790c52159c00680370c8a07940448091067e14043d8861d0b3601ac1738b8c812310dc1d082c1070902262b38079001a079413d808785c6005c2de82fd04b50036004805f0c5209ec32483f309ba14ac1a08025010e003411080011012202c17183350ff20264123859b0b52010c4b285770b0a17c41d88357005603b406f400d801210dc1f5864707420034218842b0906125c06d83850b3615b40b483d502261f0430781ac810f0024314852b0682137413d86490112022c17382ff05fa01ac33b80750b36120c1ea8087034e0fb423082cf0c01022e26e82210002202c17187f90132005c0e3845a8113002421b83eb0c8e00342158483098e125c06d859b0be205a40cf4081884219c415d4079800207c2038c0090c521374295807908ca11cc32d8959051213dc0df80710e0a16a406389af18f501e614180090c9218a426e860b12ca165c2c2823b045618e460a83e906be19c4151406580ca0024037c01d011101b6308866080cb159c004801d06ea206a023c695082a1a9437181dd1a5101060c387bc807f027c07940359a52031c0ee85d50271006e314828300f2047a009c2f3074500462bf864d0a7a023a007c00500c90026000800f026e003c00985cd003600c43118041006a1fc4074813f002200241c284e903f100d60378013007e20243b58035008d0106009803f01d6011c03780410fe201b41e9406f801e006c01886230cce0e440958131044e0b5a036c0c3051a04340c7404190121dac01ac1ed0a7a02c401a403f80361734007804700261e140208413007e01b43f8801181d20a340868011021d01b6018853d08260d0c0f6812f0b9a20243b58655001201b440584470092046426e895909ee06e418e8365045e0f6404a819715bd01b614184dd01b21f1c04c8101064216740eb83790d92194c305403f8f0a00c4311853d03da00fc00480bf15be199c4ba86150aee0c742238b7f10160ee404882410bba175c60985b304da1bd43a940418f0a204c00d803108760fac61f800e8037004c0078047008220243b581ed00ca006c2388d8b07a6297c6758b83037e21d200dc1ed0ed6202403287f1051a03fc00d83910079019605a853d01dd0106009800f008e07b43c280410fe2048c6c5818c80bb062c0c9807480af070c10840418a7a20243b5804100ae11c405b83fd0806039445240578f0a02ec3c281ed0ed62024029880b00aa070c07d85b1029a2b7a020c1ed0ed620243c28053101601042388d8b016e100c02e8812808301043c240538a7a0c8c0f9886d00da02440df8c1b0d421dcc35b8290808302ec03286130cce0e4402a814c807f1634078400f8002011c009881b0102022c470856700ae03ac40d82e3001e149c2a1880b008202ac029400f85c603ac4708567001e202c2ab8041007e1194055865b00dd02ae09f828d01fe006c56f832d009e14dc1e2406f81d61dac163841f011d00fe40580410ace155c47083f3007e15dc029813f051a03fc00d8adf065a013c1e24053858e070c10a403f8b2e202c02085670aae23843268bf506de06e420f8071041e0b1c1c382a9027e03fc1c2400f85c601bc32d800f027e0a3407f801b15be14dc1e68052801f03ac037865b08ca11cc163800f0fe20b8c3b5808f037200fc04685370ada0e141f6812b08c2120c0a383db102500fe1d6803e811f0a2432b403f8242154c0828283001e1dac10a820d038e078c47a82351a520b9c409872d007e13dc0a28147063a01d456f804f011e06d2037c2e300de15dc0fa408d80aa08da045c0130b9a135c29e881b008e015c040800f05c6022c405808d027e069414685950386166c00d85c901ce09e41fd408d83da1dac1f980ab08e6202c2bf864d01d614f440487f1058e0a0c02c808d09ba13dc038864b0b3a06da046c7f101d604142aa808d03d6204a046c76b03da272c11a82e7038e070c0b5808d0b36054412a40ab8afe193429e8bf50b2e01c40b383b50322060422785dc8117004c17180eb0afe14f40408047077209042eb859b034a1fc416382830292204c081816b02e605dc0ae808b00ea0b3c027811081030224018405790360b8c02b878506ba00c42b380bd0446019202bc35d0062206c2e684d705c61e1405e80570c26019202bc57f03da1e1409780bd0a7a1dac02b880b0ac60ee405585d70102166c09d81a50fe104ee14180590e3205540a94057817a111c205861f00360cb402b40ab87722f542eb84830b36019430c8172808f00a402380ab000204de40c8b090cb102ae00080470156037631186670aee0e442a28bef03362cd2055c01301561dac40480310a8a070452f80b515d611b406e40ab800202aa07fc10d039d02ae0b780470026) (ReplayFast.packedGroup 6 0x1b5c1b480550b620e12010c1c1000a006400dc287015e0a5200cc007001214f40e8809b15d6002c1f9801d03be1aea00bc00b00120fcc00e881a8017002432483f3000e316c0324007801600c400d80170012001c00c80210012001c005801d10121dac02f8545003202a401184f50065008e2a2809d169606f200cc00900160074003805f1012006c00c402192ca15145f783f9166900660e080b513262b741a440078012001c005806e800f006c0038019002f05d401140078012002c00e80210fe2006c0f887bf0ed6202400b828d0b2a00a40b88097000e319416b402986921c5a00bc0090016007401087f10036165400b40218012002c00e81f1003600a40108019004702ec0274021801214f4005801d05061dac40480b50e2e30dc011832512260082014c0090a7a002c00e82830ed6202400d817902ea005c02f8239016a264c38b8411037e304c0ca40238036002431480b503560a0c33d81fe80430024675853d0c5200bc52f401b80360024005801d0ed620240188629004602dc17181f10a7a008414188a50052072401b82b1005d00de00486290ca20f7c200860a80530024005801d0062006c01182e303e214f405b8021050622943df876b101218a4235847b026a00a401783e10142030c06880d3102610fc3218037072a016440582550aaa1c1c19e859b0c36146a01bc4f510d900be0df800918361a943b087730b3e0ecc57285d7010a1afa014c2830a7a0024005801d0ed62024018862909ba168c53e889300520f8420b80a10c9e034414e80d30d3e1ce42fb402989ba06fc0048c1b0ec21bac3b9864f043215a2010c009001600743df8809006218a43f88123058626944058049004209cc0f08307042606e42aa8295005229f2011c01b0012002c00e876b101200c42a280b705c6070455b81f11036202c22488a50fe2165414a8607050a0a1c27c84fb0d56227c2bb831d0ee61c4c2358a1f10260cdc0708bd90e0e205c19e806d098a127c039401b8012002c00e876b101200c4314805f01660b8c0f885cd0a7a008c3df801b044a05c432b8c37037e13bc19280fd0fe2165401781e5008611ac1fa8037051e29cc21e860b1026193c05240438ed6202415889bb12261d84409856102fa148a01bc0090016007401888090ed6017c17181f100461efc29e801b044a02cc32b81bf01fa1fc401781e502e2155461b832509de18a423583f5051e042430580c30c9e1d840d880c9102500be005803100120074404876b00be0b8c0f880230a7a006c11280b30cae06fc07e8c3702e2168c53e802f08ba175c2ec843d1486021411e88130d8a042200dc5810af21c5c3048285050e006c521402f8012008c29e80b30b4629f45ec83330052264c38b81bf186e175c22e831d076229cc27183648053180c1428287147209142d540238a7a02cc59a81c1187216042bc871714be0a1400dc46b0ec100364718b4f07661d82005c001006e00a432a80930ed62024004800b0a8a017c0e08c39008e10dc2168813101600bc1e1800d0fe2033c25a801a801b002c0e080090052017c023842d101604740e383c304ba008c00680a30ed610dc4098c39008600dc40c8087009d011e01b80290016008c40c86550a8a049c30980c10812013c18e8017033a2fbc13a821d120e15dc0a08232808700bc2a2800909ba02643fc8dc70b52073438a83210d92123c2c3403785c600a2011c0230053002c00080dd1035008e0058545001219240e0862903da0fcc2e6830b0afe0b8c678853503a22bac2028541063a11f426d860708aa0a5407186730146166c0288354801b070408e8023052a15140e0860709f60c541e1811d133e08f41048270801700a400682ef0016010c32a800d085a0b7c3b582e3002a049c01b814a80870034000881b0c46199c1c883ed00d10036021800d088a000440d8ae30c460e441f68b9680870004021881b0032188c405876b10120024314800b0a7a239c33385770096085c1f68813172e271426584cd09861184095812d016219e432b81bf008e1fc42ca8075009a2542023c0b100b205ec0c2802b008d010e005853d001215fc171805f0ed60054060804f002e08e413981e3043a010c3f882c700b610dc4098c0905ce0bd40e9872480b7156c2044043806e10dc021404f80aa072a021c21d0e8e0bf40b682d8806f079432a828d0c8a00242e6818305c614f4314857f024e1234307859b0b2a09fc29280670852120c671818e802b0024314853d0afe192426e85a318d60584577400b8ace080c00a800b198500563df800b801601e4006c2e30029002e03c8567040600340058001085a0b8c07b400b8002159c03c800d006e0a5c2ab842d079e09ec4048813008607940054043801218a432484dd0a560d0c1b1831d11ba13dc2bb857d0b0a17bc2cd806b0a1a19cc0d9848f073e076a01bc1fd0a5613742ab842d079e0024314827b006e0ccc28781c7001500de21681c4801b01e42b3800d006e016c004805f09ba000402140378002080c13d8077001210dc32487f1006e0b8c0ac82e7024e1b6c393812900ea0f54027895080ef0d0400083eb086e002432487f1024e184c30688cb0172231c484405b858e0884000800900be154c13d87f1050608d40e38c72808718a440588130fe20cd404c80cf010100de10182e3002e)) (q (ReplayFast.packedGroup 5 0xa0c409860b07d610ec00c8345068221ac00d82d304ca120c37b8d4080370024003802d0c52002c47a87650752075c04f8116803316142be8577001218a4003880b02c6166c1af8c1518f5003e007801580020aba007c13d000e0024314800b0062004c02f8d0105be00543b587f11032011401688130266003c40540158012004c02f800b006202f409e800705be1fc40168813095a013c393805c802704f4001c001000a000c3f840118012001c26e86290a560094324846508e6196c4ac8289037e059401d801101b6233c66b85a905ed0046003800900161224259803f022d000e00480070c9218a4005802d01960a0c00184dd0a560054038860b00221194239865b12b20a240df8117018e34a407985d503b212cc35a85a901b5004614180090c9218a400384dd0c16002c03880cb12ca165c00e8585018e34a41f385d503b21ad2001c0070022000c00c846508e6196c2a18009000e0a0c065802d0c9218a4005801b037e0a4c275860b0026045a00dc009000e0a0c016862900162294053872d049613f4361870b064d00660048965003a13c405388a48007004400480070506032c016862900160064001801d08ca11cc32d808f0e5a06fc60d801a803b0024003864912ca165c2c280608007001c0048003018e00d417987648033002400380cb003a1194239865b05120064047401d8012001c324862912ca165c2c280610476029c063869f01e61af43b240118012001c065802d0c9218a429e857f0a9e12a40078011052600660df801880371ab43614019800e002400b8013818e03cc3b280f50322004a00bc00b0e5a1c1427b400f80121924003857f0772153c02c84a902fe018c2eb400d881e0c7429f400b801600241f9801d103608140038017001e0a5c006847115920f4c52f8b83020d00360048629000e14f400b83f3001603ac00c800f063200743df80b502161dac04d85cd005203540d58171186e06fc277800d0b2a2f8c31885d704aa039c2ec84b1183e010a006c0090c52001c085809b002e0604006400f8032005c00480070b9a0fcc00e8809001e01fa00cc01b0031005e0048007002e0fcc00e8d8b0036007c14b812300bd007e29e80170036001c004862908e202dc4eb886b08060c741fe86050216362c4d4807d16562d9c056800517c6046c33a82d305e61e0c02087f48037361c0034017802e0a5c004800707e6007400c876b10121efc02f812300a6321440580c300920b0c45580bb00ba045200cc53d0382006c00f8018802f005c00480070a7a17341f9801d0042001440487bf00be01fc016881300a6202c0ad80490aaa110419e864304b2) (q (ReplayFast.packedGroup 4 0xc400380090b1e04f416f800f001204f43248003052e001c1578199000a25640dc800d02460b0c24481e715de202c2a38818801b002402f801112c900160038199055e002409e864900060a5c00580310c8a079400280bd0246015c209848910160cfc06d859b04fe1ec409284db0c1e003440c40058006001c0cc81e50ed6003c004813d0c9218a4005803100be25942328473051a03040278179000a004c0478289037200ec07980f90186009c015818f05ce050c035820f17c6154c40c40138012001c4b2847308ca1dac0058031029e202c0df8293002e03cc06180c90072204a002c0070012017c146819903ca191409e8649001600c42938543008a1ecc405800501ae14dc4098385124204ac484400f8002000c2bb813d0afe159c0028007033209ec15785850afa00243248189052e006432d800f00be1414091400f8ed615dc003800900c20a1c053829503720232002c007033200240c4866d0b3616f40038199027a002431481bb10260a3403582e704a200f43e04003801600c400380090b1e04f400182df055d000e002800f0a56137409e80070012002c018800305be259402f87f1005a204c27b843b02ad001600a813d0afe003c29584dd0012192400381890c52002c01885670026017c05e80050cb6000442c8199005a) (ReplayFast.packedGroup 0 0x1600c400080070012163c62240018006000440440038016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2290328 : (runProg 6 (evenMask 217) (s2290328,get4 s2290328 0) p2290328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h26 h28 h30 h44 h50 h58 h60 h64 h66 h90 h93 h96 h110 h125 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have good : Claims4 f s2290328 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4045,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1005,(R (R Z2142 u58 58) u170 170),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z342 7),Z4161,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1235,Z2354,Z3245⟩,⟨Z577,(R u93 Z1592 93),Z2594,Z3612⟩,⟨Z765,(R u101 Z1896 101),(R u50 Z2765 50),(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4082,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u93 Z1058 93),(R (R Z2195 u44 44) u171 171),(R (R u121 Z2945 121) u125 125)⟩,⟨(R Z410 u137 137),(R (R Z1363 u28 28) u155 155),Z2418,Z3317⟩,⟨Z599,(R u50 Z1724 50),Z2644,Z3689⟩,⟨Z791,(R u37 (R u7 Z1962 7) 37),Z2810,Z3963⟩⟩,⟨⟨⟨(R u66 Z183 66),Z4113,(R u66 Z183 66),(R u66 Z183 66)⟩,(R u7 Z1139 7),Z2258,(R u121 Z3038 121)⟩,⟨(R u66 Z484 66),Z1393,Z2466,Z3384⟩,⟨Z680,(R (R Z1814 u67 67) u97 97),(R u50 Z2660 50),Z3757⟩,⟨(R u50 (R u26 Z879 26) 50),Z2033,Z2843,Z3985⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4133,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1189,(R (R Z2325 u110 110) u125 125),(R (R Z3206 u94 94) u125 125)⟩,⟨Z529,(R u30 Z1516 30),(R u57 (R u50 Z2497 50) 57),Z3500⟩,⟨(R u7 Z725 7),Z1861,Z2700,Z3895⟩,⟨Z948,(R u57 Z2074 57),Z2888,(R Z4007 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R Z4065 u96 96),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,Z1016,(R Z2165 u110 110),(R u57 Z2928 57)⟩,⟨(R u71 Z363 71),(R u57 Z1250 57),Z2388,(R Z3259 u125 125)⟩,⟨Z582,Z1598,Z2613,Z3635⟩,⟨Z771,(R u37 Z1906 37),Z2781,Z3948⟩⟩,⟨⟨⟨Z158,Z4093,Z158,Z158⟩,Z1108,Z2214,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z444,Z1369,Z2430,Z3321⟩,⟨(R u93 Z628 93),Z1749,(R u50 Z2648 50),Z3701⟩,⟨Z802,(R u101 (R u71 Z1988 71) 101),Z2817,Z3969⟩⟩,⟨⟨⟨Z187,Z4117,Z187,Z187⟩,(R u7 Z1149 7),Z2267,(R u57 Z3106 57)⟩,⟨Z497,(R (R (R Z1446 u90 90) u96 96) u124 124),Z2471,Z3390⟩,⟨(R (R Z701 u94 94) u110 110),Z1822,(R u60 Z2664 60),Z3820⟩,⟨Z918,Z2051,Z2855,Z3990⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4139,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1201,Z2335,Z3211⟩,⟨(R (R Z545 u67 67) u73 73),Z1558,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3519⟩,⟨(R u71 Z739 71),Z1868,(R Z2722 u181 181),Z3905⟩,⟨(R (R Z964 u67 67) u81 81),Z2086,Z2903,(R Z4012 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z4070 u96 96),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1020,(R Z2169 u110 110),(R u121 Z2933 121)⟩,⟨(R u71 Z368 71),(R u30 (R u26 Z1294 26) 30),Z2401,Z3292⟩,⟨Z590,(R u30 Z1620 30),(R Z2619 u179 179),Z3647⟩,⟨Z776,(R u37 Z1911 37),Z2794,Z3952⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4103,(R Z162 u2 2),(R Z162 u2 2)⟩,Z1125,Z2220,(R u57 Z3010 57)⟩,⟨(R u26 Z452 26),Z1384,Z2437,Z3325⟩,⟨Z652,(R (R Z1759 u97 97) u114 114),(R u60 Z2652 60),Z3743⟩,⟨(R Z810 u96 96),Z2011,Z2830,Z3973⟩⟩,⟨⟨⟨Z288,Z4123,Z288,Z288⟩,(R u71 Z1167 71),(R Z2275 u124 124),(R u57 Z3117 57)⟩,⟨Z505,(R u93 Z1490 93),(R Z2483 u110 110),Z3427⟩,⟨Z705,(R (R Z1839 u44 44) u164 164),Z2679,Z3824⟩,⟨Z924,Z2055,Z2863,Z3995⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4145,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1206 u22 22),Z2342,Z3231⟩,⟨Z557,Z1563,(R u50 Z2554 50),Z3547⟩,⟨(R u71 Z746 71),(R u37 Z1876 37),(R u101 Z2742 101),Z3923⟩,⟨Z976,(R (R Z2112 u73 73) u97 97),Z2909,(R Z4035 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z4075 u96 96),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),Z2188,(R u121 Z2938 121)⟩,⟨(R u1 Z389 1),Z1353,Z2411,(R (R Z3312 u96 96) u124 124)⟩,⟨Z595,(R u37 (R u1 Z1677 1) 37),Z2639,Z3665⟩,⟨Z780,(R u101 Z1937 101),(R Z2802 u114 114),Z3958⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4107,(R u66 Z179 66),(R u66 Z179 66)⟩,Z1129,Z2251,(R u57 Z3014 57)⟩,⟨(R Z462 u2 2),Z1389,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3352⟩,⟨(R u30 Z668 30),Z1788,(R u60 Z2656 60),Z3752⟩,⟨Z864,Z2028,Z2836,Z3979⟩⟩,⟨⟨⟨(R u66 Z292 66),Z4129,(R u66 Z292 66),(R u66 Z292 66)⟩,(R u71 Z1175 71),(R u37 Z2290 37),(R u30 Z3168 30)⟩,⟨Z515,(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z2487 u110 110),Z3469⟩,⟨(R u7 Z716 7),(R (R Z1844 u44 44) u164 164),(R (R Z2694 u114 114) u124 124),Z3868⟩,⟨Z935,Z2061,(R (R Z2881 u64 64) u184 184),(R (R Z4002 u22 22) u96 96)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4151,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1220,Z2346,(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1577 u29 29),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3602⟩,⟨Z758,(R u37 (R Z1888 u5 5) 37),(R u50 Z2754 50),Z3935⟩,⟨(R (R Z995 u28 28) u148 148),Z2135,(R u57 Z2920 57),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4046,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1006,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z343 7),Z4163,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 (R u26 Z1239 26) 57),Z2382,Z3246⟩,⟨Z578,(R u93 Z1594 93),Z2600,Z3613⟩,⟨Z768,(R u101 Z1901 101),Z2767,Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4085,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u93 Z1064 93),Z2201,(R u121 Z2978 121)⟩,⟨Z440,(R (R Z1364 u28 28) u155 155),Z2420,Z3318⟩,⟨(R (R Z620 u5 5) u29 29),(R u50 Z1726 50),Z2645,Z3690⟩,⟨Z795,(R u37 (R u7 Z1971 7) 37),Z2811,(R Z3965 u96 96)⟩⟩,⟨⟨⟨Z184,Z4114,Z184,Z184⟩,(R u7 Z1143 7),Z2260,(R u121 Z3039 121)⟩,⟨Z493,Z1428,Z2467,Z3385⟩,⟨Z683,(R (R Z1817 u67 67) u97 97),(R u60 (R u50 Z2661 50) 60),Z3810⟩,⟨(R u66 Z902 66),Z2034,Z2845,Z3987⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4135,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1191,Z2330,(R (R (R Z3207 u94 94) u110 110) u125 125)⟩,⟨Z538,(R u30 (R u26 Z1519 26) 30),(R u57 Z2499 57),Z3501⟩,⟨(R Z728 u143 143),Z1865,(R u37 Z2703 37),Z3897⟩,⟨Z950,(R u57 Z2076 57),Z2894,(R Z4008 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z4067 u96 96),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1017,(R Z2166 u110 110),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z365 71),(R u57 Z1251 57),Z2389,(R Z3260 u125 125)⟩,⟨Z584,(R Z1604 u96 96),(R Z2615 u179 179),Z3637⟩,⟨Z773,(R u37 Z1907 37),Z2783,Z3949⟩⟩,⟨⟨⟨Z159,Z4095,Z159,Z159⟩,Z1109,Z2217,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u26 Z446 26),Z1373,Z2432,Z3322⟩,⟨(R u93 Z635 93),(R u66 Z1751 66),(R u60 (R u50 Z2649 50) 60),Z3703⟩,⟨(R Z807 u96 96),(R u101 (R u71 Z1997 71) 101),Z2821,Z3970⟩⟩,⟨⟨⟨(R u66 Z284 66),Z4118,(R u66 Z284 66),(R u66 Z284 66)⟩,(R u71 Z1161 71),(R Z2270 u124 124),(R u57 Z3110 57)⟩,⟨Z499,(R u93 Z1484 93),Z2478,Z3412⟩,⟨(R (R Z702 u94 94) u110 110),Z1824,(R u60 Z2665 60),Z3821⟩,⟨Z919,Z2052,Z2856,Z3991⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4140,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1202,Z2336,Z3225⟩,⟨Z546,Z1559,(R u50 Z2545 50),Z3521⟩,⟨(R u71 Z740 71),Z1869,(R u101 Z2729 101),(R Z3909 u96 96)⟩,⟨(R (R Z966 u67 67) u81 81),(R u121 Z2093 121),Z2906,(R Z4013 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R Z4071 u96 96),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1021,Z2170,(R u121 Z2934 121)⟩,⟨(R u71 Z369 71),(R u30 (R u26 Z1305 26) 30),Z2404,Z3293⟩,⟨Z591,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2621,Z3651⟩,⟨Z777,(R u37 Z1913 37),Z2795,Z3953⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4104,(R Z163 u2 2),(R Z163 u2 2)⟩,(R Z1126 u94 94),Z2221,(R u57 Z3011 57)⟩,⟨Z453,Z1386,Z2439,Z3327⟩,⟨Z653,Z1765,Z2653,Z3745⟩,⟨(R u1 Z814 1),Z2022,Z2832,Z3975⟩⟩,⟨⟨⟨Z289,Z4124,Z289,Z289⟩,(R u71 Z1169 71),Z2276,(R Z3129 u29 29)⟩,⟨Z509,(R (R u93 Z1494 93) u94 94),(R Z2484 u110 110),Z3430⟩,⟨(R u7 Z710 7),(R Z1841 u164 164),Z2680,Z3825⟩,⟨Z926,Z2056,Z2869,Z3997⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4146,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1209,Z2343,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1571,(R u50 Z2557 50),Z3550⟩,⟨(R u71 Z748 71),(R u37 Z1879 37),(R u101 Z2745 101),Z3925⟩,⟨Z982,Z2117,Z2910,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z4077 u96 96),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R (R Z2191 u44 44) u171 171),(R u121 Z2942 121)⟩,⟨(R u1 Z392 1),Z1355,Z2412,(R (R Z3313 u96 96) u124 124)⟩,⟨Z596,(R u37 (R u1 Z1678 1) 37),Z2641,Z3666⟩,⟨Z782,(R u101 Z1941 101),Z2806,Z3959⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4109,(R u66 Z180 66),(R u66 Z180 66)⟩,(R u7 Z1132 7),Z2253,(R u57 Z3015 57)⟩,⟨(R u66 Z477 66),Z1390,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3353⟩,⟨(R u30 Z671 30),Z1791,Z2657,Z3753⟩,⟨(R u26 Z866 26),Z2029,Z2837,(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z293,Z4130,Z293,Z293⟩,Z1177,(R Z2299 u173 173),(R u30 Z3178 30)⟩,⟨Z519,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2488,Z3470⟩,⟨(R u7 Z720 7),Z1846,(R (R Z2695 u114 114) u124 124),Z3869⟩,⟨Z938,Z2064,(R (R Z2884 u64 64) u184 184),(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4152,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1221,Z2347,(R (R Z3236 u64 64) u191 191)⟩,⟨Z574,(R Z1579 u29 29),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3603⟩,⟨Z759,(R u101 Z1889 101),Z2755,Z3937⟩,⟨(R (R Z996 u28 28) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2921 57),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4048,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1011,Z2145,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z344 7),Z4164,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 (R u26 Z1244 26) 57),Z2383,Z3247⟩,⟨Z579,(R u93 Z1595 93),Z2606,Z3632⟩,⟨Z769,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u50 Z2770 50),(R Z3945 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4087,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1072 u69 69) u81 81),Z2203,(R (R (R Z2998 u90 90) u114 114) u124 124)⟩,⟨Z441,(R (R Z1365 u28 28) u155 155),Z2424,Z3319⟩,⟨(R (R Z623 u5 5) u29 29),(R u50 Z1729 50),Z2646,Z3691⟩,⟨Z797,(R u37 (R u7 Z1973 7) 37),Z2813,Z3966⟩⟩,⟨⟨⟨Z185,Z4115,Z185,Z185⟩,(R u7 Z1146 7),Z2262,(R u121 Z3040 121)⟩,⟨Z494,(R (R (R Z1442 u90 90) u96 96) u124 124),Z2469,Z3386⟩,⟨(R Z699 u94 94),Z1818,(R u60 (R u50 Z2662 50) 60),Z3813⟩,⟨(R (R (R Z912 u81 81) u90 90) u114 114),Z2049,Z2847,Z3988⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4136,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1199,Z2332,(R (R (R Z3208 u94 94) u110 110) u125 125)⟩,⟨(R (R Z540 u67 67) u73 73),(R u30 (R (R Z1524 u22 22) u29 29) 30),(R u57 Z2503 57),Z3505⟩,⟨(R u71 Z733 71),Z1866,(R u37 Z2712 37),Z3899⟩,⟨Z952,(R u57 Z2080 57),Z2896,(R Z4009 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z4068 u96 96),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1018,Z2167,(R u121 Z2930 121)⟩,⟨(R u71 Z366 71),(R u121 (R u93 Z1274 93) 121),Z2392,(R Z3261 u125 125)⟩,⟨Z586,(R u30 Z1608 30),(R Z2616 u179 179),Z3644⟩,⟨Z774,(R u37 Z1908 37),Z2788,Z3950⟩⟩,⟨⟨⟨Z160,Z4099,Z160,Z160⟩,(R Z1123 u94 94),Z2218,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z447,Z1374,Z2433,Z3323⟩,⟨(R u93 Z641 93),(R u66 Z1753 66),(R u50 Z2650 50),Z3706⟩,⟨(R Z808 u96 96),(R u101 (R u71 Z1999 71) 101),Z2824,Z3971⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4119,(R u66 Z285 66),(R u66 Z285 66)⟩,(R u71 Z1163 71),(R Z2272 u124 124),(R u57 Z3111 57)⟩,⟨Z500,(R u93 Z1485 93),Z2480,Z3424⟩,⟨(R (R Z703 u94 94) u110 110),Z1825,Z2666,Z3822⟩,⟨Z921,Z2053,Z2859,Z3992⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4142,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1203 u22 22),Z2340,Z3226⟩,⟨Z547,Z1560,(R u50 Z2547 50),Z3545⟩,⟨(R u71 Z742 71),(R u37 Z1873 37),(R u101 Z2732 101),Z3918⟩,⟨Z970,(R u121 Z2096 121),Z2907,(R Z4015 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z4072 u96 96),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,Z1022,Z2183,(R u121 Z2936 121)⟩,⟨(R u71 Z370 71),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2408,Z3298⟩,⟨Z593,(R u37 (R u1 Z1666 1) 37),Z2626,Z3661⟩,⟨Z778,(R u101 Z1932 101),Z2799,Z3955⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4105,(R Z164 u2 2),(R Z164 u2 2)⟩,(R Z1127 u94 94),Z2222,(R u57 Z3012 57)⟩,⟨(R u26 Z456 26),Z1387,Z2444,Z3328⟩,⟨(R u30 Z662 30),Z1773,Z2654,Z3746⟩,⟨(R u1 Z827 1),Z2025,Z2833,Z3976⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4125,(R u66 Z290 66),(R u66 Z290 66)⟩,(R u71 Z1171 71),(R u37 Z2278 37),Z3158⟩,⟨Z512,(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z2485 u110 110),Z3443⟩,⟨(R u7 Z713 7),(R (R Z1842 u44 44) u164 164),Z2683,Z3854⟩,⟨Z928,Z2057,Z2875,Z3998⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4148,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1212,Z2344,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1572,(R u50 Z2560 50),Z3551⟩,⟨(R u71 Z749 71),(R u37 Z1880 37),(R Z2748 u125 125),Z3929⟩,⟨(R (R Z992 u28 28) u148 148),Z2122,Z2911,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R Z4078 u96 96),(R u66 Z87 66),(R u66 Z87 66)⟩,(R u93 Z1051 93),(R (R Z2193 u44 44) u171 171),(R u121 Z2943 121)⟩,⟨(R u1 Z401 1),Z1358,Z2414,(R (R Z3315 u96 96) u124 124)⟩,⟨Z597,Z1712,Z2642,Z3668⟩,⟨Z785,(R Z1957 u110 110),Z2807,Z3960⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4110,(R u66 Z181 66),(R u66 Z181 66)⟩,(R u7 Z1135 7),Z2254,(R u121 Z3036 121)⟩,⟨Z479,Z1391,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3359⟩,⟨(R Z674 u142 142),Z1799,(R u60 (R u50 Z2658 50) 60),Z3754⟩,⟨(R u50 Z868 50),Z2030,Z2839,Z3982⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4131,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1182,(R u101 Z2313 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z525,(R u30 (R u26 Z1512 26) 30),(R u57 (R u50 Z2490 50) 57),Z3471⟩,⟨(R u7 Z722 7),Z1852,(R (R Z2697 u114 114) u124 124),Z3870⟩,⟨Z940,(R u57 Z2067 57),(R (R Z2885 u64 64) u184 184),(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4158,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1224,Z2351,Z3243⟩,⟨Z575,(R u93 Z1590 93),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3604⟩,⟨Z762,(R u101 Z1891 101),(R u50 Z2758 50),Z3939⟩,⟨Z998,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2922 57),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4049,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1014,(R Z2164 u110 110),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z362 71),Z4167,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 (R u26 Z1245 26) 57),Z2385,(R Z3258 u125 125)⟩,⟨Z581,Z1597,Z2607,Z3633⟩,⟨Z770,Z1905,(R Z2777 u22 22),Z3946⟩⟩,⟨⟨⟨Z141,Z4089,Z141,Z141⟩,Z1106,Z2205,Z2999⟩,⟨(R u26 Z443 26),(R (R Z1366 u28 28) u155 155),Z2427,Z3320⟩,⟨(R (R Z625 u5 5) u29 29),(R Z1734 u2 2),Z2647,Z3696⟩,⟨Z799,(R u37 (R u7 Z1974 7) 37),Z2815,Z3968⟩⟩,⟨⟨⟨Z186,Z4116,Z186,Z186⟩,(R u7 Z1148 7),Z2264,(R u121 Z3041 121)⟩,⟨Z496,(R (R (R Z1443 u90 90) u96 96) u124 124),Z2470,Z3388⟩,⟨(R Z700 u110 110),Z1819,(R u50 Z2663 50),Z3816⟩,⟨Z917,Z2050,Z2850,Z3989⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4138,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1200,Z2333,(R (R (R Z3209 u94 94) u110 110) u125 125)⟩,⟨(R (R Z541 u67 67) u73 73),Z1553,(R u121 Z2525 121),Z3506⟩,⟨(R u71 Z736 71),Z1867,(R u37 Z2714 37),(R Z3901 u22 22)⟩,⟨Z961,(R u57 Z2083 57),Z2902,(R Z4010 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z4069 u96 96),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1019,(R Z2168 u110 110),(R u121 Z2932 121)⟩,⟨(R u71 Z367 71),(R u30 (R u26 Z1293 26) 30),Z2394,(R Z3263 u125 125)⟩,⟨Z588,(R u30 Z1609 30),(R Z2618 u179 179),Z3645⟩,⟨Z775,(R u37 Z1910 37),Z2793,Z3951⟩⟩,⟨⟨⟨Z161,Z4101,Z161,Z161⟩,(R Z1124 u94 94),Z2219,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u26 Z450 26),Z1381,Z2435,Z3324⟩,⟨(R (R Z647 u69 69) u73 73),(R u66 Z1756 66),(R u50 Z2651 50),Z3742⟩,⟨(R Z809 u96 96),(R u101 (R u71 Z2000 71) 101),Z2829,Z3972⟩⟩,⟨⟨⟨Z287,Z4122,Z287,Z287⟩,(R u71 Z1165 71),(R Z2274 u124 124),(R u57 Z3116 57)⟩,⟨Z503,(R u93 Z1487 93),(R Z2482 u110 110),Z3425⟩,⟨(R (R Z704 u94 94) u110 110),Z1831,(R u60 Z2667 60),Z3823⟩,⟨Z922,Z2054,Z2862,Z3994⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4143,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1205 u22 22),Z2341,Z3227⟩,⟨Z548,Z1562,(R u50 Z2551 50),Z3546⟩,⟨(R u71 Z745 71),(R u37 Z1875 37),(R u101 Z2736 101),Z3921⟩,⟨Z973,(R u121 Z2102 121),Z2908,(R Z4016 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R Z4074 u96 96),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1023,Z2185,(R u121 Z2937 121)⟩,⟨Z386,Z1341,Z2409,Z3304⟩,⟨Z594,(R u37 (R u1 Z1672 1) 37),Z2633,Z3663⟩,⟨Z779,(R u101 Z1934 101),(R Z2800 u114 114),Z3956⟩⟩,⟨⟨⟨(R u66 Z178 66),Z4106,(R u66 Z178 66),(R u66 Z178 66)⟩,(R Z1128 u94 94),Z2250,(R u57 Z3013 57)⟩,⟨(R u26 Z459 26),Z1388,Z2450,Z3351⟩,⟨(R u30 Z664 30),Z1787,(R u60 Z2655 60),Z3749⟩,⟨(R Z833 u145 145),Z2026,Z2834,Z3978⟩⟩,⟨⟨⟨(R u66 Z291 66),Z4128,(R u66 Z291 66),(R u66 Z291 66)⟩,(R u71 Z1172 71),(R u37 Z2284 37),(R u30 Z3167 30)⟩,⟨Z514,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2486,Z3445⟩,⟨(R u7 Z714 7),(R (R Z1843 u44 44) u164 164),Z2692,Z3866⟩,⟨Z932,Z2060,(R (R Z2880 u64 64) u184 184),(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z334,Z4149,Z334,Z334⟩,Z1215,Z2345,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1574 u29 29),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3601⟩,⟨(R u71 Z751 71),(R u37 Z1885 37),Z2753,Z3931⟩,⟨(R (R Z994 u28 28) u148 148),Z2126,(R u57 Z2919 57),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4079,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1053,(R (R Z2194 u44 44) u171 171),(R u121 Z2944 121)⟩,⟨(R u1 Z402 1),(R (R Z1362 u28 28) u155 155),Z2415,(R (R Z3316 u96 96) u124 124)⟩,⟨Z598,Z1723,Z2643,Z3670⟩,⟨Z788,Z1958,Z2808,(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u66 Z182 66),Z4112,(R u66 Z182 66),(R u66 Z182 66)⟩,(R u7 Z1137 7),Z2256,(R u121 Z3037 121)⟩,⟨(R u66 Z481 66),Z1392,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3382⟩,⟨Z679,(R (R Z1813 u67 67) u97 97),(R u50 Z2659 50),Z3756⟩,⟨(R u50 (R u26 Z873 26) 50),Z2031,Z2841,(R Z3984 u96 96)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4132,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1187,(R u101 Z2317 101),(R (R Z3205 u110 110) u125 125)⟩,⟨Z526,(R u30 (R u26 Z1513 26) 30),(R u57 (R u50 Z2493 50) 57),Z3475⟩,⟨(R u7 Z723 7),Z1858,(R (R Z2699 u114 114) u124 124),Z3871⟩,⟨Z943,(R u57 Z2070 57),Z2887,(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4160,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1227,Z2353,Z3244⟩,⟨Z576,(R u93 Z1591 93),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3610⟩,⟨Z764,(R u101 Z1895 101),(R u50 Z2764 50),Z3940⟩,⟨Z1001,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2923 57),Z4043⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2290328 ok2290328)
