import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 15436734566) (lf 2113570) (lf 2113570)) (lf 6936768500368374268044) (lf 999917878962077846) (lf 8389615675)) (node (lf 2214731789) (lf 12349530278) (lf 9371954918371161129118) (lf 3162383)) (node (lf 121506840682637) (lf 9445602263833815416992) (lf 7584161893) (lf 3252619)) (node (lf 6778298403) (lf 5436448837) (lf 8855504637150434525356) (lf 138550008840236))) (node (node (node (lf 13221798021) (lf 138553498501216) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 4501428942933745877018) (lf 17249050813)) (node (lf 14027202705) (lf 4501284809600976371738) (lf 141302345474209) (lf 3178789)) (node (lf 6375596055) (lf 1630279) (lf 1925227) (lf 15301927012)) (node (lf 1324114368627269666) (lf 15906480269) (lf 140203907735787) (lf 13087752250))) (node (node (lf 13490135177) (lf 11216124826914795126800) (lf 139103053766813) (lf 140754603065566)) (node (lf 118209782210711) (lf 1135011022429847708) (lf 59930162274341) (lf 3350935)) (node (lf 106113677910173) (lf 468418346611163144) (lf 68726792478821) (lf 15302066276)) (node (lf 15637815433) (lf 53331750363153) (lf 508967238280806448) (lf 123158187999296))) (node (node (lf 647185) (lf 132504104607889) (lf 69825498701855) (lf 1157563658807279808)) (node (lf 155035032076315) (lf 69823216672799) (lf 495453140528185382) (lf 3211601)) (node (lf 8265006124671624741008) (lf 876621) (lf 132507057873125) (lf 15436316774)) (node (lf 129205167038635) (lf 6107619411) (lf 8892402629997261095088) (lf 13422420040)))) (node (node (node (node (lf 1597573) (lf 16913129596) (lf 1597573) (lf 1597573)) (lf 8707709974640019669132) (lf 119311441666201) (lf 8255266875)) (node (lf 5435957257) (lf 12282282134) (lf 53332689952801) (lf 3293455)) (node (lf 8117414157133615939724) (lf 5167980613) (lf 13282160193960349040712) (lf 1245319)) (node (lf 15369281699) (lf 7315497029) (lf 62129856929895) (lf 13087719478))) (node (node (node (lf 1368199) (lf 138553766936676) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 122060556427418) (lf 69827243663455)) (node (lf 1237015) (lf 103366643761306) (lf 9445746397716005191840) (lf 3227943)) (node (lf 10805829783) (lf 1468229559387799623) (lf 8255299691) (lf 17046757502)) (node (lf 12282355879) (lf 647239) (lf 140203773485287) (lf 117660227125306))) (node (node (lf 95117487743109) (lf 12953460911) (lf 139103053652125) (lf 141304359002305)) (node (lf 101715094462601) (lf 69823350956091) (lf 486444291670442020) (lf 3342661)) (node (lf 123708011454623) (lf 128107132035271) (lf 62129722662989) (lf 17046896766)) (node (lf 1044931881714614408) (lf 132505178579145) (lf 132507192107217) (lf 138551351017536))) (node (node (lf 1216014783430770704) (lf 3959873587) (lf 105785658228184424664121374) (lf 3227907)) (node (lf 120407194837147) (lf 4362584112) (lf 130857454854310) (lf 3244383)) (node (lf 2885984291) (lf 1486246157188972620) (lf 130307900350637) (lf 100067101294636)) (node (lf 1053937981860438178) (lf 6174687300) (lf 1007715) (lf 125357748158536)))) (node (node (node (node (lf 1597587) (lf 125358687682646) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 123159866572952) (lf 68727732019293)) (node (lf 2951695242168969035784) (lf 12953526425) (lf 53332488618016) (lf 3277079)) (node (lf 2214846491) (lf 125907840344261) (lf 132506789404873) (lf 12483354682)) (node (lf 15369281669) (lf 14832771277) (lf 62129856897071) (lf 117659958689846))) (node (node (node (lf 84122371432581) (lf 139653412798566) (lf 84122371432581) (lf 84122371432581)) (lf 35737416622125) (lf 8389369947) (lf 69827176546398)) (node (lf 87421443301523) (lf 139101174472891) (lf 6913040483) (lf 3195179)) (node (lf 14966579351) (lf 8486466157489704943750) (lf 16040960235) (lf 12483493946)) (node (lf 8486322024707295297670) (lf 1695943) (lf 9372022478413690945710) (lf 131953878499386))) (node (node (lf 95118293049477) (lf 11879686289) (lf 1135028616763637916) (lf 141304224686305)) (node (lf 119309428007049) (lf 69823350956079) (lf 1062977070777794724) (lf 3342663)) (node (lf 106113677893777) (lf 8560262142083443769540) (lf 62129722466349) (lf 12886179904)) (node (lf 1400875) (lf 132506252353737) (lf 132507192074417) (lf 1695939))) (node (node (lf 1695889) (lf 409636) (lf 140202833862871) (lf 3293443)) (node (lf 102815008776339) (lf 141300197728433) (lf 130857387475110) (lf 3211625)) (node (lf 3615787041520735256611) (lf 1925325) (lf 132507057823917) (lf 109962706092076)) (node (lf 59926403964965) (lf 51682885648406) (lf 811059) (lf 139651399532616)))) (node (node (node (node (lf 11074084997) (lf 139652339056726) (lf 11074084997) (lf 11074084997)) (lf 4228243499) (lf 8255152219) (lf 68727664902236)) (node (lf 10805715081) (lf 549473243359494186) (lf 123710025179345) (lf 3178785)) (node (lf 2080595991) (lf 1026932878649893058) (lf 16175145189) (lf 1105999)) (node (lf 30239724199971) (lf 15906480325) (lf 110620845065368920025317422) (lf 131953610063926))) (node (node (lf 13490004101) (lf 62126769446957) (lf 8389369933) (lf 141304358887647)) (node (lf 118208171548823) (lf 106115557073053) (lf 6913024035) (lf 3244337)) (node (lf 53330676293649) (lf 468418346611163204) (lf 1941613) (lf 1245263)) (node (lf 12416508041) (lf 62127843418185) (lf 62129856946225) (lf 109964048269376))) (node (node (lf 918820095555379332) (lf 132503030833297) (lf 69825498701915) (lf 1157564759124345056)) (node (lf 972878684850667656) (lf 69823216705591) (lf 61029808136231) (lf 3260747)) (node (lf 123705863905425) (lf 8560262142083443769480) (lf 68726792233005) (lf 1695900)) (node (lf 10994736881380318609451) (lf 8855378520966094717072) (lf 141303419314385) (lf 15436636262))) (node (node (lf 1695903) (lf 34088551858214) (lf 122610245099679) (lf 3211529)) (node (lf 981886983952621714) (lf 1153027620096901296) (lf 57731273498697) (lf 3244399)) (node (lf 93469629776035) (lf 1925315) (lf 139104127590605) (lf 123156845821996)) (node (lf 97318390292645) (lf 122060287959238) (lf 2064612) (lf 15034081376))))) (node (node (node (node (node (lf 1106053) (lf 16107044943) (lf 1106053) (lf 1106053)) (lf 8707709976289488486564) (lf 122060220711062) (lf 8523833451)) (node (lf 5435957261) (lf 12349530262) (lf 1843297) (lf 3211535)) (node (lf 846764701413228684) (lf 1614019) (lf 62129454227529) (lf 3187075)) (node (lf 6778363941) (lf 6241787981) (lf 9298240007368015970476) (lf 139649520484396))) (node (node (node (lf 882795696314450053) (lf 139653010145376) (lf 882795696314450053) (lf 882795696314450053)) (lf 11879702699) (lf 14967087323) (lf 16980484317)) (node (lf 7674638256168252833928) (lf 12617998506) (lf 141302345441489) (lf 3227941)) (node (lf 6375858207) (lf 56630687899719) (lf 7449976939) (lf 15436144742)) (node (lf 11745419427) (lf 8707854109071898083468) (lf 140203907735783) (lf 109963645616186))) (node (node (lf 1155085) (lf 11879702701) (lf 139103322218701) (lf 17114710238)) (node (lf 6715326495144419672198) (lf 35738356244535) (lf 486445941139456068) (lf 3178821)) (node (lf 123705863954589) (lf 468418346611146760) (lf 59930565189677) (lf 15436284006)) (node (lf 15637880969) (lf 62127843385361) (lf 508967238012370992) (lf 125357211287616))) (node (node (lf 385055) (lf 450611) (lf 69825364451415) (lf 3162371)) (node (lf 155037179559963) (lf 96114251522628260181950494) (lf 495452590436827174) (lf 3244369)) (node (lf 8265006124671490523280) (lf 745551) (lf 139104396091627) (lf 16107405424)) (node (lf 129205167055019) (lf 761939) (lf 9445818464107209818288) (lf 13893173320)))) (node (node (node (node (lf 1204359) (lf 17046683727) (lf 1204359) (lf 1204359)) (lf 8707709976289488437388) (lf 123709622395033) (lf 8255135803)) (node (lf 3288604689) (lf 12953526455) (lf 53332622934096) (lf 3326223)) (node (lf 990895282651873420) (lf 6778593349) (lf 132506789404901) (lf 1278087)) (node (lf 125905692565667) (lf 7315628109) (lf 69826572574827) (lf 109963377180726))) (node (node (node (lf 1630343) (lf 139653278580836) (lf 1630343) (lf 1630343)) (lf 16040452263) (lf 1810525) (lf 69827243663423)) (node (lf 47832447049751) (lf 12550750362) (lf 9445746397716005126304) (lf 3260711)) (node (lf 14966595743) (lf 127008023060679) (lf 7449960491) (lf 1278104)) (node (lf 15503581351) (lf 778319) (lf 140203773485231) (lf 123157785346106))) (node (node (lf 95118293082253) (lf 16174686383) (lf 1135030266232520908) (lf 141304358904033)) (node (lf 119307280507017) (lf 35738356211759) (lf 486445941139210276) (lf 3211591)) (node (lf 88521223381137) (lf 128107668906183) (lf 62129722662957) (lf 11544002604)) (node (lf 1044936279761125512) (lf 114912724066449) (lf 132507192107185) (lf 139650862661696))) (node (node (lf 1187975) (lf 3691405347) (lf 105785658223678075989245982) (lf 3252619)) (node (lf 102814874558611) (lf 4362584096) (lf 1071984270166769830) (lf 3277151)) (node (lf 6644080675) (lf 1695949) (lf 139104127639725) (lf 102266124582956)) (node (lf 1053944579064422562) (lf 1761367) (lf 1007699) (lf 126457259802696)))) (node (node (node (node (lf 1597603) (lf 126458199326806) (lf 1597603) (lf 1597603)) (lf 4228259887) (lf 1794139) (lf 68727664902236)) (node (lf 9731940489) (lf 105565532897432) (lf 123710025212121) (lf 3326231)) (node (lf 2214846487) (lf 112713432342661) (lf 16175145191) (lf 12886007872)) (node (lf 125905692565637) (lf 15906513101) (lf 69826572574767) (lf 123157516910646))) (node (node (node (lf 9731907717) (lf 138554572243056) (lf 9731907717) (lf 9731907717)) (lf 62125695688749) (lf 6510321741) (lf 69827176546366)) (node (lf 100615582834835) (lf 103916399599773) (lf 7181475939) (lf 3244331)) (node (lf 999887088878043286) (lf 1646665) (lf 15906726059) (lf 12886147136)) (node (lf 11879637157) (lf 1827023) (lf 1974385) (lf 138550948364346))) (node (node (lf 112710479093893) (lf 16174686381) (lf 1135030266232406172) (lf 141304224686273)) (node (lf 828750302635278472) (lf 69823350956063) (lf 1892455) (lf 3162443)) (node (lf 123705863938193) (lf 7969930299079227113608) (lf 68726792429645) (lf 1597596)) (node (lf 32438613270563) (lf 123709085524113) (lf 141303419363537) (lf 14362894422))) (node (node (lf 1302663) (lf 1499191) (lf 123710025162911) (lf 3326211)) (node (lf 120409073901723) (lf 141300197695649) (lf 1908841) (lf 3178861)) (node (lf 11208532131) (lf 1794255) (lf 139104396091597) (lf 11543371820)) (node (lf 59926672416805) (lf 47834259308566) (lf 679987) (lf 14362001487)))) (node (node (node (node (lf 13221568645) (lf 125359358771296) (lf 13221568645) (lf 13221568645)) (lf 7449468971) (lf 6241869851) (lf 8389492828)) (node (lf 11879456905) (lf 549473243359494170) (lf 123710025179297) (lf 3211553)) (node (lf 4228112411) (lf 918844288368394372) (lf 15638241481) (lf 1695879)) (node (lf 56628540137507) (lf 13758931085) (lf 110621361578709332567638062) (lf 138550679928886))) (node (node (lf 10268844169) (lf 62125695672337) (lf 12839492374438441861196) (lf 140754603065566)) (node (lf 118209782161559) (lf 139101174472877) (lf 7181459491) (lf 3260721)) (node (lf 1297071879269629968) (lf 360328107062231048) (lf 62129722712165) (lf 1695896)) (node (lf 15637733513) (lf 62128917192781) (lf 62129856913457) (lf 12885549120))) (node (node (lf 918828891648401540) (lf 12953460881) (lf 53332690034719) (lf 1157564759124345024)) (node (lf 7969822190145161576584) (lf 69823216705583) (lf 495453140528414790) (lf 3293515)) (node (lf 123708011454617) (lf 8560262142083443753096) (lf 110016382146554406048989228) (lf 14362574934)) (node (lf 102816082665643) (lf 8855446076609906966672) (lf 141303419314353) (lf 16107724912))) (node (node (lf 1695919) (lf 34088551858198) (lf 140202699612319) (lf 3227913)) (node (lf 88521223397517) (lf 1153027620096901280) (lf 7584161895) (lf 3285391)) (node (lf 1351717) (lf 1925339) (lf 139104127590573) (lf 125355869110316)) (node (lf 97318390292621) (lf 999917878962077846) (lf 8523849851) (lf 15301640271))))) (node (node (node (node (node (lf 1204357) (lf 16107823216) (lf 1204357) (lf 1204357)) (lf 8707655931444491223180) (lf 123709622509769) (lf 8523833435)) (node (lf 2214731785) (lf 101167352037526) (lf 53332690051153) (lf 3244303)) (node (lf 990879889489084556) (lf 1630403) (lf 7047258185) (lf 3219847)) (node (lf 1315106069726666786) (lf 7315529805) (lf 9298226494919463764140) (lf 102266795671606))) (node (node (node (lf 1122439) (lf 126459138850916) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 14832853147) (lf 1153060608667254972)) (node (lf 10403111059) (lf 12617998490) (lf 9445746397716005191888) (lf 3309861)) (node (lf 3468267126628559306774) (lf 1468220762757857351) (lf 7315742819) (lf 16107233392)) (node (lf 12282290339) (lf 1695823) (lf 132507192058031) (lf 12482895930))) (node (node (lf 147339658526733) (lf 106114751783085) (lf 123709890863261) (lf 141304359002353)) (node (lf 101715631349911) (lf 35738356244527) (lf 486445941139456036) (lf 3195205)) (node (lf 106113677910169) (lf 110514274869385) (lf 68726792478765) (lf 16107372656)) (node (lf 828759099600830600) (lf 62128917192721) (lf 508966138500743216) (lf 126456722931776))) (node (node (lf 647199) (lf 483379) (lf 69825364418591) (lf 3187075)) (node (lf 87421711769747) (lf 1581121) (lf 131407143297191) (lf 3277149)) (node (lf 1335331) (lf 876623) (lf 132507057873069) (lf 16912711804)) (node (lf 129205167022243) (lf 680005) (lf 9445818464106941382832) (lf 117661166649416)))) (node (node (node (node (lf 1335431) (lf 17047347326) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 123159866687688) (lf 114248139091603012690067514)) (node (lf 5436088337) (lf 106115288719513) (lf 53332622934048) (lf 3211543)) (node (lf 990895282853224588) (lf 6778626117) (lf 128108608659657) (lf 11543830572)) (node (lf 11611185285) (lf 7315496973) (lf 62129856929839) (lf 12214460470))) (node (node (node (lf 1122313) (lf 131956831289446) (lf 1122313) (lf 1122313)) (lf 1071953480082866342) (lf 6510321755) (lf 69827243532351)) (node (lf 152835740385303) (lf 106115557187757) (lf 9445746397715736690848) (lf 3309863)) (node (lf 10671579287) (lf 7896134315035445444742) (lf 7181459499) (lf 11543969836)) (node (lf 15503646887) (lf 909391) (lf 140203773452463) (lf 125356808634426))) (node (node (lf 112710479126669) (lf 132504104607919) (lf 1008927827197264028) (lf 141304358904001)) (node (lf 119307817394313) (lf 35738356211743) (lf 15638241477) (lf 3227975)) (node (lf 106113677893785) (lf 128107668906181) (lf 68727060930637) (lf 12215091254)) (node (lf 1044936280432230536) (lf 132506252353741) (lf 141303419363561) (lf 13423370312))) (node (node (lf 1302673) (lf 3959840803) (lf 123710025195735) (lf 3260675)) (node (lf 120407060603027) (lf 35738289045536) (lf 127558852591782) (lf 3318163)) (node (lf 2886000675) (lf 1679555) (lf 139104396091621) (lf 105564659515436)) (node (lf 1417261) (lf 52232641372183) (lf 1007667) (lf 131954818023496)))) (node (node (node (node (lf 873787397950718084) (lf 131955757547606) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449485359) (lf 6376104027) (lf 8389607532)) (node (lf 10805715085) (lf 1531963) (lf 123710025212113) (lf 3195163)) (node (lf 4228128799) (lf 125907571875973) (lf 15638257865) (lf 1597575)) (node (lf 1026915284114751620) (lf 14027432077) (lf 69826438324327) (lf 125356540198966))) (node (node (node (lf 10268778629) (lf 139654083887216) (lf 10268778629) (lf 10268778629)) (lf 62126769446959) (lf 8389402717) (lf 69827176415294)) (node (lf 118207768879251) (lf 139100906021037) (lf 6778806307) (lf 3309867)) (node (lf 1318945) (lf 44535120453701) (lf 16040943787) (lf 1597592)) (node (lf 15637733541) (lf 1958095) (lf 62129856946281) (lf 139650460008506))) (node (node (lf 112711552835717) (lf 106114751766673) (lf 1826911) (lf 141304224555201)) (node (lf 972865490711134344) (lf 34638576148527) (lf 61029942616135) (lf 3195211)) (node (lf 123708011454621) (lf 8560226109437932765320) (lf 68726792429613) (lf 13423050824)) (node (lf 58827831877675) (lf 132505178546321) (lf 141303419363505) (lf 15033983072))) (node (node (lf 1433735) (lf 34638307680279) (lf 140202833862815) (lf 3350935)) (node (lf 120409073868947) (lf 141300197630113) (lf 62129454243941) (lf 3309933)) (node (lf 11476967587) (lf 1925327) (lf 139104396091565) (lf 13892943916)) (node (lf 216197523944275980) (lf 51682885550102) (lf 67076786634802) (lf 14362992726)))) (node (node (node (node (lf 11074117765) (lf 126458870415456) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 8255168603) (lf 17249050861)) (node (lf 14026940553) (lf 549473243359428634) (lf 141302345474265) (lf 3277089)) (node (lf 6375596059) (lf 1026930679425286276) (lf 16175145161) (lf 14362402902)) (node (lf 56628540203047) (lf 15906611405) (lf 110621361574202983892762670) (lf 139650191573046))) (node (node (lf 110511187435657) (lf 62126769446929) (lf 139103322218715) (lf 17181958382)) (node (lf 100615985488019) (lf 139101174472861) (lf 1876069) (lf 3326257)) (node (lf 1297089471455674384) (lf 3837283095438648967176) (lf 68727060930667) (lf 14362542166)) (node (lf 11879620745) (lf 53331750395921) (lf 508967238281003088) (lf 13893107776))) (node (node (lf 253969) (lf 16174817457) (lf 69825498701911) (lf 1157564759124213952)) (node (lf 972878685320454280) (lf 69823216705567) (lf 495453140528414758) (lf 3342667)) (node (lf 123708011454609) (lf 647245) (lf 110016824881924623630434348) (lf 15033663584)) (node (lf 129204361732267) (lf 712787) (lf 9445818464107210014928) (lf 16913031292))) (node (node (lf 927837191354318982) (lf 30239925518358) (lf 140202699579551) (lf 3326217)) (node (lf 121506840682651) (lf 1153027620096835744) (lf 62129454243913) (lf 3309935)) (node (lf 3020202019) (lf 1053962173398220994) (lf 130307497500845) (lf 126455380754476)) (node (lf 130303739125901) (lf 122060287959190) (lf 8389615723) (lf 15302516836))))) (node (node (node (node (node (lf 1335429) (lf 16912449615) (lf 1335429) (lf 1335429)) (lf 8707709976289488486540) (lf 123709622509721) (lf 8523833403)) (node (lf 3288473609) (lf 101167352037526) (lf 53332690051105) (lf 3260687)) (node (lf 990895282853224602) (lf 1613893) (lf 7584161865) (lf 3277179)) (node (lf 11611185315) (lf 6241755205) (lf 1957999) (lf 105565330604086))) (node (node (node (lf 1237127) (lf 131956697071716) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 14967070875) (lf 2089087)) (node (lf 10335994003) (lf 103366643761306) (lf 8302034753247350751392) (lf 3211559)) (node (lf 10805829787) (lf 1468229558850879559) (lf 7449960547) (lf 16912539772)) (node (lf 15503515811) (lf 663631) (lf 140203907735727) (lf 13893058618))) (node (node (lf 86321394720901) (lf 132503030849709) (lf 139103322218653) (lf 141304359002337)) (node (lf 119307817394327) (lf 35738356244511) (lf 468429893160960036) (lf 3227973)) (node (lf 123705863954585) (lf 119311039013063) (lf 68727060930661) (lf 16912679036)) (node (lf 1044936280432230564) (lf 101553901283135817486237712) (lf 132507192107241) (lf 131954281152576))) (node (node (lf 647215) (lf 417827) (lf 105784551419033653416149022) (lf 3195139)) (node (lf 102815008792731) (lf 35738356162593) (lf 130857454854342) (lf 3211615)) (node (lf 2617548835) (lf 876635) (lf 139104127639781) (lf 17046929534)) (node (lf 837765199746654370) (lf 761925) (lf 9445818463007429755056) (lf 123158724870216)))) (node (node (node (node (lf 1335443) (lf 123159664394326) (lf 1335443) (lf 1335443)) (lf 3288719403) (lf 123159866687640) (lf 2072701)) (node (lf 5436219409) (lf 12416639129) (lf 53332622835744) (lf 3227927)) (node (lf 1302559) (lf 1459221259950293061) (lf 15638257893) (lf 12214919222)) (node (lf 15369347237) (lf 14027432133) (lf 69826572574823) (lf 13893025846))) (node (node (node (lf 17716871177) (lf 138553901154406) (lf 17716871177) (lf 17716871177)) (lf 1450033) (lf 68725987057755) (lf 69826438225983)) (node (lf 152837887868951) (lf 106115557187741) (lf 9445746396616225063072) (lf 3326247)) (node (lf 14966579355) (lf 8486430125394151096454) (lf 4501501009324950700074) (lf 12215058486)) (node (lf 127005875364007) (lf 1712335) (lf 8855513644349823500462) (lf 126456320278586))) (node (node (lf 112711552868493) (lf 12953460909) (lf 1135030266232520860) (lf 141304358772929)) (node (lf 119309428072601) (lf 69823350956087) (lf 130307497435301) (lf 3260743)) (node (lf 123705863938201) (lf 128107668971721) (lf 68727060930605) (lf 12483526714)) (node (lf 1044936280432214152) (lf 132505178579089) (lf 132507192074449) (lf 1597519))) (node (node (lf 1433745) (lf 417829) (lf 140202833862875) (lf 3285391)) (node (lf 120409073885339) (lf 4362469408) (lf 1071984270166769830) (lf 3342687)) (node (lf 6644097059) (lf 1794253) (lf 132507057823949) (lf 13087637548)) (node (lf 59926672416811) (lf 51682885648454) (lf 811091) (lf 138551887888456)))) (node (node (node (node (lf 9463472261) (lf 138552827412566) (lf 9463472261) (lf 9463472261)) (lf 3154468903) (lf 6241869907) (lf 8389607516)) (node (lf 14026940557) (lf 279255615845777434) (lf 123710025212065) (lf 3244315)) (node (lf 6375612447) (lf 125907840311429) (lf 132506789388489) (lf 13422878792)) (node (lf 1368103) (lf 14832738501) (lf 69826438291503) (lf 126456051843126))) (node (node (node (lf 110511187370117) (lf 139654889193596) (lf 110511187370117) (lf 110511187370117)) (lf 35737416605713) (lf 68725987057741) (lf 69826371108926)) (node (lf 100615985504407) (lf 139100906021021) (lf 7181492323) (lf 3178801)) (node (lf 53330676293663) (lf 57729796874309) (lf 130857723322538) (lf 13423018056)) (node (lf 11879637129) (lf 1712209) (lf 62129856946257) (lf 13087801408))) (node (node (lf 112711552966797) (lf 132504104607917) (lf 53332690034775) (lf 141303419248833)) (node (lf 972878685320454294) (lf 34638576148511) (lf 61029808365639) (lf 3244363)) (node (lf 106113677861009) (lf 8560262138234951729288) (lf 59930162339885) (lf 1278031)) (node (lf 10994736874783114616866) (lf 8265082710607389065360) (lf 132507057856721) (lf 15302418532))) (node (node (lf 1433759) (lf 34638307581975) (lf 140202699612375) (lf 3178761)) (node (lf 981871590655615122) (lf 869298094524989600) (lf 7047274597) (lf 3211631)) (node (lf 11476983971) (lf 1794243) (lf 132507057627309) (lf 117659287601196)) (node (lf 486415151055323172) (lf 122609976533143) (lf 2072805) (lf 15033172047)))) (node (node (node (node (lf 13221601413) (lf 131956428636256) (lf 13221601413) (lf 13221601413)) (lf 7449468967) (lf 6376087579) (lf 17249050845)) (node (lf 11879587985) (lf 549471593488007194) (lf 141302345474257) (lf 3326241)) (node (lf 4228112407) (lf 1026932878448541828) (lf 1080992019110461640) (lf 15033491552)) (node (lf 1324087980348203042) (lf 14832738445) (lf 132507192090855) (lf 105565599039546))) (node (node (lf 13490069641) (lf 11215908654132681342992) (lf 123709890977949) (lf 17181958366)) (node (lf 118209782145171) (lf 139100905906333) (lf 59930162520101) (lf 3277119)) (node (lf 88521357631641) (lf 468414498119122952) (lf 62129722712109) (lf 15033630816)) (node (lf 15637880997) (lf 62128917192777) (lf 508967238281003056) (lf 117660629778496))) (node (node (lf 385041) (lf 16174686353) (lf 53332690001951) (lf 1157564758318907584)) (node (lf 1269787) (lf 69823216672815) (lf 468430992672604198) (lf 3178833)) (node (lf 8265006124671624773784) (lf 745549) (lf 110016824868412175078228012) (lf 15302099044)) (node (lf 102815948431523) (lf 745555) (lf 9445818464107210014896) (lf 17047249022))) (node (node (lf 1187857) (lf 101167352037526) (lf 8265145767599913156766) (lf 3244301)) (node (lf 121506572230797) (lf 1153027619828400288) (lf 7047274569) (lf 3342703)) (node (lf 55528357404707) (lf 1679437) (lf 139104127393965) (lf 131952938975276)) (node (lf 130304007577741) (lf 118761685827734) (lf 8389615707) (lf 15435874383))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c2439d828b0c7e125c23a82ff115b096c45648bf851e22fc0ad86bf05fe092431f8495092625da4dfc40708e226ee05d83fc917f22fc4bfc4970c7d22fe3db8713117e0a3c4e380dc917f0a3c01a8283050202cc45f48538856192c4bf46d388a610ac42986d312ff193c4df46d388a625fc429842b1376214c229842b137e056c14886d304b609244bb89c7892618fa4bbc4ad076611d403e8027004a036a429c4530c9625dc12e88530da7056c36949c18076028a429c9c104ba1cbc13188530e761cd43258423138e179c2f2839d0b420df24e3c51904e2060c3a049c18c9625fe24a863e92ef1e1c4bb875090c30dc4430497788a61ef43db8445087e0df42d082630c9621cc3e185190ac2177424a863a88a710ac4bb89c10a32114c4de817b060e25fc26849c3876a0ebc2f249c192ee10ac4e189c713821d024e3c64d0c1e113c4e2c14d13470a444d149c38f8627060c18452937f26a43e349bb93521d124bbc42b137605f430b861b0ab2153c4018976937b185c2f583e8937710ac22949b987ba0fca4dbc5550a9e209a4dac36d06ee112a4d9c959102526c61df85c4935f06ac2d684e888a723dc138444f88a60dbc22749ad850206a403e89ab816e0a0a4d4c54f0c35269e0d68284934b17ec30b49a384ba0bfa388c71100f92686054845507f9267e29a81e8933b061c0ef82009337061c0d381df02f126660c3818d002a03ac08349978356169427443e187c2115c1f749958bf618d24c9c04b132523fe47a88ff1327052c08649918e06198c00046c78e021b1a4c7c547131b10d430d498b842209e24c4c041039917e630785f88cf71c0433d49878b46139a4c2c28b115d260e12782f893031b741b4497f8a72186a4bec26304f925ee1e0834092f306a414049778bfe17f4431497580820d5a4b9c4fd12e2137c26d819b0b12218a4b8c4b70972218a4b7c32b09cd25b6131827092d70c2c4a94969877e0d0a4b3c32309bd259612a824500f9258e1f6834090ab08fc42a806892c308e417746838d0601a24afc4b109b5257609780f892b715fc4a24959835a0a024abc3bf09211b5e36b836892ab0f741f449538962130a4a8c0bb07fd140e18585030995253e05d8282929b02ec4a5c28f0505252615e814d0c4a0e84086494784ba179a36cc1a5050119be1b4866f0db1251602b820a9287089c0bb81ea928318642f484c4927f170c19c8587064213c249ec2b503c2082243fc14710fd1436195850d09d924ee2a7885e9273143c0e34937898a17a430a4935873a14cc1be46bf82ae096c36942e380d20b8c34386fb0d7d24ce2a38614813f027c03e418b8326062c00a493181720ff2497c5a1125b158c2ee492b8b3e139a494c46d07f1249e05b807c924b04d4175492382f609c2490c24b00f9247e28e85e6923b007c06a83f706a50936130824d00f91b4e14882fe844b027c112807c8ccb19943698368923702ec46149198962131248bc279033a066c43449158e0a199a489c23d12230f142e2490f86621454196490d854a109c32141638bf618520afc15f00da058a485c087010a0bb2293c5230a4e130a240c12f084e1202484c3dd07e1241e19f80890671241625884dc9207181c14c49018bda18d247fc04b11e923f62d3824b0bc923ee16c827a9177056c45d48f98486071246dc40b11b523de2f6861691eb23c4479c87b00f923c60ed82a291df076c46e48ed8b1e16f2475c32b080523a60ed807c91cf03ac05348e58daa0da2471c5150f892386073813291bf11c431f48dd81ce01f246dc14f01a919d633a86dc91b3117431a48d7824e0a9246ac447029e234e1e8840b095d234632482fa82e707340b981ce919f10d424848cd84a6063c0e748cb8312072a464c2530aea179a463c1ad039523162d1863c8d9f1bec36748c386560ffa460c5fb0aaa185245fc1a5002922f630086169177195418048b9916e1f0a0d1c1a3039122de25884f7098d22d600a88b386060c141ab48b18402080c1d08058915f06a413f48ad849201f20cac1cf039a05cc0ca48ab86b20d5c1c7831e91530f4432b85e6914f0cac27648a58d1a1a5638286949147228c12782530f8d228e3b6825d0efd22860c7851b0391227e0c781c48d631c14358489d8522093c0e2489b87a20d623d0c7a10e22005244cc6470f81225e205815b01b5222e44587e8912b09742f246ab8df61aaa449c12f01ed224616c8634911f01a41b486830e0a1b52446c2cf05d1222e28c87ec9113143c2744887825a02940614885835a13b2441c445087e0df2440c27102f6073a43fc15900f921f612e814505fd21ee07382a490f310ac30d48778096082a43ac6d10d1701a433a868a90e7060c13848718162029a437c177036121b612f803b039921ae105820702ea07aa434c00100d2199c382868290cf0004335c66b0cd12196132827090c700041b486690e021b5a430c37b08a1217e300861490bb000433a867290b7094c2ef48598116215e034824110ab1a0438186b690a7192c31f485182a6050c03e484f8572055417e484d8b4e18f2425c4f7035a1faa424c513035a0732423c7a30f5a0c2c1f4437986f20052422c5f104f1210e0ce859109b92106055845f059a20fe1f885f304f520f641e882509f6209a41ec50109ee20b241dc7950a021e6241cc23905d1) (q (ReplayFast.packedGroup 6 0x22f2250c60104c609ec14c829b04e205a408c845381c60004335869685eb0da42cc86d50e0a1bda0fcc40b07a2129a0c5c6bb0df61a7204dc4530316026c3b6874b0e5a26d40fc82f50eea1c3425041f98e5a10ac30789cd051a0bdc15781f8936b1cb430789cd051a0bfc38687750c1e2734250c28d04b6092403e80b701a606dc13f41f9917a1daa04dc18b013607e412784a0935b0304141499d884618fa250c9d7094125fe013802905111286307844f08560a2c25082ad133a193c4bf82fe89430bdc25082f8933b22f43da4883851e26b20fcc7510137062c04d81f9049e220a49ac027005209fa388c7a70e21220e15c8155092d07e604d87bd0f6e220c0fc879f11eb0acc4f0484f8b4218f2423c5fb0c31026e04d824f0136062c423802700520a1e1458286908f026c15c860f13ea062c14582f702a205044e8449785160bda04dc09b03f21e7a228c0b7050907e621588bc837b0acc47a409b8c1e1c4c15989f5136a0a8c15288f513ee077c49a80fd01fe03ac2258015072e0e440de81f90136008a0dec1bd041509562b884d0837b0064228418b88a6062c3a5825508a6062c3b7876d092e10ac2228155108e22f43b582af140e193c24e87830bf6184c29c85470ef6267417b872d01ba07040de8035109d281e17d899d85221cb2429c5310c79211e24b845303161dd43b7888304aa1c343b6842b0efe195c4ce89a50f06168442388530c81211e29c8561108d2676229818b0eda125c3bf8155055e228c32b82fc91bb0abc4ce82fc908f18642f58601108d21c607b82a48317062c12a8497140e1cac438842b093d21c639b873b049e1c2439a82b9110621c4504864f11b9281e0c58732940722f43c2418b8316093c2158a0d140e0ae45014a0d849e0ab45014871910607844388206941310ac29c86130bd617ec1f487df0616220c2b4882a8317125c12a842b0f6e1ef43dc87511106053c45e879f05660784438818b041214e42b285690c261f1c3e185e90a0e0c2c261418b85661c4c3db817b020603ac0c587c313cb1414479c30b13b60fa2438c2b313c9125e22984970e5a183c22784530eda10ac45e876b055e1c344fa88f310e12676157887b049921c62298a030ed919d61b486750d3d125e24b824f133a10ac45e88710e6127664ec80689403122c19a83ee93bb0ae4502499d892e093c24b88710e12183c22782b9136a28040a8804b13ee040c22580eb133a0e744a2818d002921c65048496909f0c6c268449784aa1e1c3dc87330f8210ac45e879f0c1e113c4fa84970f8e255c09a8871109d04ee034813b13b31a04381869890e30acc389824304a22832427c60f085622f43cf871310e2213c477c17b12d921c6307844f05660e744fb844a909f113c15989f5136a082c101804b01fe01440ed81df002a21c403e449788a616cc451842b117a1e7c24b884f0bd60fa4183830b0f8623a62b88880909f183c22782b30e2627d421586130a72213c080814b027e23a4103484f889e0acc38988ef13ee00ec225839108a1125e28c89dd0f85095622989d904aa283c396872b049e10ac39d8497093f22f4398449782aa0ae4508884f05ee127c5098303060a125c50ac1c306a5284e4f0888294230ae40aa849d05f9283e30789cd0816282e1488976940f22f43a74a038c1e281a200c32b0801095622989d914161cb412782550856280c01280290e1e22844ee872084ab183c22782b902a20954025803f0206028c21283910895282e30789f5089e114c4ec842b14161c3445e876b141e23ce12d82af049223ca507c42b08a622f43b5860f089e0abc5034a0b93b2093c5054a0d80fa039c15381fb0205282e4ec8a098c1e113c15c8a07939a281614882f68d0f1bec3434a038c1e10ac45e87311403113c15c89f511de03f40a0807d13ff076c15349fd832e27ee0bd81c893f311744ca48ef93ee23bc1ce844a91df27d422789f708960e7c08188ef040d27de21282a493eb0dac1b9844a93e7012c08149cf892e273a228c0a3073e012c228431f86060c7a4f8c027004a1c2c46d870893df14442d185e493db0a4418048dd857207844278245854e091412a88dc93d70cac1fc49d98856276428e851b0f8e1f0c4f1c5470c3527663c3842b117a1e7c229876d13b21d4422289e293d301444f3c18d0411279607f82a893c71ef43db8751087e0acc1be89e183c20a8a4ecc42b117a1e7c43c84530eda183c4ee87c313b21cca4eec26313b9277e2f5861293bb186c4de84c104e1276622782b30856063c26883970896109421189d893b717bc1f284c693b31c4c3db818f09a20c1c18a83e907ba0aa43df81df081200544e3c0b507f921e629c88789103063c268445388a6271c440842b134a1f2a440c88113af10ac4d249d5876a0ec42774881910210ac3a487f113ae1e74146860f139a10ac12e88bd0f6a275417b49d784c626f4183830b1056186c138853902f6146426849d5855e1d9a4e9c0bb01ad220621588f70c2e186c2fd85550e9220ac28b82910082097444049d192f201f24e7c5e50bce0e74298837c939b05340ad844e938f114c21589c7134a20d24e5c4fb0a0e1faa4e4c0a9050d271e21589a892ef010406e48bf855e1d32429c64f092a11d412685e28da711c41fc449786060c141a8445388a61b4c42988bf0e66) (ReplayFast.packedGroup 6 0x5ac2fa4a978b1618ca54ac4390a9a184a1c6c3a70756122a0fbc3a7075a16f2022c1f703ea0e340224a9380a2008a1d1c05707452a4616b827a94bf295452f8a8f8a921a22546c80900260024008876e9517115431a4a298af228a2544c5750afe2a1a2bcc56d0af22a1e40280130012004400a4a29904e1ff42b98013001228a2542c0a905052a0e17082df0d052a06216848c94ff192432a8822913322643e54a7d94f620d4328882294f7191c322881e94f30e9c1d685c294ef09b43ea830e94eb0e9c1d5848e94e7202c32487ba8dcb0eec219848a887719bc372843a94e3199c3534a6f8caa194c40f4a6d94da1f2c32287c694db1924329883494d717dc4154a698dce119a210c3df085a116421042dd8c0e048416e4a67822a045c31a4a65875a0eac3184a638c0e118416e4a618c0e0b6c2c9863294bf2954265830d0d1129762c384e894b7152436b4a5985760bea52bc58f0c61295629d84b30989294e2e184890c6d29462c5853b0b7d0b7616e8634949f03e40824a4d81520a22513c7bd144d285e0048a1694970b4416986708dbf0f1c33286de949314c42d74a478f1e004c00480110ea5291630388d89487181c5074a418616131a51fc85d147b10b421989809477161c2df4a3986420ce251bc671146b1b141934a338962137a50cc009143128c615d8a2f8aea1892516c45908c2223a515c7750efe15cc50dc009143528a60088700944f004c00880090e15289606f81069447152c2814a2180d21bf42cc4a1f8776223a50ec52b0d6b000435a81d69437004400986ec914b038c45280ae9433004c00887a0942f004c008870294271bac2334a0588aa18fa4eec41f08a521d61d488750651273e2d484e6933f08d429e888e932f065c13e80a901aa06e406b4877856621da4b9c5fb132a0bac1748617022e1054233808b0d161bba487c5a90a6d1b06360886891cb077c0c381a502f12376156886f849e28123efc9e100211f7601e83d50145070e1338866837706ec0e182808fb71f4415247d98066028a122c2ad04891f5e25985f48fab12d42fa47d384c609ea3e8c0f506ed1f3e0ed81df0d9a01f202cc01f00b11a864c888670d421b5c2a981848f6f193446e40178812005a00ac72500291e2638f87b68edf1c9c3c447358e121cd23a9c70f0edd1c2e38987528e0f1c7438347058e461c12381c70b0e051c0639087008df71ca437d46ed8e1a1bb236dc7170db51f361d8890e86fb1c6c1be46c18e321b02182c02b06091c56014886e86630ec4198432d87620cb2197c3b1065d1b3638d86cc86530ea4194432787520c9a192c3a906490df638a837c8027004c1be400980120df2008c01106f900563ed80148f6f1f5400a47898fba005239ac73500291dbe3c480148ea71edc00a47078fa60052382c7d900291c0e3a980148e031f5c00a46fb8fbe0052376c76f00291b6e3e680148d9b1f4400a46c18f9e00521bbc37700290c16182801486db0db400a43038606005235ec6c10d791abe36086ae8d3f1b0434f46938d821a4a33ec6c10cf90da6376836880d31bb403440018dda0002336c6fb0cd91aa638086a88d471c04351468f8e021a3a362c7010d991a2638288e48ccf1c1433346858e0a1b12340c7030d011836383860c86d31b6c1b440698d1201a2340c68100d119c63428068800319c4000466d8cda000248ec30912e522ce4e189ce802f005c48e42f5875a0bd2455c8b311552526224894890fb0a4443e48818a1e220249ec56b127924be322892e923313dc48c490f860a243a47dc26911f5233628c88cc90971414425459b875a166a1e3c3a7078d16661d685988b3b0eb42ce446b875611aa233c3ab08cd11a61d58468910f144c4cb4225876a089218dc30306350f661d783d887af0ebc1eb43db875e0f6a061c027018521be113886e8b5f0ed42d741b1805206c218cc30306310c76181831c88ff0ecc23f4331860a0cc2196c305065916c61da85b0865f0c1419746738452267a240c3b309011286013888683fb19cc0fe89dd094128362c7890491ff193c17f44a18eae1d3c45e84a111fe10d43a687670eba193c17f828d0e5527760fe872b13ba19ca4bac32b12e927761568a048d0f1a1c03449158002245434649b58b0e190a4ccc643101907f60fe86730572125a0fec1fd13ba1cea36ac8010a1e139a0fec9dd0e5e1b540fe867305720bf43278a0d13321a7616c869c93332774398422d835608b2333c66700011b5604d867305720434083804b01ce1b520fec9dd0ce6026c0fe87310cd622f43fb89b483fb0ae439a899903f9284614682f6941f163c31949dd93ba19ca506c80b09421ed2504c58709b9281e22a864293eb10d430949d184c609e20dbc1b701a523fe4da89a48ce723fc39946698be2131205fc0bf050507f633481fd0ce5273602087b88cc700040c286630e061a8247fc8ff0f3e22f43dd89b5887210c41f1860104ca17d430a827102d6149443148ff8ea21c4c3de809b0dbb0acc47f41fd856607f2339c2b3021919a615982030416077c02880150a5b03ac15244a18c02098c45e83e3094217d2123c259048e01f2250c26304e205ac00086690e021a5c33986c10dba1804218843909420da416b852d01c60a7a36ac8f100f91aee0ef82a283fb07f4151469d917a10c4250466b886a))) (q (q (ReplayFast.packedGroup 6 0x8843184bf180d21bf23dbc26510e5046e5f8811b08561c3c3c78c030f6e280a601c11b13ae1e72600c1e305452fc60a6872e83bb178c2ef851d07ad046e3cd84470f2617dc3ca84410892291c290865308561e34427879d03ba1da40c182710be6099413381c307d2217434b830d130211642108901023603820eec79b08822fc42248a470e1e1e3c12b8c01168a04040ee82069803095c3cd865306022ffe148872e97fb09741804bfb90ca1e125f8c39d17e12fe60df85de97ef076c1004bf581de0a925f9c53305452fc62208563148d2fbe41582cf0f292fb62b7856115192fae33e86d097d30a3414149d993b204f25f3c2b3054929760cb8a5c97cb15dc2b28a8c97c703bc2144b4184a62d023edc00b0fb52f3e21a89a4961308f45844b6194ea2d82582c3ad1609287e1d38a1e962b0eac58a4a2d875628b25e0c191179d2b061d58ac0825b0a2c0964baf85162f02580c00716012c363028b0c9707202c447491b8812246a5a5c50f17052ace2bb8b4a92d717fc55944f989f225aa5d5c51b175d2d3e28d8baa9513193442644218c0a1082515c579145529fe2888b4e8af315ac54445678ace15e244cca7f113128c63298a3094371dd450d4a198f4e286202cc39b00b11f3601587cc866300ac198432f80560cba5f0c2b3021a041c02880eb0df52f7e17482ef058a04e43384bd7901a00245eb4bdd8816249a154c1e105512f6e1df84fd06712f661df833897af203400980110df52f5615f856b0c491f6e00780050fb52f4e27e832315c12f46046808b0b812b8657083f2979f146c18a8baf174e13421fec1ad17950d2e201834b07f9229e0d68515114d2b0622e845915812f3628a84e89797143c2764bc985620bea196c02b06592f1e4d6807c978b11745774bc3857a11243124b938a962e4a4c1c2bb13052f0617c82fb04922d12519c4f914652a2e5458402948313e42588a40977f0f0409c8490977b0acc075810a92cf13e4258896697772dfc58d4bb988ba23642f583ee8a5f17ec31841d58b1207542974bb78a96060c5c94bb58eb60ae43bb4bb384a200cc5d8c18d039d2a9655283f2975f00e418a8354975b05f44334b998a9e058a096c2af05060a040d48b9904b601f409682a48b2f0b442cb8632975700e45d4c191039d2e9e1c983da974b14e40b14ba387320c7a5d0c58709d52e7e3df82390eed2e763e282390ef92e6e3e182390ef52e661578b4505ed2e5e16c8a42972b2a0c34184610c692e4e25884f509892e461da83b30c752e3e29885b0971b12c427a84dc971701040e74b89807e073a5c3c13905ce0a640b4820f10d12e16237863e8037006c18f4b838322062418284ec942f1d6450b41278ca6225204fc127013d13be28a832b09dd2e061d883b308052dfe2fe85410c292df62aa8b7b83062c425bcc26310e52dde059828496eb0efc2454aa189662a825b9c29104b60924228807c9687168c5a14b71830615545b7c2710bda185245dc2910576093c45d4b6d8a722dae2158624918f0a3c4634b69851e02dc06d4b67851e21225b2c5a309d12d8e06e812901b12d861098491091a023c091867096bf085410884dc96bb06b45adc28f05012d66289898696af19144624b5584e217c42634b538302219a5a8c18304812d160a88b44969f167c4b74b4d8b3e13a25a5c25312892d262808b3c968f02c40694b45828201f25a1c64d0c790e7e0838103073e016a5a0c571031e22041058b3f803e0e6c18d4b3d8bee1eb2044c0870112171259dc14d13d92c3e17d82f9161e089259cc50b130d2c4e5898614966f11c459ac64b0c752cce0448085091d2cc655283ee81d303a42144b2f8a3a1792596c03f06a9277e4ef83e8965717f42a286149653151c0b14b27830209c24cfc23d0a9a267a592c6e708d12c8e1c7831a964310bc2ff8616963f10dc58ec54d0c352c6e30b8615071610bc36b4b1985d20bbc56882cb0272223a58bc13905dd2c5622f8457111d2ae622a8ab8962717a42614b118cd209c2587c12905052bde57b84c289c7065c2714b0d88c6295a585c2d105a6223a583c53d160d2c2611a899f111e2c1e2fe8614960b164c2c5888e96070efc27e88ec96030634028820b040214cc0f54aff832e138257ec5910b852bee27e832306812be627a858f12bd283627a8a0c95ef17a430c4af58a5217d2579c4890b852bc650785e909b52bbe1df848e95cb180c5724aed87ba0fba575c90104f12ba6168823505d9296e29d8a5a95cf163c50786370c0628b2572c605111d2b8e11781c495c317bc26d4adf8c0a18c250fc3c5143d2b7619184da95b7152c2df4ad988ba122a56bc5eb156d2b5612d830095732ae431d4ad38f0a18043cd4ad1859a2b3e09b82ea959b1a440574acb826a0372564c22b0c792b1e113817703d1248612f8920958b181c3d94ac384c60b3c13d4ac1864a2afe36286d6924f0f441ad41e58bda18ca0d7c28d05020a0c0d7892682f307940bc4abd84d6199a55dc2cf0c692ae62c384da956f11743184ab5898617bc1f44ab38862185a558c4350c2d2abe3fb888e955b044c090848c82230b1c08882ea955709b43ea411182220a6a554c59d0b852a9e25984c2954b17bc26f4aa38b4218ea550c6d7096a219a54fc25703f92a7616c86328ab7156c37ac3690de92a6e1ef83e89533) (ReplayFast.packedGroup 6 0x53443782a303d21f3c60841c190ba1b42066c73b050e202436a878f182a30fc3e980cd057a1d62066c0a905220a1c4048c150b0a0ec41da8c43019a0bec17b8649038220342758a43100103362c280410fc6141c01680a907620ecc09a815b019a1fe41fd83bf15de258c3fa4c45829a21ba621c291188a034a61fc6d50f1e065c6218c3f0f4d310e39d828710120ac41ba8c43158e31264378c45829a1d62621c28710120ac41514c3f850e20241348c1504f1304e143880905620a9236ac585050e2024611880d05162564400858f0daa065c5c68c128dab0a2c1404287984a161461f87bd0c1e16cc1d883af07660ed43138c450cb2310c39d815b0136129c203840b0fea1f8c14386d4988f093c0fe4c4398861ff2622cc3f01361d6439d85fb187e1ef41d783b3029a12ac55887f898872ca42c242878b0a163c27d85fb187e1ef41918bd309c2283c054819704ee0a1c3c7441b85360ba4088861708362c22620c32307dd30fe611880d18820b3c16982d10f1e2034621880102c620342c2854d0a7a30fc2fd8585074a295c1778617082a267a61fc80d05ca0e9409a8c3f0ff204e4447842f13493106611880d0bf61614507880118861e3c0b189d10a8e065c62087fc988716141d881ad17962ca43fe4c418a1e275261fc80d0c1e16142d983af0766196c4eb84aa987b04d41b9837506d610ac50b80eb0566041a61dc3a505d61f4c4e88113185b059c4344c2180a2042a60ac3b3076a0b6460a880c98370a340a682f69723117448447cf87620ed40bb84f08e371c6c03c8071088e053c296888d0f9d28661348278911b014408648058bd6295a32ec4b502e1176e05483f48b0b1cec50c8809076a0ebc2c288050bb617742f0865d0cae192c3de880d1722101c20587f50fc60ed41d78585100a178411782530eea17ec1d289a505de10e42188a6705d2223459582d10f1e223c042808d1836200419184ff06812e46404880d0f7a08bc1d783b3134a0bbc2158135094d197650c83b5075e161440285db0bba17841d983b504ba190c32e4a198bb6161440283af076a17842ee86530c8a20343de822f143230b43d34a198bb61cec40283b5075e16142ee8645101a194c3de85e1143208bc17482cf0546094c3c7807b06ea07a459ac28f0db1286640687bd045e0dcc1ba836b185a286415b8a168bb7308459a88090bb60ebc2c283b5100a19442f1822f06e60dd41b58b91101a30b450c8a171873111c61ac2b70c4930b616482e88bb72cd44048c2d0bb630ce1b9837506d60afc50b45db985a20142c283af076a30cc1b5837306ea1fe46108805166a202450b8c2d0b0a176c322880d186a286429686bb180a1b3261bcb8101761cea61ac3a51863099453188650592181c1748b8705d530b661088050eea1fe427983a507660ed428c87fd030609c42f686690aae150c321880d03861b5c22c86351777292c58bc237162d2cd64028b350eea2dc46164b35986a2eec59a880d02c60e2c21581ed100a0e941b98375075e0ecc1b58431142e1cec0a784a7080e1fd461886d70ab6305e0e18b2710cd2eee60b84f3100a1fe461a851917761ff261ac3b3076a26944cc4c3384a6178a618c4f30a4a148c2a087fd0a2e142c3f18add10012cd640283b3076a2cd2617c1390d1530b628c87fc984313cc2c28805075e0ed43de851904ba1ff42f1864d0cae194c40687f918422022602c18d180930a638d807900e21b343e78187040530862fd89a5177710bc1d28b7d17762dfc30a81c304e230760c086a098330c2c2654c1787660ed42fd89988b0b20142c283730af230745f245858b0a307430e8808938708dc44745858eea20141d783b50b0a1ef412e8c210bca1ff42898c29100116164028c170a720dcc1ba85850ffa28a460c8bec8b0b1dd429c837506d612f42c289c3172220324e1c1831232200428981ad13861e3c117888c983f098c1678278982f1dd460b8c1e98571a2411882370d05305e4028c1710020dcc1ba8c2914512e463228b90985314e4613c183123130964068c2387660ed43214c218a3209744e14c1f9012307629c8c1c98332e4460c4c1d87660ed43218c189837144c0d689d49833058c4064c178a262752544c269151130466088800982b19243204c119822304e2fb87fc982330445db877498230adc35d439f97f60034003807d01ce0e7a4d0c9a10c69301e4c8867694a7294c1764bff922a02b21a4c34909d20cc25fdc1df05660a8a544c2d904f10bce001800d0db5046e08d8a8902f62fea0eecac109b5046e5ff8c0705e62a240aa811b03ba1da43c282650f263044609879b0ada21cc3ca4c138a72217a608c6250f362b4c55841dd95122ffc60382f302aa1e3c3878141049a05445a2811b14621e6c5698ab3181a080c11481dc981b14e430a4a8995120a92605c5e50726177a544c11b18222ffc60382f30c4a1e6c0aa870f0f1e2d145448c0c980f2ffc387878f028209340aa8c0705f21e743298c0b0f3530465ff80ef0e1e1e3c5a28141049a30443b48bf3148e15bc2b983930f2a1e6c6098c0711821e72609c2f316fa13cc27b85e50b4a1e5a608c1db054e03bc07d82070aee15945234c0f84ba0bda606c79d18172f3c3c94bff84ba2ffc17b4c098ac61892603c64d05f20bec0a0824c980b01441054c038c6a)) (q (ReplayFast.packedGroup 6 0x1f745ae881d051e252c05480bb016602dc0658331101e32141ee890908ca1d741478c810e3e13cc27b881b119632243c44c818f820a3c1398c810db21e22643c2eb05d2022c11889d899031c7c64382d10c5e18b4644881b096217d426e82671901322618a8b7d17821b745a74c878fee0bac174822f01162d3c4ec881b09622d7a642c80f0e3e1f9c27f832307e62b842f985ef0b1e137c40f81970dba248c0e24c7f98f231fa641c62f15fe09fa640c6670d4e067a3eecb5d0fba320422a845d0f7e02ec204832f080532063ee894b015202ec48487be966309fc0cb8b30972300d45c84c7f827e01f263ec07f0b0931ee191833e98f300ec0a580d298ef2f3c4174c6f815224225edcbcf102d2e460698a53827e2f6a3eecc6f1296009c05980b716ba10240548a53018e1f72529cb9110251f7663b83ab08ba1f74472cc310f511f7622e83ab00820ccc147897900fa01fc3ee88150b1e13ec4728a4b05021b140cb832509c123962c7845d051e283c5298c71045e2e7c0cb81c511ca06343834c77851e31dc4bc807c98ef01fc48487f30fba20542c78a570dca18dc301860516151f76020851d0dba1f740b981cf003a1c1a457c935115d31d62fb875e951717ac5454c738c66165c2ca8a2c98e317a431484dc98df253420648af915e01f2636c08d02751206240810698d71a2434680ac98d304fc0814c67810a2762632c44917ad318e3b08c6186461d525b9c02516e527ce00580eb13e601f262fc6ed18a2286a62ec441020d316e5c8881698b31234143842d0d11315e1698ace98ab11745764a37875228da1b5c57f06d52ee622e88d91772255424586030c0a0c9c1c08abe98a72f3c3b24c518892014c0864c4f835a144c2764c4d98060bd43184c4b821a008c2248318803300640108354989317dc4174c438d7e2e82473c0b511cd30fe19f8907005d30f62fb879497d70ce41a1832917d600ba4adc8f50a5a25fc4a9895b0e6930ee3c082b90ec91f8e49a87e2809b1124026810c982b00240098c14986f0a8c15281db01ce01f2619c03102960352614c3b7067127be1ea89ee875f012c1d7426184c2179a3bac1ad0eea0732612c3970895308e0ab814500f9216e05c807c8a1b144c42d43738a1e102419580410a1a230c1ab81a7016a0dca60ac0110e69304e06b80dd017200ec03e4c11859608d41744bdb829601f25e3c0090022004c380490f83c2243a5e2c0010df92ebe36e884897430a3c5c04b878b5a1f3233ac67502792e0649a8584919706944654b7d8322011c0114b73807a01f25b0c44117ad269e14789a6968b065c1908ba091bf193c46f46d3880a1b4a3e6c4f10f9a13a259bc5a909e1256e0de80ef031a09444ad8008964f11042248a46961f17dc3e1473b857a1cea3f1c6490fc5290e03e80e712a504b61458935025927562828b7c9333259441385050fd9259628385010fd1258e2898b6492a70adc1524939860a0fe2490c40509591b4e19586d2915b002400880130e0d220e008800900261e2243fc3c7091521460088013101b002438248098b462cda400c6470c9620ca3fec0130db51fe62b983c90bb91fd631f863d08fa169c03e47e3961e18f23efc823088e1d9a3e7c30706851ef623f863e8f4f124420a846a873f2d84175405b80b60e7a3c7c05b1159027e02d809e8eeb016c5b9412d80b604b23acc05b178d1cee02d8bae8e37016c5a241af80b606ba36ec05b1241002602d80088023016c00846d580b61f7a366c05b12c9091602d82448027016c009458580b6220a123c05b048d0ed602d86dc849b016c12643b380b621fa0dec05b037901f602d807c8763016c42843af8206043421280f8874b2d2c49c4383813a02840e6437586420cfa1b9c31506050dae32f8624850f12341c1848e819b00d4011407b85860ba2003c00703d501e61918bda80b701e43de8585050e202402d807b107230cc3ba407b984a0a1c40482c90f4e0adc3ac405b80f21ef402d87f500f6308c40682cf019901ee02d87f500f6033661b878e80f7161403c87bd05d208d411e8c3b12d9016e14380cd0f4e01e43de858510120f7402d875900f60fa441c87750bee1ff42808287101210ac2fb87fd05d20bac1178135187a043402886cd1852266c29c8953100101ee03c87bd0b0a0ba4175823d046a0dac03d87fc86d70c1c39d83b1074a0ebc18587e300820d4c20587f9026e1a0c338866703862c9a03dc2870bee202202dc0cd0f4e1d641d983b500b62662038c139047a0bba02dc73b050e0dac03c87bd101201ec038837505460dcc17781350daa1fe438d844703d20434003805a8dab0b4c16783a508ba04e44848a4b0d1e02b21b9c287059e0a8c169873b101216141d28239047a1dd4525871b0d1e1fe40568b90819b01e43de886504ca03341648c24819b1d641438809075e0ecc17482eb026a03343fc84470956041c32380df101a181c14d40cd8b0a08d411e83a5026e1a0c5c386950cce182c0718169052d02960cb89c880f30a1c4048c3f019a1e9c61182b1101a1cec05282a5050e202415882a30b0a0a1c40482b100f60dd45c087f500f2275428a87cf0fc607a443788bb026a2f143fc4079850e2024158858506e601ec03c8375189207a40078c1101ed02961438809056216141b9807b00f20dd460980a501ee) (ReplayFast.packedGroup 6 0xdd465c8bb9108204e448b437580821d6c4728bfb19521c1c0c68051004624f41a68313039622b40678c5c85e710241f58b27059e016c5618c1f0152065c2fb84c912da0dd43aa8c31057e0bca1bacc1f158607b40b382cf09920dd400085050d4a0612264c3ad075618da179c7550f462fec65482f30db600d40c68c4b019e23e463f4481831a07221bac2cf06ea018c02e8461026e2ab455d8aef05da180c12086bd14790dd6057868d0d221a3c33386cf0332066c1948671121625ea02dcb2700b60dd43dd8481081a1efc199845d18aa242405589150f86060c47182df18da10cc21683e7154222dc26483270a862afa471c45d13a218dc43484d911c5245622e8909015631543dd851b10d20b7c2ae8c6c90d311744e88637168a13643e244818f7610243dc85f70f86060c282830b1832131c4798557085a2a821bac481081a010416783750a3a330441c880289030fac16782eb026e2b0c4b680af02fa24521bac2cf183e0ba44b68197045e27ea02dcb270eda1dcc1678c1f032e12041f5840900b61dc42fb877b16c6141462b817b030221a43be83750a261dfc1df893f047a2faa1bac1cb09da00b41ba4869958602a460f82cf04c6134c258819d065e21a454585f50c0628fa240c40d0eee0ccc22e8c5515962ee202dc76d0e962c9c3b98c310ed6033c0688c1f032e0adc56182cf07d6102447387710bee1dec5b1850518ae05ec0c084810efa016c3bf83bf17d6242c1a1405b98ba0adc443851303922d3412f805b18bd120605484d3033a0cbc43484030856120262ec2b718b9315e2828c98964f03943c3870f0f1a315c3a6876918620afc3c28bfb19521d4c0c68051127a2c9c0868993027e331e661807c998b031c0678c7f1987090c5fb4c578f0e1e3462b8cc105a217dc5f7818304e2099c58bc667162e1a0a660cc5705d208c411b86710d06199c65fc1c302fa09c265ec9a10fa532ee2fb877a997311741678abb0bda17ac301860504f221041f78637091e087c26c83bd943e166417a86ff077a1a2a65bc2b70ea132d618a84d0885f163c2174cb38c6e18d42c986e515c932c657285f4995f0f740574cad980e00ba517c2bf145d32ae05c83fa968b274462a8b450c6d32a615b852c9927158c5154c7381d60aa4008459583b601f22aec43519250796108821503ca09e20eec4b109ee116445b830b061a07743198a0f18e616542ae8139046e0bb20eec6030c520772650c8ab00420d5a37ac21f04f1064e01b81928abb246445b830d0dea1572617c137185d327625a84b3147d326645b8c76992717dc3e44c6d891a31b424541c183820c9a434cbbf155a21a2647c30d12aa32261c584ca98bb03bc62e4c83811a2762640c08b192531de18584cb11e6131c1c5842d0bd212cc25a88450dae18cc10f86a903412ee662a88d907520c9c301860517721b2c2198688989701446254a21957618dc30183ad14413096028810d0206008c2128c2496c71dec18587708c5717d431584dc9597136431b4a93979e1e6a3eec2cf05921e121fac3df08d503965ae83f510461d9c147872910161f741398831129a20641ee80e5005a01043f884ff06460fbc4dc834108be02a41e080ad01ae1a4463f820d0d0d03961fa87dd0f961d9c4a6881907ba20c4147872901ca03745b180a9026a052c1f9807d064606a43f88a930f06323c0e6822f05dd2a4e0d48729037a090c3da81c5124b05ec4324193862a064c549442f89ba17a452b43f596ba0fd456588210bf620743e085970e3e1fdc14787dd0eba2534407833107ba10bc232892519021f9a492c46504e613fc1918925137200b405480ad0682320c34882eb011a1a1a565c3f518ee1d72402c80507e12496652832309fe24940548ae10c5e2b2c17549259906249406d4c778fba253419883f5101e207438f83dd085e119463b8c819902322440d4c8189ee010465080b7051e32646404c778fba0fd41ee87e709fe0c8c1f980a9194200b419f830b18b717dc40d442f851e329448487e70152010406c43f5993a32445ae8c9d129a1f745ed845d051e31dc6528ca9008232840548c5b07ea0ea42174ca9979e1fba64ec28f193a25643ee87c5129a1efc147845d194a1ee40208c6f1941329627f83230bb5328614780d8918f06b42878b4b118d32765ae85f7051e1f74652875f194202ec4a882850642065c64e4ca58fba25346528ca788ba0a3c64f4ca5851e24d44728979056e21ec03e803b02960372651c8250a360d5c46583150e09325e28e8c9699431d6c22e8c9f950a242264ec761096213dc26f4c9b81660a0a644c28f0082326428d88cb116a253c1988b631911326605980d891cb1fcc4724b31831e14644668ab304aa00d418d45db8bb62cc264bc3d506b1325608f83f098d3039c634442f8bf611744d28437085e165c2978c570b2a223c09c82ef1927023c2474c91979e1f22540c459150122be0b384de8fbb1f745ae894d066220c420688af0ecd323e28e851b191b20d45db882a9917061c0e2824304a201f2457c04101ca02cc14788af0db21bea457c0b700821ca41478c89105622bc6458835176e1e0c5d9818d00fa06a40e54c8b816e010414786dd039e00641ea8584915f14741a68835176e1e0c0c68a9281cb0a3c63c80d3027e22ba053c0e5014d32160d481c48fbb)))) (q (q (ReplayFast.packedGroup 6 0x2c2c03f8c368b6b0b441698af1134a10c40b18b070bf62a54167897b090629944c0868913661a4c36586e70a0e16d405683270c6226e423349b38bf6058c2a382d105a62bc453289a508622c1c54a82cf13022c24585869305de023405685c30b0e18bc48481dd051e25344d941dd8e8607743a04b278e5a25343bb4af1934a10c42fd8a9514ca2c245784b17815226e22ddc6330b760ba2549c5fb0c662a4c30a4af192f6120c2c784fb15d70bbc64185c295772fec55d46138872154c30947fd802200243fe4adb8afe291a565c447057e1892018c03101452afe08b89d89577041c08680eb00a20052549c5b905d12a2e0b681a087630a9c0ed83b1021129760758107087e11146394a458226165251fc54f0ee102f628e86dd146a06a40e340a7817a029a51ac51d0dba2e2403e4a338662226a510c03b01b91aae11c8ada8c53036c0d483b28b2f12c419183dd04e617d45108a330b2e099c34886ab033d176e2f486290bb5288613985db1372119405649fb88160ecc06b80dd016e2dca4f9c5391231254620389508c5318a426d489b8a3a226a4f5c3dd188127a665284ff064618bc57049c3994a13fc191862f09c121c6563837b10e1021e0438a8892f7189c172816092bf15c42f3433b86760d0c27f8328927f085442b416180b60584399491789820e242ad49158afe289a485c4490882289a47ccb2b138523ce0de825910ed238e01681c88e3f2fec38f888318e6238c0c6837891c72fec38f888318e624f40288378916f15ac0f0820290d310cc1dd849086d711242208c1482c3058402d873f179e1d1a0eec1ad1111058602d873f02c2016c395842b00b61ce46188731056e17dc3a0836b03060774396436b80b61ce4618873104e2099c433836b10d1058602d872b00b60e34618873102c222dc434c72d056e21a40ee48b782fa219c1b5416180b60e346188731056e183c4b682710e5e070c43d836b0e5a23c443485f702c21d021b5cbbb198107765fd88f512a614b40778735182a06341b5416197f60e344f28737116e04d40b0848d00fe11740ee873d149618bc45386c510ce1d0c19284b509ee136a45bc9f3021a014439a41dd88ba077439e88a70e8521a65fd8449088231cc60a87350ad607844f4485b8c0a116431a455d870e3222072cad118562c6202dc05b01ca1e74411855d0f9620dc21a880b12da2ac44de8ad10c3617f42ff83890b2a1a2458c82cb05ce0bcc341455d80b61f2c41180e50f3a202c3b38ad112da05ec2ca82cb05861ed415b852d0d4a1e0c5fd855d0df51b3e020831300451a960be8b168b2b0ba417589d101160844616455d80a224f418c8bd708920daa200ca6713b106662c78af080b7039402d87930f820b3c3fb87d3183e0ba417582110116044c4ec408794ba18ca02dc08700b603946488bcf0f36314c35282b30b29021e02d80e51922021c549819911e62f6a0ccca930d4a0b3c6298bcf0b2a2b0c393855d015200d4028818d18660664612408799222a4c62986a5010e16542ae8003006a01440c68cc50801021e2068333010e2f6a200cc530d4a1654200855c8b2b2f3c2ca46a5859e2f3c4038cc10f0116564038c310f6515764738bfb179e1dba200c18d18490c6607784411841066609a813f05da01f41178bf680b706643dd8b2704c6016c1388751057e0adc3b6879f02fa0b6447d8a450d9d016e0cc8b2704c61eec02d86a505b20b8416f879f080211741ee8c5518da0c64219842d0aba1db43e18183154217d41f38603116e131c36b8505146910060cc8b2700b61a9416c879f05be0b84200876d06331aec38987510a5a17dc3858319085630844c980e70b2a0a8a18cc18d006a1d440288023127a1eec636845506320c4c51380ef088210a218cc18d006a014401187b911f20c6409a8ab312ae1f1a200c7bf0d4a0b7c17082630e261eec2fb87c3030610041f38433085a0f8c45b8aa10f8a17d42638ae50a0a140403f87b90f8e230c443885a8803060c3df82df05c2098c3dd8c6d08aa18bc43489e504fa1ee4054840090d31efc0c189e50f7221a442e86670da21a9c19286af034121a60cd89eb0f8910061fd840106421f14357c4f712bd1a963dd89d10fa61a9422e8c5511b202ac31b88e310d21364301821f0f7213cc3e28c6d0a1e28f43e186af18ee059c0d046a58fa602a44e887bf0d4a1eec36746a582ce066c35287c511861ee20cccb27033210cc16782eb026e04e42438abb183e132431b821f15c906660cc88f3859e11744798aea86d72acc1b548f9806a063462548f3859e132422e8cb9010e210462a863702720c8c10f8cb31441066616784c9183e2b0c55680af0d9e1a440cc868711cb04e417682f3811e1242043c2cf08ba2ee462a86371202136413c405b80b62c9c17987bb010e10343df804108ba3154484875111c602ac15f82d905be31b43cf842b17f632a4385818d00a23084011893d01de0c4c51340878f7607b413183eb08121ee4352817b0bee1f0c282830b03021d4415f80010cce1b3c35687d311f609f416f8a830f3e06841e0890717f632a427c834309b21c2c29c808700a2170c451820a8d9f217433686670d2202bc031805d155a2e543018a3c8d4b1eec2fb87c306eb141418588f3193a131a179c2f3081a2c9c02d8c1f032e0b3c264833304c6) (q (ReplayFast.packedGroup 6 0x6f2377c2cf0dde236c282883b0f15236e46087ef061622360c18b54907713dc2828b5d0fd51bbe46087468d3f1df45fd8af10e091a6e02f87ec8943128421445458ab215144c04675896e136a2edc5770bcd16ee30389a111f50e8e1e68577074516e60a38b6889fb163c27e84da80430084181459788160a3c020894d12b228ca01bc517006e0c545ee44e3816e238213fc323137227ac054862f09c609fa277c5751595119e0178181180d0cf619185db0b2d0a1615988f517ea30520eec4ff09ee1fa2034cb7306a5017e03485b303ba16d402f8b490c0e16ea02fc5b30b6a07744bd848300d213242fb828500be018c11a8a6115d2164c09e87ad0c6616fc34d8a5114490a164bd85b303ba0a1424184c905d20bac11e885913b10a162d981dd12f6120c14280690f1a1e143038bea80d320ec4bd85b30b6a0774233814f088e0adc03485011072223465d40698b6616d4233897b107623e40ee848305ca132441c833d047a08d413187d3183e02a40cb867519522fec2fb86ef0e0201a409080ab0c6a18dc38385e90b0e163c2dc84c30e0a0c2c27786da8ceb065c3e98675024202ac31a86370eee17a42c3858f0b721df4277888916c6130c5cd46758fa6098c264806919750cf62d981dd12f6120c47c8467107213241768859067a017c2c9813d0c6616fc2e1869f0c0618141c28980867b16cc0ee897b090616d433a88f910b2132441d8bb918ce170c2c385f70fa6307c0548197067a32a45fd86ef060a13c438246ef829e00d40c688db17c10cf63be87cd09e213bc190877116c60cf2233c5b30b6a119c2808c7488cf23e44bd85b30b6a077460f87d304c6120c233823d046a31d40cb875700d2048405586350c6e1d6c2f485870b1e16e43b084c309de0c2c3aa446791f225ec2d985b503ba307c0cb875709060bb442c85f70ebe294454784830cea1d842fb875f10b21d5c5dc8c670b86161c27887cd06420cac3aa830b067901a6034868b0d0e1ab4377869108ce32bc0d0816702de02bc6478cb0951f017c2c9813d0c6616fc34d8a258c0a2a3a4e5cbb90b8923e64bd85b30b6a0774142874d0e5e053c22382b710721da465489ca911b32a45fd85f7111a1c0242cc11314ce17b413d411d823a0464480827a88cf163c2338a0e850b16cc0ee897b09060a14174823d046a0bac09a883917da0a3c2da88f910b2111c15f8b9f0c0e0994512829a973f13244bd848305d604d455f89d9022624243d489d3880e274a42cc4c910b21d3a47cc4c90ed621663038be48ceb13242c78a0f0b8616fc31b86030c0a0e1404681170ce90a162d985b503ba20e45f7897b17da0a3c24184c911f22164223887b050a23c44ac8723132601f2142c2e9046a08f4175828f05ca1df40d68abf13b20a1408980bb12122e7a47cc5b303ba132447c4bef856e0ad43a54bed92f6120c2d981dd10761cc4303873917d729845f2c635157f0bac174808b157d20ee2d985b503ba20ea4bac5051831075629f81d4872714544ba439187220e4c3124be1857e312a4fdc2b313f50ef61d683bc97b70ac465b4bbb94ea31623bac28b0ee92aee1598aba97730e9c6414b9597f62f820eac60903a929761598a5c86330acc18c4b9180062e425c4c00d19152df60198b7c92eb10244ba434986920cb245bc2b5116d2d1601f8c9695e30acc639428d851a253a575c57517c925162b68bec90771cac41c82b7128918b62808ac285a300ec0e241dd8b6a25ec241862705920b3c16882d303ba1cbc3c2878d0e9a111c0a782b713f61da431685f7107527ee29689cb8d7622343a9462d84720bbc64185c50a9627ea0eec2c903ba1cc4147862d09f625643d7462d85921cc414787a512b2253c3d7862d0f5107762da897b03ba13ec2808ac3051e25344ac833113961d842058041056e14b46514ac38bee1d0242cc28f12b224d44a6874b0ec21d6c63a8af910b2318a4a2c72b0e5a14b45fa86bb11ea1cd460a8003031a15fc4a281bc83bb0b4c168897b09060774147894d126a25645618aeb04722a4c5788b890ee62d125c4c99303792d161728b9f0c5a2e72578c7570ec218b43ad4aeb89060774147893514f20bbc63e89d895870ad415b87570e961d8411c858f15d5077639582b70a5a2fd443d81dd0e5a23c435d88f50e6a3054001818d0afe01f44a2c2511289077639c823905de320c2e185c50b0e163c2a581dc9527111c221843d0e96278450b49fb8bee2fba4d9c027018201f242cc28f056a23c44fd45b58b6a20cc42c8807136629163cd89c395860bac522896c9367201c42c88f9105e2d743a348f992f6120c2c7863705d20bac08b823d046a2762233c637033217b4302827b07da119a42cc747100e0b3c3cd894d051e205c4ac882f09f618b642c858f0bd218b426e80a51009216627d858f07ba0b4c168897b09062bac11e8a4b0386219c25c85f48b6b16d440184650b6a17ec3b1897b0e8a053c4d28431087210ac0b188030c4e0b9432d82cf05a621643cc8815051e256441688f90c621154254840b0fda25ce4f480a5138523e6317852318d6242242cc2cf129a1e62232c5fb0c6625ec241846505d208544b94465934a10c421c85fb132a18cc17482eb08ca085447c88588b6b2a4c16782c90bf616d43c2878d0e1e2e6454a8b07134a1d343b484310566) (ReplayFast.packedGroup 6 0x15e451585630efd25ce019818d0045254610882e8927f213403e4935987a1e6a48fc3d5123d248628e892e91f31de43f3881b11b7060c28148d584c609943c245678ace28a42b1882691a7192c1e884711241226e0908468912715bc28b85dc90c313ec26e483b8c8a28ba3eec3a907562bb2377c5b30c8a18fc31e845508ee16842468a2b16d51ade0c6893c8d331eac16187928cbb0f1424846298b86123c2c38a068c2714d411485ae8bb70c8c3f745b98eca11144104597809208122c2cbf517ad15661e782590bb515161d583b089df25ac43144018fe6223a1d8c3a907472bb43f9431d884e224a189c43906250c5e29a8ac68627156430d42c983b21972142c439061a26f213fc439163909b653285fb100d085655084c683a709b40e98902806f090401b41f997f61da201bc5b5027a017c021897b03f2085413f88070f0200dc17482eb01160a143d986070c66299c49f4285900e270c3cd828f06261d9201bc253008200dc450879b032e307a13fc21503f225ec24185fb00be184a10ac215100e07e4522821503f204f44bd828f05d208dc11882eb100e120c4ec8abf022624244a78816842b07e42fd8a6512f6120c2fd82e905d608dc1188400806f0a3c28c840b006e010444d85b9119600ac36e88b5039a02cc31441f98b6a010c09e897b05920b3c142821503f21e1418b876a83f325ec09e85b5059e0a1410a85fb0086146402f862714ca09fc38787690ae2063c129825503f21d341598ab30416014418d41f984a615c428c840b07a201042f0889b114208ac27283b3036216c41988715001e2fec1bd8861055607e423980f684ff165c1478959097a2694218843902c60c5c13f8b26862f0a3c49a88cd0076161213fc7710efa156c292827e86270acc59842858f360a3c4a6859712b2205c3f78973105d08562fd8a65042904f609e82418bee010a09ec7390e8e0c4c395874700be1d1439c804312f60b24398813d0e5a08564d2843108722cac36b818b997e219a09ec70905662fec14284450746015c18b831d06d9010e021897b0906017c120813d0f2a209c3af8215105219442238a2f07621dea09ec13d008625ec24184ef00be132417482eb0116062c42c85ed13162762277c13d008625ec24183b189920bac42c8c86842b120c1d8418b811618cc533821503150ec62fd84c9132a18cc37782e8827b010c12083b100be25ec3cc874d09de074409e878a89df1e6c3c6831288cb10c454d43b180be25ec3978745076219443958447145e2de4396424180be010c4bd848308ca151412087fb104e1944147875f029e111c517877b190e0bac08b81131212274c40842418a8a1194021897b048204f402f86b70d3213ba35bc2e90992120c0c1823104e22afc480413d80be14141858483027913be328875509de1dc234cc3d10816194417482eb045e04d446984ad087a115431b85871926178a19eca090bbd090602f8545067a2d74416413d85d20bac5aa808b0302060c4c886990d6e04f40318240867b25ec02f8763029e0a3c19e840b12ed0cf627b84d300be0a3c4bd869b065e0cf44a888148a8b119402f804312f6120c39c87410e8a19443958447145e1cb40c18c8705d609c42f68a6688cb151441487fb00be010c23246ef842a2afa2a2c545008625ec24186ef0fba13dc5ae882e8fbb0a3c2da894d0b2e256440b88db0fdd1bbe02f85fb1182184e31982e905d608540458a67031709040c5813c8a8b010c1d8c7390e8e0c4e02f846485a7002c001873480870b4c167897b00be010c3ee87990ca21d3422382b7187230242b98bf5148d010e02f82d3059225ec18980430f5a1ec4328874f088e28bc0e8876b0f46060c282830b16a9010e4bd82d300be010c413875f0ca2111c15b8bf518723024514404392f60b4c18983b10b2e010a0e8c65111a9010e02f87631006053c22382b7054615140e8818304e2099c433810d1496010c11b81f48a8b1d8c3bf814f15750ec641d805f12f60ec4328854503062fbc54986128a8b09c45aa85450cd1184e5f78c090c4a15d45158bf50e951516185853918721d521d8c83b00be1a6c147894d12b2205419e882c8627017c16982c912f61cc43a2872b0ca20adc61c8bf50ae630542238c0885a725ec16982cf0626275c3cd431392f60b4c2158313134a20a2189c5b5062625ec2cb831312f60b4c21589a50fde0c2c4aa894d102d0c4e4bd82d313ae1d1a169c2cf05a60c4c3a083b10f290c4e1698313059e0ec43ee879b1182184a1d8c5970b690c4e2da874705921cc4460872d0e560a145fd82b300ae0e8c189873500160c7607583b085a70b4c16782c9063a1d043f488290f5a1d7c37785450ef51bbe0a782b311ea2fd45e38057021915164d2843102c61e543fd87410a8a1a4c056828f129a256440889e910490c7616786ef063a1cbc3ee86138ed21d340a789fa863b1bbc18e883b0c261fbc147894d12b2205c46dc33d105d184e41d805f05a60b3c2fd8b7f02c6269453286130862236c1ee88f913421a24365868d064e02b41f949a187ba0c2c55085f504de131a47cc3dd14ca12c42fa826710c5236e2fd8a650906236c532868914d2313246dc8db129a1f9246dcc1d14810c762da86ef05921ce439887470e5a17ec30a896b0e56154c2a0828516160e8c03f831d0006))) (q (q (ReplayFast.packedGroup 6 0x20bc3a18161103a074445d87c486271d0c0b0881d03a21f140ad831283a31c143d781d1105e180413287ff0c2a185c13883e315322f023cbc60104ca1854138818117811c16382877d03a220bc3ff818a8ec317141668bb88e0b058440e87430ec2053c1598bfb14ba1c14028810d087e11145344427884e0a920e8c80d02c220743a180371062191c0e8882d12c21fac13182670f2e20e44df81150cda204c31f869108aa02b448447eb90e630c20e8c161103a00dc4188647122e1d840b0881d187214e43a18161103a15b40e888250e461faa48bc7af101a21462fb87b71049203601b883102c22074323877d101a15ac2bf8b8510a1203601b883102c22074323877d15961d82391c18312e91a7e3038b9a889f0aec46e88f1184505863a18161122e20b4227882f0e46209441e87610cd21104224877d10a20afc2b5880d183a1a7c0f08c2b13cd20363be82bf188905a630381688cd321cc0c1854b0cd11c8e624844f82c210ac22788bd0f5d113e0b0842b122e20b422789a90ef9113e307816109061c8c2278161073a2032391c723173a1d0c241805b0f8a245c416860f02c210ac3ff8ba70cc22674279851b0fd60efc4ab8617177e04dc30d8b070bfe15344cf888f0b860884174499d82c2120c2688397133a112a5d3c917105a058421589e310492e7648b8ba710591c8e48b882d0e862e743918ba782f6063c52888248e47093c15687230406076c611886e973b21e40b04985810a0d024a4c03b1741227e0a682910082102406e4161922e20b444f8825107a263c41787611292120c3138161057a1ffc3918743029a041c06f8421130a276c4e983e9061a2a84262852b0a961ebc3be8993186526164128183188a1df24a4c7431062245c44f8761130a053415e8649021a25243128b9d0efa07fc17e4b9d904a07b43db858117e61eba4c2c89f0ec220944c282bf056e306a4c2c917105a227c3a18825130a312c5bd49858ec21c8c3be8c1d18562fec0868bbd14a61c140c68cc2919719c462b888e818f308c0638984913f1d0c48b882d0ec21ffc3918c5f0f8a232c44f879712da2b4460886a502f62fdc3be87af132630ac6348cc6913f317c44f87609197317c3e28761174e1e5c44fc28f180e227c01a86d90e09227e14787c5122e20b439188cb026a294c17781a9045e227c5ce4ba7922e20b43ff896d15a230443528bf70efa0acc3d748cb922e20b424187ff01a603740548c2d0f2e301c05d840d0a362e9c4658704985b01c4131896d15a23044616827c98bf1d840a68c4905ca0c4e3ff8723188e1df40c5c18b062531660208291039d315e5a98a54989b2d4c36b4c4b8a9630c261bc2210b8530ce15c8c3698430a4417c49c5857a2cea48bc7430ec2308448b89c50f89308648b87c50ca619344178bcf1061306e3d787b70ef92e3e1ea806f0a3a17945c7891e975302dc0694b01855e306a4ffc0351751081e38d89ff03b603ec103429f84ca0a7a48bc2e50906245c3138160922f20c43a189170f2e16cc24187ff0ec22c044a9882f156210d44b585ed0bfa26f430d827107121304277817d0ab5254e32282b712a618fc5fa894d18412c063ff87af16020bbc09b8bdf10ca19ac5a9882f186317dc4124b018f5e21940bd82650ec2245c3cb822f0cd620bc2fb882510e61df460382bf1601245e48b87ff1385245e48b883098571df4159805100ae2fd434f491795a216cc3ff876112da05ec2ca8bf705961ebc352877d17f60acc2968705185620bc558843512d617f44de89170c3530ae028893d10760c6422488508cfb19f437f48918c0e2242610c12f08fd307e12482f8983b1ebc3e287ff0e460994138876102f62fdc15f8797051e301c5808251048601f436c80b717221c12580c28f18321c1458080351909306614781a505a30b445d04c07851e02cc63c8ba097ef0b0c5f8cad10b292fb613481110b2a25b25f5c28b0db12f9615989ff02112f061328617071613bc1f18bdc974f010418a819116fa25745d38bc106b61024198456f8ac215bc004480d97f60acc47a852d17ea2032107c2650c0218542a6820e93870b3c4e14be18a22167c2ef4bdd8a4a17d25ebc3e30be92e7e02085150395105e20b85f486272cac189896b0dad24a61fc892908ee016a4aec51b19690e6e213895c863f007c1cd831e8a57099430385f4816b02d41ff42db84fa09e408f80ae82d30b6c48186330a5605a435a4b9b85b60b6454489030c66059c50e4a15942a0d425c4c8d504e1245648a876c96f714045bd45bb85b216ea54ec60715392e1e30085f496bb14e460249158ad62452598c17b0306228c0e74b27927e18fc09782a4963b05843e54b0b8546184c31e4ae987aa1792549c11518cd2a3e2df85c50b222ee233ac5890ce927fe15989ff0e3529a64f0800894a3151c5b742db85b60a6410d863294970dbc1bd858088c70704231886283830f740e083ee948b0fc41f780ab146d28ce0d28b8892bf14644af441b83562e1a107c601083507be300861505320444174820f03de215a515c2d7145304843e94a25864613fc26f4a09875a2fc42cd49fb859608c417449e983d20aaa2cbc18d0b2d276636b85ff1635275e0b3866281d311ec07449d3886610b41f382149343111421f837c932b042c04a810693170a8c11486428af3) (ReplayFast.packedGroup 6 0xfb41e18874921f0bdc479c2a501ce1e3a475c291050123962808c5a918720844bd8a7d0e7e17dc30f8621103614043ae86690ef2230c06748c7835a2d6a462c28f035a1f32461c993054a039c15181db00f9033e39f87ab10ca033c1d7875c819f1fdc3c98699019d1c565c88595816e01f21d7c28f180e25e45d0888100da0eba03ac0750b2906be0d7803d0e2922ee0e381ab00f922d617d82f9028a1b32453c78f05ed227621588468007000c54f473b80061cea227c003089d031e00180c69113000c52142078006081a443c00317c922160018b269103000c52940218006008242bc003188d2146001893e9093000c51a40bd800602f241ec00311e50dce0018372876b000c1da48318006308a417c00318251c76001871c8feb000c3fa471580061c5204fc003013d1d6600187588e37000c38d41af800606ba36ec0030db91f4600187d08d9b000c366430380060c0a1bbc00306ed20b600188b486f3000c1bc4245800609121b6c00306d907f600181fc848f000c123422580060892126c00304990ece00183b2837b000c0de407d800601f23c7c0030f1d20962fb882683f31e140fc874c82371e1c3a6811b0f3120762308a670919204e28e83d5165920362c789c917a5134e2698b8e8c27134c309416197c20582404cb5902c1106e20d81609003134c58547ff979a05823e6cb9f02c11f164b181608f7b2d940b047af89a62922043c08702c11e865b381608efb24ac0b043fd87fa05823bacc4f02c11d0e463816086e70dcc0b0472991120582393c95902c11b4e36981608e4b243c0b0472193de0582286c50d02c11c765d781608e332cdc0b04717901205821c9c39302c11c563ba81608e27269c0b047118f9a05821d2c3a502c11c3e45381608e1b23ac0b0470993360582382c91b02c11bbe5e581608d832d2c0b045d3968605822d8cb4102c116be4b781608b5b29fc0b045a9969a05822d2c8c502c1168e5ab81608b3f2ce40b041af835e05822b0c9cf02c1147e4438160845b08b40b04515935e0582289c88102c1144644281608a1f261c0b0450b918605820d5c1ab02c113962728160834f069c0b0432b86560582278c5a502c113b62d6816089d716a40b044e98b3e05820d6c1ad02c1139e28981608903143c0b043fb8a2a05821cac51102c10df6269871486a7134c2d741b189a606c2198c4f102c10cbe2758160862713a40b041eb89da058208bc4e702c103f6269883c81cb168c0b0406b89a60cc2015c4d30b6100a6269851e804f134c197402590920582006c50b02c1002e2b085dc800707ac035826301ca000c00589a1001a009438688730e4217dc386871903161c9a012c2b306a500360f580fd00d6000c131827102f60b941398029004a04d40a782ef05262b8a005c0fd03d61c6400589c30e51002e035802b004e002c38e847107f6101c384400b805600a459b816101ca000c07e806b0e32002c4f8871713d623d422a870d0c7e062c4b08800801707ac131827101fa01ac241871913e21c5c4f5832309fe045c2ca82cb15262ee41a04003801a000c005870285e7093c17e42d385220bea07fc3c30b8503f6360871281cb0034001800b01ca174c38940e5801a000c00587a103d61c641618865019f16543e9807582260baa039c39507b101ae006800b00060b4c039806b0e4e07ac131871904e2062c0bd84810dd901ce006800300161e240358727086a07ac38c870b00e60b2c1668075156225ac30d85fd07122c6444782e705e501d60068003001601d43c44073801a000c00580730f1101d621a89bc80e707ac006800b00061c2c38c826317e209c2035c1eb0d820034001800b0f121c2c381871901fe04d4035870d05d60b2c16682630d4a09c2035c0e505a603fc067813503d60034001800b0f121c2c01480250e3207b403587d313a20bb4108822f038a07340bd818f09e61c844e986ef11ca2ab442b406b85a60afc07f813503d60034001800b0f121c2c02d807500e601ac16182cb06fa1c4439285f7054a1c8407e83130ddf1404006800b00061e2443482d301ca1c6452a837513a61c5c248848d08120f1458a871c86fb0afc0f6883b0c8a1bbc22087bc81ff07ac006800300161e24385871904c603fc386827115a2165416586a481ff1c14006800300161e2403a807300d60afc07f810d00ae1c3c3888c5d13c20df207fc2bf00ea01cc035844108920df43878711127a03fc154470f83d6003400580030e161c645fb88648e0b23bc0f546c18006002c00685d38e060b4c14882d3029a009401380d2890300a4012889c86a70434083805701de0df2169c00d05a50cde31f85d30c85085628085c281cb00341698025004e03540f5800d0016000c13187890056009438c8027026a0854246849108aa0edc38183fb029a1c74385805b07ba255422b830707020d4c38b830b12ae0cdc19a87210e4a146459c88e902c21c344b884db15ea039210ac135001a002c0018789085610cc21a842d0e061c9c0a6870b00b60f9c2fb80030056009438c8721062608541ba84f311561c5a189c1eb001a000c005818303020bac56886ed05961b0441d80710e49036e14880da83d725fc38741d1802607aa019c033090105863a18161103a07443e2815b062620bc32a87050efa1fac42887ae8fd70a445e447058626)) (q (ReplayFast.packedGroup 6 0xe8e1a081f70fc20eac1d4870f074506be1a081f70fc20fec1d583a9076606bc3dd84c914ca1e342f581ad07de143c3f941af87661ce432a834103ee1f841fd80410522056c0d7878d112e1fac05488fb0f49143e19581ea87670eac1d483a303ee1f8440583410da507de0fb87bb0be2003c1d583b1076609b446f880a83ef143c283834103ee29e429c82390ee60ea41d38339060e0c2c28987fa8a1f17c400783330682200c273872510161c5c287472584da0ece1d483a70bee0eca390c26d14ca29d43298607026a0bf415887a48a1f0cb428745f187520e9c39283b38ff614141858338871b10d41c643418682003c1d583a70e7e201c21a848a86831c8425887fb0be2200c1d98721097201841d483a70fc213fc65683408be31c8425884b90be20eb41d384fb0eba1eec2e182390cc609c23aec75d0e711de60c282708ebb0a440ad875d101623fc327863f08ea1e3a3aec26d0e7f1c8425885f70ff51c8639f87fb09ee1c8239fc73f100613ec390473f8e4213fc3f0873f07670ecc39c473f801e1c961c685f7086a201a267c25d0f790ece28c840b00820f44493835900d60ecc40580370f76097445484cf18b10ece1e8864b11fa0ecc46944c9859e1322390c3a9075a136a34cc865048a217a2ebc56b0e49167e0778be6810f0b64043455b946e0f8202dc05b163a25ec3a44245989a156a107c2ad1169077e128824300f9034648f89f30e41003e007875c819f0ab4478400f8e7e1de400787c100af0ae4622400f8e7e033c007881f00ae1de43fb8b0712d609fc36b80591036063c3bc80cf0c1e1d745fd82b30a5a1e2401a8051184a330c44040598a8e2d4c5b7400f8ef2015c107818f0a32095400780590ef21f9c27f81df0b610326159852c801f1de4107818f0a32095402b800f00b30c543ae8bfb056614b43c4400f81921de410785710a32063c12a82e50e7e016c12980570fce0344002800f048a166c1be81b10406081403782b300b1166e1478c9a848b15c428c818f04aa094c0728b230bc103463bc820f031e032428c8255060e15c4172873f00b6094c02b80d1119a0a3c122837d01ca167c2f08321185109163bc820303bf0acc3ae40d18ef200d401d878917f6077c02c820481931de4107818f0a32095418382e50e7e016c12981c7048a0724016804101a2032401383ff0fce13fc63d880e841f1cfc40d820f051e1e4c477859a80eb098c4b6807504f5166e39f877904a6015c2cd875d17f60acc2968789006a014460281c918d2330c2eb807d11021f622cdc73f1036083c1478793019e015c172805b0c4e16cc0cb81b90b361f140d586988f5725b40c08b7f0c3610e42774699819e183c39f87790eba0acc440852d184a1e222cdc4f7096225b40c089d109ba2dfc1658bc50b35083e39f877904a6083c47c87e70d321e4c140894f118e065c4b3880e8d33083c39f80570ef2098c3ae8bfb05661a64054827d032e14b40e280350f111a663bc82b317f614b43c48b9100a2330a107c73f0ef205ec0c3818d0f12326c4b6879280af033c3d586010e7e1fdc02b828f0f261a645f6405780ae207c107877904a223ac39f420f8e7e015c472820f038a00ec48d420f903e033c39f87ab0c022c1c30b842b0c2a0e2c3bc87f7032e245c0d4891b00fe01b4132820f02220b14557875d082622040258c07149d246e475881e922f1eac3c98699143123ae06787ab0fee083c5d0869880af033c3d586010e7e185429c88e50ef21fdc129875d11f21e5c40d88cd0a3200d412a81c706360dc402b88ea91f314745c548eb92860812472c9250f550a4e14981ce841307842b482088f8b069c3e2488784d22e1a441c157144121c643882a28ef31de406787f70315208e14587269043060c52847bd85222622122c00d0f7907ee12286cd03f6039c443480d865602d238fc0e50c751ad611a82cb05d90cfe273832e813f0a2c04f428d89d214da111c4e70ca609742b184e90bbd05162d98a7b0b4904a62a58b7a819f05143e08821051a1d740948223057e189422084490e3e033a111c75d0f8225ec411873f0ef217dc40d8223030621945bc87ab12a61e4a111c183103e14042a58b1082531d740a287c112f6208c410828d0bee206c09487ab04461de419f85390ae62dec40f433f8c460adc5f988830b0203bc4ca88848447208415b856b0afe2fd44414129852a1edc3bc82bf019d030e061812905f9027e15882a3054a0bec17c8223013d051614688210e7e0a4435a878f028a26ac3c941458d6a1e3c0a287eb0f56203414882e5067e234415e875c867f207c4118b97067d230e1588c20901b097435ac9c50eb9113e2158a308787099435a89dd05410a3639f882111861f045378899067e163c1468793153a1eac158844f07861f02227ca6f049e1de45db8c5a851b230c3e08821113229bc19f8291051a203c1ee83ed0fce01044068875039a146c40d84b1176e14ac3bc844f0f5521d614884510f1d20364108197141a316a1f6c58f09f60c8c57f880c867f23943e085f710360cfc0cb81ad03561e4c4188a890f560ac443786690ef10cfe47285f710361f0414888eb0f2623bc3e687e706160cfc3d582b107da093c1e143ed90361de42a588f887870a4417b814d0eb90cfe53087b7112223ec3bc8a2b049e0714016833f0686) (ReplayFast.packedGroup 6 0x194c4e2432f8102117440284fb04ee10ba17ac14d121d07d639b8b3b0ea9020622e883f11b218dc48080ab0bd61814301858704f20fbc0cb821f0642136419783bd09e6122c0408401148a1e3433b8387005e0d0a040c45d11b2181431b8603107e02ac4808279043e17ac1f784d9077a122c24781970b0e0c8419784f313f216644558b3301020d0c1c382f50cca0e342e286f30616157c433816702da07d2041c0810106123a37cc08d0915166602e845d11b218dc45585eb0c0a180c1f783bd064e122c36586c50d121be41c585c50b3122d624e815b05fd22ae22e8c80912f0b3c03a464f85160e9c32781490f1e0be2337c66f14251fce5b7854104e2070c3f945b78cca19da2c2c3cd063515b62b8850c8127025c049835489a70c343d2411180b616cc2c2856d02221f2c15e8625088e17dc41583750306228c45541118ada16142db86250856216422385f710560c2c1ba818107d22efc2f583df09a604443da45b7857e225a2b6c5850a7215b42ba882b0e461e0a2c2c7f10b0a14742fb85b7105522ae4e28748912f17dc15b878310561edc3da47ab87a2053c20584ae8b0b016c42c85850f6a17dc3d5882a8b0b0adc31285730b0921662208c648f571edc432878302f60afc5178ab316c116de2b184d30f6a1edc432878302f60afc12982030a6a177a269c56306f60dc415b8c090856134c3c1825317f62bc460286fa89a71d240c181290f6e2de44f288350f6a1e743f882b710f6225c14784d30a4f25e403e452380b617c21b1c3630f55136e2fe86150a4a148c42c4339864612c418589eb1372259c26d84f9120e0ce4090821f0a4e16dc50448a98a3a0f441ad489789ce06b42d440a7816631e4053807c9127220c21a888f8e9216cc2fb883712d6220c21584390ece053c1f1818b0b661e0c5ca87b504ca180442f8bdd00c1220e4b58617137a186c47b85fd071209c40c5824490c70b2c174438f86b20e3c1ab40a58b1e2b8405284e08e871c4c05987428bc71b742f1485989fe2b72229c2c300e90446132811108a6199c14f829b043219c242bc15300f92156237871e89a7097c26946b3858e2b3a354c4750c7d075e0eb86b30d522a2a40fc2470bc5206e0a4815d00f9203e237863e901b14742ef480b856230242268c01111107be1e8835880f709a4161807b05d6022c0f748078b9218ea387c51d0e1d200e238863e8ff700fc0e4424d893a05740a4824c801713a400547f78d8e0e3234cc56b15b5018603086988fe701844ec424580c2091203ac06100e91eae03087aa8f2f01843cb418b80c2062a3f3c06117d91f860308bc08fbb0184465446380c2118a277c06109dd1f160308a5a8f83018454946df80c21b7a0f7c06103dd10ee030843a8f7701844e947a580c2218a3c9c061157d1a9603086a48f1b0184572478980c22a823b9c061185d04ee030813a8ebb018442a475780c22f7a39fc06114791ce60308b088e4b0184573472180c22c6a38bc06116311b5e0308a828d430184447468b80c2297a1b4c06106d1199603086648cdf0184337468980c21a22343c06113011a0e030868a8d030184343467180c21a0a200c0610d010e3603086d686cb0184338436380c21a821aec061133d0d06030897085c7018448e426d80c20b8a119c3cd095d07de238840707f106be21a89a880cf164411985c280c30d040304065865610141fc406183ee0d941b1835d00ce019403087dd08020cac0d7840504da202c23883f8835f06bc1c6880684db06bc13641f783ee1f82387c3d10bcd1b4e0d3850e8cc30d641ab838f0011093603e824d09e21792001c2e500050dd60fb83748cbf0b9442b4659822a216232bc54b11b5133e28e84ce8cab0a44441465188122032327c28b05f5192e1e488928c8f1464474405b8ca6016a241c4830cb11036241840c8823120c208440f8906103a226c4830899112e241844a8be3120c32f44ad890619821ebc48307ad0f6e24183da82bf120c0af447f890611fa007c4ad001d129e253800e895712ac00744a98952003a252c4a5001d12be257800e82b30564007415d82ba003a0a1c143001d051e0a3800e82930524007446d88da003a21fc43f001d10f621e800e82b7056c007449b8936003a203c407001d1016202800e8817102c00744998932003a251c4a3001d0f4e1e9800e87a30f440074495892a003a239c473001d11d623a800e88df11bc007447188e2003a1e6c3cd001d1116222800e8887110c00745458c96003a0a7c14f001d054e0a9800e888f111c00744938926003a24ec657001d0ec624e800e875b194400743ab8c8e003a1d4c64f001d05560aa800e874f195400743a389d224b202dc6450ca2016a0d7c5f703ee1f840d78739081215120d7c34103ee1f841fd83a30f1a0ea43dd8739008206bc3d282c300f608bc4e889fd10c906be0fb87e1035e0ea439c80410682016c3fd83ad074e17c42d188030a0219a42de87730a720fec1d58757056e3014455832b076117c61d683a7045e08542d1880287531fec0fb87e106820ea43d2873905620fec1d683a70992200c2808a790b7a08bc2a587bd0ee606ac418886e89930ac432983b384ba30821d4c3a30f1a06bc00787fb06821edc3b9824f05760b941d488030b461c8440543a987560eb41d38501153a122c2de8a7316d9))))) (q (q (q (ReplayFast.packedGroup 6 0x231c03583ed10620bdc17f80f90c42007207cc01503660a3c0d4883105fe0bdc0d288c705ca192407c847f01ee0414160818d03fa1dba082c8dd05560c5c32140f986f60ddc1a98643031a0c744f482c081270a3c00a81b317d202ec0d280b3004206a405b807d118e01ac1f6883105ee0bfc0da812d057a00741d4840d06aa024c1e580f906f60d4c321839b0692041207cc0f90896041200ec28f05fe0bdc00a84830816128c0f186db003a1f621f6c8b5102610321a7cbb70eed0bc60da8b5a85a31b6436d40a58bd2137200acc43002a0294063c1a9018d05661918aa4818f20c414786550b2a035a052c28f10ea0b4200ac01504b62e8200ac015018e284200ac8c7018e0a3c178894f014a01042058c59069e23e428d81c509e6065c0d283ed17420a0c32489c1016610bc58082b9008e056400a898f0edd10be3b28763131e1d7a1f6c483057a1d9c1dac3b5102a283440843b588ba10bc3b140a5851e253c17888c7081a0ea445a83a703c61fb43f887ef0fca13ec0528c6102c60ae451f41e3851e253c46381e3076a058c1f688150a9e2ed21f6c8c7051e0c8c54289b8876b25ac40c883513d60c8c13f8b070d1226e4373889a8693108c23f4237864628942f783f283c720cc41b87ef07da205a0acc8290f5a1dec4db885e828f185c21b86150a821fcc5a98720818b05640a3807c80c30314419818b00c103a621a888280c301843d8877f018a20cc3a2888308560ed43b14061818a16d441a85090f3220cc3a2866b00c2205420384711375018606288330c0209941ee888301d210e421885f509760182074c6010fc2217a062c7450ec603143bf8509057e1e641d782bf019206f45fd88f5029600545fa8c51150d03162fb882701d2090453e8763106a1d140f68b790f6e1e643d882b717ea0a8c43d81e3158e0a2414080bb018a11fc543804d131601f20f1c5f7104e03a41208a7d16f21e643b187b70f620adc43d8873106a0a8c0e186e304ce21740c183750a4208dc29a81e30e7e2234321807d061a115403f887e81d31d1412080e90ec60d242b082b70f62166643286b302fa219c11887568ac31d14120883501d21d8c1a485f7104e2de40c187b70f320dd43d887ed100221ec5fa863f0e0a11fa1a4c77f0a120afc3cc83490af218942248a870ac223d43d84561852a0eba1a4c5090f321dfc15f8bf5075d03a607488250ec60afc15b877f0f6e1ec2074c0e9088e1d8a074c5f7104e189429c88350e8a1d8c0a7810d074203a425484af08ea11c4237809700fa15e454385ab1592060c1a48919066103a63b185f7104e189441a87450816101c3f68999102a0ce422781830efe15e420d899301d201f211bc4f301fa26642b084eb035a0cac3884231846e08c41b245098a1217ac3d885990be30b0c30087e68bd71d8c3a285090efe17dc4198883085610d40a78aba8b3317dc4194509904e1424419836384c609c40c08b7f12d60d8a284c4530f621dfc15a876317f61d1406480150632014435b800918a223c444044d7832e02a44be43bd932e0722180c3d1095d05a60b4872a83e3102c4bb416981020c043b28169112e1d420b4c29102b605a44d28163071607c43a5824f055a0bda0f8c26304e205f459584ee82d3098c3a782d910ca217c48181f102d10c06131808109ae1d8c02d850905ca056c264829104ba0ef41808a890576065c138874b02f61edc0e385190ebd1426120875089af02041ee805f0ea2056c1d387eb0e9e2e5c544852b14c205bc53881a0889f0c2c4ba8b6d12a91136148840109060bea167c55f02761232040c3ef04ea020416c82cf179e1f243d98765055e0534313844d0b66120c169444d906610061488c0e87df2f3c13a8746866b2bb44aa833509150cbe124883085eb2bb42af8a3684eb117404082cf05b20cbc22783ef05be189c13a879f05ea1f1c2738523161e10043dd84d688031f1c0bd818311461db42ba88b7119218941c889f71216113217accb70f3d09d622e8081059e0b64197827507de100417a87b109ce23bc28444d78abe0f741f48a0114890bd626482b105e9100639987310e8a100413843ef889e0cbc04082df05c20b64167845d07d6189c2d983ef00fe22ac2af83c50856170c24785c50b0e04d429c859909ae1cc439582b10546222411387108b331e7c2f88c350ea1135e14884d705620bdc43785f711e61d2c2a5875e89af1d3c15e8c450ed6152c59e444f865e020416c82cf09e6135c0bd844f0e621e7c2848b490f611426148865304ba21f435f88ba889f020416784d708ba13cc197844f0bd614242cc8b0f0a0a2734598450988ba0204167832f09ae113c2f584c90be6142419985f7133114260bd84f30fda010462c8b31114614240be86670de117ce22e8081059e0cbc26b844f09e6141c28085f702f61fa462c824f0ef605f40e041a7834e0dda2f5c291161e14140c081c08b331404587444f8e661004316874488030ac4329840104ba0bf40c181350e5a113c246455f8df2123226bc08108ba09d413843ef88ba0fbc51b8a4507c22b5c582813b050d0fbe22e813b15dd09d62f9827507e10cbe19783dd01020b64167845d1212315413a827707de18ac27b83bd17b62c3c200874505eb1d8c14882f48803132456143ef8bd2135c55b43bd8e621e7c3d8874f04ba) (q (ReplayFast.packedGroup 6 0xfa44f283df16a61f12168c72d06c61dac3bf85f70ef6010c3c18645070a1dc45b185050e962fbc1a783750302199c33c8c3f06420f9429c8625110a10ac220844900fe0fa450d802f07be1484168824487cb13e4404438586c61dac5f7877f0bee010c3c1864506c61dac3a583850c4a2214220844907aa248450d43858e960d8c3b58bf50af10d8e05e84530ed10d3e223814f0c4a15e4237880702090d362758642828f18040a3431d81ca190a121c243063a1dfc1a68783070a10d42a2834f0b490d361b180bd0ed2098c2fd8271069a26921cdc69f10c90d8e18e83630872220a1b1c867017a1da4131834906c60e1618e888286c70f8c21885f5071a149430a431d817a1da4131831d0f0609c42fd8a9512d62c1c4d287a5069b0f8c54c431d817a1da41218263069a09c43a5872d017a1da4131896b04fe2c1c3d2838d02ca06040b3816b0d1e1dec4e8897d0902047c0548caf0a2a17d444086010ed614b43768b9105221db460887390d421c5c03f831d00f90d3605e87690486098c1a782710c36151c1a689bd12d609fc58383578fee0c3a1a7c74b0e5a02f43b4826308560f8c21c84350862053c1a081070bea18042fe83490ed61e94138868f01d605940b382db0dda25f4512803501521dc420580d4869b02f43b482630cc609fc30b8167069204b434782da848702f43b48263048609c40bd8617110626f430d896b0bd217f413f83070a72151c3d2838d0ef6059c363868f09a20c3c16d8a250901090e1a683e30e961cb405e876904c609c43bf84310872090c3b5860110be17d42928244848702f43b4826304e210d421582af0eda090c1b188970f56198c3c1877102ce200c2d2812d0eed0d36218843508720f8c3a580bd0ed2098c1388b070f4a0e341b4868902ce05ac34786fd0dce27444be82db0bea047c2fd86010c2211a43b58aed055e1db439c8c1105de1a845dc8bd10b8a13542ce43498bfa17fc1c6433d87ca17d218ec47511c10b062df82c10b7900f6205803d01b908de48782a30e36089c14040bd846e02f2178c49d0e1d0b461c4838506850b06047875c84871db402d8781086a00dc2a28782834b065c48281ac817b1cb45ad81a5032e00741f582c10ef6231c035828f19362e8414186ed0152090c05e42c1918e12f43b682c100861e0a160c01d096213dc14782810506065c054890908aa26d426e429d87f61b4a14bc5450b49092e22c86051502300c2af881d027508de00a872c83df127440d82fe83c7187410541cf8a82154c122419585fe0be40aa82c08033147436e884900fa00640ca41b590da2e82012c51d004900661ea80188367094c47c410588de10f425540c786422c5a05ec01d046e02ea050c68916490096020840b03dd008614b85ed053900764a68b35051e0a040d68025003a078c1788810803b2e84036801d0b3600840f18811035a12c40128307051e02f440a84f50a96130a012c28f19361ddc00e828f129200841818025038a11440ef40258eee2524012801d051e031c0f181ad0eb6220412580dd17660d340144025803a007c0f1881103660a3c129802511f2071404984b1032e13742c3875b04a60a3c0e780c71102092c05185d90c79007614780a1003a20541688777020a0c740da818d16ee1c1a18ec105051e166c4a487070eb6031c0288973049504160c3810485a3078c40880a1003a2054273851d05a10bc60c1831c85a31f94155c183148100760f182d105560072168c01505561ddc3df81e31022028427981ad0e22161c35542ab918e16cc05081e3005201041478ba100da28cc2cd8707009225ca050c28f01422e84036803b05a228cc5d982aa85a30b445d08777007601b43f281e310220a3c17888150dba073c0bd831d83c6204452087e485e3152c27c42d1865a1442050cba105a2205402081e3102200543df828f014206b40e6825102521dda050c07f00820ccc03584b109ea0d5c1aa840b076e02841c181cf032e05ec26e84df0b220c9436586d10d161a0c3b9845b091d0b461478ba10502204c03581ac8557166c383424b851e1c520f1c1e30eb5090e5a780a11755078e2cd828f0db21c1c5d08b7d099a2ecc3bb85f70316205a0d9c0150f7e00dc40c412d944a259c25c86628177166c14782d1025a0a3c2fb89790fde02ec0c58770818f090c64240bb8176031c3f8894b129a02a405b87e5121201f40ef84550366165c3d786428367184c321412d81761fb40968949051e00a43f481cf036626ac0ef41b38fda2edc3b8412d82f606cc36d8191031a04b20d9c17b0312061c096c7e917261dc2063c0150f721a6c05dc0c701761b6c082cc1904be2e8205dc0c7002a1ee42d980bb1116146408280430fe104161478035020a1dc412981c5012625343f28197096213742c3894b0152281c484410581260a3c4a782830fca02a40c18b110aaa1fbc07cc05b140a2422063c2f101770a3c0498b810076097c0e78173039a05ec36d8197032206343f48771096224645b885390fde016c19e40b3806a2ec2049c28f09e613ec27f84f70fda1fa459a859b0db627fc36e824b016e2e443aa40159292005200ec34f102100565ad80c7002a06cc14781a910622fa417f88c7017601ac05b807d034a02cc01083ed012603e41d483a7003903e614780150366069401081a900fa) (ReplayFast.packedGroup 6 0xe542d743578ae2005a170c5a106d5008616a89d1042e0082103c96b0c2e186c4de85fd07120d5a0fdc3d109a9063e28d818f18b1049604d89f503f614e410381fc823b11841708aad023a19640924383887e1442156c2ad17e905ce009800900220c1204ec18f002d01be2f28c0b07ae0e0c037809d02e606c2288c511088616e2288ca8d088e285a25bca1f0b79075625b81d48a17117c64a4509811a261227ac3d10a8a129226fc9fb0a9e08e428382ef1362272a26ac0c5001d13362158af68977300c2af867084ab095400b44a394b2005a1dac323157227aa189c455076e12aa12bc257002d0b061568016846f0a4417d8c1f1061078e33981e7044e0c4a0ebc2bb002d05a60b487650c0224cc3af41698ebe05a415d87b7002d05a63af81690ece1cac32481a985221edc0b6c983002d05a60b4872b074e0a440ad82fa82d306a43a682d902d2181c1348b9711f627444488a6314c22a743db84590b162294150816d03ad06a600a872a81fb0b9400b82c1049e2d7207bc28b0ca6097417c409f85161f8c25140958bee027c329828b0502065c3f1882301fa193c04a8237076a128a04ac28b054a0a040d4809f046e2fac3ac89ad04b602fc17b80f710e202543e8818d03c5128e00a874888ff0ab415d87b288b700dc19c441788b22b7a1e0cbbf0782105424743ff826e04e433843ef885a0fa21f6c3e907be1e920cfc21d033d0f960a1885687430f442c24089811200ba14dc2650c0e0b6414d4363847624421a6c50104850cee3a4832f87de1cf2047c58f064a1b44362832f11da16fc04783bb0d060b84392432f8a7e15445608adf071908de145823683a7181c131829b03a618d453189dc85eb06ac0e242438306132a043c607010d02f61d3815b0fd5011e22b81c0805b0cbc3f54017808e005c3b6802d0efe194c451834c805b02f43b48cbb097a090c13180170eda16cc280827102f6060442e86670e961cb434f86d10cf21a340a682910ed61fac1d380810eee0b6c17a81970ee22d8c1df833b187e00b419480290395090e3c182430f02005c3b6874b0e5a0af40a6829111a10d363a589c50e590bd600b876d0e96227c39642d18816056c06e412f825e11fa0bcc5b3114620320b8c5fb02c615042a98271134a2d4c25f8417071905be2a385011625005e00b804784861e0200bc5f7069a05c429c82d100be1dec2808913002e13e44d8830b077e08d455383430b7a167433e802e802f005c1bf834d02e214e4168877b0a02244c05e8769008e0d9c0b785bf02f216343ee416f8ef60b44280804714aa060433382d1046a011c3b88171002e0e641a685390ef61404489872d017a1da4365867110821ddc19286750725011e3b88171002e0e641bf834d0a720b443bd8501122602f43b483630e5a011c11a826307ca05bc3388841059a11443bb82790e7e0e4c0cd885c82df098c3448bbb07be107433385f502de0b22023c01706fe0d340b8853905a21dec280891300be0d8c05e87690b7e098c0bc834f0ce21a0c02386ff05ea16721a7c2cb0de905e609b82cd05d9011e10f82630d1210b422886670d060fb200bc2d10ef616cc0b88a4b069a02f43b483630a72017c3c18a1b0a4214c400b80470eee0d3c0cb81790ee209ae1fd85ae82f3140448989b1046a0b22023c5011226210402389b1061608d44aa86830e7d011e1ee8501122603ec4aa84331822011a07dc3dd0a02244c18680470d6a0b2c11a85bf0b8a087c244827904d60702023cb151489005e1a681710a720b442808913017a1da427c819d123212c40bd84c3060e005c3bb884116a60d9200bc771017a1da4168819d069a05c429c891307d6005c26f83250d961b4455e8683059a09e200bc2d100be1e0c0b885310a660d341b1876b17de16cc396819702f201043a588e70dda008c02383db054e190c07d8016869f1dec280871906420cac3b88b6317b10d360b882d100be1e0c2d983ab0bee292c1a6885314350d360b883630ed62fbc396844307421d2c0a7810c82e30b4402f878302e20eac1b1876b17de1894223874a82e302f43b48263069e0b4439685f70ef614040b88841026e0b34228877710d227443e9842d081202a428583ff03360c8433a87a482e30d8c168805f0f0602f43b485f70ef614040ec8171033a19c417a819b0ccd0bd65c68589059105c61b182d100be1e0c05e87690bee1dec28081d902e22744165836518ae0b220ecc23d02720f14314417186c61dac5f781710c4a1d2c1a782d100be1e0c39682f509d613b431c888117c60a9450d80e7009a01f20b8c0bd0ed21d2c1a7833305a2017c3c1842b088211242178a1b02e213ac17a826308a2274416586810d22076217ac1970ffd076613182db05ea11541a64171817a1da4131842b08a21d2c220844914361484168842f06c61dac5f7834f09f6067433886b103b214b43338165033612e40b886ed059205ec4ae877a833b210c0ce82cb108911465568437859a09ea164c26312fa274408f867106ca1ac43338b53059110be09c865c869f1dc41a78cba87db1bfc0cd859c87cb0b9c03a434f86c61dac5f782d10a0e017c3c1830b069e130c2f783e9085618941d58433085a1e221a7c3630ed62fbc16885490a760c2c02f8783069e18941d58375030221741c2c7a50e7e2a6a1a7c30b0856))) (q (q (ReplayFast.packedGroup 6 0xa63af85930c921d9c27b83a7141a065c2d982e5012a1d3413a808f06660c2c52084f9077e00a40bd854b0686093c471459382d21d3c2c6c02d0e55162e0b587890cc50fc658a8aed07e22ab451b44cb85ca098c46a88bf023510de055843687db00743c843cf879e112a134c4f709620ba41758b5f01162d420f6c269155a2a420c7ca550996131c2a487bb096a0fb200bc18f002d04960928016816702cc00b41e383da078a00cc1ed003106560f6819488ff11fc00b41b38366005a2b6c56d002d162634c80168b0b207c00b42098412005a2c1c5d7002d0ebe1d78016841f083c00b45818b3e005a0efc1df002d032606480168a27144c00b40338066005a2bfc709002d000e00180168a1b143400b42f385e6005a2bec5b1002d033e06780168af7257c00b45799986005a2bbc647002d15d641d801685530aa400b4571945e005a2b5cc05002d0c5e0f683168ad322dc00b43198632005a0c9c193002d15965fd80168ac32bac00b4559972a005a2a0c6bb002d14ce36a80168a5b21bc00b45258d9a005a28aca31002d140e43b801683fb07f400b4247848e005a25dc9e1002d12de47a8016892b264c00b446d927a005a231c8f1002d11864648016837b06f400b44599142005a21ec8b1002d012e02580168093012400b41ff83fe005a0f0c1e1002d10860f68582880b15ac00b43cd8ad2005a1c3c1ed0b0101460288016857f0afc00b424f849e005a0f4c1ed03d1079e0f681e686bf21ac00b4205840a005a02ac055002d013e0278016869715f400b43478afe005a101c203002d082e10580168677159400b42e18aee005a15dc575002d0ae62bd8016831b063400b4187830e005a128c251002d094e1298016856b0ae400b42b38566005a156cb7306a901863b180610e89074e16c81d280af015c00b42598f26048c050406184b2209c03087c7029a17dc4198289831609ae32f801684b309643cc80610f8e015c5bc801684b30054126c0610f8d076e0ed8016805b00b446142378c9208da10fc21f0442274211fc12314510806100801683ab00743c340e187be1164302835f0c62164c210881d09760fbc5ba855f06ca1a1434a886714ee03820e0c603152d06fe2a38b7f02de186c49b8387030213ba097c3df195e1a4c343412781361d443d587b881fb1e9c24740d1921a04bc321408f8962163c57c8843082e0c9404786d10d8a1af43e285bd0b7e0f1411f40c1817e1cbc16c860701be189c19d80c10e8a1404507889114c2298c319885b08aa161c2c58a1f04d61cdc208830b14720fe2060c0bf0e5e0b6430380df0c4e0cec65e889108aa037c20880bf0e5e0b643038627067623ec31980a90b0e0d2c2018347024d02fe06087331046030439981c1037e1d1406f84fb01821ccc04a87310516181c5308a630b1e034452b84170e7a02fc36c873501fa075450f84b70b86154411d8a2c81fb005c15d80fd0e55070604f82bd0e5506fe06087330ca606fa068c45d0c0e295a04ac2b1012903060e0873101821d142fb87410a0219a400b82b50d76256c39540c1827a1d243228ac3027a1d2431e85870c7e169406084f709621cdc26e8197051204c436e88510a3a03440bd87fa838304f43a480df0bee1d04395859910ca005c5a981bb0e8a191441d82e10c7906ee03886b30eae08d41b240df81be0eac1d3874902bf04f439940df83761d142fb8741049a1cbc12c873303821d24156815f080a1cf43958155057a189429c810701be10f40c1801705360f345fa8730887b140452a8c8f1232131425a8462880b0ab439b8405037617dc0e0874904b21ccc3958155057a12a4257862508aa11b41c88891079a16045f98730855b06ec3a285f70e8207043a482590e66195c00b82bb055a057c31242ad83761d1432b801704c614e42bf856b0a063054395869f055a1cc20e0c63f0bee1d0412c873303761d1422a846f08e21cf40e08017057610f20e0c5010a96060c5db8657098a12d40e0443d8e560f362238bd50c4a15fc60a42598bee1d0409e84530e921cc45bc872b17de005c2238bd50c4a15fc60a846f17c509360dd87450bee1d0428081bf0e6604f43a4863f0c7a200c22a85870e7a069648481a5149906fe39d872a8377051c3a4813d0e66057c51880170bee1d040dd82b10f6e1cc20ddc3ad028e1d2409e873302be28c400b86250bee14e43a0818303760f444ba873683770eb40af8625028e1d2409e87331462005c2fb8741030614e448c83ad028e1d2409e873309ce097412682fc828f0eb40dd81bf028e24bc24a8aa2837f0eb42fb8741037e14e42b985750ac6005c60a846f184e1c7a0dfc3ad0bee1d040df83d10e6e03043978b79002e20ec39541bf875a06ec2f386a90db906ee1d6884f075a057c0dd863b0b4e173c25583e50e5506ee1d6845508e211bc23a873d182a15cc1ee81bb01ca17443878c410e6d06ee1e685e282bf111c3954147887a1182060c0c10e8e169415580170aea18f42c386af06461cf43fa82590e560afc025820b02f62902060c5150b4a13e429c8555002e03040a38730818314542d284ff096218f431f85870b4e168426e86af032e0c8c14082890e7a03044d98477048e30541e78559009e0a2c0dd81bf014620f40af45158b4a18f440185870a231cf426ac3230d5d11862218c1486d7) (ReplayFast.packedGroup 6 0x1e743a48015051e00743e580290222053c03081f10a021fc422d88c681af1d2441b80d70f6a04143f8815510562dc4014814f02af0c2c2ac816f0856220a0aac79d106e007408287f1118e0c8c26d89eb01ea26e413f896b07b104163ce803d851e00f206bc79d051e035c0f880f9829e00a206bc8370f3a1e5c4158601003a0fac19683fd020a185a01dc0c501ba035c01d859481eb224c41a40f18772170a068c155005102de10f85bf0422084c4e8409584ca05c2047c51d15d1018e2aa885e80b30a8c15281db01ea03c403e853303be013c1054017849e005a019c3fb00820a74328882c805300cc3b2808f0b6600a43b385b50ea2016404a872a80b300cc3b28029179e1d9a014c72b0c4e00cc3b280590ea2025431380590ea200cc3b28029086a0a2445e818b10621d3c12784ed00c501660198765011e25ac583827f071a01641b486fd0d46062c01488c70e9a098c4b68c110ef2162c2ce816713a225f4166812f0e721a842fa82ef011a2f442e186110a0e081a047c0330eca00a43b1808f0ea200dc07482970ecd02ae27381ad0369023e0148763011e174c3b3408f80661d94395808f012b056c144408f8066314a031c1db0459015602a84f103dd015624e8ba50bbd00ce019874d0052231c3954047808e1e92019cc7500c600a425e80430ece168c031808f052a2de401484bd00861d9c2c182630ec61404055875b086e025405b83ab03b200cc0cb89d101f20b2c2ad403380c6023c5bc8029097a010c3b385830ec602ac05b83ab17de0a940688063011e1cac5bc8029097a010c3b385830066285c1bf87630a0202dc1d581d9012a1d5402083fb01561d6c1ee857f09da015438180f103be01f40e4804f079605ec0518a55026a1eec35a83f080ab063402a86ce8067023c03187630a0212f40218767005202dc1d581d9052a2de413180950eaa0fec2c180ab0eb610dc2bf8bef082603e40cb81eb06422bb422a864309da0a9407987d103be00cc03e40f993a20b2c3ee8361059102de031872b011e2de404a8755008200a41fd84bd00861d9c2c1876301561d6c2808bef016e076407c8a17084e18fa07cc263086e14041bf8391068e18941cb835506422bb41f087dd069e038e11a8af30d6902de205863f08aa11bc5768a1706420e3a04ac08f005212f402187670b061d8c055875b0a022fbc39583330616255405b842b075618942278539068e060420d8aa7142e031404a40ab805212f402187670e560b940558755016e0eac40140b7861614040ec83bf06ea119c1a140ab87f60104204832b12520e3c50b4063811e00a43a882b10e56132401682370ec60e9c3b382750eb6018c2fb875f0a020dd40c78755060e0e4a031c029011e0ac40bd8063030631d2031c291049e14b40ab883103b60bd401a843c8043099416182790342018c010821701c6182c14c408f8e9e00a42fb875f04ca023c3a8872b0f6e21940bd818100021ab4055874d058609e44a881a0815706b41478ba1129209440e2408f8e9e17dc3af8169011e1d8a050c6090fad00a60c280290ea200dc3b380a10eca03e432280ab016e2b4416182cb0e9e25b4352817b05762fbc1298625110a082c2b489f7009e285a0c2c0290ea201d405540f98ec600a43a880ab016e2b44608807106ca02843b2896d16a631d205bc0a10eca00a43a880370ece0eac0558263016e1d7c43980f9030a0aec090418588a61d3c5f788008243094c38740f9816e1d7c27b80290ea200dc3b3872b0eaa009c19c81f70eb502de05085f70ec902ae0148751006e1d9c3a680a10eca1cac09080ab003a061433686670d2202dc02e8071015a03e43b1418582ca099c138817b02fa06042cd875f0e060ae44ae40b780521d44395874d024202ac00e83eb00d60f74020828f0d1a061409a813707fe02b41068909090e12244aa830701a602dc03e88130ec613ec11a8afc830b0bbc17582130a1619c2055c0290ea204843a680a10eca02ac02d876300e21d541df84ff0e560074630807915f60f8433a83090b6e00ba055c74d0e5600743aa84ff024200a43a880370ece0f746308c41076a26e422f80aa824300a43a880370e9a1cac1478121007b102c0208979018a2da401e807c82431cac3a6801d07ba02843b2876707561d54630809318820ed44dc8121015712e45ff40a18e560d4c4c680ab0e9a0a3c4bc801d1742031401e80a0815700a43a883530c2a17b4138818b0c3610e41a48b530d4606140b3875f0d1e25ac4c6872b12fa0b6c05583eb014201ac20580410a3600941ac8763076e13ec39c85c4814300a43a8803706a61d5463089eb1372186c30a896b024210e42fe80a086a71cac1a988830c2e151c2a6853d0bda17a42ff8271040e0d243d2868f02ce289416d801d0e990f6609080a0820b10c421c826502090d4e1ec874d0c2210c421c843508561cac1a0828f00521d4401b87670e560a04141894f01521d6c48489b907ba318422a85f50816190c13384f5045613bc290835287b31844218843904c604161a08bd6805300a43b2818b00521d94135872b020a1d3c16084631061041601487650c021cac558815b04d6062c3b24095932219dc20981050f4a0edc1ec8309068601fc01740298bee00a43b186530b1a00a43b1875f011f1cac3a78653035100a601481690e9d)) (q (ReplayFast.packedGroup 6 0x9c40b3897d047e05ac0c0817d056e00a40388c110d022b3415f862708aa0f7422b85f50c1a148429488610c8613b42fb87ad0e8222244408581009a2f1a15bc45504ca219415b82b9058606ec4338b5302ce02ac49a42c38586219c0dd42c3817e219414a802902fa0afc1d742b9856e16cc01b802f05ca12b431f42b7806e00bc359886504ca00a403081030e8e1664010c253004220a4331851902ca059c055879b180e0a3c0d9c9ff0edd02ae1618278804305ec0c08b5300021a5c35c86ad01561e6c1618269004102ae3a38273051e00745ff80ab03660f742ed83f28207016c31f406d92aa0fd41f4404980da077c024818d041500c6440805118d2040c03e824701de0f3c0184207886a185c590898d137a23dc2fe8389056e1a2413884c1040e10d4074850712ae0efc1738c3707fd0ade590898d05d60ba409b835d01d10ad61be820485632eb41184297856600a2144c263132d09d612984e70165046608c88a484c3078429b42498a8a00ba121c471005d08de0ef856a846708cc014415584ba12740aa4233846605341488237181e209a11bc14d02c6153c2964233805e08dc4148029029a0a22092c2e50bf60492070c42d01c104960928028845b2fd40144213821a00a2106c2b10ca6095c15d8201019e01f446b806884030f5413041f78ace251441941ef902e02043cd41db888200a20ecc383005106d602787ee8347098c1cd40dd897222ba034c2b105f9013e2fb8069009e00bc0d1804f0b66037401483ad088e15c20d4c0c5080e20ba06ec0dd01bd068e02187c28327101c239893082ab056c4f64145978600a2034c3ad04ba055406f404f875a013c03484430bee08cc0d48193109a04ac238858701ca031403e806b168a1d04288873680d306d402781a3075a004c0048011182a0c0c18281a908aa11c423a88ad00d21ff44f5814480d30f444268068836b0eb44074147802600240088c15060a0092027c1a3035211bc2fb804f0ae60aec009800900223054182840b0ffa06d4404404f828e05140d483ad0926189402781bf856e00a2027c1a90bee126424d846f08ea11c40d181bf102222b40c987a90b4e0994138807d0306013c12389c0837f102c0d485f708aa0f740df8c410fd106fe1d681a90816124c312845513d61e8c1328271030606f615f8028836b0aac5e341a9875a18fa0d1c3ad109d064e1d6863c82e3062c3a341698522092417b409b81361f22029c1070206108c029844a82af077c0c68200829f06342bc40f590aa00ba06ec02f01ba03d45bc814e80671024020851d0b5a0cac01989290cc1053e25e80430f0e329c0ea40f5805212f402187c701ea111c3d587b9061614140c18a41098e12d4333867916f230fc3c383210ee903d625e804301e90376014806100b612f4017804301ba03d646087c881bb01840a6849d00b61edc5b887b3055e1132053c23f0cb22bba046c2b50051015e08987d2805f1d2401785b3011a05a432d8171051220da017c02f00c2015c447882a80af02340b48837005e00a40a780570fe20c2c0b78061093a055c3e54057805e029c014814f0082102c02b80610a3a098c138887302f6094c1de405782d220dc04680290b66294432d818300ad02360b4883701ea0184046882b016314040df408d82d220dc07a84bd02e202340588035014e098c138828903161f2c014866308a605943da80c90df502360308171097a05a441b802f014e098c20584070fe220642838289031625b43e58663086e2c1c4b5827f1822059c1b487390d4204b437e82ef011a2aa2058c0f500c205c425e8169106e029c13180b101ba0354138829101521f2c13d897d059a059c26f8662816300bc3f880b10f960a4416840b18fe205c40b48837014e098c2f887b50052062c4cb819308b2159406a81df01621bea0b8c02f029e1d9a07ac02f01f203d2098c189034503d601780f50082147420583d1001e12bc21188b30dba04c406a40f58fe216cc0b4883713461f2c0ab80f51055055e0538b7908a600a40ab87b482d317dc415802f014e05a422987b516f200a43ef814f0ab105a62fb882b005e1f2c44c81688223159401440d7881200ca017c0d7106e00bc53540fb84c609c45688c110d4900be06b8837014e00a40b887cb0a462de422982bf0f6a00bc29c8625096e2162017c0a70222018428081710f9600bc3f8818503522954183891901f60e4c40c41a9814e130448980b70302098c5a9885d0cce0d9436886a7059a114442089d10e7e0c9433a81a0830b14040c7818116a621740c28913016e2b441b241858a7615241c2402f8a020c2c1ba896903022d4c3338679005e04e41e087c5122505c6014811100c205c43f8865700ad05c6014811100c2140425e833300ae060c646854b048629542628307061a12d41c98047103105a601681a90f6905564e280288223035c41b8111005104164c6854701d1035e074860f0b66120c06b87cb052210d430d88bd0a9e083c3da40d7814e2c840388c1115a22c1c58f8b82814f035c0538837086a19ac4c6888303161ed429c8547005220ac0de809d04a2140a053c74914d61e7400a87cb01ae00a40888061014e1ed44328b530375029e3ce8029022201842808669057e0a3c2b2887b12f206f40ef80a7092a1bec311856a81af035c2fb882b01ae) (ReplayFast.packedGroup 6 0xe5432985f700260dbc08b81370b92006c207877504ba13c42c38413066616cc1aa8ba3063e0014061840308aa11e403e807f014604d4318848f050e180c36f41378446004a00dc35100360d62009c097072a194c0098145026e1df40bb41378026025c1ca865303ce13943fc81730ac604dc100816103f6078c12b41e78026051404b83950ca616a40bbc2f50021004e04b8653072a07d400985a903cd004e1ca817709ca04dc3fc801283eb025c1ca8117012e194c27481e785ea004a0a2c0970ca60e540fa81450b520c120a2c3950ca605141ea83c9001213a42b1813703f6177c11381e704ad05161ca865307460514004430580120bd61e481458ae605120fac0970ca60de4182830306da07d41b584f10eea204c12e80d700fa030c201812b05f907d602788ad01021dd452340978bee07d404b85390576194c159872304ba30843a04097812e088e32982b303b618920fac65304ba0acc0fa40978446025a0a2c4e7128d025e329809705ea1ff204bc6530bee16cc04b8567028a2f1a04bc04f0ca60c2415984e704ba0dd40bd818305761184105809707ad0c2632982f58ae60512150c6070542277431a416f8f860c2c0b742f181ca0cfa0f4c40900d505d618b81e902ea1fea0a1c5e70956050c12342118422170a176c1bd037e1edc3cf42e781d61c2a154c2b105cd099e07582a882a709c413387a4807f054c01f83d30096028a0a7c297054a00e614b80e701d6077c2a0870b0072053a0c3c187031a1c2a0a7c051029e01f40a983d301450b9e0ed8a268267039c09942df852e039c15242c98dba2cba161c04d01c50afe10e828c8213161c26a80e480530424014410b821600a2083c1070051050e0a1802882a7054c01442bd888e00a215cc44500510ade21f8028827f04fc0144141828200a2025c04b00510406080802880a30144014415182a200a20a5c14b005105360a68028855f0abc01442b3857a00a2158c449005103be077802881cf039c01440ed81da00a2075c0eb00510ab631384828557189c32d402b8c4e00aa017c643005d0a3631e802e84db1904017426988ea00ba12fc3a9005d0906275802e846f11ec017423588ee00ba118c47d005d0886276802e843b169c017421b8b4200ba072c0e5005d0866326802e842f191401742078c9200ba0fdc80b009d079616f81e483ef141c4b4403b851e00ea0ddc40b03f506ce1ef83ee830b152c1a6408f84be023a006c25d05e1002e006800a82d7094c2bd4139897a07da09bc563051904360c8895c8207085c54540fb83ae30ea039c09700e503263e4804f00c102ae13180ab1276275a056c5c30b7e0efc2a787ee80e3086c50e406d87ca00a202ec58700a7281c017404d88de00ba024c02301bd01161d5802e80632eb41384023840e011401880490306008c49a4049806201140108241009a081c029848d0abe04dc0368049126a12f45a9805d0d720d9403082c504d2168a036c48d026e122c2af826300da274416583ff06ca1a143478b5305b60cd44aa8381061d01b60b3866707fe0b2c4a84053804201140188029048210ac2fb857500c20174029804880bb09940dd886716a6059c055879480630114010804d10ca00c44b6804880a70904014842b07ce15d40b5818500c100c6138896d04ce199c01886e100ba04dc4b08287091e0f1c2fb83750f290116010804d017e007448480a9129602fa018c27104ce070c333867f04620bbc174813907fe08640224021809a081c3a3802100da008e56880708043008c2d982070e8e00a401887b304ca2194359802080631d1c01880288047081c02682e500c216d407d87470052008c3d9826510ca06ec359868f10ce059c055879b015a242400e4023805e12b41598565019218fc231876f110201440c6803500a631a4086802301de08dc1cc844a81f71d1c07d806d8f360a3c64f801c809b081c1728455009a01b42da84ad01c718fc017406d856e1ecc3a3802900da00c62b282b30192118c3b7888100a200c4086406d856e00dc036879b047e01c64b686a50562218a036c7b3005e1d1c22a80290c8618fc19b831d0b0e169c2e685d51102138c0368829051e2cd42cd81b280db13dc155888d0d5e1fbc18383210559013622a82410206090402680bf04e6189c10382b700da20e44b0823900e2048c13682210912170c27d88c680db00a41208207056e1154036816b0c3e18fa036c207056e0134036824101c6122410e81c3073e0bba10ec207056e090402680bf00da038c1dd84890a0210bc15f82b9046a0bb4110821d171a231a15fc04d017e117c00e42b98fba0d9c15c40e3885e1154248813701c626d410a42b98ce21a8433383df083a1f52071c235182e0d92036c029048202fc215842d0866121c242816b0a02007422f8629046a08f43ee404d8482189c10382b7009a0ae4030806d009208fc01480e302d610ac2178667182219c20b5c2bf0bee1eb4231816a81c708fc280818501c60b0c1f3842e8587219c1b240e3843e038a024c029057e1e140fc80c90ea6118c18c88890b120122036c1291072258411c80710246122424380fb04da19b442e82210dd61b242e185c100da141c2a8830e8573115402d863f04830904017416b8bee1eb43a0849511110136133845504e2060461e804d0207040c030404d84ce)))) (q (q (q (ReplayFast.packedGroup 6 0xf43f7803b0a0a03d4030403b803a14041ee832d0fde0c2c22d895516aa09bc0bd8b5300761f1425f80cb883217d201dc1ad051e0cc42c382210b7e00ec11781c501961c4a007c0b100c2003c19680f709ee212c17840f7803a02c403082f50a72073c19c80ba80ff03dc03f879a801f03e4205800e81eb042422d850d01ea158203fc45312da01d43d98b5305960b341b2807f048903de07c80b100c2048427b8505039e03dc19d82e1053603d43fe412181620482122c29704e504860308b7f12d60bd429c85530242073c1808339048a1e2a180c791048b09144b642f59622186c30a8b5308720d22169c29701f20b7c23181df00fa012c1e989c0807300e439942c996f201ea163c50100c10b161e880e500ee0b22093c12900c100e601c8126858706b419f4039807201ec02282490f9220840304127824e1f240278061028e00e2093c03900f60b0c0c1812714a20182161c9d500f500e601c87c9008a06f415e8625058624520b7c1ad05e100e603d816f049200e403041cf81ca14320b7c07b02de1ccc3e381270a0a0c2c2328b55039e06ee1858465050210e44ef416f80f600e60b787b90a8e183c04d885f0f3e0a5c01c81bb0e650a9e0c08b7f09dd06ee07c8106826f086c09b407780ee06ea14dc40b06010a0e06f8746828f04a403d400f84920f4400784af04d2013415c80c3028e086c2c24281861614143c484c284e7118c16f807c83eb0b7c23181f5042506ee13481ba84b7083c0a8825b05ed056614182810152065c0ac41e781a20a2c0f341198432268a057c21b051901ee057882903160464011807a8467052c09f807d02af0a5c23141198f861d040578829011a08ca03dc0af1052055c3d6860104ca01ec08c415782ae1d02111c24f092d04663e180d1023101ee03d87950e8202bc414801d07ba17d430b84310872162c138415781f20a5c2a08157052e041c10980eb0445055e14b82b705722f1c29981e10e020a9c02880e702ad01ee057882904e602ac03d4287811a03441794119815e09ac41440ab815625b2057c0af0f86008c3a0804f104e0a1c3d6826505361e5408c896509f6248c4624119815e1f0c02182870f5a04640278827047201141778839058a0b1c14682a18b0e2ee42e1429b850e1eb405784530f850a1e05787c30232013c4138239008601143a082bd037e189429c8287133228ec1464287857a01140df862501f2013c20584af07222fcc1c3411d80ea0bbc1658760823302bc3e18023037a02bc3e180430e82013c02280f9057a18942028347178e013425484ab081601cc10940af815e1e5400a8740815f0a1c10383a7010202bc3d682d911f60a6c42d8118815f0a1c3298207074e0a84040874104c60acc41382e504e205f4336866705a21a4421581db056204741258bc7015e14843e987a50dae0eec2a886e5047618bc2e042d18522053408380e7114d0a863a0814d056614b211bc2370a4a0bf2143c741029a0acc169426d84ae082c08082fc844f01c4150422380a21c02107c2a501ce01f2100c2fb0282149417c41fb82a201f20aec15d15a907d6025807c83e3097c0ad81e785fe1e3c13480e283c7101c1348caa83bb09a43c741b98486038a03dc07b0f2905fe08b8137065905ce07282190519036e0288212818f1fbc414851b01b6143c40b8747008205cc20580f9018d05d61908b1701a905ce28d817281b71fbc3a38175035a1e6c0d58197008225f405480db018a0a2206dc0230f92053406d4175835a1e6c0d581970e8e01040ba840a82ef1d1c28387ef0a0220a427d8373102e01043a1879b02ee102c07c8289018f035406386ee82ef141c3f78501105213ec27981770e8e05ce02087430f36008c0b987c9052220c43de87cd0f1e2d1c36041778a0e1fbc27d8197035606b43cd8747008205d601187c9052220c44be80a901a505ce0d5850f102e0204110872881b300543cd8263052201041688081102e102406c80a910ca21cc4be87b3032e083c26782ac81f720a402187c902e603ec13882630f3600543a340fb8f92060c0bd87ef049e1d1c0a680fb18420a4447c82ad03e105ce41480430f920c2c3a38b550522060c0a680fb049e0bda0b0c26310461e6a079c15b093a268a061c04f0b6603cc15b80f70272030c02187c8828b2de43cd40c3828a013c1ce82b701ee030c5464145809e0adc07b85b3027220a42b085390e461fba07bc0f30a722272079c24902e603dc2e585310b8e03cc1e88249073a22cc2058c1481e703cc2d98879056e04e2079c39d01e603dc29882b7178d03ce12480f303ba023a079c04f01e60cec2908161049205d409b87e50856255429c814512820c340bf87a50bfe1862079c16104920e740ba80f30ff905d60b0839d0a620adc3fe4161809e10ac29c8145061605820b9c42301c5058629c84cc828b1fbc414850506162ad209bc24304d903de124828c818714c406140f3884609b2061c51d07a2127444a401b849203d400d40a3843a09b204bc6530026023e072828c803705cc08b40138566004c07b809700360cac1ca804f0b660b9408d8081010e1ea2009c1370576025c009825d06f6194c1ca82a501e6147c03e808f02ea0a8a00dc01b0522025c1ca811709e2006c418865317f9006e04b839503d6194c12e801b03720be200dc04f012e) (ReplayFast.packedGroup 6 0x30410687308067003c0408043002602c40198291012e09d440b80d70fdd02c6131800f0102004c02188a3019602c45448a9d05b2298c0cd822681630a4400988a300f611fc06c80410a3a2cc417c805b016103663f784c90f45032e03d84f70962003c02180130f921ee43df82bb00b6010428e840902f2161c35784dd0642065c65081c8805708a401540bf8ca605b2009c1470025023e07980608027032c009800f008601141648063017e1d1a022c15f001d004e030800f008601ec009804f0f9200545bc806280270114030800f00f6060c04780130163003c03d837501b21fba047c00f00860b244638786808b01840228015099621cc03d40638f360acc08d4045801e010c3e4800f009e016c03d84b10306246429c85570a8622e452083070f7214740208045076e018c0ea83dd15b214ac215879f037e1892031c07b001e13dc258826313b60f9c2fa848b049602c4638403b8d121b5a00cc2a5054603bc0f08c14801f01ec01d80630032003c21a808f01c608644f18060811f10d414888bd131e093c398808f00c1038e046820081bf068410f8210813f088c0a081510a4d024611f8aee81130234179403b80761d1c00c806301070534039c08d0a59011e046824f184100ee00c8063001e01ec0238073012e0424046809f01060ac40ed820700763052041c72f040e02343128405068e14e404b8061182a02dc038873701121cf41ee80e308aa08dc522813501060f145998c81012101ce00780470032018c03d808d040e01cc21580df08aa123409a82f281bf081c0714073840e13dc04684b100e616cc3128539068e101427c84c301c60c1c046824f05f2305439b8237046a0544035840f07b62852039c24f040e023403082bb0a2a01cc04780df06be040417940df811a093c06f82f8811308d4250808881bf09b410d8bf8814305040fd4063814201ec031801903062dc40b08270814301ec0318019012e049a031c06300f6028406f40f5855e0a2c4bc825a81bf2dc43a340a180c601ec00c8bb705660b9405f80f4811f086415782bf05fa038c09581fa80e7081c15f4063803201ec0238bb700c2086400a83b3055e2de43c280630f35011e00c814d0522081c15982fa808b0d6c0f48354803300640508732803301ec02280a10306003c00c87c70212152c51187b9176e061452a84c5060e0c3425a8393008e1efa00cc07b008a02840c18b790f0e07541f580190f720cb4520816e80330a3c0828217008a0104047806b051a08740398ba9003100ce01987b8815f0fec2874045808a0286011800e811308d43864071861606cc55a843305010116082804500c20aec53681bd0c4a02bc1544045801e01ec0828733008a1e1c0ea83dd01121ee403880df0f3e01ec28084b104ca17d430580a100fb09c40c08b530f4a1f14219812880e7052c09f807c80e30a3c0d68b77030e2312022c10309621ccc13180890f7201143cf896d0302217403883dd014217d439f860b09a62552038c50112da060442e86d116a61ba42588843064a1abc33a80710e7e07b4167846b083e182c14f4045837a0444039870b00a20634367846d144e0aa40224073837a099c03941038e6604843cf850104c602244b6818116a6217400086d10d5a0c9c0a281a1020602dc16a82990c161f120a2c66d0d222174131897d04f20b6c08f8caf07c202843d287c50e7e04a61868ab4811314041858375036607dc0c08b5313221f1433b8088824306f40398405021504160828021001d013614b804c820b003c082807a806700cc3df411384c602dc09d8115022609ea082c1050f91042e120826081bf06f425d80738552013611981f4808b03bc085400f801e011406f807b009e0184026812903ad013612f8073051900e612f803903ba013206fc045001e0a4406f4109858e01ea022c00f04be079c03d80450f362de400780f784be0a1a022c07b01ee01845b8800f04ba097c02240f7801e01ec12f80f70f1e09a401c40f79042011207acb79023501ce17d82f902920892026c0d1055e0bf2022c0d1011a0bf201dc241051900e612f80e2801f003c03d803b0072013c03080450a021aac2c3828c8077003c06f803b037a03e415e804b9742012c109403b801e01140dc807b0072003c027806101be03d401d8073081601140de80f9057a1894254804d0b1101ce0278045037a03e415e82130c4a01cc2c4804d095503d606f879108a606f407c82bd0f52084c083854100a203ac38340b183361e92007c00f02e2003c03d80b101960fac00e814481972dc403d40b180f6062c0a2828f102e04a40c18061049202c43f78041004a01dc035871c81630ccc5208109065a0b0a03fc249058900fe2c3802e801f01ec007828301ea003c03d80b10505003e03d8039001e090c1f5801d007e06e412480610f3625b403a8c1116a60b341b2823d005e0bbc2c38bb9042900fe00781b9049202c4030400f801e0924030807f0506151c0dd885f0e6e1cc416f824503be00fa03fc07f003a02c414780cb007a1fba065c50108b61c9a03fc0b1102e1e6c01dc3dd0a02098c4b68c11086e2d4c1b2823d023a13043e284bf01962552007c00f05061cf401d807f01eb220c218843916fe054c0c087a480ff140414680e30b0e11540d2403b85061cbc14282a712d9003e03f800f003a)) (q (ReplayFast.packedGroup 6 0x360838001001a0114021805500a6031a02ac0d100e5014e12e8291020e0152022c00300020a0c2fd818b011a3034065400d8002034400182af001a0114148815500c22e643cd816102d20b440d4832d01a20abc0b48291020e07ac107899707620572022c00100060034019c18b0505003615780d105ca093c065814503fa0252001c00106660034050806d008a014c032840b0082000c03f80610066062c46a80b715a61e441ee8617086210e42fa858b171102de04c80b7051205d408040b781561ea204cc79f0f7e18041ee8617086210e4443858b10c90196397874700b71ccc2f8873080a70ccc02982d3031600ca029c1710222015c14b8747014201b419981070e7a25ac029806100c609fc583842b0cca2554361809e80af090c0324045800200341998033031603da006c001001a00dc3c387c9008a1a743cf4045806e1f2404d805701f2062c14b857f0089015e09e87470316053a006c00d0a720ccc0b18032801b00041998057001a01845cc803280af0344172824f03fa00ca029c0e5022e0c840298aec800301a400080230f92062c21a8107013a22f43cf824504a207f40a58099052500060348000802308fc16b805715dd000600880a100021e6c0c5805a8003004400080b704c6062c0198333065a10340808747029a265a05bc0a100b60362050c221019100061f580a1011a098c138817302fa01840d7803302ee19b400083bf0d221ab406f82da81430284083817300c206bc0198177077e02dc29c80ec816f098c05b83630b7a161c082819704f209f408f803106c903b613185510a7e00c4138838d02f601640d940b9829a0a4417b878f017208c409940a1814203ec03080af01b3020c3a340af886a09ac09a814d12ae1cda050c107066616bc110803300b70284135401180d200440108c9080b30c1c0434011802203b402c814d055e0a4420082ad05f501660b88011826201640088539012a10d44234011802202340654011802201641fd85af015e08ac046809d049e049c101805b0a6a0742008c05905820044065c09d049e04fc09340118582150404e824f024e03bc101805b06060784008405986de0dec02c80cb02121084076812f0522097406c41098196016403e82ad008d032e08480ca82632f3c0f74109828a03b65e7879b03a61eca06cc1070212069c06c40cb80b20dbc00b8107049e0a44093810906350166065842b00b214e4423874680b30164076818b020e010e021879a81db032c21282af0549016602c81308197032c29c81630e8d032e0658131028a03b4208818b0f3616ec3d940ed820e16bc077829d0b0e0ddc0768140828b0abc116414188521154318852f1589032e046837b020e027412781270416080c59f822d128607ac1a280ca80b3023402c40d781ae04fe59f820a80b30dec04e824f024e082c1018b3f003e02bc14e894306ee027416080588273114c3d940c98356041204ac09501922a32098c32f0e5d01ee03d8060825f0abc3ed40c797320182001c373000500ce01980c6815700cc055412b8272000a094c1310005027604e8002802f005c00141278a26000a090c56d0005002e0058002823700cc331410d8412000a084c9ff0005041e2408002820b1ca4001410387fa000a080c6ef000503ee2be800281e715bc00140ef821a000a075c16b0005038e325800281c315dc00140d9874a000a06bc2550005032e22c800281930f3400140c18312000a05fc191000502c628b8002814b0c54001409f80660c3a04ac34b0005021e268800280fb0d5c001407b8a32000a034c5f70005016e18880028097146c0014043810e1eca019c4bd0005003e145808d013d000e00185f90066010c137800f00f6000c28080e116a601f43e284b30c060cf455340438006003c03d850101c229540c7830d02a5004e04680cf041d000e007804b0086000c009807b00b6228c0fe806d012a055c3cf405b80b6012e0098003001e010c3e481bd057a01a43c3828301f2012a034c00f0086000c06487c9057a004c03480bf0f3e23ec058800f0086000c06482d903820b744488a610c0e01ec280801301822ad418680a48183003c021800301920b640e0889104c601ec2808013082a10ec34f855c817f06f40888044816301ec29d8549001e004c30388fb05b2298444882dd014b04bc55583c280d3003c00180f902bd000e03480d1002602940018060814b016c034c06900c2004c04bc08d093a095c06882fc80d3003c03d850101a2004c141829100d203ea040c1f90ea501c60da87ec80d30e9c2514063820e084c07580510e69016e03d8b29001d0116109810700a20b9a019c061001e010c009803300d201c4022808d00c60a2c100805b0e8d01c603d830b00c2004c03885390102005403140818f92075402d81bd16d62552034c0330026003c02188a300c2020400980690522005405f879a80d3003c03d80130f921ee43c381d50576016c020851d051e11740bc87a1039a161c27b8197014a18c2019c013001e010c451806100f600cc1ba817b00e214e404b80b1011a082c009800f00f61d1c28a865302020304034873080e301ec28280708163004c04b8291011a053417b409780f6003c1ba817b04c6004c3e4805b05da189410182a903c21a7c3cf4033806602060228013001e01ec3a387370a3a) (ReplayFast.packedGroup 6 0x6436e80c30e1d0056000807b006e018400a818b00e21e6c3b784ff04c602fc4b6817d00621ba44c88677003e205c1918c3f001a0c1c20980f3010d007e00180f90492101c121813703b212a200ac0030816010400a882c8037002c3e4818b00250066001800104920f442058025094a090c0354015800600d420580a51151004e03080150025005e3f287a307ba09945c34015800601ec12980e1051e2cd40598302802701a400080030016018403e807b013a094c0708013002a0c0c1d080eb0bc2092400b804108160094094806b018a03541fb80370136129a00bc001167e0c6c1028371005500560018001013a00d400f82b50391004e0058023001f03a43e44007800213ec11c854f12c20ba408a8a8e80070004009804900420a0c0b8800f000613ec4b58b0704fe054c008800706461cf41a084ef0486059c01f84dc802300044b5815301ba13ba003c0010506004c13f896b160e0e3436286c702a613ec007834109de070c04f816501ba059c4de832509ba0f8c21585910bea096430089090e620a5c031813505de0bac08f87388007002c0098049004205c4007824d0022092403e809d01c2094c03d80eb167e000c2ef83a1040a0a5c10d821d000d0046007824900fa0f4400880b10bba0adc15c821b1829004e00587328023092403e80b107a21c3c0a18269048d003e005815e801b0034576400b801e002c009829103e1002e00780110026005c04780010522005427d858f02b6002c00c83a7005a006c1918b0d17a613f40cc867509c212e413b819f05fe1a9c11780f10d11006e000878b172e1e8a00cc0010b1e1fbc3cd832317a6066413b84e0802f003c009808f173200040ad8069002e09ac00c4017812e0182009c013001e00ca008c001001e00442d9801702b6006c1f68b970f5200a406380bd102d00a6160852c803701545cc800102b601a400a82910f362e5c3d982af02d206a200cc0150f362e5c23f852c802f0044009806917321d1a009c00f00d2004c3a34011801e023c014800f00c2097403d849d009e1d1c2fd861702c62cac1c585390bbe161c3188633082a048c337400f80d20064008801501ea003c398893b0e8d00460348019002e006c0418039035e1e6c008803b0f650046000800b0022010c022845700f20c8c1714045800213ec4b6817d04c60efc03380310dd20d9433380fd0476142434680ad09b20b6a021c001077e13ec03382e515de122c09d808507ce07da01dc001029a0a4427d800b055e02e417b8817045e27ac02e80ac8073002c3f780830a9e24ec30d87a308560abc168401b8032000400584fb05ca006c39b83bf00ce1d1c397854f163e2c1c590836302260244350401b8e8e002c057401980d200e400a8039002e0184000821900160a4403d825d023201bc10e8830802f01a4000800b002e006c27d803b00861fbc00a80190f35010e2fd854f13e900ee00d85b3055a011c00b401b802e006c00a8bcf10661e6c0a681d30f660abc200401b802e0054000800b0522018403d825d013a038403e81c7167e0ad200bc039002e06bc3a34017802e00e42d982ad011a0a2c10040178002002c17280390b1e13ec00b808d00360efc2e1803b00861e6c21a81251405010e05381e50eb900ee04588cf0e8d006e005801b0f1500e60b88029811a002c030825d0005006e00587ef024a068c3d140198002163c20b83bf1606170c03385510a7e08ec01d872480070274030807b0005005e00084fb0b1e2e6405687ef0f362c0c13181f304e1002e034800b002e102c0688a0a802f1d1c005818b00270344135400b80160054005801303161e6c0a6804b052201044b6817b01a6135c0e54013802e002e0058747086a127a005c171001e0004025824f013a033c009811103621fea000c0690002231c005400d913626e2005c01b000200a400c87470e6e002c030850702060c840b8827f160e25ac1c6867b187e0f9c183800d0c3500a600d8001003206b4081805706421cf452689b88033006401187328037057c00cc823000301a4000400b81ca139c124804307a2038c005801a801b14e4093400380fa035a000c001020e000c0068039003200a40c5879b0f921fbc021806102ee08e44b0896d00ea04740bd82cb059a1f0429c8bb90f9e021a021c0e5049205fa014c0290f361f2422987b3009a0adc0ec8095021500a60218061014201b401488d500a6016c138827f12d6162c022878515a62f5c45e405b8f1602ac3d140538f0e07f404c819303bd010e0728249024100a6050806d00520a5c07d8061052a041c021850704fe25ac583838d0d8a19ec0228053065a045c120804d056e0ae45234053813a0fac20382430652271c61f8081060e0144066404598222c1c28380750d120b3437b87390d42167407f4029852e00a2021c78b0f72098c608896d04fe25ac5838259071a13bc362868f02ce0c9c57682da803300e4006800102e21cbc3a3805b014201b42bf829700c60ae400c403980020034050806d0006097c01c80430522011c46a818b0f3606a41968101032e09f405481b70329010e000800d0066000412f80a100da0222006c0030002003402180f9008a00dc0c587c8808b011401b878703461e7a022c29701f616d43e48029813600a2021c00d02bd00a60fe81df01ce00a459f81ff024d))) (q (q (ReplayFast.packedGroup 4 0x59c16d400d80060074005802301f20274002805f080e090c4e3800f0222003415c82b71272002614b8051021a0022007c00b001e04e43cd400f80060004005800509f6017c0118243080e09fc583801106420fe2006c003138e0a5c08880db1271002e034800b0f92062c00580050f92003400780010016000c27d8b0704fe25ac07c80110d1207f419086e703be043c0f184690f7e27ac48487b90152102c02080d4801f002c00680050f92026c2d982ab000600042fd858f09f603e40fe822f14ae0c4c2e1400d8016000c3e4809b086a22f4026879e800b01a4030800f00460054007802300260014000803700c201ec00c80270316007c3cd8071102e098c27f832304e205ec0be89910cce19dc3738c3f001a0c1c209812b010d001600780230026001403080370492006a00fc003080e02d200dc0e1074203aa007c00b0f92003c030818b0006094c07c81fc801f002c0074015806e000c000801d051e006404981590175004e034801300c2005400d80010006008c01b8249003a0a3c59a801907ba02ec620832308aa028c4dc80c50152034c01a818b0edd0056009801b0046000401b806100f600540b280c10032062c3cd807104c613fc00f881700620f74191843718821ba44c884690cee104c61f812b00b10066001824900ee) (ReplayFast.packedGroup 3 0x2740058023001a004c14b8111001e10ac15c82b712aa002400881d904ce1dba008c005002e09fc4b58b07071a00443638015013d00060ac8000800700f4001401d803a000a015c19d000100a600080bb0005009e2058002804b2a3c000402195f6000200fc28f0005006e020800280330354001401789f6000200ac3230001004e00180010016003401180130f66114c432879b023600f40b3812d0175004e00080030016001427d83eb004603e402f827f12d62c1c27783410022054c0b3832310c2005c2c8840b0082096463780d4801f0134001400d8006001400683ed102e098c4b6827f12d62c1c1c6868f10ce)) (q (ReplayFast.packedGroup 2 0x1400b8009107208e41778023001a001c007879b003e000c0008028801f001400b800b0046002441c823905de00340038115004a14fc2a8813504c625b4015803102fa1f045dc838d10ba008436487ef013e009c00d895500321054637400d822a08e402f801d004a153c40b879b048600ac150802e8013) (ReplayFast.packedGroup 0 0x690016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h10 h26 h28 h30 h33 h42 h44 h58 h59 h60 h64 h84 h95 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u42 (R u26 (R u10 Z450 10) 26) 42)
  have u12 := (R u42 (R u26 (R u10 Z456 10) 26) 42)
  have u14 := (R u42 (R u26 (R u10 Z459 10) 26) 42)
  have u2 := (R u42 (R u26 (R u10 Z460 10) 26) 42)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z4123,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,Z1123,(R Z2221 u123 123),(R u57 Z3112 57)⟩,⟨(R u7 Z336 7),(R (R (R Z1389 u89 89) u95 95) u123 123),Z2432,Z3382⟩,⟨Z693,Z1658,(R u60 Z2658 60),Z3854⟩,⟨(R u26 Z873 26),(R u37 Z1906 37),Z2802,Z4015⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4151,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1149 7),(R Z2299 u173 173),(R u122 Z3197 122)⟩,⟨(R u71 Z370 71),(R Z1473 u157 157),Z2477,Z3488⟩,⟨(R u7 Z723 7),Z1765,Z2700,Z3928⟩,⟨(R (R Z940 u3 3) u20 20),(R u101 Z1941 101),Z2834,Z4052⟩⟩,⟨⟨(R u84 Z187 84),(R Z1205 u20 20),Z2365,(R (R Z3262 u95 95) u123 123)⟩,⟨Z538,(R Z1551 u90 90),Z2560,Z3613⟩,⟨Z787,(R (R Z1843 u44 44) u164 164),Z2758,(R Z3954 u12 12)⟩,⟨(R u84 Z1015 84),Z2029,(R (R Z2883 u64 64) u184 184),Z4072⟩⟩,⟨⟨(R u7 Z306 7),Z1228,Z2392,(R Z3316 u124 124)⟩,⟨(R (R (R Z620 u5 5) u9 9) u14 14),Z1572,(R (R Z2619 u59 59) u179 179),Z3690⟩,⟨Z809,(R u37 Z1876 37),Z2780,(R Z3975 u14 14)⟩,⟨Z1058,(R u57 Z2076 57),Z2908,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4129,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1127,Z2258,(R u57 Z3123 57)⟩,⟨(R u7 Z341 7),(R (R (R Z1393 u89 89) u95 95) u123 123),Z2444,Z3388⟩,⟨Z702,(R u42 Z1723 42),(R Z2670 u20 20),(R Z3896 u12 12)⟩,⟨(R u84 Z894 84),(R u37 Z1911 37),Z2807,Z4037⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4156,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1171 71),(R (R Z2325 u105 105) u125 125),Z3225⟩,⟨Z493,(R (R Z1498 u89 89) u125 125),Z2484,Z3501⟩,⟨(R u71 Z736 71),(R (R Z1791 u3 3) u33 33),(R u37 Z2714 37),Z3938⟩,⟨(R u84 Z948 84),(R u37 (R u7 Z1971 7) 37),Z2843,Z4057⟩⟩,⟨⟨Z285,(R u84 Z1213 84),Z2375,Z3294⟩,⟨Z580,Z1557,(R (R Z2566 u58 58) u178 178),Z3641⟩,⟨Z794,Z1850,Z2765,(R Z3959 u12 12)⟩,⟨(R u84 Z1019 84),Z2049,Z2888,Z4077⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u57 Z1248 57),Z2406,Z3321⟩,⟨Z629,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2642 u113 113) u123 123),Z3753⟩,⟨(R u1 Z817 1),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2786,Z4000⟩,⟨(R Z1072 u69 69),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u57 Z2923 57),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4141,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1135 7),(R (R Z2275 u106 106) u124 124),Z3166⟩,⟨(R Z360 u136 136),(R u84 Z1437 84),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3427⟩,⟨(R u7 Z707 7),Z1750,Z2679,Z3908⟩,⟨(R u84 Z906 84),(R u101 Z1933 101),Z2813,Z4042⟩⟩,⟨⟨⟨Z178,Z4161,Z178,Z178⟩,Z1184,(R u42 Z2335 42),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z520,Z1530,(R u57 Z2490 57),Z3519⟩,⟨(R u71 Z749 71),Z1817,(R u101 Z2729 101),(R Z3944 u12 12)⟩,⟨Z969,(R u101 (R u71 Z1997 71) 101),Z2858,Z4061⟩⟩,⟨⟨Z290,(R u84 Z1220 84),(R Z2380 u106 106),Z3304⟩,⟨Z592,Z1562,(R Z2590 u113 113),Z3651⟩,⟨Z798,Z1865,Z2769,(R Z3965 u14 14)⟩,⟨Z1023,Z2054,Z2892,Z4084⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2414,Z3325⟩,⟨Z637,Z1647,(R (R Z2646 u113 113) u123 123),Z3794⟩,⟨(R Z833 u145 145),(R u101 Z1892 101),Z2792,Z4005⟩,⟨Z1083,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z2927 57),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4146,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1143 7),(R u37 Z2284 37),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z365 71),(R (R Z1469 u30 30) u157 157),Z2466,Z3469⟩,⟨(R u7 Z716 7),(R Z1759 u106 106),(R u84 Z2686 84),Z3919⟩,⟨Z928,(R u101 Z1937 101),Z2829,Z4046⟩⟩,⟨⟨(R u84 Z183 84),Z1197,(R u42 Z2346 42),Z3245⟩,⟨Z526,Z1540,(R u57 Z2503 57),Z3547⟩,⟨Z778,(R (R Z1839 u44 44) u164 164),Z2753,(R Z3949 u12 12)⟩,⟨(R u84 Z1004 84),Z2023,Z2863,Z4067⟩⟩,⟨⟨(R Z295 u69 69),Z1224,Z2385,(R Z3311 u124 124)⟩,⟨(R Z596 u74 74),Z1566,Z2613,Z3666⟩,⟨Z802,Z1869,Z2773,(R Z3970 u14 14)⟩,⟨(R Z1047 u5 5),Z2060,Z2902,Z4094⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2421,Z3352⟩,⟨(R Z651 u69 69),(R Z1654 u95 95),Z2650,Z3821⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1899 101),Z2796,Z4010⟩,⟨Z1103,(R (R Z2217 u105 105) u123 123),(R (R u122 (R (R Z2998 u90 90) u106 106) 122) u124 124),Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4124,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1124,(R (R Z2222 u105 105) u123 123),(R u57 Z3116 57)⟩,⟨(R u7 Z338 7),(R (R (R Z1390 u89 89) u95 95) u123 123),Z2435,Z3384⟩,⟨(R Z699 u74 74),(R u101 (R u65 Z1692 65) 101),Z2659,Z3866⟩,⟨(R u26 Z882 26),(R u37 Z1907 37),Z2803,Z4016⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4152,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u71 Z1158 71),(R u101 Z2304 101),(R u122 Z3201 122)⟩,⟨Z386,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2478,Z3491⟩,⟨(R u7 Z725 7),Z1773,(R u37 Z2703 37),Z3930⟩,⟨(R u84 Z944 84),Z1957,Z2837,Z4053⟩⟩,⟨⟨Z247,(R u84 Z1209 84),Z2369,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z540,Z1554,(R (R Z2562 u58 58) u178 178),Z3632⟩,⟨Z788,(R (R Z1844 u44 44) u164 164),Z2760,(R Z3955 u12 12)⟩,⟨(R u84 Z1016 84),Z2030,(R (R Z2884 u64 64) u184 184),Z4073⟩⟩,⟨⟨(R u7 Z314 7),(R u57 (R u26 Z1239 26) 57),Z2394,Z3317⟩,⟨(R (R (R Z621 u5 5) u9 9) u14 14),Z1579,(R (R Z2620 u59 59) u179 179),Z3691⟩,⟨Z810,(R u37 Z1879 37),Z2781,(R Z3976 u14 14)⟩,⟨Z1064,(R u42 (R u10 Z2124 10) 42),Z2909,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4130,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1128,Z2267,(R u57 Z3124 57)⟩,⟨(R u7 Z342 7),(R u84 Z1425 84),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3390⟩,⟨(R Z703 u74 74),(R u42 Z1726 42),Z2674,(R Z3898 u14 14)⟩,⟨Z897,(R u37 Z1913 37),Z2808,Z4038⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4157,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1174 71),Z2329,Z3226⟩,⟨Z512,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2485,Z3503⟩,⟨(R u71 Z740 71),Z1799,(R u37 Z2716 37),(R (R Z3939 u12 12) u14 14)⟩,⟨(R u84 Z950 84),(R u37 (R u7 Z1973 7) 37),Z2847,Z4058⟩⟩,⟨⟨Z287,(R u84 Z1215 84),(R Z2376 u106 106),Z3298⟩,⟨Z581,Z1558,(R (R Z2567 u58 58) u178 178),Z3644⟩,⟨Z795,Z1852,Z2766,(R Z3961 u14 14)⟩,⟨(R u84 Z1020 84),Z2050,Z2889,Z4078⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z1250 57),Z2408,Z3322⟩,⟨Z631,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2643 u113 113),Z3754⟩,⟨(R u1 Z821 1),(R u101 Z1889 101),Z2788,Z4001⟩,⟨(R Z1075 u69 69),Z2170,(R u57 Z2924 57),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4142,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1137 7),Z2276,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z361 71),(R (R Z1443 u90 90) u124 124),Z2462,Z3430⟩,⟨(R u7 Z710 7),Z1751,(R u84 Z2680 84),Z3910⟩,⟨Z909,(R u101 Z1934 101),Z2815,Z4043⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4163,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1186,(R u42 Z2340 42),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z522,Z1534,(R u57 Z2493 57),Z3521⟩,⟨(R Z754 u95 95),Z1818,(R u101 Z2736 101),(R Z3945 u12 12)⟩,⟨(R u84 Z997 84),(R u101 (R u71 Z1999 71) 101),Z2859,Z4063⟩⟩,⟨⟨Z291,(R u84 Z1221 84),(R Z2381 u106 106),Z3305⟩,⟨(R Z593 u74 74),Z1563,Z2594,Z3661⟩,⟨Z799,Z1866,Z2770,(R Z3967 u14 14)⟩,⟨Z1028,Z2055,Z2893,Z4088⟩⟩,⟨⟨(R u71 Z327 71),Z1341,Z2415,Z3327⟩,⟨Z641,Z1651,Z2647,Z3810⟩,⟨(R u65 Z840 65),(R u101 Z1895 101),Z2793,Z4006⟩,⟨Z1089,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z2928 57),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4147,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1145 7),(R u37 Z2285 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z366 71),(R (R Z1470 u30 30) u157 157),Z2468,Z3470⟩,⟨(R u7 Z719 7),(R Z1760 u106 106),(R u84 Z2689 84),Z3920⟩,⟨Z932,(R u101 Z1938 101),Z2830,Z4048⟩⟩,⟨⟨(R u84 Z184 84),Z1198,(R Z2353 u14 14),(R (R Z3258 u123 123) u125 125)⟩,⟨Z529,Z1541,(R u57 Z2506 57),Z3548⟩,⟨(R (R Z779 u12 12) u14 14),(R (R Z1840 u44 44) u164 164),Z2754,(R Z3950 u12 12)⟩,⟨(R u84 Z1006 84),Z2025,Z2866,Z4068⟩⟩,⟨⟨(R Z296 u69 69),(R u84 Z1225 84),Z2386,(R Z3312 u124 124)⟩,⟨Z597,Z1568,(R (R Z2615 u59 59) u179 179),Z3668⟩,⟨Z803,Z1870,Z2776,(R Z3972 u14 14)⟩,⟨Z1051,Z2061,Z2903,Z4096⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2424,Z3353⟩,⟨Z680,(R Z1655 u95 95),(R u60 Z2652 60),Z3823⟩,⟨Z864,(R u101 Z1901 101),Z2797,Z4011⟩,⟨Z1105,(R Z2218 u105 105),(R u57 Z3106 57),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4125,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1125,Z2254,(R u57 Z3117 57)⟩,⟨(R u7 Z339 7),(R (R Z1391 u89 89) u123 123),Z2437,Z3385⟩,⟨(R Z700 u74 74),(R u101 (R u65 Z1698 65) 101),(R u60 Z2661 60),Z3868⟩,⟨(R (R Z887 u2 2) u20 20),(R u37 Z1908 37),Z2804,Z4034⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4153,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1165 71),(R u101 Z2311 101),(R Z3208 u125 125)⟩,⟨(R u65 Z424 65),(R (R (R Z1496 u89 89) u95 95) u125 125),Z2482,Z3495⟩,⟨(R Z728 u143 143),(R (R Z1787 u3 3) u33 33),(R u37 Z2706 37),Z3932⟩,⟨(R u84 Z945 84),Z1958,Z2839,Z4054⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u14 14),Z1210,Z2370,Z3292⟩,⟨Z578,Z1555,(R (R Z2563 u58 58) u178 178),Z3633⟩,⟨Z790,Z1848,Z2762,(R Z3956 u12 12)⟩,⟨(R u84 Z1017 84),Z2031,(R (R Z2885 u64 64) u184 184),Z4074⟩⟩,⟨⟨(R u7 Z315 7),(R u57 (R u26 Z1242 26) 57),Z2401,Z3318⟩,⟨Z626,Z1606,Z2639,Z3746⟩,⟨Z811,(R u37 Z1880 37),Z2783,(R Z3978 u14 14)⟩,⟨Z1067,(R u42 (R u10 Z2126 10) 42),Z2910,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4131,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R (R Z2270 u106 106) u124 124),Z3129⟩,⟨(R u7 Z343 7),Z1426,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3424⟩,⟨(R Z704 u74 74),(R u42 Z1729 42),Z2676,Z3902⟩,⟨(R u84 Z902 84),(R u37 Z1915 37),Z2810,Z4039⟩⟩,⟨⟨⟨Z141,Z4158,Z141,Z141⟩,(R Z1177 u95 95),(R u42 Z2330 42),Z3227⟩,⟨(R (R (R Z514 u3 3) u9 9) u12 12),Z1528,Z2486,Z3505⟩,⟨(R u71 Z742 71),Z1813,(R u37 Z2719 37),(R Z3941 u12 12)⟩,⟨(R u84 Z952 84),(R u37 (R u7 Z1974 7) 37),Z2850,Z4059⟩⟩,⟨⟨Z288,Z1217,(R Z2377 u106 106),Z3299⟩,⟨Z590,Z1559,(R u122 Z2581 122),Z3645⟩,⟨Z796,Z1858,Z2767,(R Z3963 u14 14)⟩,⟨(R u84 Z1021 84),Z2051,Z2890,Z4080⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1253 57),Z2409,Z3323⟩,⟨Z632,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2644 u113 113) u123 123),Z3756⟩,⟨(R u1 Z823 1),(R u101 Z1890 101),Z2790,Z4002⟩,⟨Z1076,Z2188,(R u57 Z2925 57),Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4143,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1139 7),(R u37 Z2278 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z362 71),Z1447,Z2463,Z3443⟩,⟨(R u7 Z713 7),Z1754,(R u84 Z2683 84),Z3914⟩,⟨(R Z915 u90 90),(R u101 Z1935 101),Z2817,Z4044⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4164,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1191,(R u42 Z2341 42),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z523,Z1535,(R u57 Z2497 57),Z3524⟩,⟨Z758,Z1819,(R u101 Z2742 101),(R Z3947 u12 12)⟩,⟨(R u84 Z1000 84),(R u101 (R u71 Z2000 71) 101),Z2860,Z4064⟩⟩,⟨⟨Z292,Z1222,Z2382,Z3306⟩,⟨(R Z594 u74 74),Z1564,Z2600,Z3663⟩,⟨Z800,Z1867,Z2771,(R Z3968 u14 14)⟩,⟨Z1032,Z2056,Z2894,Z4090⟩⟩,⟨⟨(R u71 Z328 71),Z1353,Z2418,Z3328⟩,⟨Z644,Z1652,Z2648,Z3816⟩,⟨(R u65 Z843 65),(R u101 Z1896 101),Z2794,Z4007⟩,⟨(R (R Z1097 u30 30) u150 150),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4148,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1146 7),(R u37 Z2290 37),(R u122 Z3195 122)⟩,⟨(R u71 Z367 71),(R (R Z1471 u30 30) u157 157),Z2473,Z3472⟩,⟨(R u7 Z720 7),(R Z1762 u106 106),(R u84 Z2692 84),Z3924⟩,⟨Z935,(R u101 Z1939 101),Z2832,Z4049⟩⟩,⟨⟨Z185,Z1202,Z2358,(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z531,Z1542,Z2541,Z3551⟩,⟨(R (R Z780 u12 12) u14 14),(R Z1841 u164 164),Z2755,(R Z3952 u12 12)⟩,⟨(R u84 Z1008 84),Z2026,(R (R Z2880 u64 64) u184 184),Z4069⟩⟩,⟨⟨(R u7 Z304 7),(R u84 Z1226 84),Z2388,(R Z3313 u124 124)⟩,⟨(R Z598 u74 74),Z1569,(R (R Z2616 u59 59) u179 179),Z3670⟩,⟨Z804,(R u37 Z1873 37),Z2777,(R Z3973 u14 14)⟩,⟨Z1053,(R u57 (R u42 Z2067 42) 57),Z2906,Z4100⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2427,Z3359⟩,⟨Z682,(R Z1656 u95 95),Z2653,Z3824⟩,⟨(R u26 Z869 26),(R u101 (R Z1904 u69 69) 101),Z2798,Z4012⟩,⟨Z1112,(R (R Z2219 u105 105) u123 123),(R u57 Z3110 57),Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4128,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1126,Z2256,(R u57 Z3118 57)⟩,⟨(R u7 Z340 7),(R (R Z1392 u95 95) u123 123),Z2439,Z3386⟩,⟨(R Z701 u74 74),Z1712,(R u60 Z2664 60),Z3870⟩,⟨(R u84 Z891 84),(R u37 Z1910 37),Z2806,Z4035⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4154,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1167 71),(R u101 Z2317 101),Z3211⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R (R Z1497 u95 95) u125 125),Z2483,Z3500⟩,⟨(R u71 Z733 71),(R (R Z1788 u3 3) u33 33),(R u37 Z2712 37),Z3936⟩,⟨(R u84 Z947 84),(R u37 (R u7 Z1962 7) 37),Z2841,Z4055⟩⟩,⟨⟨Z284,Z1212,Z2371,Z3293⟩,⟨Z579,Z1556,(R (R Z2565 u58 58) u178 178),Z3635⟩,⟨Z791,Z1849,Z2764,(R Z3958 u12 12)⟩,⟨(R u84 Z1018 84),Z2034,Z2886,Z4075⟩⟩,⟨⟨(R u7 Z316 7),(R u57 (R u26 Z1244 26) 57),Z2404,Z3319⟩,⟨Z628,Z1614,(R (R Z2641 u113 113) u123 123),Z3752⟩,⟨(R u1 Z814 1),(R u37 Z1885 37),Z2784,(R Z3979 u14 14)⟩,⟨(R Z1070 u69 69),(R u42 (R u10 Z2135 10) 42),Z2911,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4140,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1132 7),(R (R Z2272 u106 106) u124 124),Z3158⟩,⟨(R u7 Z344 7),(R u84 Z1428 84),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3425⟩,⟨Z705,(R (R Z1735 u2 2) u33 33),(R u84 Z2677 84),Z3906⟩,⟨(R u84 Z903 84),(R u101 Z1932 101),Z2811,Z4040⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u12 12) u20 20),Z4160,(R (R (R (R Z162 u2 2) u3 3) u12 12) u20 20),(R (R (R (R Z162 u2 2) u3 3) u12 12) u20 20)⟩,Z1182,Z2332,Z3231⟩,⟨(R (R (R Z515 u3 3) u9 9) u12 12),Z1529,Z2487,Z3506⟩,⟨(R u71 Z746 71),Z1814,(R Z2722 u181 181),(R Z3943 u12 12)⟩,⟨Z961,(R u101 (R u71 Z1988 71) 101),Z2855,Z4060⟩⟩,⟨⟨Z289,(R u84 Z1219 84),(R Z2378 u106 106),Z3300⟩,⟨Z591,Z1560,Z2586,Z3647⟩,⟨Z797,Z1861,Z2768,(R Z3964 u14 14)⟩,⟨(R u84 Z1022 84),Z2053,Z2891,Z4083⟩⟩,⟨⟨(R u71 Z321 71),(R u26 (R u10 Z1296 10) 26),Z2411,Z3324⟩,⟨Z635,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2645 u123 123),Z3757⟩,⟨(R u1 Z827 1),(R u101 Z1891 101),Z2791,Z4004⟩,⟨Z1080,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2926 57),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4145,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1141 7),(R u37 Z2281 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z364 71),(R (R Z1468 u30 30) u157 157),Z2465,Z3445⟩,⟨(R u7 Z714 7),Z1757,Z2685,Z3916⟩,⟨Z917,(R u101 Z1936 101),Z2824,Z4045⟩⟩,⟨⟨⟨Z182,Z4167,Z182,Z182⟩,Z1196,Z2343,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z525,Z1536,(R u57 Z2499 57),Z3545⟩,⟨Z768,Z1830,(R (R Z2748 u113 113) u125 125),(R Z3948 u12 12)⟩,⟨(R u84 Z1002 84),Z2011,Z2862,Z4066⟩⟩,⟨⟨Z293,Z1223,Z2383,Z3310⟩,⟨(R Z595 u74 74),Z1565,Z2606,Z3665⟩,⟨Z801,Z1868,Z2772,(R Z3969 u14 14)⟩,⟨(R Z1046 u5 5),Z2059,Z2897,Z4092⟩⟩,⟨⟨(R u71 Z330 71),Z1358,Z2420,Z3351⟩,⟨(R Z647 u69 69),(R Z1653 u95 95),(R u60 Z2649 60),Z3820⟩,⟨(R u65 Z849 65),(R u101 Z1898 101),Z2795,Z4009⟩,⟨(R (R Z1098 u30 30) u150 150),Z2214,(R u122 (R u121 Z2977 121) 122),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4149,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1148 7),(R u37 Z2291 37),(R u122 Z3196 122)⟩,⟨(R u71 Z368 71),(R (R Z1472 u30 30) u157 157),Z2475,Z3475⟩,⟨(R u7 Z722 7),(R Z1763 u106 106),(R Z2694 u124 124),Z3926⟩,⟨(R (R Z938 u3 3) u20 20),(R u101 Z1940 101),Z2833,Z4050⟩⟩,⟨⟨(R u84 Z186 84),(R Z1203 u20 20),Z2359,(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨Z535,Z1546,Z2548,Z3610⟩,⟨Z785,(R (R Z1842 u44 44) u164 164),Z2757,(R Z3953 u12 12)⟩,⟨(R u84 Z1011 84),Z2028,(R (R Z2881 u64 64) u184 184),Z4071⟩⟩,⟨⟨(R u7 Z305 7),(R u84 Z1227 84),Z2389,(R Z3315 u124 124)⟩,⟨Z599,Z1571,(R (R Z2618 u59 59) u179 179),Z3689⟩,⟨Z807,(R u37 Z1875 37),Z2778,(R Z3974 u14 14)⟩,⟨Z1054,(R u57 (R u42 Z2070 42) 57),Z2907,Z4102⟩⟩,⟨⟨Z334,(R (R Z1388 u89 89) u95 95),Z2430,Z3375⟩,⟨Z687,(R Z1657 u95 95),(R u60 Z2655 60),Z3825⟩,⟨Z871,Z1905,Z2799,Z4013⟩,⟨Z1118,(R (R Z2220 u105 105) u123 123),(R u57 Z3111 57),Z4122⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
