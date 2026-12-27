import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2462515 : Store4 := (node (node (node (node (node (lf 286739) (lf 8707709976289488486564) (lf 6241869851) (lf 3449251)) (node (lf 9731940489) (lf 846777897163571364) (lf 53332689952801) (lf 3178821)) (node (lf 8117288054694580748428) (lf 140200686117051) (lf 8389501035) (lf 3416479)) (node (lf 11342749829) (lf 1925325) (lf 8255135803) (lf 11342749829))) (node (node (lf 13221568645) (lf 16040468655) (lf 68725718605909) (lf 3358995)) (node (lf 46732801122323) (lf 11585104751532957909034) (lf 7181492323) (lf 3178833)) (node (lf 53330676293663) (lf 141300197744829) (lf 7449960551) (lf 138548935098396)) (node (lf 15503515811) (lf 14832738445) (lf 208915598770268) (lf 15503515811))) (node (node (lf 9740205152083120300036) (lf 4362477613) (lf 123709890978005) (lf 3227943)) (node (lf 116560313360516) (lf 103916399665325) (lf 129757540286628) (lf 3318163)) (node (lf 123158188531856) (lf 117111747322053) (lf 202317522370640) (lf 2080894)) (node (lf 8560118005452542083208) (lf 1728595) (lf 69826975096895) (lf 8560118005452542083208))) (node (node (lf 95118293082253) (lf 3557187619) (lf 8265136760400524181660) (lf 3506485)) (node (lf 14631010459) (lf 7084401006900703232156) (lf 128108541313192) (lf 3441003)) (node (lf 29140078370853) (lf 1646665) (lf 2056403) (lf 29140078370853)) (node (lf 837765199746654370) (lf 990910679573217476) (lf 141304359002305) (lf 837765199746654370)))) (node (node (node (lf 1089541) (lf 8707709976289488437388) (lf 14832853203) (lf 3547567)) (node (lf 11879456905) (lf 846777897163456660) (lf 1585320401457250336) (lf 3375433)) (node (lf 8117414157133615890572) (lf 12819325103) (lf 8389500973) (lf 3539325)) (node (lf 12148056197) (lf 5436448837) (lf 16980598971) (lf 12148056197))) (node (node (lf 11074183301) (lf 16040452263) (lf 68725987057749) (lf 3490073)) (node (lf 5704425477) (lf 105016045559963) (lf 1925347) (lf 3473749)) (node (lf 35736342732817) (lf 106115288670369) (lf 7449927727) (lf 1474612)) (node (lf 26940786663461) (lf 53331750395977) (lf 139105067049149) (lf 26940786663461))) (node (node (lf 110512261177481) (lf 3288670225) (lf 121510733455517) (lf 3506473)) (node (lf 18790744084) (lf 139100906021037) (lf 13208400242012121219142) (lf 3440993)) (node (lf 3422855203) (lf 117111478853765) (lf 202317387923504) (lf 3422855203)) (node (lf 25841543503907) (lf 14698586323) (lf 14093884496544365527102) (lf 25841543503907))) (node (node (lf 385041) (lf 12550840499) (lf 1826911) (lf 3244351)) (node (lf 51129505521677) (lf 1564735) (lf 7315742763) (lf 3408241)) (node (lf 10773096719422698307588) (lf 1477220814650114056) (lf 1728691) (lf 10773096719422698307588)) (node (lf 1417261) (lf 990910679573102740) (lf 141304291655872) (lf 1417261)))) (node (node (node (lf 2483134469) (lf 4228243499) (lf 14967070875) (lf 3195149)) (node (lf 7674638256168252833928) (lf 1564839) (lf 123709890961569) (lf 3490121)) (node (lf 4228112411) (lf 1581121) (lf 15906726061) (lf 3441023)) (node (lf 56628003282983) (lf 7315628109) (lf 16846250171) (lf 56628003282983))) (node (node (lf 1122313) (lf 35737416622125) (lf 68725987057693) (lf 3277083)) (node (lf 46732801122309) (lf 9224227824150620029082) (lf 15772442787) (lf 3490139)) (node (lf 6510092321) (lf 9445602264933595545760) (lf 140203773485231) (lf 1572928)) (node (lf 10920688686960707141640) (lf 53331750363153) (lf 1153060609606910172) (lf 10920688686960707141640))) (node (node (lf 24740957921293) (lf 106114751783081) (lf 123709890928797) (lf 3391789)) (node (lf 1269787) (lf 139101174472885) (lf 1071984270166999238) (lf 3309923)) (node (lf 12013838499) (lf 13758931077) (lf 1007715) (lf 12013838499)) (node (lf 10994520702001000833058) (lf 1531274456545771588) (lf 141304358887647) (lf 10994520702001000833058))) (node (node (lf 1187857) (lf 12550824099) (lf 1576329145255452702) (lf 3350935)) (node (lf 10478164982626875768844) (lf 69823350956079) (lf 15906726115) (lf 3539313)) (node (lf 99517413499043) (lf 114912455614601) (lf 8523849851) (lf 99517413499043)) (node (lf 90673421184014633310388236) (lf 122060287918278) (lf 3195139) (lf 90673421184014633310388236)))) (node (node (node (lf 78582687194285503361908741) (lf 91277957943850287122169894) (lf 1810525) (lf 3244303)) (node (lf 1220629) (lf 12953526441) (lf 9445746397716005126304) (lf 3244363)) (node (lf 2214846493) (lf 175926223028256) (lf 15906480301) (lf 94568469331996)) (node (lf 11342766243) (lf 14832738501) (lf 208915598884972) (lf 11342766243))) (node (node (lf 2751602697) (lf 35737416605737) (lf 68725718491165) (lf 3522845)) (node (lf 117110136283269) (lf 106115557187765) (lf 15637979301) (lf 3211615)) (node (lf 123708011454621) (lf 1613893) (lf 139654017630382) (lf 1835104)) (node (lf 128104447402149) (lf 123709085556937) (lf 1153060608667254972) (lf 128104447402149))) (node (node (lf 9887797121270329483268) (lf 106114751733905) (lf 139103053717709) (lf 3375413)) (node (lf 10404368998033204142098) (lf 103915996946589) (lf 15638257865) (lf 3457383)) (node (lf 1351717) (lf 21878079559) (lf 811059) (lf 1351717)) (node (lf 102815948431523) (lf 1531274456545656852) (lf 1153061709118423230) (lf 102815948431523))) (node (node (lf 5435957257) (lf 1387137825643986964) (lf 17114603743) (lf 3473729)) (node (lf 121506572230805) (lf 11732417495893935505438) (lf 16040943787) (lf 3187075)) (node (lf 95119098552453) (lf 8560262142083443753096) (lf 8523833451) (lf 95119098552453)) (node (lf 130304007577771) (lf 123709622493385) (lf 3285391) (lf 130304007577771))))) (node (node (node (node (lf 141839281831940) (lf 8707655931444491223180) (lf 6376087579) (lf 3457285)) (node (lf 10805715085) (lf 846777897163571348) (lf 1585320401457348688) (lf 3211591)) (node (lf 8117414157133615939732) (lf 12953575599) (lf 7315742765) (lf 3441021)) (node (lf 99517413499013) (lf 1925339) (lf 17114833147) (lf 99517413499013))) (node (node (lf 10000375941) (lf 11745452199) (lf 51133398294557) (lf 3490067)) (node (lf 3557007381) (lf 11585104751532957909018) (lf 6913024035) (lf 3375445)) (node (lf 2214830097) (lf 141300197744801) (lf 8523735147) (lf 1376296)) (node (lf 15503581351) (lf 15906480269) (lf 141304224768237) (lf 15503581351))) (node (node (lf 92918464454789) (lf 3288702993) (lf 139103322218715) (lf 3408169)) (node (lf 2214764553) (lf 103916399665309) (lf 129757942939812) (lf 3342687)) (node (lf 1335331) (lf 13758963909) (lf 202317522370608) (lf 1335331)) (node (lf 8560118009301034123400) (lf 6107603027) (lf 14093884496544902529118) (lf 8560118009301034123400))) (node (node (lf 95118293049477) (lf 3557187603) (lf 9298167940976811344028) (lf 3522869)) (node (lf 14631256219) (lf 9298023808194401632412) (lf 1925227) (lf 3457387)) (node (lf 24741763391493) (lf 44535120453641) (lf 2056371) (lf 24741763391493)) (node (lf 1053937981860438178) (lf 990910679573217428) (lf 141304358772929) (lf 1053937981860438178)))) (node (node (node (lf 872488965) (lf 1433647) (lf 16846135515) (lf 3178761)) (node (lf 14026940553) (lf 1515687) (lf 1585320401323032608) (lf 3408201)) (node (lf 2214846491) (lf 17114325179) (lf 7315497005) (lf 3359103)) (node (lf 6641602578041397330052) (lf 6241787981) (lf 17114816747) (lf 6641602578041397330052))) (node (node (lf 13221666949) (lf 16040583343) (lf 53332555767837) (lf 3522841)) (node (lf 5704687637) (lf 105015911211163) (lf 1859747) (lf 3490133)) (node (lf 53330676293661) (lf 141300197695649) (lf 8523735087) (lf 123157785346106)) (node (lf 22542605918217) (lf 6510223437) (lf 141304224653501) (lf 22542605918217))) (node (node (lf 109960827576452) (lf 4362477585) (lf 139103053766813) (lf 3522857)) (node (lf 18790645768) (lf 139100906021021) (lf 13208400242012121219110) (lf 3490145)) (node (lf 87650737709102135901454371) (lf 13490495621) (lf 1007735) (lf 87650737709102135901454371)) (node (lf 32438747504683) (lf 1794259) (lf 14093884494345342271550) (lf 32438747504683))) (node (node (lf 148437157003280) (lf 12148170915) (lf 69825498701915) (lf 3277119)) (node (lf 51129237020685) (lf 35738356244527) (lf 7449960491) (lf 3441009)) (node (lf 95119098552483) (lf 1477224663142154248) (lf 137454121795762) (lf 95119098552483)) (node (lf 59926403964965) (lf 1827033) (lf 141304157438144) (lf 59926403964965)))) (node (node (node (lf 4630618117) (lf 7449468971) (lf 14698569883) (lf 3326221)) (node (lf 1812111379) (lf 104465954128038) (lf 9445746397716005191888) (lf 3539273)) (node (lf 6375596059) (lf 35738356162593) (lf 139104127639725) (lf 3473791)) (node (lf 1324083581899038754) (lf 14027432133) (lf 16846119099) (lf 1324083581899038754))) (node (node (lf 2751537157) (lf 35737416622121) (lf 68725718556749) (lf 3326235)) (node (lf 99516339626117) (lf 9224227824150619963546) (lf 15906709731) (lf 3178845)) (node (lf 53330676293649) (lf 9445602264933595480224) (lf 140203773452463) (lf 1638472)) (node (lf 1333088032240467976) (lf 5436416017) (lf 1153060609606910140) (lf 1333088032240467976))) (node (node (lf 24740957888517) (lf 106114751766697) (lf 139103322218701) (lf 3457325)) (node (lf 32437673631771) (lf 106115557073053) (lf 1071984270166999206) (lf 3359079)) (node (lf 11476983971) (lf 14295801989) (lf 1007699) (lf 11476983971)) (node (lf 10994736874783114616866) (lf 1531274456545771540) (lf 140204578693311) (lf 10994736874783114616866))) (node (node (lf 1140957193) (lf 1482805) (lf 1576329145188302878) (lf 3375425)) (node (lf 103914654638235) (lf 69823350956063) (lf 15906726059) (lf 3359091)) (node (lf 11611185315) (lf 8560262142083443769540) (lf 8389615723) (lf 11611185315)) (node (lf 11068532859376786292748) (lf 15101272277) (lf 3227907) (lf 11068532859376786292748)))) (node (node (node (lf 9463472261) (lf 11879702699) (lf 53332555817045) (lf 3260687)) (node (lf 3556941843) (lf 106115288703145) (lf 9445746397715736690848) (lf 3260747)) (node (lf 35736342749213) (lf 1441187619047604256) (lf 139104127393965) (lf 116558702215196)) (node (lf 11745435815) (lf 15906480325) (lf 208915598884956) (lf 11745435815))) (node (node (lf 4899086345) (lf 26941055115281) (lf 105180088500219139439820828) (lf 3359011)) (node (lf 98966516703364) (lf 106115557187757) (lf 129757943185604) (lf 3244383)) (node (lf 123708011454609) (lf 46734412161093) (lf 7449976913) (lf 138553498501216)) (node (lf 6789194545579406164104) (lf 114912724066449) (lf 2089087) (lf 6789194545579406164104))) (node (node (lf 86321394720901) (lf 797232803100295312) (lf 121510330736797) (lf 3391797)) (node (lf 10404369013426501148690) (lf 139100905971885) (lf 15638257833) (lf 3539303)) (node (lf 24741763391523) (lf 21878325319) (lf 679987) (lf 24741763391523)) (node (lf 129204227498147) (lf 119311307530437) (lf 1153061708313116862) (lf 129204227498147))) (node (node (lf 3288604689) (lf 1387137825643986964) (lf 17114587355) (lf 3506497)) (node (lf 121508719730843) (lf 11732696719070832476190) (lf 16846250155) (lf 3219847)) (node (lf 11611218085) (lf 745549) (lf 8523833435) (lf 11611218085)) (node (lf 130304812884139) (lf 123159866671304) (lf 3293443) (lf 130304812884139))))) (node (node (node (node (lf 1335429) (lf 8707709976289488486540) (lf 104576584825608357357961242) (lf 3482023)) (node (lf 11879456909) (lf 828761849185206420) (lf 1585320401457348640) (lf 3227975)) (node (lf 8117414157133615939724) (lf 17114341567) (lf 68726792478765) (lf 3473789)) (node (lf 12148121765) (lf 15705260236) (lf 16980599019) (lf 12148121765))) (node (node (lf 11074117765) (lf 12819226795) (lf 68725718605853) (lf 3408153)) (node (lf 5704491029) (lf 11585104749883086422042) (lf 1594332549051342882) (lf 3391829)) (node (lf 4362346525) (lf 106115557171361) (lf 7449960495) (lf 1409068)) (node (lf 1035923583082487970) (lf 8707854109071898083468) (lf 141304224768221) (lf 1035923583082487970))) (node (node (lf 110510650499205) (lf 35737416572945) (lf 123709890977949) (lf 3424553)) (node (lf 153933775536136) (lf 139100906021045) (lf 1892455) (lf 3375457)) (node (lf 2617548835) (lf 112713432342661) (lf 1657385143260282928) (lf 2617548835)) (node (lf 8560118009301034107016) (lf 5704933395) (lf 14093884496544902529086) (lf 8560118009301034107016))) (node (node (lf 112711552966797) (lf 3959840803) (lf 9298167940976811278492) (lf 3359035)) (node (lf 1286173) (lf 9298010295745849426076) (lf 7449976939) (lf 3285391)) (node (lf 29139809902597) (lf 1477224663142154308) (lf 1859795) (lf 29139809902597)) (node (lf 1053944579064430763) (lf 972894631594852500) (lf 141304224555201) (lf 1053944579064430763)))) (node (node (node (lf 2483101701) (lf 3288719403) (lf 14832853147) (lf 3211529)) (node (lf 11879587985) (lf 12819259559) (lf 123710025212065) (lf 3424585)) (node (lf 4228128799) (lf 17114325167) (lf 68726792233005) (lf 3383707)) (node (lf 1368103) (lf 6241755205) (lf 17114816731) (lf 1368103))) (node (node (lf 13221798021) (lf 8781505959783715651750) (lf 68725987057741) (lf 3195163)) (node (lf 29139004465157) (lf 7010609527555859234970) (lf 15772475619) (lf 3539285)) (node (lf 4362346513) (lf 7121298999747529801888) (lf 69826438324327) (lf 1523770)) (node (lf 26940786647049) (lf 5436448785) (lf 141304224522429) (lf 26940786647049))) (node (node (lf 1155085) (lf 97318524526761) (lf 123709890928845) (lf 3195179)) (node (lf 18790744072) (lf 106115557138605) (lf 13208400242012120989734) (lf 3514795)) (node (lf 11208532131) (lf 14295867589) (lf 974931) (lf 11208532131)) (node (lf 32438613270563) (lf 1744981) (lf 115457101795695841518534718) (lf 32438613270563))) (node (node (lf 1433745) (lf 1532083) (lf 69825498701855) (lf 3309887)) (node (lf 10477894764999764770828) (lf 35738356244511) (lf 109412288176133265261609002) (lf 3457393)) (node (lf 99517145063587) (lf 1477224663142137864) (lf 8523800679) (lf 99517145063587)) (node (lf 11068262641749675245580) (lf 1777863) (lf 3162371) (lf 11068262641749675245580)))) (node (node (node (lf 4630683653) (lf 4228243495) (lf 16846119067) (lf 3162383)) (node (lf 5570207763) (lf 12953526453) (lf 8302034753247350751392) (lf 3162443)) (node (lf 6375858207) (lf 1441187619047604256) (lf 16980484301) (lf 3506559)) (node (lf 1324114368627269666) (lf 14832771277) (lf 2072701) (lf 1324114368627269666))) (node (node (lf 4899020805) (lf 3288719401) (lf 51132995575837) (lf 3391773)) (node (lf 117108525670533) (lf 9224218816401005428890) (lf 15906660517) (lf 3277149)) (node (lf 106113677893777) (lf 9445602264933327044768) (lf 131407344877742) (lf 123159530176596)) (node (lf 1333091880732508168) (lf 6510223377) (lf 1153060609606779068) (lf 1333091880732508168))) (node (node (lf 42334217805837) (lf 97318390276241) (lf 123709890863261) (lf 3522861)) (node (lf 32437539397651) (lf 139101174472877) (lf 1044962122311188646) (lf 3408231)) (node (lf 12013887651) (lf 954875284611965060) (lf 1007667) (lf 12013887651)) (node (lf 96218878664867) (lf 1531270608053633044) (lf 1153061709118554334) (lf 96218878664867))) (node (node (lf 5435957261) (lf 169328347856932) (lf 15101321435) (lf 3408193)) (node (lf 86322065875085) (lf 69823216705583) (lf 16040943843) (lf 3252619)) (node (lf 12148056227) (lf 7969930299079227113608) (lf 8389615707) (lf 12148056227)) (node (lf 11068532859376786243596) (lf 14564368585) (lf 3252619) (lf 11068532859376786243596)))) (node (node (node (lf 10000343173) (lf 11879702695) (lf 68725987057755) (lf 3293455)) (node (lf 5704425491) (lf 105565532881064) (lf 9445746396616225063072) (lf 3293515)) (node (lf 4362346527) (lf 175926222913568) (lf 1135037413930401964) (lf 123155772080156)) (node (lf 15503532199) (lf 13758931085) (lf 1711436586065690716) (lf 15503532199))) (node (node (lf 40134926016521) (lf 3288703017) (lf 105181121531399715726917660) (lf 3178789)) (node (lf 116558702747780) (lf 106115557187741) (lf 129757943185572) (lf 3277151)) (node (lf 105563922071696) (lf 46734143692805) (lf 7449747505) (lf 1884262)) (node (lf 8560118009301034123428) (lf 123709085556881) (lf 69826975227999) (lf 8560118009301034123428))) (node (node (lf 95117487743109) (lf 1466419) (lf 139103053717661) (lf 3424565)) (node (lf 120409073885339) (lf 139100905971869) (lf 128108608430249) (lf 3359083)) (node (lf 29139809902627) (lf 15503794375) (lf 13651140118577370775602) (lf 29139809902627)) (node (lf 129205167038635) (lf 121510599237829) (lf 1148555359906676926) (lf 129205167038635))) (node (node (lf 5436088337) (lf 169328347742228) (lf 139653010940122) (lf 3522881)) (node (lf 103914654638229) (lf 12953575611) (lf 9224444023324234498218) (lf 3375485)) (node (lf 99517145063557) (lf 181426532859980) (lf 8523833403) (lf 99517145063557)) (node (lf 130303739125901) (lf 1794139) (lf 3326211) (lf 130303739125901))))) (node (node (node (node (lf 1327236) (lf 8707709974640019669132) (lf 14967087323) (lf 3514795)) (node (lf 10805715081) (lf 846776247694688404) (lf 12986944728738600452128) (lf 3342663)) (node (lf 8117414155484147122316) (lf 140200686117039) (lf 8389501005) (lf 3506557)) (node (lf 11611185285) (lf 1679437) (lf 16980599003) (lf 11611185285))) (node (node (lf 13221601413) (lf 16040452267) (lf 53332555767885) (lf 3424537)) (node (lf 3556941829) (lf 105016045559979) (lf 1892579) (lf 3424597)) (node (lf 6509830173) (lf 141300197728417) (lf 8523735143) (lf 116560312827956)) (node (lf 1384489) (lf 1712209) (lf 139105067180221) (lf 1384489))) (node (node (lf 110512261111941) (lf 4362477609) (lf 139103053766869) (lf 3457321)) (node (lf 153933775536136) (lf 103916399599773) (lf 65427854647335) (lf 3408225)) (node (lf 2885984291) (lf 14295834821) (lf 202317522141232) (lf 2885984291)) (node (lf 1400875) (lf 1745107) (lf 14093884496544902398014) (lf 1400875))) (node (node (lf 253969) (lf 1482931) (lf 9298167940976408625308) (lf 3522875)) (node (lf 51129505521685) (lf 9298023808193998979228) (lf 7315742819) (lf 3375473)) (node (lf 29140078338053) (lf 12101424440460528091144) (lf 1859763) (lf 29140078338053)) (node (lf 1053944579064422562) (lf 990909030104334484) (lf 141304291885280) (lf 1053944579064422562)))) (node (node (node (lf 4630585349) (lf 4228259887) (lf 16846151899) (lf 3178765)) (node (lf 14027071633) (lf 1466535) (lf 141302345474265) (lf 3457353)) (node (lf 6375612447) (lf 1144019871287689390) (lf 16980484331) (lf 3408255)) (node (lf 56627600613411) (lf 5167947789) (lf 17114816699) (lf 56627600613411))) (node (node (lf 7231862348606289805445) (lf 1450033) (lf 53332555702301) (lf 3244315)) (node (lf 46732801187861) (lf 9224227824150620029098) (lf 15504007331) (lf 3359067)) (node (lf 6509830161) (lf 9445602264933595545776) (lf 140203773485287) (lf 138550948364346)) (node (lf 1333091880732508196) (lf 6510223433) (lf 139104127525053) (lf 1333091880732508196))) (node (node (lf 24740152582149) (lf 106114751783085) (lf 139103322218709) (lf 3309867)) (node (lf 153933775536136) (lf 106115557138589) (lf 108203214782563297027211302) (lf 3539297)) (node (lf 11476967587) (lf 117111747289221) (lf 974899) (lf 11476967587)) (node (lf 58827831877675) (lf 51132995510293) (lf 141304358985967) (lf 58827831877675))) (node (node (lf 1425552) (lf 1466531) (lf 1576312652513886238) (lf 3326271)) (node (lf 10478164982626875818004) (lf 69823350956091) (lf 16040960235) (lf 3482023)) (node (lf 11342749859) (lf 128107132035271) (lf 2056315) (lf 11342749859)) (node (lf 11068532859376786292772) (lf 1827015) (lf 3187075) (lf 11068532859376786292772)))) (node (node (node (lf 4630814725) (lf 7449600047) (lf 9224371956933029675162) (lf 3211535)) (node (lf 10109185075051814354963) (lf 12416622761) (lf 9445746397716005191840) (lf 3195211)) (node (lf 1318945) (lf 175926223028272) (lf 16980484269) (lf 3539327)) (node (lf 96218610196643) (lf 15906513101) (lf 1711436586065690716) (lf 96218610196643))) (node (node (lf 40134925950981) (lf 4362477615) (lf 68725718556701) (lf 3490077)) (node (lf 117110136348821) (lf 9224227823600260169882) (lf 15906709701) (lf 3342685)) (node (lf 123705863938193) (lf 9445602263833815416992) (lf 139654017663150) (lf 1736788)) (node (lf 1333091880732491784) (lf 12396644407632368042000) (lf 1139548160517701820) (lf 1333091880732491784))) (node (node (lf 9887797112474236461060) (lf 106114751766673) (lf 139103322218653) (lf 3359023)) (node (lf 50031738724379) (lf 139101174472861) (lf 1071983720075411622) (lf 3424615)) (node (lf 8338730055520019054755) (lf 1630279) (lf 811091) (lf 8338730055520019054755)) (node (lf 102816082665643) (lf 12544200348022960848916) (lf 1153061709118554302) (lf 102816082665643))) (node (node (lf 2214731785) (lf 169328347856916) (lf 140202833862875) (lf 3440961)) (node (lf 103914386186389) (lf 69823216705567) (lf 16846282987) (lf 3449251)) (node (lf 99517413531813) (lf 8560262138234951729288) (lf 8389615675) (lf 99517413531813)) (node (lf 97318390292645) (lf 15101272265) (lf 3260675) (lf 97318390292645)))) (node (node (node (lf 11074084997) (lf 12819243183) (lf 53332555816989) (lf 3326223)) (node (lf 29139004465171) (lf 1531963) (lf 1859683) (lf 3342667)) (node (lf 6509830175) (lf 106115691421857) (lf 1957999) (lf 1277980)) (node (lf 11745419427) (lf 15906611405) (lf 1711436586065690716) (lf 11745419427))) (node (node (lf 4899282953) (lf 35737416605713) (lf 105181121517887267174711324) (lf 3211559)) (node (lf 116560313417877) (lf 139101174472891) (lf 127558517031076) (lf 3293535)) (node (lf 123156108116112) (lf 1459208065542299652) (lf 7315529777) (lf 2064508)) (node (lf 8560081976655523119240) (lf 123709085524113) (lf 69826975227967) (lf 8560081976655523119240))) (node (node (lf 112709673787525) (lf 3959857203) (lf 139103053652125) (lf 3473717)) (node (lf 12483526811) (lf 139100905906333) (lf 15638012073) (lf 3391851)) (node (lf 29140078338083) (lf 15436677319) (lf 2056419) (lf 29140078338083)) (node (lf 129205167022243) (lf 121510330671253) (lf 141304359002337) (lf 129205167022243))) (node (node (lf 5436219409) (lf 99517816152213) (lf 1843297) (lf 3547567)) (node (lf 121506572181645) (lf 106115691405487) (lf 1941613) (lf 3391869)) (node (lf 12148088997) (lf 1794253) (lf 8255266875) (lf 12148088997)) (node (lf 6936768500368374268044) (lf 6376104027) (lf 3350935) (lf 6936768500368374268044))))))
set_option maxRecDepth 524288 in
private def p2462515 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18b432680d90002074a47cc62501911f5e20584070bb10e863eb8276840b0e7c1d0820491ef166c47ac77304f923ce27b85d90336158c14948f188f21772477c8190b3523ae13682c711d523b613688eb8b220774157424d849a095403748e981c20ac2473c0af0cb919ae2b8859a8c3719ac03542b38dca186a156c2b30ac60ab2472c40b081a0ac2369c70d0da5238e0cd829291c3102420383f091bf0c0c03748dd84b21f4a27bc5db0bb2158c27b8293033a14d246dc30d00dd1f7613682bd05611aae35587dd0b41119e1d7854888c7119c1bf8462907b011c41e481f8a9e1534466465d84ee197440f859a91b313e40f148d784be09ea46ac5710b8d234e37c85ed0005234626c84d0919f12bc2b548cd84ee232e3c183d291931174463c3c707cd23162bb88c38862166a460c0a30cb51a7e34f837c917f02ac32d48bd84d20b0414348bb819a215c18e465b819e196c13b48b989fe16da45bc447082d22d622883f907d122ce364848a91630b3c14448af85860a02456c42907a522ae2a983d2915309e43ebc55b07a5191e3eb8646914f167c40cc81907a522962cc88a38f4e1522450c257049e01ba44fc127091518ae16682808c531f7431446278dee189a07ec0fd01751826304862a8c2f185c035489d8e961a2a44dc65b019d22660718104912f0194103487b80ca21ea302c6050c8d225614b819d0525220616d81771101224e14a8280872f0e5c1ca85b88ebf1d7c0db46458dee1912448c17f05360a02447c185050d22361ce84c09117029443a475f8ebe1912444c75f0d19221e1d7848a910b0d5c26a46998d320df2441c1250631220614b828090ff02ac43ec131019121ee071810690f3091c18e4877824e032243ac12710dd21ce19c83d890e3160c3a0486f807e033a436c515100921ae2af84df097921a626d84bc90cf02ac1ea486583320a4a431c34d09811a6e0b181b68bf30df42fc869a90c30194104485f8ac20d041fa83e083cf088c0a981e690bb1b3431447578abe12a43ab85b090b70d2c25f4859862a215e3af862690ab151c1b2851f06ae135a429c25f0ef521464198181038212f425f839b00420d52427c3af06d52136253835d09b21352425c59910931d9c18b47bd8aaa153c3de4847855e0ab42c980e0908b04c43d585988d2b0eac1da837d00ae1a5437c860e9073111c41c4843815609f2420c26d05fa0ac2350c40d01c117be15c8269050101f603e81af036e08541dbc06b0c2a17bc350803f076d20fe03582fb0cd7186c372866a907b06040e0408d811a01ba41dc34d07c120e61e483e6906f0b442da4835894e0d1c26c84be906706041a984be906311d41e583f0905f056413a482d87920f82385c70b0e1a1962415c4a9097520a6046822100dd209e2f7869506f9209615884110bb9208e2b885989043097c13d87730b31207e37b8702903b13bc29b822b044e0aba2e5c0ab04ee156c1ea45c98b96152c2e4481b8afa0a8240cc7030d4f1bdc35348178aaa166a40ac06f0c6f075c31b4813868e12ea408c3c308420f5a407c55f0b6d1a5e34b837c8c6f0c2415746078c0e18da406c5df101711e42ec480983b20ad217fc2ff00dd201e16585b4900b16142c383849007117416b85b490031e7c37e47ff860e01ba3fec42909151fee3c1827a8ff305bc0e047f78f8a0c723fac4a709751fce16d8171050d1fc628b84bc8c6b1c0431a47ef863a1fb63e2827c8fd7160c2d847e98b1e0ada3f3c5770b351f962a9859a8fab07d43ea85988fc70d1c25f419782d609340cb81be8fc306640dd47df860a175a3eec6cd0e0d1f6e128819b03851f660b784be8faf181432f46398c1218e23eac7050ca71bbc32947d384a201ba3e8c16d05011f3e18082b08f9b09ac14047cb86ba13523e4c42b07b1194638086508f8f145c2d947c58e9619d23e1c17b03751f0637d864c8ed71dac31a47bf868e12ec2b283e08f7b1e9418b46018cee180431380c88f770f2c2b546c58b861e7c36247b984ce0a023dbc267050d1ed6035837d0c2e1bec34b47b38cfa0c721edc56507b612fa3d8c45107c51ebe22e85b48f5b113c1f147ab8ece0c72365c6cd0d951ea624286ff8dfe1c0436347a78eca1ba2373c79f0dcd1e962e2878d8f1a1c2a36bc6f70dad1e8e1a984c08f430344151479f8e1a1c2a3cec5890ad51b4e36984ca8f37129c26d84d28f33149c2a14797824a0c723cac1750312001a3c9c4690b851e461e3856a8f1f11742db478d8e1a19ca3c5c2770cc718243314789878e0fc23c3c0cb0cb7196c38086248f0b13fc2cc47838ee21982379c4370b351576379855c8c1701ac02086150df2182a3c0c0b7050d1dfe03082088c3f1a1c2ffc06b0bfe187a3bec43109091dee0b082748ef304d40374777827601ba3bac25f0b3e09dc3b9c74f0e051dc630386aa8edf097c13b476982621da23b6c76706311dae38086748ed30c642cd87678cea1d9638086fe8ec70a6c19747618e1a1b4a3afc6f70ced1d7607880ef00a60354069875b800601ac2f886fb0c2d17d600185f38bea17ca3acc25f04e919f6304867c8d4b1c0435247578886114c1c2475580060df42f986f50d311d4e22785b08ea30b442d9474f8c0219723a6c5770b311d2e380865a8e9304dc0374747875610bc2454745868e0f823a1c241062d) (ReplayFast.packedGroup 6 0xf144b445a7848e1dbc4b3874b026219d439c83170bbe0bbc3a0439b814a03220d5c1ab0e5a1cdc1cd855f0b0a161c43883850eba0b4416e85a70e621c7c12382ef1276049405288830e7a19dc313886f11330e94399475d8e5a06ac1cd85850b0e0e1428a85b88737099c2da82d105ba1c7c3988247024a0c7433c868f0b6213fc28a850f070a0e6c39e893b0a861d0428f847b0ba90e6e25387ba835706ac39882d1052a0e6a1d2c34309b212ea1cdc26705020a0c01480bd02ea24a210cc0f107b2122c0268339074e0e920d5c24704ce1cb439b88990e4a260433986750cee18d4313898302b2056c1cd898705ba1c7c09280a510de1ccc26c873d12761d042ef8739126610ac067875d0356072c17585290431261e33b862704ce0a1c04c87c9130e16dc2af858709820e141a1898b92ea1cca4c3c5a30a2a12cc2b583cb07091f262c2850f0b6d0e6e39b898302b2091c4c086750d4a0e6c2d582dd097a130c38f84a70672029439e893b0e82177c3e4873887371cdc4c18159048e260433b86270cea1944133828701320e6c39e893b0e82177c4c2c87d0e710e6e1338287094e12fc25e839b005613fc2d1850f0ad60e142098007017a04140d0804d02ae071c0f94983848e260433b864504ce24c4399898709b21cf449d898310e21c7c16e89850b6d261e13389870b560b7438f89830e7a129c4c54983814a049412389810cee191433a8635127606dc0d78741007206440c785df1305262e3ca84bc931305d40034987848e260433b864512621ccc4c285b70abe16142c384bb06860e124c2c247130219dc32286750ca218d427f85a30a2a143c0f78385039a072c1e5856b094e12ac25a873d050e24ec04c8929036e1d0438f80390bbe04944c1c73908561d724c0c88b063a0bbc098874112ff177c39c489985b6061428b82870b6e157c2c2858709820e14015839d113125f63e2827492f70bbc4414979814604944b3497785ba16d24bac03f019518560b088430cbe194c33081f503de0154029861492e707d40f78057039e209c307497181c6040230ac0ab04be07340e786990bea0f1406a861492df097c4b6c03f0f0e249a4b5c76f05de25824b4c86700260e3c02b49678fee1dba4b2c2ef12c71dbc09889618f8a0c624afc66112bb217406444818cbe1a3c32c879f0a4e15b42a384810b85256e0b087ee92b30bc417985fa9133226405e495782620c724aac51512a7143c1c249518132032a4a7c4ef0a692536438880a929704c4092871c879f091c09883cf0635252623e83f0928f029421583d2928b0c7433b862710f9250e2be8936879f19ec36586770d1a189c1e7494189a213541148536927f106c213869e927b147c2a1493b8afa0bbc3c6c3170f1a24da1d8c3a709310ea61d883a9126924e6365848a926f15b429385c4926b11ac23687b4926700e409780ce926300fc0db492f8212018c003414b839a128c0a5492d847a06da495c3c507a524a60598006924f02ac13b488991120db2492c3ab0f69000e001864f03a50f3e09883ce92470d7426889218aca0fc21e7c03f075e21bc1b683cf0915222e11c83169043049c21588211115247e2da85b90b0a161c48ec51b070922de01f884e8d7b1af4237475b83961d6a459c33d07b120861d78627116520562a486450dd51fa630f835a8fbb215c06747cf886204ac077470d858e01840ff47018ac20f8a37dc2370a021ed237cc2c70efd1bde2ff86c28deb14bc25684fc8ddf164c20b46ed895215aa372c26d06161fa2371c271000d1b8606e85930fb91b7e13082630be91b761cf839b07cd1b66136830b0b1e0aba368c04301211b362c787ce8d8309c415a46bf8ac20f92358c56907cd01f6086807c8d5f0b1c40a469d8aee2082338c587116d17f633885fc8cdf19c433746338ce218ca309c6710c250df6360837c80d71b0403540038d82000a34bc6c10d7d17de37285f68c831bd432046858dea1a1233fc6fb0d2d17c637d85f08c231bec30846038df2180a325c67f0c95195633f86548d1b1bdc346461d8e02187230cc6cd0c31185636686148d231b3434846218dde188200cc6ef00311a3e37786ec8caf1bbc36c463b8dde1a3a311c70d0c451016386840484331c3410c414b8e1a052a04bc70d012d13b637084ec8c471b7427646218dc613b230ec6df09d9129636884a4880b1abc20246198d6210121bec69d06f9086632b8218829718ec0a540978c42025a30ac623012d01ae30e806a8c07185403545fb8c3201aa00cc6030031000e2fd80028bef17dc00145fd8bfa000a48ac4a70ad520561368814904b164c41247dd85fa1f7245bc3c9116d18de13686368fe709ac3f947db85321f6a46cc30b12291a8611388d881f303e4350491b9156166a48cc479092d245e1ae84d085670acc03548e7886e239a48ac58f0bb9244e131826102ca17d230dc5c50a8608d42e18543022a092430d82f8922302ac3b7490f820a104407145f18be2000a486c0430375242e27f8200921315042a4852304921ed2483c1db0401241623485dc8ccf19fc333490385461964332c70d0cc9240625581568c7b11e424c45ed805203020b4c00302d217b437c863c8abb1c342ae48ff83b20aba47ec591055d23ee0ed81568be7036400185f30c5d19361df84948c5b11a41f840018df6)) (q (ReplayFast.packedGroup 6 0x9dc540859a952704c4548c42909092a3e04e80a90be12a3621087b4951702640624a898eca190a543c41d150b15d42cd4a838b3616641c8841d0d31292e1228a4a914708f4451489b913609f2540c09908320f8a53fc27d04ea029c36f4a7d8c2e17ec2f886df013609da528c13511be294253dc4291195228e45185a0919702ac46587090e06198c35383a0919702ac40b859b124e154c4654a7985e20bcc3da4a778a52151a539c50114e529d611b86fb0f6a29ce2b9859894e314ac29187b48f531ea42cd46ff8dfe166a537c021005a0702536c1270ef929ae2cd8a6992ba1c1a533c3d913ef27dc1b64a658156207a489c277122609f24f4c8230b36277c280842113d1298e1e3874494c302644ae4a5f8dfe168252ec35307c1296e2cb86ff090521e6098887894b309dc52bc09907c529562938a0694a70b344494a5191420cba527c3af0911290e52089c68c1f290c25d46038c06183c02b457b8af215ea526c2f1046e0c6a3d9c7b30d9d292e099831c94930f1c1f0457b8af61ed2523c57b0b8524961da8924948b028c43a4a43805a0d52520c7c504ed28fe051827c947b18240664a3b82620c6a3e9ca3b11be1f4c1974a3b826a096419b4a39847a24c2507c125141e0f4a51bc55d0cb128d61fa8744946700ac0034a31848e24c2517c4a709a91d7e3af831c945b0a5c1424a2b8b0a15aa514c3f507c9289e1a980068b3b16743d38544944b0adc15782bd01c1288e0908318944304c445f4a1f8a92287634786789437029421b881913d5286618c87c51221118e2478462942f029c3f7831d001a1f7250ac223142923fe13888fe942b054c0f14a1382ee09a4160828086c719cc33b86790ec2189c34784c9019e0d8c2a34a118e961a942e5405981de03c408880590c22185a30fc4cb0992064430f8358941f26ac35646bf8d7e0e643804a0d814609da505c26f000d28261a384bf0f5715941f246e78f5616822a0c5c30dce1502503c823140b1e9c2a146c98c4e1b22501c5990f4e1502500c5990ee609d24f8c0a5086e27c44f549ff922227f63b987e68c670a8415184e901b218cc34f49fb814a049443749f98a1208f445246c58d8a120a4fbc63b0d511e5e12387968233034c08c80ee8c7b178c31e47fd875e049c3fe4987885227da268c35d09a213544a48229070614da427c3af0b2e1c0c38287070d1a1a3c365884f0a92150424182350492149c4c3476988521da24fbc5770262091c3d5859a93eb0ce427f84ba93e70d2c00349f18e061a9c1ec49ef878a0f524f4c9e313d1279604c89e493db00a4003410b85da042c18c49eb8aee1bca085c10b054527a611987b5023a0bcc18c423384660bc418b49e78d321a141ac433f807e0cfa315c1850c551dfe3bf832c93cb06143db49e3848a2786096831c93bf10cc4eec5070b2d276e25384d909792766182880a93af1484264477f8efe237a34dc0330d35275609685fa93a712ac00349d1895613024e7c1b7028a06d24e6c1ad0199272e0ca81b4939302743aa49c782620c624e2c2ef1387091c18b49c18672130211dc23b036d048e01c8123019d26fe43885b4937b1b7c34c453d823e14f2449c267112526ee01c812d019d26e607280bc936f04ac18c49b5828a065221ec38d087914962f885f50c2e149434c49b385de222a4d8c41b090926be0ac87b6935b099c14a828287130e2c1c483d89357182406449a990fa269e42e867b063126960198017036d0e361e9838d07a910f62fc86b50879266631f8194880b0f0c06b842313321012468c35d11a1268e4cc846e934304741768318933f08cc1758316933b145c2db499b8afa043c06442b385661af24ccc3c307fe0f4a4cbc039025e0332087c10d021e171a3aec57d08da1d724cac57d05ea14ac2e249938cc62442407c80f098126460d58722931f03c41ec804d067200ba4c6c0ab12d5261e23687e8835706ac39f494d82621d5e18c86770c4e03320e5c005018106ae39681ab0395086609280c88397086439b87290156072c39882470ede259c3a581310cea1ce418b82e905de25343a041cb84321ca439b81cb10e216d416a82d70e4a1c7c11e895f0b611206347865e8397086439b81cb09021ce42be872904be02ac43082d505ae09dc392871f0cb2197c0b0879f0c0a24c4399895f0eae16c42c28587070a0ee41d284990e7a11a44b4c5270ada170a4afc4ff0a2a143c30a83fd070921862dc886d0b69169e28a8384890308f439282d5123d072e39b872904be02ac2408219039616e210cc72904be1cdc05585a70e62179439c821909030b5c13b871f0cc2049c4ae42198e6e1ca405585a70e62179439c85e10e8215f412f89690abe16142c385a3070a257c13c86610c0e1dc43658481045e08f439288610e3e049c215821890c321844c1c18702e6001a240c7370e52257c05584811131257e0ac816109821c941ce88a1041122664af827889031cdc39480ab024e1c7c240815909820e741a880c10211120613c865f0902181439e8931113114f6244853d0b9126061e1841b07a525a60e585b68ebb0bdc2e341cb89fe1cdc2be872904be02ac3e485170a2a1c941c28161047a214c1fe86590cc2197c30a866510ba1dc4329871f126607d40f7804d039a072c084810501a20a8c06082f70012180c2fd860f0bea) (ReplayFast.packedGroup 6 0x13fc2b6873d0e761ccc59284d90342001c284834b0e4a061c261473b8a9e251221dc66110ba25d20d6c1ad0e761cda207c3f7131506b60d68739081e152c2a7843b083211444f4c59b0e3e1c24051878a887706b439c83f3078e103c35b874f0e0610ec33546b78a9e296221dc1ad0e720fcc1e3840f10460e4435b8a5708751ade1f983c7007e1d14399443b8a9e09dc330885d018a1d3c33b89e30466196433281ad0e720fcc1e681a7062209cc14e856d0e7a047409285ff0d6e10ec1fe8401078e152c2a784a714920d4c1a68007070a09bc0d0856b0526164417482a30e5925262a6854f0156249c330874f0ee21c0c1ea89f510451cee207854b0a9e249c3a786770e0627a21b9c34507720dca207c73f0e7606b42b687390e7a2524207873715761eb41f0802b1443001c13784af0ad616144e2c58712fb0d341c2496d8f5a00ac1ae8341000e20c41c2826f095e28aa207c73b0a9e249c3a78677034e0c44139829d081e27144e1871f0e5a0ba42c4826d05960abc4ce82930f9228524a4c1ad0e72153c1f983f70e6e1ccc4a2c0ab12d91cee39d873f0832113c532873690a3153c57281b68e7710640d6854d0a9e1cec207871d08ba1cd405588cc881f153c0518a410f2d101e39e8abb0e6e1ccc1ae88510f12252420784070c1715ac1f083e30056282a0d6c247035a25f40ac81310ada1cf439b88350e662c3c1d785c10b7a182a0d6c97d0a9e25140d68a20928b04c405589449653152c3d4859b0b821db2593c1310a96153c4b582ef160e026c339867b0cca1b2c1518485080617dc236863101b125f609882470a9e25f418e4b258e7a213439944d18e7a2aec39b873307ea214426844898e6e1c7c22e873e871712141c58488943b111c22c838490a312bc2b2835d07ea1e244a4840710a1182e50e831a801f003c3054b238a461882590c133163f092c18e4b1d848214245034b1b88021bea573c50715cd2c6628385a0962f02cc0318106962b141c21c85a0962714242cc40ad815a09f254dca9b03292c462c485b6961f04c412387b3149d2c3620c866a8ebf05643af4b0b9506026c56e4a1d943a151a4ccc5f10a562662460c12711812c260b0827c917b061445e49219242135a011c179004608224d6c0b713590a4614884d6960f0bbc18c4b05852e284a581c23f0f691ee614b87b89603117c225838495fb117c28a85b695b32b6403747a58ae21e944e14afb844214da371c2c7000a1b8c0ec8afb15f92bfe2c487ae95fb05cc57b820690c705cc28c886295ef144457b4afb800a1b8c0328061070a16443574af98a36144c1c24af78a320e1257ac34108b60f82016c02d000d2a7654e8276902f16cc1cf85b490131d2c3b2881704ed02b605686de8dc70b1c06e85930dc62022579c0ab07a524ae04e892a937f115c4df4af1885227fa577c3530d612a860c28aa095db059c36f46c183be1b02551c6a50eca2a8a454c6a511511b062c886c091af15dc46b87730b3d2bae2c98ae981ba0ac247ec4f311f92b9e21685a0844b0a4c0ab8225061d2b760b2815d0be91bbe06e86ee941f029450747ad878e1eb253ac24b14e928be14c8a2e94a30b4c52844058b021012428c56513ed1f4e14c87d2907b20f442847d189be1f4253bc23514ed052e132814a920f14444834ac784aa2b724ebc4df158d0e9625383a48deb162c37a492f8b222a92483c173120d1a1e163892e834b0f0c1e285fd0d0d054e0a981a48d0f1a1c34f835913ad283e21b8a0e95cb191c13a4ae38a2616ca240c4810a912b86220844d07092aee1e387368eff0b4c3bf4a6f907a001a0dec19d037928be26f806f04b3096455d490d8086001a269c5170411012612c890c803f0674253804909b628bc00f84d3000e2ab429b8a6f09de130a56fc0b5000d1f2e17e87ca95bb05e448647cb84da0a4a024c8dd033a137402487ca95b711ac4f34a2f90ca05bc04488de907b137c41e40498ace067426e804890570d1c3edc4df105506f626d8a2e8097143c2d9401f8fb6066c128804b003e06f2025c06d00961f6a0e0c0890096070256cc26d03360c241494a338d96293a4fbc3e114660f8a1e8c9f707a12b5e16b845f0b712006400894289db14840e784ec95ab00840dd4ad3888a105a568c54b0b312b2e4198353159612a422d8acf88920e1252fc3af024e10c452f848a959b066c186829290cb09bc4324acb906602d42b283e68df3095437c4ac980c204120e1c5091045012614981c30092237a563c047030207123e8c17f0fc509ae13587d080b318e402c46ab814a10dc35583d2958b029421b88ee9587162413482c5056126b616789ac95830af455fc77906592af631480c6957701240e24ab9858a0b4439682ef0e612ade0538035019d1eb61f987ac956b11dc2c685d8903309ec2ad8819102d2ace330874f0ee21c0c48d496192c209f2044c1bd01120702558c0e105692abe21887a8918715c44614aad83022aae0b7800695531d2c3b282750aaa167a553c41911992a962c983848f7716343dd488d87462232551c8ab0b2d2a8616c8780953f149c2654877814621da542c42515092a762aa8598953719042fd409f813e09da54cc305066220a4197407780f201dc2444a9782be29f254ac5730a0a16623f2c7650d4a10a43f288ac8df7092c28386fa9503))) (q (q (ReplayFast.packedGroup 6 0x1cf40428723033a07ac0d681c1010a1c8c2b6873d003e1cfc10684db07a1083600f873f010a1c8c14c873103d6152c2a7873715760fcc1b982770cb21d3c1b386650cee1c0c3968b07134219ac41182ef025a0e4415082a3062e13a4200820d0f690dce04c80a30f621c7a1b3c26d0e7e15b439e874f0e0619ac20c80d907c107ae00f873f0a9a152c39c853d003e15b439e80850e4606740f5873706ce1c24331854f04ea056441a81c086cf2aec39b856d0e7a067439f866b083228d40e041eb803e1cfc39c80850e46152c2a782990e6204c41b3872d0b7a0bbc58380a7013619cc33a86650e961d9415082751046051c0f5816886cf007c39f80850e460a6439881311652106453d8abb0e6e15b439e826d0b7e02641f380d9894e0d34497856a803f0214391856d0e7a007c0d6819d01b2070626d81c081b3036404287230ada1cf400f80ab0a9a152c2a782990e620d9c396891105de1964330881f0cca1dc420c82a310ce034419c84db0fea255423a83cb0b0e105a1b3c0850e4603642b6873d0a9a153c1368589124e19843b888670672136c25387f50ad60f2c4aa41ad833a13741fb835d1062135425684af070a0dcc003401f8ada1cf40428723035a16ec1b3801f0e610d9e39c80d9015616ec2a7831102620d9c26889650bd21064392872d0592247a0d6c0d90e7202ac2df40d98ada1cf439b8abb01b20fcc22783e114ba288206cc5950e722aec0d6838b0e5a0364398856d0e7a021439185bb003d03662a5854f02620bbc06c8964871715b439e826d0b1224520d6c5950e720214391854b0a9e0a643988131035a1cb42de82ef01b32c1c05380a3013619cc33a867b0cca1d2c36582a105461d640a38b2711a617dc20086b30c6210fc06c846d071506b60d687368b7f021439182990e6204c41adc54f06b506b6042872305321ce42dd856d0b2a06b42f485bf01461c7c1658afe8b7f021439182990e6204c42a78a4304ee170451986608b7b0a644b287308a7b02ac21488ee8383129c556883d0381134612087f7124d12e625387c91281101e2a68af287a3129c4a443678a9a2bcc356860910fd0d6e4ae866104ed07de1648b10835b1cfc1e68abb0e7a1ccc1fa8407089e25b41f0408586ce10640fb872d035a15b439e80850a9e1f9c38487030cc61a343b78275014e028c04d815902ba1c7c41a85f108a21ccc341873906b622da1b3c085079a2aec0fb872d035a134439c83f30d6e1d3c381865f0c0a198434886590f3e0f8c04c8a49069a0d4c19c8a350e6600fc2b6873d094e152c2a785990a121c9429e84b90b7e0d5c1b383d10b7916fe1f98831070a282c00381a111f516f61d383b30a7614fc24a89cf036a11a42e482f705ea2a6a29ec4ff094e12f40ac8851036614fc0c6888506cd134604283cd157628d4399803f03ee1cb40d6856d0e7a129c2a5854f075e27e439284d109fe1404295833906da1a4c34586630eca1dbc58582748a57260c26044d1875e00fc2a5884f1406208c452842d083a16f42df85230a561bf438382490f6a1e7c365853c83f3153c25d84bd067205641b6889d04e906b604283cd0ada16ec2a7873f035a113c2448739014609dc330885d10ea1ccc1fa8406835b15b439e81ad0e620214268873903f20fcc2f2803f14920d3439d84b7100a16c2268c47f0ada1cf42538085079a2aec0d6873109a21364399803f10be0b5428b899d0f92161c1c2834d10c60f9c4f6880e89a315b439e81ad0e6202141e685bb09a200fc39dc73b10bf1c940b0823d10a11cee16a8517133a1f244e287f483ef15b439e84a7010a0f3455d854b0a9e09b42b585890b22164c39f838503ee106422d89e883ef0d34253854f07c2217c1f383f30e66026439c803f0e761c7c05a800710c61c940b081f68e77153c093865a87a3045c32d4329883216da127c03f0f0e153c13b421b87961bba0fbc78704f102160d6856d0b7615342a787310e7a1cdc055873b0e7e07dc39c80850e4a058413c86610cbe1dc4302894715e61c7c20c82d7094e1f2411e89310e660d7426c8940810b021439b873b0e7e15b439e81ad0e620b5410d8159094e145c26089db0412009c4468354843706b439887370e761cfc16a80ab0a9a153c13c86610ee22bcc43384190672145c4c1880e83ef1cec39f81ad0e62179410d872505aa07da10dc0ab0a9e058413c823d0435021639b80ab035a1cc42a7822f010a1ce4450872502c209e410dc1610e761cfc2b6865f0c0a24c40fcc73d0e662c941ae83f709b20684418800712aa0d2c3fa41f7923e114c22183850397161457140858e6e1cec39f80ab0ada1cf40d68731034e15342a780850e5a072c39281f715e61ab4331827902b2129c28b84c113b60ce4399803f075e0f420fbc24f0e6e106421589910ef21c7a0e5c22f0e761cfc055856d0e7a06b439885bb02c2214c40f865f083210ac302871f05ae1f242538afb1262234439940858e6e1cec39f80ab035a1cc42a6854f057e0bf404288ed0e4a058413c86610ee22bcc20c87c8810b06b439882fd0e6e1cec39f82bf04da162415780ab0ada1cf4139854d010a1c7c4a386ad0c1221d43998b25142a07dc0fc89da810b0bf415f826d0b120abc10d86e1070a117c4508a1503c61f2c0e5832900de0214084473b8a9e249c3a787031046) (ReplayFast.packedGroup 6 0x101e0cc87f8868b1bb44be430d940a1662154c6651035042e177872c80bf0d141c2401f833a219453781c08027042c02f8013003e1d042f1853d08f20c1414c85d90bb6158c2c58acd0a69042e2a7805f0a7a007c3a08731061a1cfc1548737124e1d3c38186770cb2199405580130a96277c4738ad10b361c7c27f850908421c94085817b0e5a163c37c86ae8217152c2a7810b15a229cc37d8967062e04b417587b485530f3431882a8861b14f402f801f0e8211e4139854f0b06177c07e85bf10161cdc18689270cc21dc429a850f0fd6106420345bf8b06177c2ea453d8b7e174c39b854f124e19843b880130a9a219c19c853c8ba7017c00983c7072a162c2c68ae1025d14f626d84a7155a12fa268c5df137d120e2f085830a79017e02f85bf00261ce439b80ab09a2120c39844d180be1342241c81f085210ac39f871f0bc20d6e16b87d2869b143c260405f80260d342df85d30e7e0a6418288650e7218c4399835b0abe158c2c5858d159a01bc1c2897d000e0604021805f098200bc27f80b514be1c7a1adc7390b7e0d342e9873f002618c414c830509061c7c051812706b5120e3998739075e0f1c35688650a96001c0c080b50d661064224845b0b360e1438384a90d96130424184ef1209174e00983050bc2160c2ec847b0b060f1c1c68955070a12a437686ad1416060426045c989fe142425e85bd82f61c921a6c5bf0e621ce42de813106b6026431887330b9210641e388c7069a1ab42c5858d070917262a586ff110d16f639885bf079a1cfc55d85830e7204c41ad809901461c7c35688c8881f0b7c05d440188e62494243439589b6129c4198a0b0ad508161e383f515e9004e0098722825f0fcc4be8a488027004c09785bf0bc615342a785f7015616f42c5858d070a08142e983070ffe1ddc1de8aa7093108162008013025e16fc2fb80ab0b7a163c396876f0e9e1c0c330885d0b1616341c285610ac6178c2a585c908f2176c207860b08320e542cf849b0a6a14244148229044e1c9414983250409182e1f8849307720d7a2e4c013025e16fc2fb80ab0b7a162c2c683850a9a153c55385e308f2176c29987770b9218f22fbc73707e616f42c5858d070a25f42268a488803004c200812e8b930ef403745bd8bc62762295c44f078e0fcc3054401803e1d0439f85e30b0627621c6c4590a2a1faa152c5e1100504be00f87410e7204bc05582a50a9a153c2c1838c854b004c055801f0e8215342a782a5071b1cfc21488cc854b178440f8419085607e62da81b385ae1c7a097c0130e721cdc1c68733007e172439f801f0e82152c1d7812f0abe162c2c6838513f214ac392412f8e72004c39b838d0e6600fc2e4873f075e007c3a0854b0b7a27e438f872505a604bc39e84e10366056418281f9054a0e1423d85dd0a3e14d45018221044e242a152c34d0a32130a0fcc4a90a2207e2097c03f0b921cfc20083af0a9627e439285bd0e3e153c253812f0832116c22483dd0b360e1438485110cc620bc260412f878e129c2b584c5007e172439f83af0a9627e439285bd0e3e007c3a085f70a560e1423d84170dde0344396812f0132029c04d86b106720d4c1b680070d16050c3b285f514e62a0a097c03f0a96153c13b865b0cb21984097811f0cca1a4415282a3116e08443f4452b869a146429545f7894e007c3a085110dea14ac0ed8a2688030ebc01f83c708021894345836d067225441f245c9803e1d042f085830bee1ebc2e445f785ae17262de871e871b1cdc2e486310e7d0dce003820d88b6083219fc5b5102e111c1c240fd8bbe160c23c83c707e6113c3d68a5d0b6a03f424b424f87ee113c53140138e62004c39f8723049e153c49386610ee202ac42e89bb0e9e1c0c33b865f0c0a207c2108433048e0cfa127c0130e7e1c8c12785f685531cdc1af8abb08f20fcc1f8424f8e6e18c4399824f0e6e2aec1f9837281d3247c39240138bee16fc39887230a9e0aa439b89270e9e19dc32f86530cc21dc442e80ab0bbe160c2a6881f083216d43f589bb10ce0e3427f89550a2e091c1fe8ab50e4a0ba40b081f5062a004c074871f12e60b2c39642a98bbe160c2a5854f089e1d4c2da89550a2e2ad423b86710e4a0ba406882a90ef6240c39645f78bee1cc4268c73909a21cda2fbc7230bee1ce439f87310b7e18c4399803f0a9e04c432d80990b7a1c7c1e68abb0d0204c42a586b30832166c51e87088d670f9c356c3530d07282c4e9856a8d03162c2c683850cbb116c1a683e68c630f342a5854f068e2aec1fa8a3507ca106404c865c8bef1c8c2e487310e721ccc01f81310b2a0f342a783c70cb616f404c848907ce0ce401f8247075e22244ab428f851e15aa2e4c5bf0b060f1c1fa8347146a0f942e0c459088e0e144aa84a90dda130413789ec8b7f007c3a045bd8a9e230229eca990fbd13ee43887ae89d31cd422b871a89bb026406444c789fe280a19fc31d062e29cc08e833e86d709044ab41b38a9e09d4330865f0d2218141b584c7036513462a789270cc2217443f433f8a9a219c3da89a5104e0854340833f03690f461e886608803152c2a7874b0eca2a021e8c85d01990e2e27d815686f329cc3da436788a20d3e1e38a3483d714640f54345808a0d141dd8378841b02d41a783e883d7061c1a884c2810b23941c2401f8ada)) (q (ReplayFast.packedGroup 6 0xa4c0b6828310060b7418780bd043e217e00e81ba90b3060c144476b833601ba390c865000d15ee210859a848b2854118c3830b2223a2103c50914a9060e0b6872282e3060c0b841cb8462257207cc437014a29aa007c00f0e7101e60968616801f16ec18883cd111a1ca43b580f90e7e091400781590f6e1dac07c873f00f2081c16e872d03961c7a03cc57b00f21c8c38f896d125115ee07c857a88371c8c027872480f303e43b5873f00f2091616e857b0e3d01e600780f902b21edc04c824500f2106c2138721138e19cc3cf872d0afa23f2390c00f01f20c442dd81590ed61cfc3db809900f210642c487f480f3091403c89c6840f0b1439040ff81fe112c5808af903b6081a390c2c30af61c8207cc2ef0e5a16ec007876b05d21cfc0ac831104d20b141438ac30b1203e43fa480384d2200a3b5c3110b760f34446876b0e51009e01383548fe324a438f476b8ed6003c14b8723026210a433587090cfa18244e689568ed7003c0ac876a87431c941d0871e8ed715c43b482ef0e5a09a4142809910b1003e2dd8311079a003a0b8c171000d00ce0548032801f223400787290fe21dac42f873f085219ac384867d06d5217e1778725160a1cb23b5c76b0e7d1fc600787f10e4521663f2887c8fe31cfc214866b0e1219f443c476b8ae21da2007c00f0e7110f621e88aa8bfb17a42d941cb8856029417781ca801f25cc2fe800e8e2b007405e46cf84ce180e0b682848bfb0b7438f8ab90af710ac05281cb826226dc0e580798cf61b2c0988078848b04c4499824510b10e863718928839719dc33d86270d96217c06741c993561b3a03cc48b074219cc33a879f0d4a22ac1c488fc801f003c17782e912e601e4215872d0e3e099c0e4400b8016180a03cc079001e0bbc17489730e5a099c0f887230472072a0e4c589039107c613389748397162456180d1026207c40e5838f863a1dac07741f18b1202940e5c71f039317a4203407f84d20aba03cc00f05de0ba44b9872d0e4a23b42c48ac30fea103458084610bd2205a027c2671101003e027871f08560294098800f136e19cc33a867b0f3e18d435286cb01e20f6445583a1071e014447e400f809e1c7c21580a5026201e438b870f0e2a19f430486a50d960c6c52680cf07b21fc403f8887048e003a03cc725009e1c7c21580a5026225cc0e486750cee19ec35286270d9622ac06783a10fe2122c48185c500f229c20e4c71f02620c6c4bd82470e5a1c8c1348880809f25cc2f481cb0e4a09040728131063619cc33a86770cf61e7c32886270d960e8448181c9083225dc40385b90ade1cb427f804f11f90726098867b0d96240c1d086750d4a1944339879f04821fc424583b50af623f42b785530af224ac2d983d30d3e13fc05486130bfa015c0e481f08397247c0e58b00809f07d40f7804f00e6073c0e689c9019d25d614b82828437112c10d4973911a1ca22d2c5a5035525b614b826a842b0854265488d911a1cc2403c589100d23f62e288fd0b8d259655e88c292bb2a54581495b92b201c4037476d886e1db2019c033019d25464a2815d02ca254441187090cfa198c4f18a7c92a302ac2838501129219d44f18a7d0f6a1d3c21087030cd525263a5880904ee10844de49458ae202ac42187ef0e9e04b4381866b13be29cc54647ed847205843f6831492172444177874f0cee1d0a484c5b5102e242a21ac0ab0c6a1d2c11180ed124e210c20c8423086a00442aa855904c2098c2db85f509fe24224a0c92715da210a492c4191151242648486989217239423049098a461872482c131015626a2481c4270756122a47ec46d14e1234e11186c691a3117c464c51b0b6d22a63a588a8911b1cdc446873914f61cfa460c19d0f35223639c87370262263439688c1083210ac446871e8c1b02ac4c240418be2183402048c18e721cdc055822310fb189443e48b78bfa1b0a446c58905961fd2445c6df04e922262b085930b2220f21a6c4a906991fc623687f08f071e0c1ec407f82660c6c03f848a910b02844f741bf82f206fa43fc6df02be09d2106c6e3058e15a42b083c9000e0abc10681dd070921d609584310ed90a9e29382a68af729c42bd85c490bf01e4245476d8eda19aa428c3af1211213e3fa87c90ac2161c41ec97d07cd20be134879c905b1b8c003482985b6223a153c7610f3e132c2a88968844b066443284ab044a0a9c0ab4827949e1cca203c2cb0b6a16cc47e8b0086ef137c1bb840713e5207e25484fc8467091c49d40ad91861c2433e86630159046e0b087ed111502b608d809f815a098c04f411b8466046c18c81290639074e21888088287050c0e94803858a0a021d0c46b136109360b5824d0375088e3a586a50741054e11181528fff145c4e847f984720c7227dc2df09f504a612289588237046c09485fa815b2b7405647f785922672056c0ad04e91fd62f485b48fe3048424247d38472256a0bec78304f905b60b6817d000d0a0e135828313da0a0229ec4af0a791ebe05c80068eef0b543e3473b842a06d239ac02b09811bfe25784d68a23144426046f988521f9a37ac2bd0e590156285805503e91ade2c6847b0bb91ace505800703420a4a356c3530d03061c260463d874e0db2318cb010e3d182e0bd87f08bef25544ed45d3898214642888385088220b229ec1a109a9) (q (ReplayFast.packedGroup 6 0x276c3c6873c854f0c2433a874b054e00ac0528125001a16243948723043e244c31b895a86131e5c39142a780560294092800d04d70b2410fc7290e461f4c39241ab8e4609ac494885880570034133802b0e460a5c148871f024a06ac0278725048216ec1e68311063619cc3cf82a7033a087c36742a7852e099c39e89430e5a0b14141429185ba0a0a0d5c2ef054e1cb2015c247001a16ec015854d0ada1cf418481ab0e720f3c51d87330cea0d7435289470e3e0b7426c84b908960d520d5c309005615b439e85bb0a9e091c0068595079a0a44396838908ae06ac08b87490636082c0d186730cee19943138645071e1c9440d8b25039a00fc187886e871f1d240d182dd04ce05c41438929095e07540ab4389805616ec006856d0e7a0c24148872d0e3e2044399835d07ee20c41aac7950bed0a46133824705210c26015856d0e7a16ec133800d079a0c4417482ef15721cb42c4838f0bd2101c484402b86aa003c123800d0b2a0f3401583090e5a15f41c4871f05ba115c0d581170e920c6c0d186730cee1e7c31386450b8e1714234851f0a961ccc4378931013226ba2a5c35d07ee2482256c03f0a950e261aa802b06121cb42be800f1106204433987330f3e0fdc2e385c508d2147c26c8922861f2a3c31f8388861300ac1aa800f04ce091c00685bb05231624162838f061e0c242c480e5024a0c6c33b862713f61ccc1ae83f710622ac42e485b708a60e1425684f9052117262c4881d09e60e1428d8a150dfe078a015c2470e7a00ac49d872c80571cf4007800d0b120b14015830f8e3e115c2db895508ea086a015c2c50b12149c13380e5061e16dc2298443070a03843ca86c1000e0d34015828686ab0bbc396835505d2003c1c7800c8a9703341c486410f890e3e1628267079a129c0618795105e0a1c1e580bd12aa1cd21aac2ef0e5a0ba40078267001a0b1456180d1001a1624123873d0a4e030c38f8125061e02942db8419071d0c3e12384ff0a861bc433e87968187162422b8aeb15fa1f241c2400d801a004c394800d0ada16ec18882670e7a030c391819d052e0a4c0b68355061e08ac3cd4355852e067456c84db0111030e006856d0e7a1cfc2a5854f079a091c3b3871f01861cb41778233062e1c94339867505b219943b282a310362b442cd80d1038e13fc20c84a7030a17244ed84c1112e0d52061c00d0a961cfc3b3829f018608cc1d0c3a10e49030e006854b0e7e1d9c123856d0026215c0618509108918661e1861887af136c1eb46df85960b2438c422582de0892276c50309d91a1e0b987fe854b160c15241a58a9a0692237c2c708dd08961378224880f162420342a7858a07c2039c56d054d002e039800a8c171b8c34344ed8afe13b207fc2df01fd172e16f88d08b930b6458b443d8956218a1ebc4a70c150e6e3a182410ce619d43cf874b04ee15543de89370b91098e4e083d6814302840e8c26304ed0036006873e821f04941cd400d801a10f40e8873d0ae2043c0ce879b0a3e1714387833d1649172639e851f1181003617982f1087a043c007847f001a1cf429d882309b6129c2e4453b8e121c0c33e86630d4e249c421853b002e172a29dc2610dbd10f621e876d0466043c39487250e3e05dc16c87b888df1b8c57582af03ae0774003874908de0e1221ec43d021d11be0318802887b0bbc2b887290e5a09a414b843d0e3e0b0c141443d824a1bcc384867d063a090450987248467090442481c2821f043c39f41958aa610f2087c1950a761c8c2b8800f08fe270c3d286730cea148c3cf876511aa19ac4ef84210cfe08cc35c810f08dd14ee43e87228467091c2b8831d0cea1d94539866b13be1fbc21080b101421a6456e87c0832b1cfc39182330ae21d9c123800f08fe1ca439e871f094e030c18b86730cea19dc33c879f0eca1a3434785c503861c940c282d90f6e208c49484ff0a76276c26087330672068442a40c38ae21d9c12382ef05e20bcc42b81c30e1219f44f1831d12b2190438186a70e12192c28489f9036a030c4e7819484671cfc39185270ae21d9c58e823310af1ca4392872d07430e8445e41d18ae2074449b870b8e1624420e8c0ab0ae2149c49b87170e1e19f43b28809062e074418c4079823a01e236fc6df14fa1f1458f41938c82064a1b1c52706c51e1e3c38910902327ec42b897a86d31a441b4480788ae201a3eec625019503e609280f88f8b04744ea43b793861f144214389939e272a0dac7090e061c1432586a70d1e06d42a480c381860e241db47c18e961d9413a8a7313791bee01f81b48b3b24bc5748384875b04b44f180390fb907464ef8421046e04740e8400d8ae20bc4179800d049625642ff86c305661bec41186fd0f3e0dee237896883a31bec12586170f82090453a867f0dfa1c2425086230cc607441308926856702ac210881111ed003617982f10156149c2b8800d06f610cc28388090b3a1c3c1d682b312d1003617982f1128a02ac440812d063a19d433b88790c4e0034062488185e60bc44a285270ae225644088a790a02281a408c0ab0842166c38487030cc61a9c4938811002e1b7a3f7c31d0fde19d40b2894890fb091c17882f312a10ede01c83b6867b232c21980ab14220cf443cc76514e625223b6c1250ed91d9e3cb87670de5200e22a81088f1b091c3c6421f84ce) (ReplayFast.packedGroup 6 0x1c9438f812502361c8c11c831d043719e434785090f2a20d43cc873c8387070c39f411b868e137c0bf84bf023628220e5c00307f20ba4177872d058223b457081cb11fe15842c983e106820e120e5c7af1179046e25587ae821f278c3da40ed9186028c47a403594e61e5c542867507a21a62001c73301da1ca400980030e5a0bbc2be825f03961ce409889c70ce619d433b867b0cca1e7c3a586270d960a8c40d875d0b8a171c55b811b09d6084c23583a9091600d40a38758806b17cc2fa842f0d31000e01a80ed000612e408785890b760c443fa844712aa17f2087c589078e113c1f987ad0b6e29744aa8475043602ea015c10f0e3d000e076872900261ccc01a831104d61cb4177857d04be00ac39c8131138e19cc33b86650f3e189c151881b0eba17142e38ab709d6084c235811b054e1c9400182df028e04dc38f42a783d2073417080e50be5046e04d80c8805712e41e3803501da113c1f987ad14ba00ac2078724805700d425c844f07e600ac3d6809904d61cb417783c701da1ca4120811b12761c8c140c3950e7909ae140873904d603b4394803505961c7c051812505921c942c484b9078e004c399826d072a1e7439e849f06d609041b14281806a0b2c25c83c701da113c1f980db0f5909ae0768729006a0b2c38f80a3024a09aa112c7870e5903b611281f1044a072c39c81310e6600d42dd83110e4612e4153872d05de03b444186770502189c39289e510dd03b61e685950e3e122407642a7878e162413487f501862872112c73303961ce4098803515720b6c16e87250e3e26dc33b8627050208943914281826200fc1aa4225852e137436741cb806a000439b8abb089e0fcc4fb802b095614aa076c0b7109d014656f860a805715842c28587005500d639f8051006a072c39482810e4a05ec00087371576089438f82a70e5a003c12f89c70e720fcc07687b1033209bc255809902ae09dc0e382a90cb10a9e39f803505021c940008737044a1c7c13686e30a9e2b7c39c89c7000e19d41a98765161a231a140c73f006a08ca112c73f03961ca401a838910ea1cb42ce873883971cfc01a80510b760c440bf829704ce0a04142822512521c7c3b687af0e6d00d6028873f0e660ba4177872d04da000439b8abb0a9e1ce409883cf0e520a9c38f80350e4a1b8c1eb8adf0cb900d609882f3006a0bc438488230cd60e4420e81cb11750bc60988a3c806b0bc41798035007625642ff84030e12198c54b8a7e8807208c335841d02510f3e0bf8297080e1c82184c26d02fe0a5c45742ab82ce057c15540518e7e1c8c028872d05de12e41e7872508061c7c1848729001e270a201c2ef0e6600fc44186750cee1d943138125078e1cfc43a866b0e72106420143cf89721cfc028872d0e661c8c1e789b3001e1ca438f80b70cea1d941e382ef007e19ac20c83e307e6253439c43cf8e7e014439687231366003c39486770c4e07a4399803f0622039409282e30f2a2a2c3db430984ce2a82028c7230e7e15c4136805109720c2439480130a9e1ce44e386730cea1e7c3a587650b8a0c3c1e78822861309b418484e50e3d0c260928733007e1d5a094c50d0a0a1a7a028c26d0e661c8c01f873f097217dc394831b0e1219ac20c80510e7204c418488bb061e04a22fbc2e90e6600fc29187250472167439c85c9826222ea2cec26d0a9f0f1c0288ae101871644376405187e60f1c52480c300a1148e45e82c1017223b4003843d154a23fa272c2c30f2a1e0225cc0010e6d12be21083c311dd10d614b80b70d9d101e05c828488070fcc54583e286e71b8c1b983d7858e09b4475859c87a31d2c18743cf89ca2a0a007c389001d0ede2c9856a8737164c4be438f894213221c4c125014625aa007c25f05de004c2b886730cea19943cf874b0eca0a8c46a876f10461f9c08984030136003a028c051078e20c4376812e86ab08e445d431b8cfa198c4f18959061f29fc56e809b1225042e17482ef02161cb2184c131007e0f42155c2f305e229f2153c0a314d2230a106c0a31135042e106810a826f0494051896082171b8c076c45113ed036e52e80ba81b316243fb40c381b20d7a060c25f0e5901462b085910b2600ae4be83e080472a24411400f872218ca006c189050900060118013001e00343968911131a15f4485825f0cb2049408e86650f3e206c15189950b8a171c20180790a460002011c02b0e51003e085800d80560c3c0618051005600341e6800f0e521c7c05580db00460e6c392402388ae0b2c2c486af004604dc0308255020a042415580c100521c3206dc00d001e014438f8457059600ac39480ab01861624391811b133a1c92061c02b061e0ba4028800d001e1c7c165826d0185008e165826d15d6162435786e308de23b412a8007123a008a028c2a7014a00ac0068729061219cc33a879f0e9609dc2aa8051073624dc39283d70e7901460158729014a0c2433a874b04ee097431a8125001a162414f82e900a21c9416482b101a203bc20c899c80a30bcc05080a5024a2504317895900a203b4078842301b50c26092830906310c3e00987288613049418e802b0e520494006858904da0ba4120872505920ac406882af038e10d4312810e854f0a9c18486750cee1d2c313802b014a049400687290e46087c1db827713f605642aa87330a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x19b4068831d0d0a1a5c33d835908e208cc0c9419788f2015c39983f7035a01f439e81a70a3e043c006859505d20c441c2853507fa20c4105806d0452089c110835703260bb4396826d055e1b9406e840d027a0b9c24a836f06e2065c0df80068327004c00081b50e9e1b5c49389110ab2098417d84cf032619a20dac6770e06093a03ec2e906fe0e041dc8535041601b4113807d05da1cb413682af0dca038407d80f3092901f61c3837f021e02ac0da871f01c20494372807d0e5a092c4b341b5870e02ac0008455092a045c03e824b063a259c33a872d05f61d2c357866912821c9203ec0ab000217ec41f85771222259c159874f00b31c0c53a405788f2043c055833d119601f433a8625083210dc38f823f00ae03b4297838507961bbc396857705d614ec02c40ed919610dc38f833d0dd2147c174873d01da082c10782eb0a6a150c39688eb0a121c92076c0ab067a189411f88cb0866108403e8013000206d441f80ed0f69015e08788cb086e1c7c20c847900ae14cc3a4806f077a12541f681bc80af0e04055823f1196108400085350e7a082c0da8056847f0434064405787020dfc0098057107e03b62b984a101d906d64658433084202ac2ad89270e9e0324381811d06f1043e006872881671ca453d873880f3232c21980ab00f101f64658433015604b41258079942e0c7443c867480b329cc05588cb095e10cc11f4057870a0e1c3da400d80021d0402b872d00b2003439c89870e4501d657b8724801b11fc02c80570e5a0bb417580750b1616342b7856305d20e1439183870ece043c03e807905161cf40d086b30fe2003203ec0570e5a0bac176807500b21c8c2c6858b070a0e1c059856f0ece1c7c22a824708f211fc2b1810f0b321c24382867d0c121a3c18e811700f201f428f85cf0762151203ec73d048e152c256873280f30bac12385990e1219f418e87c50c8201e417681b500fa063c5478262821f1d9c38f85090e4a0b6415b40b38c8619143b28677039629cc087405985d201d42b18297159a21940d380570e5a0bac2c5858d0b2a0c440378721070a01c40c1828300120e1c142809901661fc4171812513d610dc0f480590e1101f6384864b0a020c3445281b50a4226d403e424f94e6081411fc7b514ea278203ac07501e300043a0407580ae1cb417682eb05d21cb42bb8001049e1c7c09280a513d610dc38487070cfa18e436580f101de013406b82890e7208fc245847300ea1bda144c26708fe0a2415487970e4605dc44a8297159a01bc29a825509de13e4101424f8e5a15dc2ca8311049e1ce409884290f5211a42f585d8849f1cb42bb824f05550ade2838501111e0264131c3ad095e1ed2127c2d908fe0394133824f048e0adc27f85070a02223c04c87f1095615ac1e083ad0f6a10840e587070ee2061413142b78b321e9c13242ab8aee0a26392847f0552147c28482410619099649e82a8849f1c8c0c18297051202cc390421788220382033c82501c1015e03381250742019c189812d023a0494000829f00ae20fa108c58f0e81015e10882170a1228140e58a95040a1a7c30980110ca21ba42a1401183e607bc008805681f31a842eb406989f22852033c0f9049e099418e86750eca072c54a80690a1216642b78001063a19d4328826905d20a9c15781c703e607bc008829f0d3e184c337806700ad0aa64788738854f0b0c38f406988661434373406780d2019c17d42658482093e1d080f981f2154c507423f8fca1b1c54842338aea108430c421b875a20fa102c4331631072e2ba857a826f09940e6881a804f0e74013411b8c1e12f2076c25f146e1dba061c16704f9003e43f85f4800712e400780030b760c4412780ed0e4a046c0618459100a17a43e3411b8972003c001834701da1c9408d872905be0b2438f872d05de04dc0ac834f069a287208dc51705b606141a68a1d101d03b6001800f0972093c39c8131079a16540f480ed0e52030c2238a1d09122554051882b043d03b600784b9079a099c0618459143a201455d86ec8187000c1a784b8815b073c2968620810b091c120841a806b02943008318801f1cfc01a8739026212e4001811b0e52021418c8875001e1c7c056872c810b12e400182ef0e5a021438f80ad84da0f3455d834f040a030c567408585de1cb413682e902361ca401a84b900060d1c39f873902620f34056843101da028c461872302b220243848abb09be19d43318639069e130c3f1823f01de030c1cf855f0e4a034404281fb056d070e26f8acb15560d1c1ed87e307ce12ac56f411b8972000c1a3873f006a1ce41e681c30236271c33a876515760d3c1f28419017216843ca800709fe274208dc0030972070c08d87230e7e00d439c82e905de1cb429187250472086c4ab41c389720fd40014035806a072c3944035800612e4085834707f200d439289830ba500d601a82330e7d00d600184b902160d1c1fc81c3006a1c94391817b0ba5072e39f800309720fe42b8811b03961c8c3c6826b8e7a1e5441a410b87f215942548ae10e8900d625c800307f2070c392810b0e3e1cfc18d8709104619ac1c88034838712e4001834707f2070c384867d0cc60c6c39184df047e1c7c22888b50e8a2b7c2b287d8847f0494051831d04fa08fc15541cb85de1cb4136873f000612e41fc81cb09ca) (ReplayFast.packedGroup 6 0x5a2064c0010e6e07c4133829702ee0b64142871f013202e4092800703322194174824d0062269c062408f95c60cfa028c4510dc60142042c55f0b1a162c57b897d0981003e26f810b0fc5002e007871f024a1c9439180850016177c39c836b0cee189c047872901460322047c0010e6e160c1e38267052e15ac0bf84ab011d002e0078723010a000439b871f024a1c94005872901fa028c39c860106d5002e392800f0e46000439b808500161ce413382970e3e03fc04c860281ff0dac33b86270431002e1338723052e2b342c184790ea6002c4a785be810b000439b83c70e3e049439283110e7e021412085090bd60c741f986750e961d942d0841901fe1ca40518a9c81ff07c414b89f705c60c2c43240f18fce033e3b9876e811f1ebc14240858e7e000439b871f024a1c9418882410a120c7433a87650b421064218873907e611e42498497011e04f202bc39f0a3900d61d78241143e0daa007c7230e4a003c000873708ba165407280350e720dac33d86cb00ae13fc281850b010a1ccc0e184df0f7d02160988001149e221c1ff85f90d6a10fa02bc73900021cdc1b586790d1e090422e834f08ce1cca01ac5830081003e39187250e7e00d439480010e6e003c02b855f0ac215bc2c7858d0b161cb44be83e701322b7c3b7816f0e9e13043818784801f000439b87230e7e00d43948451001e1ce202bc7230e4a1cfc01a8729001e015a03bc6990aea2a0a007c50904820dac42286750aaa15d43a5876504ee029c007405780021cdc39c8041878e0fcc23c8367072a0d7c3c44035800210d439b400f952a16642d08555085a1a6413b809b001d00ce08380830205000600080f0805706fc18c400b8e4606740d681c080030004092800b00690006005810f006600042ef89050e71000601980ab0002043c438800b079a021407f871d1296271c02b86750cee19ec185874b0c4e1b2c2ec802b0142210c06784690dbe059c0af8077149e1fb402040ff810a00cc000810f10e203fc165830b021903fe07f89110cc2217430640ff8e5604c402b40858e3e00cc0558001021e134422b880705be1fac396891104be1964330874f0cca1dc433b800110e2002c3928241062a045c22b847f0b2a203423c88db0b7e126427783bd070a02143d0812c810b15fc2c0819480af002c50c872c80671ca438f810f00ae0004438800b0e7204c404283190cea19dc33c86510d4a189c347826705ba00cc39281851052267407f892880670b740cb80330292106458087950f6e0d3404c887282930b7413387390b6e22e44aa83fd02921cf425387ba829315242a185210d2a07d40ac84dd0f6d015e000810f0bbe015c38f410f8e7e043c394871f0156052433a874b0eca210c48882050e5a21e40048167105a1c920a4c00b06320c5c3a1811d046e1c940c987c50e9e29fc0508927122205242fa872d001220b2087c10f0e7e002c38f82c30e5a15dc16c872504821424425410f8e7e052c133800b0e7204c43b483190aee19d433d872d021e1b2c36c809915260a1c2348171029e1a8446c414b8e3e065c133800b08fe091c18b86750cf21d94347814b0e5a15dc2cc85090e4a223c04c89290016091c18b86750eca15dc2cc84ff0a121c940c284ab09820ce410281cb0cee189c35286730cca15dc00583d50192156c1e2811d0c65052e139829f0b1e0c2c0a58264832f1c8c14b81aa8297142442b412d87962b4a087c73f0fca1ce2005c00100161d02059c453001b146c3f5400b8002003443882e9101a02cc087800b0002003443880ab05d204b4312874b0d4a088c0508843124e24444c08427085609742ad82610e5a1c7c43382cb15d6005c3aa84e315fa0e12096c12d0015043e1748001001a21c440687388077293c01d810e825b02ac064402b805616d2087c6f708e504362eb85b50fae205c2d984ef070903ee27c82270a69015e16e89be8017003402b872905d20bb4175800a813b0f0c1e9402b901a205c3eb846080170004438880d010a1ce44ab86770c4e00ac0008871101a1ce404289570cee189c07d8723026200cc33d86cb120619d4328826701ca0b7406488bb132e026404e800b0bf60a1c41485f502b21c940e681ec81f7099c14b8291005503b60ad818f029501f602e820280af1ca4396805700fa02ce098873880fb003439c808512ae19dc3138269058a032404c80798f2a0a1a006c00d0e7d015e006805705d2202c2ef873e80bf10ac07740578b06163c397400d81e2015c00680b280af043c02b858f0e5a0bac17681bc80af0ba423f810f0552015c391824700fa14bc299805f067a00fc03c86430e75017e2628733164a0fdc26c835d034201bc418805f000d01e61238079023a04b203ec311001a0a743918479021e02ac17480ed0e660fdc03e80fb070614c427c820f025a0bb4086872d043e1b9447580e0825b02ac00081bd043503ee17483850a6a0ff410582290526097413689270e5a1d3c17681b480af0ba423f82a90a3e11e40d380570e660fdc0d6873d032e0e0c29884f9041e04b4176872d04da0abc37280fb01c1083e08780ab05d2083c175872d04da0abc37280fb0e3e049421b831d037f202433a40fb81e603ec326806e825b043c09681bd92221d3c0c9c703039606d2096c10f08fe0004396883f05f61b94096824b0cd2)) (q (ReplayFast.packedGroup 6 0x19a007c30b001d052614c8148874b0b9c27443a18ada1d021cec47f0bcd0e6e23f83fa827f11fc09f439588fe11921c8c47f08c10e3e23f85ea871311fc23e437989361ce21b9c4990e710dc624b873886df127439c413b82761ce21b4c4750e710d9e222873886c7110c39c435f88821ce21aec4910e710d5e1f9873886ab0fdc39c4341877e1ce219fc48d0e710cf623b8738863711e439c4319889a1ce218ac4550e710c4e229873885f70ee439c42f388a21ce2178c4570e710bbe247873885cf113c39c42e18bc61ce209cc1390e710b7e2f2873885bb0fe439c42cb8a2a08d2105c21f04150b16323810a8587097412f856b0b261cb2160c60910ed02ee00280ba837f1d940df40b192262b74058888a856f0d5c1b442b384a60b343b14177859a05dc14e42ab82f60802154c26714590a7e133829505090a7614d87cc852f137c42d4245848a06f2148c02d15a90a2e09b80d285130cb42d6833482df14540b789d0821708f408542158a520852132c16104c72c2401f865f0c0a24b210ec331043a023212ac1d90dc62ac2127c5550ab6229a07dc4c501f504b6096873c849b13144a7401f803e1cf2125c6b30e7908fe29e873c82a713140a94237922e1cf211ac3a50e7908ce4ed873c845f245439e4227906a1cf2110c84d0e79068e0d1873c8343068439e421f86ba1cf210dc52f0e7906760ce873c8433136c39e421389b21cf2107c4c50a69083626b873c8417135439e41ff898a14e20fac4a70e7907c6262835e83db131427041df84d20ae43664185830a12a428841bf950a29cc58a874b037d07462bb8b12838710dc11141c182c228fa0dfc09f0d3106f617e826d055d06d61da82490a9106be3d98886835b0b7c3c741ab82de1f820cbc2d5133906560b087fa832715d425741718a12228a0b5c4ab04de15aa0b1c03f0419053e11e869a829b10ac44f414b8b2a16920a4c8dd066d051e3e48353028320e41c2413d95ee2742097c3471451026e04d81d0825b129c434411d82b6058c3aa41118afa073c591410f8862036a069c57d0546206c06980d50eb5043629481910999042e0b081ae81ff10dc2cb8707014a1dc41ec40a9815222ca07ec43b108503e62c8839a81eb0ebc4fc40ef849208d43da40db8a12168206cc6a50eca246a064c2f70546044c2e340b385a2224a04ac521071d024e095831c811f077c157408585ea0a8410985c480fb23d44114059805202ea027c3c70db901060a68151052500ee1338295052500ae04a855c801f163c07c86e4801b159c41980068017002c391800d001e010439480010b06165401580a30e3e122416f899c80571ca40008737009e1cb42ef873912c61ca40008737009e1cb42ef8739026216ec17582ed005600ec20c8a1d09c6259c3b7824b0cc217fc30386cb0d8603bc06b840080a305ec1a6403b8bbe000439c81310e521cdc027872d00560bb417583c70b7601441f183f500761cca028c0010e7204c43948737009e1cb401582ed05d616ec07280010e6e0f1c394803b0e660fd406d403b84be04c43b7865b0cc21b2c443841f007500ae17682eb05d21cdc1e385830b2a16ec38f848905be16dc2898af907fa00ac35b89670ede08bc12586610bfe1b2c361847300a20f8c1fa882680a32b7c07a826f02d6233c0ff81d50a69013e164830b11da287406c4041801e1c8c027800a805711ec338400f801a0c442f5802b0e7e002c39180c90e52000439b800f022e049408e871f08a20144396804101f9003e015873f00161c8c064872900021cdc0f4809306321cb433a858f04da0c2c3a5800f0132028c237871e801f09b4391827d02b2003a015c00b0e460004015812502620162020c09907e61c0402040598e721c7c39b817b010a0102015c73f00161c8c00680c90e520c44015858f0b1a162c39682ed0bd60e14000873715c203fc04c83f30d7d00ae00683110bd6002c391873f01921ca401580a300b201f439640598ede0bb407889670e9e10e4212805880fb000439b826d02f6003e007854e8057000438f80410e6d003600087370e46002c2dd802b0b06013c27d808f0e521c7c16480a30e5a02cc39c896300161c8c01580010e6e0ba42c185d90bae0f1c23d800d0a2613e429884f500de15ac12a8a0b02f201f2006ca1d001a0e12059c583011e0b242dd84fb01661d4c289838508ee037c338402b80021cdc086802a81fb097c2bb876f01e219643a786650cee1c0c151831716361662015c00b0e46042c39f80c90e5207a4049872d0b1e0c2c2ec830b00021cdc07e84790e3e1ce405184310055042e00087370216043608b812502621c7c39c845107e62462085c73f01921ca4000873702161c7c051810d0b1e16342c5872d05da03c420c80fe821b0ba42dd85d9101611a439c8431101203c433a86c716420c7424382370a7e20fc2d081110e1218e43e7410b80021cdc1e3873f01921ca4085858f0b1a162c396838505da116c07f8099107903fe07f812f0e71042e0008737078e0ba406487290622175c2ec880b08f61ce407e872d05da03fc04c810b09f213bc298806f00c209540bd820282170e1422d8065021601b41ca8534821705044b840ff8ede03c44b3874f085a107402c40fd87d60dca049c25f0aee0c6433986750cca1d2c15082a30ede1d640a38093014e) (q (ReplayFast.packedGroup 6 0x138c3aa408b95ee0b4c23188e080530a640c581f1141609bc1488569051200a41cd814907e20e242f0835b009204fa014c08d06ba0cfc1b183130b5e0fc41c287db03e10086002872301120a6410c801f00421cfc019808b018609bc505829100520a2422e813f05cd030e14c8292811700cc14c829300930a645058aad0091020609d82df066900ce39482fd0e5a0c143a0857d11be0ba439f80bd0e2e198c33380330e4a097c15180d10102283438f408185aa117409a8ac880670bf4396825f060a1d042be88df00e20ba439f83cd05320a8c068808b0e3e122416b8135020a00cc04081ab15bd022e12f80a301860a2a035c2e701160a72010c0050e521c8c04482990432007c0bb872500420ba446f830505fa1cb412f80fb00d604ec0a18203053b0d5c1b7420381161f0a0a1c3050e8215c417e872d05d20c8405e87170e1e199c3b282a10b32071c27f82aa80d71c942ca829900d610c4176406b8e4a2b1c038806a81f70bf418282990e4a237c563807105d21064035c72d04be1d042b880130fce1bf4332879f01920a8404285c509d601ac3278143000d00860bb87250e520a643e5872d0aee0a4c2b18569141605e40dd8031003a008400d804700520f94399829d07d60aa43a085dd0a3e03ec10183af098d0aa62ca82990b760aa4176c71f05a60e7419842a9814609ea14ec2ef06ba0cd2142c80103a105de0f4859505320f1c3e58aad0e5a06ec284874d0dfa1e7c05e8721052600741a980490ace01bc26083e700ae13cc277822c817b0ba418289430e8100160c1808904ce1c8c14c821903760014142819d12521c52002c0890e46001414c82670f9600ec1818177053a0b3c48081e5050a0a6c1e380bc853712c41c5856a84f7049c4b242198e462374044419d8f5e0aa200fc01f011309ec398402994161ac4014885e803f1c8c14c819d003e086446f8aad01110a5e14d841684f7000c00587408317159c0c58a0a84c70cf41b18372805f0d4c0c0802e842f163c185826d055e0ac410b81e781f6079a11ac5170d59079e2ee88d90b16079a0dbc43701b1034e1ab83c701a5014e2c48052832b2b742fd418b83020a5a046c29905be035c046417d8bf21af200bc8df11c601ba00ac017002a09f20b7c2e70b61052e17f82ae82930d8c1cd88e0825b0c4c2d840d791be04ec0a440d581aa035c3aa410785da288a069c31b07e102ee09d806e815f15dc3ba402b86fa1d54252802a810f021c0374053874a16d2020c3c906be1d1201ec0a304c900de133856a804b12ec25e833902b205f41ec401990e20d0440280af00a602ec01b886d0032056401e812d004a010405180ab0e35010639b871f0856049c45488f8804b05642c3858915ae052c08b80250e5a097c44c402595ae0c8c195845f034e026402080d301c6062c0128106826f02ac39b412d806e1ca2069c45f10f502be05d80370e520b5c38f8737015e0b5439285850b0e014c1c2886d01a608d4132873281a702ec01b87290b121cb412f801902b20b5c38f8737015e09ec32f86050cb2199416a872500a6069c2d488710ac6165406983251321034e12f823d02161a6c0db818d031e00e414982e901a5014e00c8aad0e4500f616f83ac806f1e5400cc12d0b0e157c4aa8805098212f41a181ed10e2006417488050abe161c4aa84c106861ccc1a88399025a1c8c001873101761cdc0b7803705be2b5c2dc871f05aa02bc1328724806f20141cc83390e46000c39887370b121cb412f803715ae16e438f82d5015e10ac392819507b100de391858904c6092a00cc8050abe161c4aa84c106861ccc25e839906720e1c0b780bb025a1c8c43880030e621cdc2c4872d0ade00642dc81ed05be02ac0098037110a097c4c083d9085600f4344868d0cca1e7c37580c9132a18cc428403d84be004c01e878b0e2d00de35186a90f3e18ec01e401980061cc412f82d705aa1c7c39280af02c209ec32c865f0cca0a8c150813701ae03540e7875500a600dc00c412d82de162439680bb10e2161c2af835912aa2014260886b025a0e1c19c839307320d441b28ad70b721c7c16a87250e6e02bc2938733002615bc14c8375077a1c3c1df85cd08d20dcc18f8720877f0ba439043bd84be1d2c352827b110a219c0b3815f0aae0f0c3aa81cf0a0618721bac0af075e10ac469814c86cb07c42c185870ac20b7c1cd838907e10d66438834180061cc2131c32b029505be43880030e5202cc398403d932a1d741d7836506da00f43f440bb8b0e16142af897d04c616142c3897d068226240b788710e52000c05d87308683161c2c2856100520e1422c83e684c7169c26040bb84c602ec1a042638b0a161c4be855f06b21c7c2c2858712fa158450e83e702de0d0404c81590e462b7c34382630e4905be2c2858712fa158450e83e70abe201428a816f13da13021acc955098102ee072827301760d6439140bb8b0a161c4be85610abe0b9c16f83e7070a02ec28a84c10b7200a416a818a86b316142c3897d0abe049c43684c102b2058a1a0c7330b0a28741a7433786820dd2198ca5111420cda14dc413082a15aa04ac4730d761ae4342867f06b20252128c29b05a21784046c32f0662094404643b9868204ec1bc43b1842607d440943ad862616e21d4c2e70b6902162be8084819315f406440678616) (ReplayFast.packedGroup 6 0xd5c524401b868e0f1c1a783e508320264078400f8ae6148418640058e46003c0b680890e4600140cd801b001e099c0cc801f00421cb444880b30e7e099c14c801700e21d042b8819d0e6e0e8416682cf0e4a1c7c052843713d61bf438487050cca1e7c31c8119145e1ccc56289f10326156c2ab833b010a17fc3da81290159008600782670e46022414c82b90505006e00782670e4600140cc819b01120a6410c801f0b760c14128801b0e7e00c401787210306010c0ce873700521744010872d05722b0403381de8043008437c4029860a094414c801b0b760acc19782b903c200a2018c7230ed60012017c089001e007c391830504a2086414c80050336006c2dd819903ce1c84486818300531cfc0ce873704ce0a6401086f90e5a0ae41848846804310a437e87090e061c1c3b086390d4e1b2c01080990fe222b404e812714da1ff42a6805f0e8e044c04a40218e061a9c384863911621c7c0528127131d003e39180050112086400f80290e6e003c006401b85c2006a007c19b00de0a6418287210336003c241832d0e7e045c3bc80bb0e3e085c218872d0fce1c1c365888713ae1cca007c299060a1c8400782d505a60aec02e873f0e3e1cb42bb802111e60cd4234831b022e2aba010c2e1064e231409384310da21c1c1d38938801f0a641828721008606640cd800f0bc20b8401782e5004209b42c788d903ce015a017c04315be016c01740218e4a1cfc284871f14be1ccc1f783eb06ed003e14c83050e4223cc19a847b0ef2038400782e50b061f7c0c0835312aa083c27a84c0803702ec19a400d8e46007c10c8089000a00a439b81990336063414c801b0e7e003416a8033065a1c8439180050112007c10c80290e6e00842b38234804305e414c801701060072006c18d03360664014801b0e7e07fc3a0873705320084019800d05ae2afa006c0290e6e0664018800d0aca0f240038aad12aa1e8a018c26d0b120afc122400d80521cdc0cc819b0532078400c8031065a01ac023800c80d7006403985b68063006401487370332066c14c8031064e01ac00685b100e7207c50e400d803200342b584b5010e0712035c01903721c841a9834d143a16c4023c4b3051d00c638f80290e6e149c3948013031a0a6419a85ab006206e439083530982127c26582c10db500c655684c306a61c82010c19b05320b7c173803101760a3446f806b003216c44aa83c90ad612cc25a81c480371d0414c859500420bf4560871f008e0aec392801b0ae214242cc86fd0e6e0d840f88a5f15760d5c3168072808f0cb4197839d0175008639480130e5a097c010871f0146033c3a085710b3207444618a73162a2a1427f87250cfe1ae43a085710a4e1cdc02386db0dae199c38880c906f5011e265849f0d5a001a010c7410ae20a643bc802103e2011c37e859903a213fc392817b0efd011e3a085950e6e1e7c03980bd08d20cd455d839d06ae0fc2014c72903360634014873f008e1d0402480bb010202ac0c9808b0e3e0b4c39286f50a1215c429380ab050a074417a82f70d3a1bf4381870502ce057c3cf86a70d1e25a40468433017e1ed41218542817f1284088408d925622dc4d1408b8ae2149c0558013036e2b1436a85570995020614c832d01ae0ba417e872d04be0a140a1872480931cfc53d8728808f00a439f87290156066c02482e108522acc02381591031011e014873f03361ca4055804905c210a418283cd0532011c3bc8ac1065a1cb416985770e4a23bc28483c1145e1ccc0f8839b075e0fc42348a5a808f1ca4055842901b21b1c18283cd03360a6438f80bf024e1ff4536873308d2079c023872d04da163c46c8057944a0e0c107404788521f9c38487030c721a9c3908047131d0126182829909ee0cd423481170ef202ec38f842901b21b1c3be40298332066c14c80290e5a0bf42c482bf15820cb403781bd010601240f1817b0039012617e826d057e08c2014c3cd03360a6401483050bc2160c3ef803106b60934107838107060e443f540298e5206640cd818d05321d0401482e905ea0bdc024801b80361cca024c29900620f341b0839b0e820d840f883af0afa149c009806f00e217fc02483cb07e211a44b486c50a821c4c49f865709ce132a024c36103e20e241f883c10ac2097c0558375119a1c7c20c895505ae16da018c08100dd008614c801b93ae001a002c7230112007c00280210e6e006c06182e9060a0bf439680298e521d043858942803b0b54269401b800a008439481370e6e1c8c04482990432007c2b3825d0ac615a4136826f14160a4402488df00522ab40dd84c10062007400d805703d2022c4aa808d065a045c45f408d85ae16ac19a813f01be0da420b408b89fe1cb439f874d0e1218240638117065a0b9408080e306fe0e0c28e40578e460864044829904de282c148801f000a1ca40108737026e09b4396804911be00a42b38aad098213fc0dd801b003a00c400480130e4a145c39f857700ae235c2cf88a70e0e1bf42ab83c510ba1d840b480c700de051408b84cb065a147c0fd822c80af10a421b871f02720b4c084402988321cdc14c813703161ccc0f8826f14160a44004826d0e5a159c014873f0aee2ab40dd84c1006213fc46b859f114e1c2438183c3078a182435380c707b2045c19d8335065a022c392805702be)))) (q (q (ReplayFast.packedGroup 6 0x91609581ad066902160098085019229f2121c1f101a509060bc81ce8307060c03742078256073a100c0dd108107461e48206835302dc100417780c204120a6c0b5000d03be2b8852712d224dc08a80ef0299003e009827d04ee244c2ac869914e6003c29086fd03521b4a090c12102ee02ac06e82b4829b1bec007854703220ecc3da413b83a204ec0e740e581ca053211dc0e5072108d6072839481c303940704105820a1c7a081c1030e3d04f609e871e84630bc438f422f862a1c7a116c3670e3d0186030871e80c7018c38f40b5816a1c7a09ac1350e3d08ae22e871e843b0af438f421b859e1c7a032c0650e3d07fe22d871e83cb117c38f40dd81ba1c7a0f1c5bb071107662dd81fe83ab16ec29b41d18baa1d020e7c5d90e8107262eb8740838b176c3a041ad85c21d020d2c21b0e81060e183874082f30c043a0412b860a1d0207cc5e10e8103de2c6874081e7162c3a040df8aae069205fc56d017d02f62b680bc801f140400740d7813a03e2043c56d010d02c604e8182815709c40ea404f83ea035a018c363039d007e00c80de80171d2c0f1400180021cdc00187410016007c05585830472013c05880310a1e0e1419e867100660f244bf858307520b9c0b08733007e00f4498871f0c9203cc07b869104c607141f3404f8262000c3a0801f0156002c3fc86770c8a05840008737009e1174518834f0e65013e00187410016007c055871f014604aa00fc04f0e7e007c000873706a6000c3a0858b0706282c1e38344809f1cfc00f80030e82000439b835312fa0f242c68682803f000c3a0800b00021cdc0f2804f003e1c7a027c0030e82002c0278796828f0cf43a040ab80021cdc2c180ab088e000c3a0800b029206b40e8871f028e1cb2055c0ab02f21cb438f80030e82002c0a3c24712f102ae0a381c9070a000c0558740839311640ec4179835a07240bc4029852a00a401d41cf85be161c41b410780021cc2049c0010e6d0046120831705d6024c59081070f6a140c008413f88f61d02090c13f0e3d013e0df867480230c740908a4b133e013c3da8611039e0042055c30b032d007e179801e801b028c055800d0e3d0426084871e84331e5414f407d8a1201f202fc05f0edd085e330885d10ed05464d6871e80b3054456f827f00b10826225871e840f09b41db420588921c7a101c3191075020e1a580828403079c02041fd86361d020fdc6e10e3d07de05280a30e4d07360e681cf0ea902de05b871e81a7034c3a0412f878e04ba0f5c347006604320f4c2290075028632c86fd014105e60bc83848283050438f41e785e61c7a056c25f0aee02b20f2c24712ae19d43a58765061e29cc573807683c71d940504183833e060c48041cb847a1424233412b82561f4a02ac23d02c2015209cc1390e3d05be2848a5e82970664199414385be05ba07cc07313a205dc13880f90296050c0b140b192fe05ba050c0a10396081453980b10d3102ce3ca80b2821b027408641c5867218f205cc0b903ae159c0e241e18c4a21da0e9c0a303a5077e2fa811f0bf505ee258817b09f907763ca8149098106ae3ca81aa83b7221c364886e822f045c392400d83d20032035c06b0e49007600e872483b3232439241d78d5a1c920eac2550e4906b60d68724826704cc392405180a21c92034c1e900d107460fb87248393172c39241c5911e1c920e1c1eb0e4906ee4838724837323fc39241af887a1c920d5ca530e4906764c18724833718ac392419991421c920cbc8ed0e49062e31b8724830f1fcc392406180c21c920c2c1fd0e49060e0ea872483030774392417b83b61c920bcc5130e49018e031872482ef0764392417384a61c920b6c1e904b505a60f481e480cb019439241678a321c920b1c2010e49057e1048724829b07a417141498a2e1c920a3c2c90e4905160c387248287095c392414185a61c9209fc2c70e4904f616c8724807300e411d401784b2005a09dc22b041d04ce25888fa8253070c3ee411780321dda089c12702c504460eb872480f70ed42a3807b090d040616a8101058a1c92086c13d0e4903ee27f851701f6150a080c2d50ef61c9207dc23d0e49038e16d872481bf065c39240d989fe1e5426040d78312084c42d40d183ea00da067c3c9006d031e0c2872481870f1c14040bf8a4e0ebc1d587610f3e016c05e85c30aa215e44f384c8817b149c1d783b5075611b430f84a1126a2b6c08640ad8a12280204ec1730e4902564fe8758811f08f4103408d8262091c0d7408b894213b2044c42d13b9021e251818f153d020e34087248103049c05281c9029901ce15d872480d715a42b083cb055e23fc00381dd03d60e12033c2d50e49017e3a787030e9901761ab878880b711ac523404f824204cc30b400d801a1cda025c5850095003600682d70e610036398800d135a1ca2010c81512610036006802100321e3a010c45d0042013c0a387c900b625f400383c90b4605aa02dc45d0f920502010c45d10c1003639880210e4a026413982a500320ebc3c784ff001a058411e848104f90086010873080a70ecc2a4402181ca0b7c09c802100a616142c3838508ba16e41cb83a3121e0dca02bc59104e2023a023c431113d010e1a480b907c901061e3835707c500ce16e8040806325fc1c6402f803208ba014c21d065d008616f83a8803f) (ReplayFast.packedGroup 6 0xb410f823e80d700642d9886106c62552020c01904da0afc0204065801a0114030c72900b20242006c00d00570244394400d805e0014394800d042e0702006c0010e6e1ca40028137005e011411e8161003206cc0068733006a008432184ff065222a2006c0450366009400680f8804b00ac430400d8426000439b8729026e07d4030800d004901860228019083200342db402f808a1ca40178053012100be3948091008a0014000873700c200bc410873280c3000439b8729026e011400f8419029201ac03080c100c901ae00f863100021cdc20c80050e660ebc01f819d069a0ce4533406583ea084c11984bb02b20ce43c18278808b1ca40328045000a058439980010e6e04dc07e40658e52024400280450e6600fc00087370e5204dc03282fd0449019600280450e6600fc00087370e5204dc39f812900021cdc02287330e52001409b806b00c625bc3964063827205040fd819700ea0e141178065033201b4031406b8e5201ac39f40458e7e01f41b08b25043e0d540d181a1000e01bc1a58045066d01f6394806b800201a653d873680830bf40fa856b042606f411b822100d201aa017c2cb000207d40a48053003e020c0208a0b005d01e60e1838480db17b40af406780321454096405985be006411881f880a70b7c08b40038176000a020c409047500ae025863080230374082813505fe0442006c1f50155000e0d6817900e6052a000c3cd0006003400c80c3002209cc000873101f2033c02c81c901c9004600680410e51003600180110e7e0034002816103ea02b4033872c801b000c048812b03ea003407381ad00ea06940eb8385035e001a006c091000607d400684ff00ea0f240e880f70e5a15ac3a68a0b0e120d4c0a28663097e1dbc04c80a300d9003600281f50762075c3998a0b007e0ebc006856b0ade096401581af02b2044c044402381ee051a006c3c9000e06bc0d0809d02660e12001c023000a000c1a0805901661ccc394804d001a0992026c5950292007c074804d0832076a026c019045606cc2db404180320f1c068402380221cfc00283410ae201040b08053004613fc03e823d015a026405187d50e5a079c09c804d043a0422011c00507621ccc28480230069014e00281610ae2000c009805309fe208c37e87090e0a1e7c331864b0d1e214c13a809b04fa0984053810b1332186a029c005076203d43994041800a004439f81f50206010427f8075079200cc0e882c30e661cb43a686fd0e121c14332879f0cc61a3c3ac805302ca0574042404183ea075c04a800507621ccc01f81f503ae282c39f80110682040c00980d70e5a010405181bf0ede1894387874f0e0601e2020c1f509820ce40eb81e7008202643b780eb056e1982081c005002607d408184ff00ea0744396874d0dfa1c24382879f0cc61a3c4ca875d0eb2026c0da8194820700142b8834103ea0ec40eb8733007e00ac04ac09d000d02260a6808907ce222419c872d06da22743ac40898832102c0ff8095070a1644396402b87621ccc1d78005002607d4260833906da1a24349868b0cc61d9404480d70e5a097c3ac876f14e62a1c0b2815d005502d61a980b5118d03ae0fa80070162068409040e5803206cc1314059868e0ec41138955079220e402c802e819f03e408b40c58292075c0ee81490032038c2db800707be061a048c0010e6101b61e3814103ea03dc102879107ce2bbc25b8007033205540b1403582c228e2008c72900da1cfc1a0809104ce09ac0fa801102ea06840ab81c7019e1cc40028733048e142401f8035035204943cb86750cee19443b2862703e6168407580c4819f04cc0a3409183ea03dc0674011868209ac3d78731000a1ccc123803f01ca00440d48091024a1d7a072c26703ea1e5405b8103011b10c404640918352099c143809101c9040e081814701e60f1c376414792fa0e140b384c08157084c0bb406d8e52099c14a819b03ea0f1c0a381750342055c14d80ab0bde01b40b441478f5e0862091c7951125048609981d50419019e136806681cf06b407b820680f326543f3874d150a10e4280812301ce0332008c3af039605c43788431085a107433e865500221cb4153807881af07d40eb80d7000d040e07b814706be0f2414b407984d201e2048c1f504d2019e108879080c3019c2c481df02420bf4100806f032e001c0cc8061026a02441c240ab91be01bc0cf803a80c70424081806500c603741c280ab000d077e2c4818a8247048c4cd87b481d31cfc03382df01d102ae2c880aa80a7092402940e985ce03a20e7c8e103c60fc2088c06f02220ab20bbc23702ee082c11481d4827f03dc09f81ce80f724ac03d81df090909c60ff838484df03e439f42638b2a12242da413d834e001205bc0b7027a1e543db425b8e06043a0e4c7230e5200f439941a581e606940e4407f8572084403f42418422090212bc139035a0504095814a845b07f409c81ad06aa0ee41bc837103060bec1168257039d096607b825781e60e120edc1270146076a111c437119506160bc821d055d06062c88181037905de27884ef046d04861388120820b03740bb810505fe061415641e184460782103c147040d00a6168802884ab07140798229041d00a6095802880430ebc010425381e6073a128c1fd039d093613380010e51024602283bb0121)) (q (ReplayFast.packedGroup 6 0x40fe825504a100160058004800f001c00180090e7e09bc0144009800600b4004873304ce0a540b7819a801700040018267052a023c0cd40078006001c001802d00121ccc002803f00160a7c04c827a80171e54001400781661cfa001c001001a001c00487330e5207c4002803f0016028c01e80030e5a1dbc330885d0029002e00280090e66016412b873f006a08f40b085090c8619443a58aa903de214c3bd884304fa10640e3872d04ba1cdc04c88890309001e00487330e52003400280070e7e014c01e8058800f0004394800500121ccc0068037000e1cdc09b8223008a1cb43b780f10016064c3a784330c861ba4387870314e603ba003c0010a4e15c40048005002607c400381bf0e1e003a003c14100120664003401581a607dc065400f8f260172003c00103e20d5c1e381e70406297400381bb070a0da402e400d80121ccc394800f001a033c00d803d0009003600487330e52003c39f8005001a00040048733075e001400f81a703da0074396825f002a1c1c3308ae714e6026c13a8add00ed00560008af10e6e097c39983af003e069c0f6803f10ba1a441b6833900421c2438286630d1e005c13a801514ee05744cb8a7c80431d343f384ff083200e40a688c6803f074c3638046803b0504095821103f6065c0dc8079000d005e08f80cc801f0004293800f00121ccc394802100320f3409b801d06ea06cc0028017006a05842db89250c8500760048733075e0f340408001003e0524004863103ca12a408d81ed02e616f4028802700390086024800f8e6e003c00c80090e521ccc00281a7009a2aec0e4816b045600ba007c7370002002409e81ed0e521cfc39980051576003c46186291489003e00085270ae2002439983af001e131c00081f1007200bc0ff8205039e00841ee84ba807312ac04e84bc805f02d4003400f8a12280a004c009001e0b7c033802f05a200c40258384805f0004007802f00120b7c02c805300320d840fb872900d61cdc15f872d04be00140b0823d1612040432c86610cbe1d3c0c8818f0ec2181c30286530116053c01c805501be035401d81190832108c2d884ff0c2900ee30b80970be100be00482df00ce006401989530285003e00780b3001100460a480c50172274a007c0090022006c007873708561ca40fb81e0804b2984097401b81f206cc0124011801e1ca439b8137002210ac0f0401180021ca40028009003206cc293801102c208f400b85b7083222a436a86430d8e1ba4043810b029e151c0c880bf017a1a8c03d4017800a1ca44aa80fb03f61bc44c9872c8023000400480190292007c10481e50c6200840418a0b000e02c40ec817a801f00241a38019078e0d3c2e0812e80131cfc000800f002200240d6835503fa0ee40c18251038a03cc0f4820e8023003c0d58001011e0012007c00f0012004400b873703ee10dc00d87288007000c10880730315006e0d6835503fa09041dc872d030602bc09f825109fe14242af825901060d0c01740178002003c0048011062215b42b880170e521cdc0fb866b0dfa1c243b0879f0cc624dc4b48005022a013c473809f0ab219a410a82f8802f003c00884370e6d003e000800905ba00cc1a383c7069e080c20c800f002e010c4e987d10e46149c06c81ab01b608f450240178ae204bc04c834f08320014394859b01e21c243318b09070a1cb40398180801f0b741e38203006606b40fe83b9070a060c12940098e7e00441b0800f0036005c000829504ce066c09380050e6e029401b812b0076054c3ca807f053e1cb44dc8009036e27ac50d86d50d8e1bf448180ed01bd00de0478000802f099c14a84df02fe005a00dc347078e0d3c09783f50086274c01b840b046a1ebc1cf879513a1003e00780690e51003e008812f01321ca4002800f16121d3c12d400f802204bc04c8729000a0fd41a7801b0e5a09b417e807311ca08d41c3800f04220384158400f800210c4404870f0026230c293870900b6198c0074011805a0004008873f00820014047822c80831ca40208737026e0014022872d045a013e000876f0e9e1c0c12f80130ae227fc0508421086619943cf80c912d229cc0be404585fa018a020c34705ba079c0f5814d07d100460168049002100be086800680231cdc0a8873f0e520014017801102c202b439682fd043a07ec1a7805704e100be0a6812e802312ac1a38141013a043426083c9040a13fc00883e70e5a026402f402189520e12006c50902c208f4010400180021cdc006802f0166041a017c0010e6e041c017873300821cfc0068267000a069c0008737052a00b40cd80450e5a013c09580e7035a00ec0d2818d03460e1405d8387048a05b40388577086e14242cf87030d4e1c2432586390dfa08f4052803f023202a4453892b080a06c40e6855702b604742928622809f1cfc2b880450e5a00341338295033600b40008737086e00bc3998005014a142411e88230d5603fc551824f13f20c340c986fd0a9a0cec38783b314e219940644045801a0a542f78189001a0a5417e824a8083000439b873f005e041c399800d04ce001414a802d0336043c3d381ca805f00340278361164a0684003402d8436048a006c02d005e01140068005034e0724030402d8e520244032802f000a011411e872900021cdc020872d12be084c0fa82330976) (q (ReplayFast.packedGroup 3 0xc0038243001a0934001803305ba0042001c00301260032001c0050e6604f4391803f001a000c11c85c8800b0034001813106d6009433d40038002003c00680070126002c007800d0126001439f813d0e46000c399808d016d000e001800f001a024c002873f027a02dc3918795068e0e3c06387970cf61b2c53684690011004600383c704060e1412c86ec801f000c015400d80061cc2005c2430f2a0d1c01982dd03d6031c3d787ab028d002600080070276157c011400780060d02002c0e30021000e00280090e7e001c00180190ea200c44aa4009800e001416f873e800b001c0018267052a001409581ad0526) (ReplayFast.packedGroup 0 0x680930002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462515 : (runProg 6 (evenMask 217) (s2462515,get4 s2462515 0) p2462515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h50 h52 h56 h58 h60 h64 h75 h91 h107 h114 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u12 := (R (R (R Z3957 u60 60) u76 76) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2462515 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1124,(R u37 Z2285 37),Z3333⟩,⟨(R u71 Z361 71),(R Z1336 u122 122),Z2444,Z3632⟩,⟨Z700,Z1583,(R u56 Z2755 56),Z3875⟩,⟨(R u114 Z906 114),(R u101 Z1892 101),(R u57 Z3124 57),(R u114 Z906 114)⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1165 71),Z2335,Z3401⟩,⟨Z450,(R Z1469 u30 30),(R u57 Z2499 57),Z3689⟩,⟨Z768,Z1636,(R u56 Z2807 56),Z3978⟩,⟨(R u91 Z958 91),(R u101 Z1940 101),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u91 Z958 91)⟩⟩,⟨⟨(R Z164 u3 3),(R u56 Z1197 56),Z2356,Z3501⟩,⟨(R (R Z490 u73 73) u76 76),Z1531,(R (R u114 Z2592 114) u122 122),Z3756⟩,⟨(R (R Z809 u76 76) u79 79),Z1749,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R Z4166 u60 60) u124 124)⟩,⟨Z1020,Z2064,Z3230,Z1020⟩⟩,⟨⟨Z287,(R u57 Z1244 57),Z2377,Z3569⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1547,(R (R Z2698 u120 120) u124 124),Z3805⟩,⟨Z875,Z1818,(R u121 Z2940 121),Z875⟩,⟨(R Z1070 u69 69),(R Z2164 u122 122),Z3294,(R Z1070 u69 69)⟩⟩⟩,⟨⟨⟨Z35,Z1128,(R u101 Z2307 101),Z3339⟩,⟨(R u71 Z366 71),(R Z1340 u122 122),(R (R Z2460 u44 44) u64 64),Z3652⟩,⟨Z704,(R u91 Z1590 91),(R u56 Z2768 56),Z3879⟩,⟨(R u114 Z910 114),(R u37 Z1906 37),(R u121 Z3138 121),(R u114 Z910 114)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1174 71),Z2341,Z3437⟩,⟨(R u12 Z455 12),Z1476,(R u121 (R u114 Z2519 114) 121),Z3712⟩,⟨Z772,Z1649,(R u56 Z2813 56),(R (R Z4031 u60 60) u124 124)⟩,⟨Z971,Z2022,Z3194,Z971⟩⟩,⟨⟨Z186,(R u56 Z1201 56),Z2362,Z3514⟩,⟨(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44),Z1535,(R Z2615 u52 52),Z3760⟩,⟨(R u1 Z819 1),Z1753,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u1 Z819 1)⟩,⟨Z1024,(R u121 Z2096 121),(R Z3235 u64 64),Z1024⟩⟩,⟨⟨(R u7 Z305 7),(R u121 Z1268 121),Z2382,Z3609⟩,⟨Z667,Z1553,(R u37 Z2710 37),Z3827⟩,⟨(R Z887 u50 50),(R (R Z1842 u44 44) u52 52),(R u121 Z2944 121),(R Z887 u50 50)⟩,⟨Z1076,(R Z2169 u122 122),(R (R Z3315 u120 120) u124 124),Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u7 Z1143 7),(R u101 Z2317 101),Z3373⟩,⟨Z386,(R u91 (R u75 Z1384 75) 91),Z2474,Z3658⟩,⟨(R u7 Z719 7),Z1606,(R u114 Z2786 114),Z3883⟩,⟨Z924,(R u37 Z1913 37),(R u121 Z3149 121),Z924⟩⟩,⟨⟨Z141,Z1184,Z2345,Z3446⟩,⟨Z460,Z1496,(R u121 Z2532 121),Z3739⟩,⟨(R u12 Z777 12),Z1655,Z2847,(R (R Z4076 u60 60) u124 124)⟩,⟨(R Z993 u52 52),Z2029,(R Z3205 u122 122),(R Z993 u52 52)⟩⟩,⟨⟨Z261,Z1213,Z2368,Z3528⟩,⟨Z599,Z1539,(R Z2641 u123 123),Z3773⟩,⟨(R u65 Z845 65),(R u114 Z1757 114),(R u57 Z2923 57),(R u65 Z845 65)⟩,⟨(R Z1044 u5 5),(R (R Z2138 u44 44) u58 58),Z3245,(R Z1044 u5 5)⟩⟩,⟨⟨Z334,(R u121 Z1279 121),(R (R Z2407 u39 39) u43 43),Z3613⟩,⟨(R Z678 u30 30),Z1562,(R u101 Z2732 101),Z3832⟩,⟨Z895,Z1851,(R u57 Z3106 57),Z895⟩,⟨Z1099,(R (R u107 Z2217 107) u123 123),Z3319,Z1099⟩⟩⟩,⟨⟨⟨Z61,Z1151,Z2329,Z3385⟩,⟨Z440,(R u91 Z1425 91),Z2485,Z3665⟩,⟨(R u12 Z759 12),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u114 Z2798 114),Z3961⟩,⟨(R u91 Z945 91),(R u101 Z1936 101),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u91 Z945 91)⟩⟩,⟨⟨(R u12 Z158 12),Z1193,Z2349,Z3458⟩,⟨Z486,Z1527,(R u114 Z2583 114),Z3752⟩,⟨Z800,Z1712,(R (R Z2857 u103 103) u120 120),(R (R Z4150 u60 60) u124 124)⟩,⟨Z1000,Z2048,(R Z3210 u122 122),Z1000⟩⟩,⟨⟨(R Z270 u5 5),Z1225,Z2372,Z3563⟩,⟨(R Z621 u5 5),Z1543,(R u114 Z2676 114),Z3789⟩,⟨Z864,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R u57 Z2927 57),Z864⟩,⟨Z1054,(R (R Z2143 u44 44) u58 58),(R Z3260 u123 123),Z1054⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1312 u28 28) u58 58),(R u107 Z2414 107),Z3617⟩,⟨Z685,(R Z1574 u27 27),(R u101 Z2742 101),Z3866⟩,⟨Z902,Z1870,(R u57 Z3116 57),Z902⟩,⟨Z1106,Z2260,Z3324,Z1106⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1125,(R u37 Z2291 37),Z3334⟩,⟨(R u71 Z362 71),(R Z1337 u122 122),(R (R Z2456 u44 44) u64 64),Z3644⟩,⟨Z701,(R u91 Z1584 91),(R u56 Z2757 56),Z3876⟩,⟨Z907,(R u101 Z1901 101),(R u121 Z3132 121),Z907⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z1167 71),Z2336,Z3408⟩,⟨(R u12 Z452 12),(R Z1470 u30 30),(R u57 Z2503 57),Z3707⟩,⟨(R u12 Z769 12),Z1642,(R u56 Z2808 56),(R (R Z3996 u60 60) u124 124)⟩,⟨(R u91 Z961 91),(R u101 Z1941 101),Z3186,(R u91 Z961 91)⟩⟩,⟨⟨Z179,(R u56 Z1198 56),Z2358,Z3509⟩,⟨(R u12 Z557 12),Z1532,(R (R u114 Z2593 114) u122 122),Z3757⟩,⟨Z811,(R u114 Z1750 114),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z811⟩,⟨Z1021,(R u57 Z2070 57),(R Z3232 u64 64),Z1021⟩⟩,⟨⟨Z290,(R u57 Z1245 57),Z2378,Z3570⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1550,Z2700,Z3806⟩,⟨Z876,Z1825,(R u121 Z2941 121),Z876⟩,⟨(R Z1072 u69 69),(R Z2166 u122 122),Z3300,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1129,(R u101 Z2310 101),Z3351⟩,⟨(R u71 Z367 71),(R u91 (R u75 Z1375 75) 91),(R (R Z2461 u44 44) u64 64),Z3653⟩,⟨(R u7 Z707 7),(R u91 Z1592 91),(R u56 Z2769 56),Z3880⟩,⟨Z911,(R u37 Z1907 37),(R u121 Z3142 121),Z911⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1175 71),Z2342,Z3439⟩,⟨(R u12 Z456 12),Z1487,(R u121 (R u114 Z2523 114) 121),Z3713⟩,⟨Z774,Z1651,(R u56 Z2815 56),Z4058⟩,⟨Z973,(R u56 Z2025 56),Z3199,Z973⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u56 Z1202 56),Z2365,Z3515⟩,⟨(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44),Z1536,(R Z2616 u52 52),Z3762⟩,⟨Z833,(R u114 Z1754 114),(R u57 Z2919 57),Z833⟩,⟨Z1025,(R u121 (R u107 Z2102 107) 121),(R Z3236 u64 64),Z1025⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 Z1270 121),Z2385,Z3610⟩,⟨Z670,Z1555,(R u37 Z2716 37),Z3828⟩,⟨Z891,(R (R Z1843 u44 44) u52 52),(R (R (R u121 Z2945 121) u122 122) u123 123),Z891⟩,⟨Z1083,(R u107 (R u75 Z2203 75) 107),(R (R Z3316 u120 120) u124 124),Z1083⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u7 Z1145 7),(R u101 Z2320 101),Z3380⟩,⟨(R u1 Z392 1),(R (R u91 Z1389 91) u123 123),Z2482,Z3660⟩,⟨(R u7 Z720 7),Z1614,Z2788,Z3884⟩,⟨(R (R Z938 u3 3) u27 27),(R u101 Z1932 101),(R u121 Z3150 121),(R (R Z938 u3 3) u27 27)⟩⟩,⟨⟨(R u12 Z155 12),Z1187,Z2346,Z3449⟩,⟨Z483,Z1497,(R u114 Z2568 114),Z3742⟩,⟨Z778,Z1656,Z2850,(R (R Z4111 u60 60) u124 124)⟩,⟨(R (R Z994 u28 28) u52 52),(R u56 Z2030 56),(R Z3206 u122 122),(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨Z264,Z1219,Z2369,Z3531⟩,⟨Z602,Z1540,(R Z2642 u123 123),Z3784⟩,⟨(R u65 Z849 65),(R u114 Z1758 114),(R u57 Z2924 57),(R u65 Z849 65)⟩,⟨(R Z1046 u5 5),(R (R Z2140 u44 44) u58 58),Z3253,(R Z1046 u5 5)⟩⟩,⟨⟨(R u7 Z335 7),Z1288,(R (R Z2408 u39 39) u43 43),Z3614⟩,⟨Z681,Z1563,(R u101 Z2736 101),Z3833⟩,⟨(R u114 Z897 114),Z1865,(R u57 Z3110 57),(R u114 Z897 114)⟩,⟨(R Z1100 u30 30),(R u107 Z2250 107),Z3321,(R Z1100 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u71 Z1158 71),Z2330,Z3386⟩,⟨(R u12 Z443 12),Z1431,Z2486,Z3666⟩,⟨Z761,(R (R Z1631 u28 28) u64 64),Z2799,Z3971⟩,⟨(R u91 Z948 91),(R u101 Z1937 101),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u91 Z948 91)⟩⟩,⟨⟨(R u12 Z159 12),Z1194,Z2351,Z3477⟩,⟨(R (R Z487 u73 73) u76 76),Z1528,(R (R u114 Z2588 114) u122 122),Z3753⟩,⟨Z804,Z1723,(R u56 Z2862 56),Z4151⟩,⟨Z1017,Z2050,Z3211,Z1017⟩⟩,⟨⟨Z284,(R Z1231 u120 120),Z2373,Z3564⟩,⟨(R Z625 u5 5),Z1544,(R u114 Z2677 114),Z3792⟩,⟨Z865,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R u57 Z2928 57),Z865⟩,⟨Z1056,Z2145,(R Z3262 u123 123),Z1056⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1313 u30 30) u58 58),(R u107 Z2420 107),Z3618⟩,⟨Z688,(R Z1579 u27 27),(R u101 Z2746 101),Z3868⟩,⟨(R u114 Z903 114),(R u37 Z1875 37),(R u57 Z3117 57),(R u114 Z903 114)⟩,⟨Z1111,(R (R Z2275 u76 76) u124 124),Z3325,Z1111⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1126,Z2299,Z3335⟩,⟨(R u71 Z363 71),(R Z1338 u122 122),(R (R Z2458 u44 44) u64 64),Z3645⟩,⟨Z702,(R u91 Z1586 91),Z2762,Z3877⟩,⟨(R u114 Z908 114),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3136 121),(R u114 Z908 114)⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1169 71),Z2339,Z3433⟩,⟨(R u12 Z453 12),(R Z1472 u30 30),(R (R Z2511 u33 33) u50 50),Z3708⟩,⟨(R u12 Z770 12),Z1644,(R u56 Z2810 56),(R (R Z4014 u60 60) u124 124)⟩,⟨(R Z966 u67 67),Z1957,Z3187,(R Z966 u67 67)⟩⟩,⟨⟨Z180,Z1199,Z2359,Z3510⟩,⟨(R (R u12 (R Z567 u11 11) 12) u28 28),Z1533,Z2594,Z3758⟩,⟨(R u1 Z814 1),Z1751,(R (R u56 Z2883 56) u64 64),(R u1 Z814 1)⟩,⟨Z1022,(R u57 Z2074 57),(R Z3233 u64 64),Z1022⟩⟩,⟨⟨Z293,(R u57 Z1253 57),Z2379,Z3589⟩,⟨Z652,Z1551,(R u37 Z2703 37),Z3823⟩,⟨Z878,(R (R Z1839 u44 44) u52 52),(R u121 Z2942 121),Z878⟩,⟨(R Z1073 u69 69),(R Z2167 u122 122),Z3306,(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1132 7),(R u101 Z2311 101),Z3352⟩,⟨(R u71 Z368 71),(R u91 Z1378 91),Z2465,Z3654⟩,⟨(R u7 Z713 7),(R u91 Z1597 91),Z2773,Z3881⟩,⟨Z917,(R u37 Z1910 37),(R u121 Z3143 121),Z917⟩⟩,⟨⟨(R u65 Z71 65),Z1177,Z2343,Z3443⟩,⟨Z457,Z1494,(R u121 Z2525 121),Z3715⟩,⟨(R u12 Z775 12),Z1653,Z2817,(R (R Z4062 u60 60) u124 124)⟩,⟨Z982,(R u56 Z2027 56),Z3200,Z982⟩⟩,⟨⟨Z247,Z1209,Z2366,Z3519⟩,⟨(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44),Z1537,(R Z2619 u52 52),Z3763⟩,⟨(R u65 Z840 65),(R u114 Z1755 114),(R u57 Z2921 57),(R u65 Z840 65)⟩,⟨Z1028,Z2117,Z3237,Z1028⟩⟩,⟨⟨(R u71 Z321 71),(R u121 (R u91 Z1274 91) 121),Z2392,Z3611⟩,⟨(R Z673 u30 30),Z1556,Z2722,Z3829⟩,⟨Z892,(R (R Z1844 u44 44) u52 52),(R u57 Z3010 57),Z892⟩,⟨(R Z1097 u30 30),(R u107 (R u75 Z2205 75) 107),Z3317,(R Z1097 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1146 7),(R u101 Z2322 101),Z3382⟩,⟨(R u1 Z396 1),(R u91 Z1421 91),Z2483,Z3661⟩,⟨(R u7 Z725 7),(R (R Z1627 u28 28) u30 30),(R u114 Z2796 114),Z3885⟩,⟨(R (R Z943 u3 3) u27 27),(R u101 Z1933 101),Z3158,(R (R Z943 u3 3) u27 27)⟩⟩,⟨⟨(R u12 Z156 12),(R u56 Z1189 56),Z2347,Z3452⟩,⟨Z484,Z1498,(R u114 Z2574 114),Z3746⟩,⟨Z798,Z1657,(R (R Z2855 u103 103) u120 120),Z4133⟩,⟨(R (R Z995 u28 28) u52 52),(R u56 Z2031 56),(R Z3207 u122 122),(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨Z267,Z1220,Z2370,Z3534⟩,⟨Z605,Z1541,(R Z2644 u123 123),Z3786⟩,⟨(R u65 Z854 65),(R Z1760 u97 97),(R u57 Z2925 57),(R u65 Z854 65)⟩,⟨Z1050,(R (R Z2141 u44 44) u58 58),(R Z3258 u123 123),Z1050⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u107 Z2409 107),Z3615⟩,⟨Z683,Z1568,(R u101 Z2738 101),Z3854⟩,⟨(R u114 Z899 114),Z1866,(R u57 Z3111 57),(R u114 Z899 114)⟩,⟨(R Z1102 u30 30),(R u107 Z2251 107),Z3322,(R Z1102 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1161 71),Z2332,Z3388⟩,⟨(R u12 Z444 12),(R (R Z1446 u76 76) u124 124),Z2487,Z3668⟩,⟨(R u12 Z764 12),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2803 u120 120),Z3973⟩,⟨(R u91 Z952 91),(R u101 Z1938 101),(R (R Z3182 u30 30) u64 64),(R u91 Z952 91)⟩⟩,⟨⟨Z160,(R u56 Z1195 56),Z2353,Z3488⟩,⟨(R (R Z488 u73 73) u76 76),Z1529,(R (R u114 Z2589 114) u122 122),Z3754⟩,⟨(R (R Z805 u76 76) u79 79),Z1727,(R u56 Z2869 56),(R (R Z4159 u60 60) u124 124)⟩,⟨Z1018,Z2052,Z3228,Z1018⟩⟩,⟨⟨Z285,Z1235,Z2374,Z3566⟩,⟨Z635,Z1545,Z2683,Z3801⟩,⟨Z866,(R u107 Z1799 107),(R (R u57 Z2929 57) u58 58),Z866⟩,⟨Z1058,Z2154,(R Z3263 u123 123),Z1058⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2432 u79 79) u103 103),Z3619⟩,⟨Z690,(R u91 Z1580 91),Z2748,Z3873⟩,⟨Z904,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3118 57),Z904⟩,⟨Z1112,Z2276,Z3327,Z1112⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z1127,(R u101 Z2304 101),Z3337⟩,⟨(R u71 Z365 71),(R Z1339 u122 122),(R Z2459 u64 64),Z3651⟩,⟨Z703,Z1588,(R u56 Z2767 56),Z3878⟩,⟨(R u114 Z909 114),Z1905,(R u121 Z3137 121),(R u114 Z909 114)⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1171 71),Z2340,Z3434⟩,⟨(R u12 Z454 12),Z1475,(R u121 (R u114 Z2516 114) 121),Z3710⟩,⟨(R u12 Z771 12),Z1648,(R u56 Z2811 56),Z4025⟩,⟨Z970,Z2011,Z3193,Z970⟩⟩,⟨⟨Z183,(R u56 Z1200 56),Z2361,Z3512⟩,⟨(R (R u12 (R Z568 u11 11) 12) u44 44),Z1534,Z2614,Z3759⟩,⟨(R u1 Z817 1),(R u114 Z1752 114),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R u1 Z817 1)⟩,⟨Z1023,(R u121 (R u107 Z2093 107) 121),(R Z3234 u64 64),Z1023⟩⟩,⟨⟨(R u7 Z304 7),(R u121 (R u91 Z1265 91) 121),Z2381,Z3596⟩,⟨Z665,Z1552,(R u37 Z2706 37),Z3826⟩,⟨Z881,(R Z1841 u52 52),(R u121 Z2943 121),Z881⟩,⟨(R Z1075 u69 69),(R Z2168 u122 122),(R (R Z3311 u120 120) u124 124),(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1137 7),(R u101 Z2316 101),Z3372⟩,⟨(R u71 Z369 71),(R u91 (R u75 Z1381 75) 91),Z2473,Z3656⟩,⟨(R u7 Z714 7),(R Z1603 u79 79),(R u114 Z2784 114),Z3882⟩,⟨Z921,(R u37 Z1912 37),(R u121 Z3144 121),Z921⟩⟩,⟨⟨Z87,Z1182,Z2344,Z3445⟩,⟨Z459,Z1495,(R u121 Z2529 121),Z3733⟩,⟨(R u12 Z776 12),Z1654,Z2843,Z4063⟩,⟨(R (R Z992 u28 28) u52 52),(R u56 Z2028 56),Z3204,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨Z259,Z1210,Z2367,Z3524⟩,⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z1538,Z2620,Z3764⟩,⟨(R u65 Z843 65),Z1756,(R u57 Z2922 57),(R u65 Z843 65)⟩,⟨Z1032,Z2135,Z3239,Z1032⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R u121 (R u91 Z1276 91) 121),(R (R Z2404 u39 39) u43 43),Z3612⟩,⟨(R Z675 u30 30),Z1557,(R u101 Z2729 101),Z3830⟩,⟨(R u114 Z894 114),Z1850,Z3105,(R u114 Z894 114)⟩,⟨(R Z1098 u30 30),(R u107 (R u75 Z2214 75) 107),Z3318,(R Z1098 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1149 7),Z2325,Z3384⟩,⟨(R Z410 u11 11),(R u91 Z1422 91),Z2484,Z3663⟩,⟨Z758,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u114 Z2797 114),Z3886⟩,⟨Z944,(R u101 Z1934 101),(R (R Z3179 u58 58) u64 64),Z944⟩⟩,⟨⟨Z157,(R u56 Z1191 56),Z2348,Z3456⟩,⟨Z485,Z1499,(R u114 Z2579 114),Z3749⟩,⟨Z799,Z1658,(R (R Z2856 u103 103) u120 120),(R (R Z4137 u60 60) u124 124)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z2033 u39 39),(R Z3209 u122 122),(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨(R Z269 u5 5),Z1222,Z2371,Z3536⟩,⟨Z609,Z1542,(R Z2646 u123 123),Z3787⟩,⟨Z859,Z1765,(R u57 Z2926 57),Z859⟩,⟨Z1051,(R Z2142 u58 58),(R Z3259 u123 123),Z1051⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2411,Z3616⟩,⟨Z684,Z1569,(R u101 Z2740 101),Z3861⟩,⟨Z901,Z1868,(R u57 Z3112 57),Z901⟩,⟨Z1103,(R u107 Z2254 107),Z3323,Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1163 71),Z2333,Z3390⟩,⟨Z446,Z1447,Z2488,Z3670⟩,⟨(R u12 Z765 12),Z1635,Z2806,(R (R Z3977 u60 60) u124 124)⟩,⟨(R u91 Z954 91),(R u101 Z1939 101),(R (R Z3183 u30 30) u58 58),(R u91 Z954 91)⟩⟩,⟨⟨(R u12 Z161 12),Z1196,Z2354,Z3500⟩,⟨(R (R Z489 u73 73) u76 76),Z1530,(R (R u114 Z2591 114) u122 122),Z3755⟩,⟨(R (R Z806 u76 76) u79 79),(R (R Z1735 u33 33) u50 50),(R u56 Z2875 56),(R (R Z4165 u60 60) u124 124)⟩,⟨Z1019,Z2055,Z3229,Z1019⟩⟩,⟨⟨Z286,(R u57 Z1242 57),Z2375,Z3568⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z1546,(R u114 Z2689 114),Z3803⟩,⟨Z869,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2939 121),Z869⟩,⟨Z1067,Z2161,Z3293,Z1067⟩⟩,⟨⟨(R u7 Z344 7),Z1322,Z2435,Z3620⟩,⟨Z696,Z1581,Z2753,Z3874⟩,⟨(R u114 Z905 114),(R u101 Z1891 101),(R u57 Z3123 57),(R u114 Z905 114)⟩,⟨Z1123,(R u37 Z2278 37),Z3328,Z1123⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462515 ok2462515)
