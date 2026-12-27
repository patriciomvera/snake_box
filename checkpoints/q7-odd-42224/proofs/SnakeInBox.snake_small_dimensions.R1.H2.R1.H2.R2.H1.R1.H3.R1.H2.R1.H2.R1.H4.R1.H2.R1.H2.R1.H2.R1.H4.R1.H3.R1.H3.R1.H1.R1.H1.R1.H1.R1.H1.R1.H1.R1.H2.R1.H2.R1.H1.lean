import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126454038577176) (lf 57349) (lf 57349)) (lf 8781505959783715651750) (lf 136904298930389) (lf 2056411)) (node (node (lf 14027071633) (lf 647232) (lf 14027071633) (lf 14027071633)) (lf 140200551833775) (lf 123710025195735) (lf 3473689)) (node (node (lf 18143888236565) (lf 131956697071716) (lf 18143888236565) (lf 18143888236565)) (lf 119310502125705) (lf 1612349146650951718) (lf 3490121)) (node (lf 55528357404677) (lf 132506252353741) (lf 69826438291503) (lf 3211631))) (node (node (node (lf 319495) (lf 15435874332) (lf 319495) (lf 319495)) (lf 1351829) (lf 6376104027) (lf 140203773386943)) (node (node (lf 14295441557) (lf 16107044931) (lf 14295441557) (lf 14295441557)) (lf 581699) (lf 1585320401457348640) (lf 3457315)) (node (lf 4228128799) (lf 876635) (lf 136904835915977) (lf 3375445)) (node (lf 15637733541) (lf 1745107) (lf 62129856946257) (lf 3506547))) (node (node (node (lf 42334217805837) (lf 16107044908) (lf 42334217805837) (lf 42334217805837)) (lf 12282282134) (lf 14698569883) (lf 3350935)) (node (node (lf 118209782161559) (lf 14362992726) (lf 118209782161559) (lf 118209782161559)) (lf 97926681115943859833552900) (lf 1859683) (lf 3326257)) (node (lf 14966841503) (lf 100344827939109294114897932) (lf 7449960491) (lf 3277149)) (node (lf 1425579) (lf 972894631594852500) (lf 1085497268139327664) (lf 3441023))) (node (node (node (lf 113261375897744) (lf 139650191573046) (lf 113261375897744) (lf 113261375897744)) (lf 35738356244535) (lf 15101305045) (lf 3211535)) (node (node (lf 10330428900450345582600) (lf 126458065109076) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 126457663258823) (lf 1603336999258325028) (lf 3440961)) (node (lf 53330676293657) (lf 1958095) (lf 16175177963) (lf 3391845)) (node (lf 3288719403) (lf 999917878962176198) (lf 25233924152) (lf 16107044871)))) (node (node (node (node (lf 1161964990027055108) (lf 360476) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 35737416605713) (lf 136903762026649) (lf 2056413)) (node (node (lf 1728661) (lf 15033172032) (lf 1728661) (lf 1728661)) (lf 139650796011678) (lf 123710025162911) (lf 3277083)) (node (node (lf 51129237069837) (lf 136354877866086) (lf 51129237069837) (lf 51129237069837)) (lf 8560262142083443769540) (lf 1071984270166999238) (lf 3260747)) (node (lf 30239724199971) (lf 132505178546321) (lf 132507192090855) (lf 3342703))) (node (node (node (lf 40133315338245) (lf 12214255660) (lf 40133315338245) (lf 40133315338245)) (lf 31339772698647) (lf 6376087635) (lf 140203706269886)) (node (node (lf 30238650343447) (lf 13893173320) (lf 30238650343447) (lf 30238650343447)) (lf 46734412161093) (lf 123710025212121) (lf 3260711)) (node (lf 6375596059) (lf 1925325) (lf 16175145189) (lf 3490133)) (node (lf 96768164659336) (lf 1744981) (lf 1657386792662171696) (lf 3408249))) (node (node (node (lf 253969) (lf 12214337590) (lf 253969) (lf 253969)) (lf 66524279136281) (lf 53332555817045) (lf 3482023)) (node (node (lf 963870386419859607) (lf 15302516836) (lf 963870386419859607) (lf 963870386419859607)) (lf 125908377247941) (lf 7181492323) (lf 3473719)) (node (lf 35736342749213) (lf 14832738501) (lf 16040943843) (lf 3277151)) (node (lf 59926672416811) (lf 52232641372183) (lf 811091) (lf 10200743943))) (node (node (node (lf 5435957261) (lf 647226) (lf 5435957261) (lf 5435957261)) (lf 35738356211759) (lf 1826911) (lf 3326223)) (node (node (lf 972865490711134356) (lf 123159664394326) (lf 972865490711134356) (lf 972865490711134356)) (lf 40136939708425) (lf 128108474179749) (lf 3547567)) (node (lf 123705863905425) (lf 62128917192781) (lf 16175177933) (lf 3539301)) (node (lf 7449468971) (lf 999917328870719638) (lf 2040040) (lf 10200907800)))) (node (node (node (node (lf 4630585349) (lf 548892) (lf 4630585349) (lf 4630585349)) (lf 11215908654132681342992) (lf 136903761928345) (lf 69827243663455)) (node (node (lf 1220629) (lf 16643981376) (lf 1220629) (lf 1220629)) (lf 35737953509409) (lf 8265145767599913156766) (lf 3490077)) (node (node (lf 10477894764999764770828) (lf 139654620758136) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 8560262142083443769480) (lf 1071983720075411622) (lf 3178833)) (node (lf 10846928735012479320070) (lf 8855446076609906966672) (lf 132507192058031) (lf 3457393))) (node (node (node (lf 9740205138888510980100) (lf 13422362668) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11437260579666835947542) (lf 104576584825608357357961242) (lf 3195139)) (node (node (lf 10256632915856673923078) (lf 125357748158536) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 46734143692805) (lf 123710025113761) (lf 3309867)) (node (lf 86441664369572614550798358) (lf 128657491869900) (lf 16712081641) (lf 3424599)) (node (lf 127555161325704) (lf 1531274456545771540) (lf 132507192107241) (lf 3506553))) (node (node (node (lf 647199) (lf 13893025846) (lf 647199) (lf 647199)) (lf 34638576050203) (lf 53332555767837) (lf 3547567)) (node (node (lf 18143619768329) (lf 16107823216) (lf 18143619768329) (lf 18143619768329)) (lf 125358554316997) (lf 15504023779) (lf 3359035)) (node (lf 18143888220177) (lf 8707854109071898083468) (lf 62129722712109) (lf 3375457)) (node (lf 59926672416781) (lf 1540278906820018198) (lf 2056419) (lf 475143))) (node (node (node (lf 3288604689) (lf 15033172026) (lf 3288604689) (lf 3288604689)) (lf 69823350956063) (lf 69825498701911) (lf 3195157)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (lf 1477224663142154248) (lf 1062975421309026468) (lf 3211591)) (node (lf 123156108083344) (lf 62127843385361) (lf 62129856929895) (lf 3457383)) (node (lf 91277957943850287122169894) (lf 119311441764505) (lf 2056315) (lf 10201096216)))) (node (node (node (node (lf 4630814725) (lf 14227767324) (lf 4630814725) (lf 4630814725)) (lf 131953275027600) (lf 9150562459341049888920) (lf 1720444884832075838)) (node (node (lf 46731190509573) (lf 14362001475) (lf 46731190509573) (lf 46731190509573)) (lf 1441187619047604256) (lf 53332690051105) (lf 3178785)) (node (lf 10478164982626875768844) (lf 745549) (lf 15638257893) (lf 3195219)) (node (lf 15503646887) (lf 6107619411) (lf 8855513644349823500462) (lf 3359091))) (node (node (node (lf 13490135177) (lf 14362001452) (lf 13490135177) (lf 13490135177)) (lf 105015642742935) (lf 14832853147) (lf 3260675)) (node (node (lf 12282175639) (lf 139651399532616) (lf 12282175639) (lf 12282175639)) (lf 55530505150469) (lf 1013431976714764448) (lf 3522861)) (node (lf 14966595743) (lf 7315529805) (lf 1925227) (lf 3359067)) (node (lf 58826892337187) (lf 121510599237843) (lf 1085498367919587536) (lf 3416479))) (node (node (node (lf 1433745) (lf 125356540198966) (lf 1433745) (lf 1433745)) (lf 11585104751532957909018) (lf 12839352759550854397980) (lf 3227913)) (node (node (lf 10330320810210796666888) (lf 17047347326) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 98531217785703672605851654) (lf 1876069) (lf 3522875)) (node (lf 53328528777233) (lf 909391) (lf 62129722466349) (lf 3514795)) (node (lf 11068532859376786292748) (lf 122610110881991) (lf 2039929) (lf 14362001415))) (node (node (node (lf 10805715081) (lf 16643981370) (lf 10805715081) (lf 10805715081)) (lf 69823216705583) (lf 69825364418591) (lf 3277079)) (node (node (lf 1270064574955225115) (lf 131956428636256) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 119311039013063) (lf 61029808136231) (lf 3375433)) (node (lf 6644097059) (lf 101553901350691461298487312) (lf 62129856897071) (lf 3441003)) (node (lf 12819226795) (lf 136903762043081) (lf 8255266875) (lf 116558433779736))))) (node (node (node (node (node (lf 286725) (lf 131951596797976) (lf 286725) (lf 286725)) (lf 1450033) (lf 123709622493337) (lf 17114816747)) (node (node (lf 14027202705) (lf 1695808) (lf 14027202705) (lf 14027202705)) (lf 140200551833759) (lf 140202833862875) (lf 3490073)) (node (node (lf 51129505521691) (lf 136354743648356) (lf 51129505521691) (lf 51129505521691)) (lf 119311039013061) (lf 13208364209366475784230) (lf 3162443)) (node (lf 1315075282931302404) (lf 123709085556881) (lf 110620845065368920025317422) (lf 3244399))) (node (node (node (lf 581639) (lf 16107044892) (lf 581639) (lf 581639)) (lf 1343636) (lf 6241869907) (lf 140204511707358)) (node (node (lf 1745045) (lf 16643981379) (lf 1745045) (lf 1745045)) (lf 680003) (lf 12986944728738600452128) (lf 3309861)) (node (lf 6375612447) (lf 12175328519692063703106) (lf 16712016103) (lf 3391829)) (node (lf 11879620745) (lf 14698602707) (lf 62129856946225) (lf 3539315))) (node (node (node (lf 9887797121270329483268) (lf 16643981356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 104465886920854) (lf 16846119067) (lf 3416479)) (node (node (lf 12282224791) (lf 15033172047) (lf 12282224791) (lf 12282224791)) (lf 117111747322053) (lf 6913040483) (lf 3359031)) (node (lf 8191210140627843104918) (lf 14027432133) (lf 109412288176133265261609002) (lf 3162463)) (node (lf 1917099) (lf 990909030104334484) (lf 1007715) (lf 3473791))) (node (node (node (lf 1187857) (lf 524346) (lf 1187857) (lf 1187857)) (lf 35738356244527) (lf 15101305037) (lf 3244303)) (node (node (lf 119307280507017) (lf 131955623329876) (lf 119307280507017) (lf 119307280507017)) (lf 126458200178887) (lf 13134568224772871192612) (lf 3473729)) (node (lf 53330676293649) (lf 1712209) (lf 15906726117) (lf 3424613)) (node (lf 3288719399) (lf 999917878962176150) (lf 25233924152) (lf 16643981319)))) (node (node (node (node (lf 872488965) (lf 12214255644) (lf 872488965) (lf 872488965)) (lf 62126769446957) (lf 136904298930377) (lf 1941725)) (node (node (lf 1269911) (lf 15301640256) (lf 1269911) (lf 1269911)) (lf 139650795946142) (lf 140202833862815) (lf 3391773)) (node (node (lf 18143888187405) (lf 139653412798566) (lf 18143888187405) (lf 18143888187405)) (lf 7969930299079227113608) (lf 1071984270166999206) (lf 3342667)) (node (lf 56628003266595) (lf 132506252353681) (lf 140203907735787) (lf 3375473))) (node (node (node (lf 40133852209157) (lf 475180) (lf 40133852209157) (lf 40133852209157)) (lf 30239992635415) (lf 8255168603) (lf 1148555359906676926)) (node (node (lf 47830836387863) (lf 116561655005256) (lf 47830836387863) (lf 47830836387863)) (lf 55530505183301) (lf 123710025212113) (lf 3309863)) (node (lf 4228112407) (lf 1794255) (lf 16712016101) (lf 3539285)) (node (lf 127555161342116) (lf 51132995625029) (lf 13577312605488510795824) (lf 3424633))) (node (node (node (lf 385041) (lf 12214362166) (lf 385041) (lf 385041)) (lf 66524816023577) (lf 53332555816989) (lf 3490053)) (node (node (lf 1253401) (lf 15435874383) (lf 1253401) (lf 1253401)) (lf 116561924391109) (lf 6913024035) (lf 3506487)) (node (lf 53328528793629) (lf 15906480325) (lf 9224444023324234498218) (lf 3293535)) (node (lf 59926403964965) (lf 1540282755446358086) (lf 811059) (lf 229383))) (node (node (node (lf 2214731785) (lf 1695802) (lf 2214731785) (lf 2214731785)) (lf 35738356211743) (lf 53332690034775) (lf 3440913)) (node (node (lf 972861642219094152) (lf 125358687682646) (lf 972861642219094152) (lf 972861642219094152)) (lf 44535120437257) (lf 1062977070778040516) (lf 3178821)) (node (lf 88521290481808) (lf 53331750395921) (lf 15906676941) (lf 3359079)) (node (lf 4228243495) (lf 123709622509781) (lf 2040024) (lf 100065759117336)))) (node (node (node (node (lf 4630618117) (lf 13422362652) (lf 4630618117) (lf 4630618117)) (lf 11216124826914795126800) (lf 9150593986187843240136) (lf 69827243663423)) (node (node (lf 15944596496389) (lf 17046683712) (lf 15944596496389) (lf 15944596496389)) (lf 11806208975238511067168) (lf 9371954918371161129118) (lf 3522845)) (node (lf 10478164982626875818004) (lf 8560262142083443753096) (lf 132506789404901) (lf 3211601)) (node (lf 10847144907794593103878) (lf 1728595) (lf 140203907735727) (lf 3482023))) (node (node (node (lf 10268844169) (lf 647212) (lf 10268844169) (lf 10268844169)) (lf 11437233557518980268054) (lf 14967087323) (lf 3219847)) (node (node (lf 10256777031044749778950) (lf 126457259802696) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 55530236715013) (lf 123709890961617) (lf 3391789)) (node (lf 10805829787) (lf 1679437) (lf 16175145161) (lf 3473751)) (node (lf 32438747504683) (lf 1531270608053633044) (lf 132507192107217) (lf 3539321))) (node (node (node (lf 647215) (lf 116560447045686) (lf 647215) (lf 647215)) (lf 67624193450011) (lf 53332555702301) (lf 3383707)) (node (node (lf 31338296188949) (lf 16643981391) (lf 31338296188949) (lf 31338296188949)) (lf 1630279) (lf 15772459235) (lf 3391803)) (node (lf 35736342732825) (lf 663631) (lf 59930565189677) (lf 3408225)) (node (lf 59926403915789) (lf 1540282755446259734) (lf 2056403) (lf 524295))) (node (node (node (lf 5436088337) (lf 15301640250) (lf 5436088337) (lf 5436088337)) (lf 34638576148527) (lf 53332690001951) (lf 3227925)) (node (node (lf 32437673631771) (lf 139652339056726) (lf 32437673631771) (lf 32437673631771)) (lf 1477224663142137864) (lf 1062977070777794724) (lf 3227975)) (node (lf 2617548835) (lf 62128917192721) (lf 69826572574827) (lf 3506535)) (node (lf 11879702699) (lf 123709622509769) (lf 8523833451) (lf 109961363914776)))) (node (node (node (node (lf 78582687194285503361908741) (lf 14362001436) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3959873587) (lf 9150593986187843141784) (lf 1720444884831944766)) (node (node (lf 1243008891927830532) (lf 15033172035) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 11806208975238511067168) (lf 53332555735073) (lf 3277089)) (node (lf 1302559) (lf 745551) (lf 136905372803303) (lf 3227987)) (node (lf 126456052433063) (lf 12470404365078758056002) (lf 9372026984762365821102) (lf 3391859))) (node (node (node (lf 109961364504713) (lf 15033172012) (lf 109961364504713) (lf 109961364504713)) (lf 104465886920854) (lf 14967070931) (lf 3285391)) (node (node (lf 14429659287) (lf 14227767375) (lf 14429659287) (lf 14429659287)) (lf 55531042021381) (lf 1013431976714698912) (lf 3457327)) (node (lf 12819095707) (lf 6241755205) (lf 7449976939) (lf 3178845)) (node (lf 58827831877675) (lf 119311307415701) (lf 1085498367919587504) (lf 3359103))) (node (node (node (lf 1433759) (lf 126456051843126) (lf 1433759) (lf 1433759)) (lf 11585104751532957843482) (lf 15101305051) (lf 3293449)) (node (node (lf 10330428900450345598996) (lf 117661971955796) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 98531217821735768159698950) (lf 59930162274341) (lf 3350935)) (node (lf 53330676293661) (lf 1712335) (lf 59930162339885) (lf 3539297)) (node (lf 11068532857727317475340) (lf 122610110881943) (lf 3080313) (lf 15033171975))) (node (node (node (lf 11879456905) (lf 17046683706) (lf 11879456905) (lf 11879456905)) (lf 69823216705567) (lf 105784551419033653416149022) (lf 3375385)) (node (node (lf 1270064576834289691) (lf 136354475212896) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 128107132035271) (lf 1612349146651181126) (lf 3408201)) (node (lf 87650737709102135901454371) (lf 101553901350691461298454544) (lf 69826572574767) (lf 3457387)) (node (lf 12819226791) (lf 119311441666201) (lf 8255135803) (lf 117657945423896))))) (node (node (node (node (node (lf 548869) (lf 136349643374616) (lf 548869) (lf 548869)) (lf 35737416622125) (lf 136903762026697) (lf 17114816731)) (node (node (lf 7674638256168252833928) (lf 14227767360) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105015575691422) (lf 123710025195679) (lf 3522841)) (node (node (lf 15944730714125) (lf 139653278580836) (lf 15944730714125) (lf 15944730714125)) (lf 128107668906181) (lf 131407277777063) (lf 3195211)) (node (lf 1876133) (lf 132506252353737) (lf 110621361578709332567638062) (lf 3285391))) (node (node (node (lf 1122313) (lf 16643981340) (lf 1122313) (lf 1122313)) (lf 1499191) (lf 8255152219) (lf 140204511707326)) (node (node (lf 14295441557) (lf 17046683715) (lf 14295441557) (lf 14295441557)) (lf 811075) (lf 1585320401457250336) (lf 3211559)) (node (lf 2080595991) (lf 1695949) (lf 15638257865) (lf 3424597)) (node (lf 15637815461) (lf 1761491) (lf 62129722499121) (lf 3252619))) (node (node (node (lf 1179789) (lf 17046683692) (lf 1179789) (lf 1179789)) (lf 35737953558553) (lf 9224371956933029675162) (lf 3424517)) (node (node (lf 14429905047) (lf 15034081376) (lf 14429905047) (lf 14429905047)) (lf 125907840344261) (lf 7181475939) (lf 3408183)) (node (lf 1318945) (lf 14832771277) (lf 16040960235) (lf 3211615)) (node (lf 26941055131685) (lf 990910679573102740) (lf 1007699) (lf 3506559))) (node (node (node (lf 1140957193) (lf 548922) (lf 1140957193) (lf 1140957193)) (lf 35738356244511) (lf 14832804045) (lf 3260687)) (node (node (lf 119307280490633) (lf 136353669906516) (lf 119307280490633) (lf 119307280490633)) (lf 1646665) (lf 1603340847750348836) (lf 3506497)) (node (lf 87046200935750735069642768) (lf 53331750395977) (lf 16175177957) (lf 3457381)) (node (lf 4228259887) (lf 972895731106496662) (lf 25233924152) (lf 17046683655)))) (node (node (node (node (lf 1409359877) (lf 475164) (lf 1409359877) (lf 1409359877)) (lf 62125695672337) (lf 123709622395033) (lf 16779149532)) (node (node (lf 1728663) (lf 15435874368) (lf 1728663) (lf 1728663)) (lf 35738356228145) (lf 140202699612375) (lf 3440925)) (node (node (lf 51129505521685) (lf 136355548954736) (lf 51129505521685) (lf 51129505521685)) (lf 8560226109437932765320) (lf 1044962122311188646) (lf 3440973)) (node (lf 56628540137507) (lf 8265082710607389065360) (lf 132507192090799) (lf 3408241))) (node (node (node (lf 40133852274697) (lf 524332) (lf 40133852274697) (lf 40133852274697)) (lf 34638307581975) (lf 6376087579) (lf 3162371)) (node (node (lf 47832447000599) (lf 117661166649416) (lf 47832447000599) (lf 47832447000599)) (lf 42336097181701) (lf 123710025179345) (lf 3326247)) (node (lf 6375596055) (lf 1925327) (lf 15638241481) (lf 3359063)) (node (lf 127554490237064) (lf 46734814781461) (lf 1657386792661942320) (lf 3449251))) (node (node (node (lf 647185) (lf 109963377180726) (lf 647185) (lf 647185)) (lf 1405189058262908952) (lf 51133398294557) (lf 3514795)) (node (node (lf 13745439023113) (lf 15436734566) (lf 13745439023113) (lf 13745439023113)) (lf 125358017413317) (lf 7181459491) (lf 3522871)) (node (lf 35736342749209) (lf 15906611405) (lf 1941613) (lf 3318163)) (node (lf 26941055082509) (lf 12617996332616565440534) (lf 679987) (lf 360455))) (node (node (node (lf 3288473609) (lf 14227767354) (lf 3288473609) (lf 3288473609)) (lf 69823350956087) (lf 69825498701915) (lf 3457297)) (node (node (lf 972865490711134344) (lf 126458199326806) (lf 972865490711134344) (lf 972865490711134344)) (lf 1477224663142154308) (lf 1062977070778040484) (lf 3195205)) (node (lf 123156108132504) (lf 62128917192777) (lf 1080994218402152652) (lf 3408231)) (node (lf 7449468967) (lf 119311441764553) (lf 16712007896) (lf 10201022488)))) (node (node (node (node (lf 2483200005) (lf 647196) (lf 2483200005) (lf 2483200005)) (lf 16174686383) (lf 8265118743802991411352) (lf 69826438225983)) (node (node (lf 46731190542357) (lf 13422362691) (lf 46731190542357) (lf 46731190542357)) (lf 1441187619047669808) (lf 9371950412022486253726) (lf 3440927)) (node (lf 10478164982626875817996) (lf 647245) (lf 136904835916005) (lf 3244369)) (node (lf 12282355879) (lf 5839167571) (lf 140203773485287) (lf 3506545))) (node (node (node (lf 110511187435657) (lf 1695788) (lf 110511187435657) (lf 110511187435657)) (lf 11437260579666835849238) (lf 14832853203) (lf 3227907)) (node (node (lf 10256777044239291965446) (lf 131954818023496) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 55531042086981) (lf 123709890896033) (lf 3440941)) (node (lf 10805829783) (lf 5436448837) (lf 16712016073) (lf 3490135)) (node (lf 58827026571307) (lf 12544200348022960848916) (lf 132507192074417) (lf 3187075))) (node (node (node (lf 9961593105864873607174) (lf 117659958689846) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11584834533905444192282) (lf 51132995575837) (lf 3178761)) (node (node (lf 31337759285257) (lf 16644694136) (lf 31337759285257) (lf 31337759285257)) (lf 56630687899719) (lf 15772475619) (lf 3440955)) (node (lf 53328528777241) (lf 647239) (lf 62129722662989) (lf 3440993)) (node (lf 11068262641749675245580) (lf 12617996332616565440534) (lf 1859795) (lf 13422362631))) (node (node (node (lf 5436219409) (lf 15435874362) (lf 5436219409) (lf 5436219409)) (lf 34638576148511) (lf 69825498701855) (lf 3211543)) (node (node (lf 50031738724379) (lf 125359358771296) (lf 50031738724379) (lf 50031738724379)) (lf 114912455614661) (lf 1892455) (lf 3293511)) (node (lf 2886000675) (lf 101553310987325458780586000) (lf 62129856929839) (lf 3539303)) (node (lf 12819243183) (lf 136904298930391) (lf 8523833435) (lf 10201194520)))) (node (node (node (node (lf 73735) (lf 15033171996) (lf 73735) (lf 73735)) (lf 3691405347) (lf 9150593986187708924056) (lf 1720444884026638398)) (node (node (lf 1243039678253408260) (lf 15301640259) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 1441187618644951072) (lf 1585320401457348688) (lf 3359011)) (node (lf 2214846491) (lf 876623) (lf 132506789404873) (lf 3277139)) (node (lf 11879637157) (lf 14430150867) (lf 9372022478413690945710) (lf 3424627))) (node (node (node (lf 24740957921293) (lf 15301640236) (lf 24740957921293) (lf 24740957921293)) (lf 12752183462) (lf 16846151899) (lf 3293443)) (node (node (lf 100615985504407) (lf 14228774996) (lf 100615985504407) (lf 100615985504407)) (lf 97926090784102505085681668) (lf 1013431976446263456) (lf 3178801)) (node (lf 12819095703) (lf 5167947789) (lf 7449960547) (lf 3195229)) (node (lf 10994736874783114616866) (lf 990910679573217476) (lf 1085498367919390896) (lf 3383707))) (node (node (node (lf 1695903) (lf 131953610063926) (lf 1695903) (lf 1695903)) (lf 11585104749883086422042) (lf 14832853205) (lf 3195149)) (node (node (lf 10330428896601853558792) (lf 123159530176596) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 127008023060679) (lf 1603340847750594628) (lf 3375425)) (node (lf 35736342700049) (lf 1695943) (lf 13429720636300764741676) (lf 3195235)) (node (lf 11068532859376786243596) (lf 119311441649815) (lf 25233924152) (lf 15301640199))) (node (node (node (lf 14026940553) (lf 548928) (lf 14026940553) (lf 14026940553)) (lf 69823216672815) (lf 105785658228184424664121374) (lf 3408153)) (node (node (lf 14698143899) (lf 139653010145376) (lf 14698143899) (lf 14698143899)) (lf 114912455614601) (lf 1612349146651181094) (lf 3424585)) (node (lf 1351717) (lf 123709085556937) (lf 69826438324327) (lf 3506539)) (node (lf 16040452263) (lf 136903762043033) (lf 2089211) (lf 123155503644696))))) (node (node (node (node (node (lf 286727) (lf 139648178307096) (lf 286727) (lf 286727)) (lf 62126769446959) (lf 119311307448473) (lf 2056429)) (node (node (lf 1237141) (lf 14362001472) (lf 1237141) (lf 1237141)) (lf 139650796011694) (lf 140202833862871) (lf 3195163)) (node (node (lf 51129237069845) (lf 131956831289446) (lf 51129237069845) (lf 51129237069845)) (lf 119310502109321) (lf 131407143297191) (lf 3244363)) (node (lf 1368103) (lf 123709085524113) (lf 110621361574202983892762670) (lf 3309935))) (node (node (node (lf 13745036271621) (lf 17046683676) (lf 13745036271621) (lf 13745036271621)) (lf 34638441930775) (lf 6241869851) (lf 140204511576254)) (node (node (lf 1237015) (lf 13422420040) (lf 1237015) (lf 1237015)) (lf 1613893) (lf 1585320401323032608) (lf 3227943)) (node (lf 4228112411) (lf 1794253) (lf 132506789388489) (lf 3473749)) (node (lf 15637717129) (lf 1794259) (lf 1657386792662171728) (lf 3375481))) (node (node (node (lf 1671309) (lf 12214288438) (lf 1671309) (lf 1671309)) (lf 66524816023607) (lf 1810525) (lf 3449251)) (node (node (lf 118209782210711) (lf 15301640271) (lf 118209782210711) (lf 118209782210711)) (lf 125908377215173) (lf 6778806307) (lf 3424567)) (node (lf 18144022470681) (lf 15906513101) (lf 15906726115) (lf 3244383)) (node (lf 26941055131661) (lf 1761367) (lf 1007667) (lf 3539327))) (node (node (node (lf 2214731789) (lf 13422362682) (lf 2214731789) (lf 2214731789)) (lf 69823350956091) (lf 1008927827197329612) (lf 3293455)) (node (node (lf 720660063086346376) (lf 139652204838996) (lf 720660063086346376) (lf 720660063086346376)) (lf 44535120453701) (lf 130307497681093) (lf 3522881)) (node (lf 123705863954585) (lf 62127843418185) (lf 132507057823949) (lf 3506533)) (node (lf 7449485359) (lf 999917878962077846) (lf 16712007896) (lf 10200776728)))) (node (node (node (node (lf 2483101701) (lf 524316) (lf 2483101701) (lf 2483101701)) (lf 62126769446929) (lf 136904298930329) (lf 2089087)) (node (node (lf 115459056910484) (lf 16107044928) (lf 115459056910484) (lf 115459056910484)) (lf 35738356162593) (lf 140202699579551) (lf 3473693)) (node (node (lf 51129237020685) (lf 139654083887216) (lf 51129237020685) (lf 51129237020685)) (lf 8560262138234951729288) (lf 1071984270166769830) (lf 3457357)) (node (lf 56628540203047) (lf 8855378520966094717072) (lf 140203907735783) (lf 3441009))) (node (node (node (lf 9739988966106397196292) (lf 548908) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11437260579666835947558) (lf 6107586587) (lf 3187075)) (node (node (lf 47832447049751) (lf 123158724870216) (lf 47832447049751) (lf 47832447049751)) (lf 55531042054213) (lf 123710025179297) (lf 3195179)) (node (lf 6375858207) (lf 1925339) (lf 136905372803273) (lf 3408215)) (node (lf 127555161342088) (lf 1531274456545771588) (lf 1657386792527724592) (lf 3473785))) (node (node (node (lf 385055) (lf 12214460470) (lf 385055) (lf 385055)) (lf 34638576115739) (lf 53332555767885) (lf 3522821)) (node (node (lf 31337759301653) (lf 16107044943) (lf 31337759301653) (lf 31337759301653)) (lf 125358554284229) (lf 106993846205060452603936802) (lf 3211577)) (node (lf 53330676293663) (lf 14832738445) (lf 62129722712165) (lf 3342687)) (node (lf 59926672416805) (lf 1540282755446358038) (lf 1666398938913718322) (lf 12214255623))) (node (node (node (lf 5435957257) (lf 14362001466) (lf 5435957257) (lf 5435957257)) (lf 69823350956079) (lf 53332690034719) (lf 3490065)) (node (node (lf 972865490711117960) (lf 131955757547606) (lf 972865490711117960) (lf 972865490711117960)) (lf 1477220814650114056) (lf 1044961022799544484) (lf 3227973)) (node (lf 123156108132496) (lf 53331750363153) (lf 1957999) (lf 3424615)) (node (lf 7449600047) (lf 136903762043093) (lf 16712007896) (lf 10201071640)))) (node (node (node (node (lf 4630683653) (lf 1695772) (lf 4630683653) (lf 4630683653)) (lf 16174686353) (lf 9150593986187843240088) (lf 1720444884832075870)) (node (node (lf 46730922074117) (lf 14227767363) (lf 46730922074117) (lf 46730922074117)) (lf 1441187619047669792) (lf 1843297) (lf 3490079)) (node (lf 10478164980977407000588) (lf 630851) (lf 128108608659657) (lf 3342673)) (node (lf 15503581351) (lf 6107603027) (lf 140203773452463) (lf 3539313))) (node (node (node (lf 13490069641) (lf 14227767340) (lf 13490069641) (lf 13490069641)) (lf 11437260579116744491030) (lf 16846135515) (lf 3252619)) (node (node (lf 10671562903) (lf 136352864600136) (lf 10671562903) (lf 10671562903)) (lf 46734412128261) (lf 1013431976714764496) (lf 3457325)) (node (lf 12819112095) (lf 6241787981) (lf 9150666052579048063176) (lf 3539287)) (node (lf 32438613270563) (lf 1531274456545656852) (lf 132507057660081) (lf 3219847))) (node (node (node (lf 1302673) (lf 123157516910646) (lf 1302673) (lf 1302673)) (lf 11585104751532957909034) (lf 12839366271999406604316) (lf 3211529)) (node (node (lf 31338296188937) (lf 17046683727) (lf 31338296188937) (lf 31338296188937)) (lf 98530627489893313900199942) (lf 128658297356515) (lf 3506491)) (node (lf 35736342732817) (lf 778319) (lf 62129722662957) (lf 3490145)) (node (lf 11068532859376786292772) (lf 122610110882003) (lf 16779067602) (lf 14227767303))) (node (node (node (lf 82209907429036952849055752) (lf 16107044922) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 69823216705591) (lf 69825364451415) (lf 3227927)) (node (node (lf 1270046982769180699) (lf 126458870415456) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 119310502125765) (lf 61029808365607) (lf 3342663)) (node (lf 3422871587) (lf 101553901283135817486237712) (lf 69826572574823) (lf 3359083)) (node (lf 16040468655) (lf 123709622509721) (lf 8523833403) (lf 13892780056)))) (node (node (node (node (lf 188423) (lf 15301640220) (lf 188423) (lf 188423)) (lf 3959840803) (lf 1794139) (lf 14093884496544365527102)) (node (node (lf 1253525) (lf 15435874371) (lf 1253525) (lf 1253525)) (lf 565315) (lf 12986944728738600452128) (lf 3391779)) (node (lf 2214846487) (lf 745539) (lf 16175145191) (lf 3293523)) (node (lf 11208532105) (lf 14698586323) (lf 1974385) (lf 3473779))) (node (node (node (lf 24740957888517) (lf 15435874348) (lf 24740957888517) (lf 24740957888517)) (lf 12752183446) (lf 14967070875) (lf 3326211)) (node (node (lf 118208171548823) (lf 14362001487) (lf 118208171548823) (lf 118208171548823)) (lf 97926681079912863791333380) (lf 1013430876934635680) (lf 3260721)) (node (lf 14966579351) (lf 7315628109) (lf 8255299691) (lf 3244381)) (node (lf 10994736881380318601250) (lf 990910679573217428) (lf 1085498367650955440) (lf 3408255))) (node (node (node (lf 1695919) (lf 136351656640566) (lf 1695919) (lf 1695919)) (lf 1564735) (lf 123709890928845) (lf 3162383)) (node (node (lf 10330428900450345598984) (lf 125358553464916) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 117661570236615) (lf 1603340847750594596) (lf 3408193)) (node (lf 53328528744465) (lf 1827023) (lf 132507057873125) (lf 3375461)) (node (lf 1433647) (lf 122609976631495) (lf 25233924152) (lf 15435874311))) (node (node (node (lf 11879587985) (lf 13422362688) (lf 11879587985) (lf 11879587985)) (lf 69823216672799) (lf 105785658223678075989245982) (lf 3424537)) (node (node (lf 14631026843) (lf 126459138850916) (lf 14631026843) (lf 14631026843)) (lf 128107668906183) (lf 1612345298024710182) (lf 3457353)) (node (lf 55528357404707) (lf 132505178579145) (lf 69826438324271) (lf 3178861)) (node (lf 16040583343) (lf 123709622493385) (lf 2056427) (lf 125354526933016))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1832025c02713de29dc40287f90096003400880290fe601ac0378a3d146e1ff41f987fb072a0ecc39286470d6a1a3439186430f521c8432987bb00da018c024800f0016009400080fb070a1fa40ee81d50232153419f84470b7227a42b786330c1a19d42f885fd0162201c136861881f7177c1238a810fd5012e4f7802700220034035806f147a29dc40287f9146e1ff401487f300da018c0258049001e002c01280030002296c12380b10fd619d431986870d5e2a041c287e9150a111c08c868f0d1606fc32180fb0dbe094414c4a85896e12fc541c13902d52a060538803150208ec0d781f504312a063fb80a703320654400806114f6201c2bb8a7f8b5a1e3c53ec6470f56176a53dc283047d296e4f78027147a29dc52d880494f30d2c1a4860c94ef009c4f780290fe601bc035800d0022294c53ac7f90bde102c51b87fc94e7103c2f74a718bfa1832537c58f0c4929b620683fb11ba1adc4744a6b94260a72534c4c314cb13844ffca690ec127e601289f893df27bc07880a7005200944ff89f313fa22ac532883094d3190c533c7a90bb5299651e802900de01b403580270092003c00680110016000451b88af07ee22b41ca83b30e461c9432186470dbe1a3435a811903aa11544f486330cea02c4123886714c709841494a6185ba0f9252fc7af128a293a52ec3a10781296e036806b142127fe4f78a3d01e2029c037806d00d6018c0068011004a27fc4f94a59813e039a52bc96109fd27fe20689f1013e039c047816f072604dc11f8a5710a6091c14e894f13fd295e51b83b310ae1c8c12386430dbe0a4c130887094231b9c14e4a0588a204624f7c02500160044006802900d6029c0788a05116e27bc04f80eb011e103c1c98a11115d281650289f3082210344f688fb072a28462288a110765295639287ad0d1928f60138a3d0fdd294e20285ee94a310344f94a4f89861382526c7650f261c9a525c9c3093d29260fa8a47826e0182522c35b06ba0c42507ca0f14611a4e3288692947b00a451e887e925324a43b04a3d814e01ac00680110016009451e4a438f1a29063dc8760947f287c5184a3d93ea03c404f80eb011e10341c983b30e4a191c346811908a22222507c72508a2283a51dc311061e0d0c1684a398baa027c0474a37946211445104a35894e28ce32387548d6f0e541d9468f83aa046435b87930d1d25fe24383e28dcf1b9c4bf85dc946311441db4a2f8f6e1a1a516c6df0d671ee43594a2b814627ea514c5c90765289e29a8a22944b224420889f2944710442f74a21894e270e4e18722943f28542f0497992f21d8250ec7610c861b7c1494a1b8ec2190c50cc7a90bc1285e3db86ae942b24e43d44a1392f21a2a508c725141f191c3468118941b1d84321878d0b5d282e4f888e493d3012c00186af037e27a2504c405140f14d42f74a05940227ca501c3950b9d27be4f788aa9403104420388e493ff104420385df11c927f605289fb8742023a4fcc0a713e51d8e3d6876293ef100c05283c493eb27c444249f3813e03aa4f8c0a5080e03aa4f7c9ef081222da4f7c0a501d527b620883fb11e127ae2968185035906fe19080f5037d27a63828687009a012400280fb13cf06ec19146a98f0a1aa24cdc563133527964cb829893c714ac2f449e18c2e277e4d9875093bb0fbc2f549db8f7a1e2a4ecc2770c35275e11880db0d871b0c3de867a93ab15e42b889d380aa0c8c33089d18f6e1c124e7c29712ba08c24e6c461077d272e28a85e8939312844e3c6e50eaf1d643ab49c5881217b24e1c7b90ea527061ce83e4937f26cc3c549bd830a26ee0518222932f265c3dd476f8f5a1dba4dcc0b9047d263e05284610806263a4dbc52b0bd91b3632886cc936b11440ad84a093671ef43dd49b18ede1eb43e049af8f5a1eaa4d6c3a10bad26ae32387ab0bc526a626885190a15269e4af87a6934b11c425049a38f821b1e3d686c69343066411e850d0a1e13540ff859a933f1f044cec7ad0e61266e2b5833093330e7c2eb49978f7a1b724cac39d07c1264e3dc867c932302844c7c3a1077d26360c2898b813e088a4c4c16900c1261e1a78046930b1e642e7498380aa00c432f87b50ca926061d283e88cd31bdc320c0550c8219a24bfc6510f6525f615383b2927724ec1d8497b842e00cc0d747298c9a1ca24bcc7b90dbd25de20485ea92eb0614111497392b61e9a4b8c24712df09844b6c15b12a125a60c3896892d70e9c2eb496982fa06aa4b3c44501160fa24b2c4d70bad258e27e89618ebe257e3de876a92bb1b744adc7bd0d85255e0c2895692b3021c12049578a52085c0d8807d0b81255605c824092a714c42f449518bc20a5c4a7c7ab129b1eb4370494b8232044c01f80f31293002402a86310f6e19824a3c0090c6e18d24a2c7930ec9250e395829312831944373493f88ba1194198493d814e08c249dc6df12731ee43914937859613aa49ac45b08c60cc2499c05700b20a120fcc1f9038124c6230860c925f0614276492d8716085c2df492b86461c2c31fc0090c8218fa494c7b90f511af602a82130cbe1ed435e49278a3e06640d7492590ce21cc43682af075d248e2e5822e924302b41e8491f831e15e427e491d815e11cc135891b879e1734118491986d2114c2534917889611ac2504915858e0ef2489c20b0529) (ReplayFast.packedGroup 6 0x17f44498ae782a6209a572c5d3080612fc1a183bc95c714842f34a5b84be098411e8860875717f41d588b914b62b344884ae18e562abe4a0829894b717f446c84a3075622e45578a5b12092abe2b58185155d2b7e0a98a1095770904547c0870445296e2fe8a8f100e2aec4498827108a054c52d890f15bb082c5084adb8f4e177a547cabb151e2b660be898a95af25cc2f04abb8bfa2aec4494ad583322a9a547c5fd151e296c4874ad384be09845694a5b8bfa0eac45c85330bc21eac32386e1112621ec46c84a306fe15a42ff8609104e16e42e081f70406167456088fd14b60a4c345825f15a72184568c1990479296e0a2815314b6201a560c15b14212a3e2fe85e50f521eac32186470ec21b843c78ac10bfa224c1d588b910f629d44858525108a174410582950b5209842b78a8f10c12b3629a85e89253176c4948a748e470e542f08a1507610eae2fe88d909460eac482856b159a24443048893104e1c8c4224acf8a2613b2391c5d1030a13b427882230a520a9c1a18091121e082c2ed87a90f56190c32387230dc228c435b88fd11e62b3c5288a1105322184125825f047e03044034acf828a054c25f83f7100d2b362fe83ab1597278c48245e3938e129a1d5c5fd075624442f185e895930db425347998122088a31ac0c504810eae15785fd11b2128c19988a50fca235c2f888270bb61e9c3d486530c861e6439187610c6a05f4111809107552aee1258247100e21844c58a298c02174c11080b9047e023c3b2c13b01fd178e15785fd0eca244455d88931452190c3d48ac90342178c1258247100e25544304ac9855e1d9455d8222945317f441388d909460ccc45287e511ae18d431bc17d044518d63b087231452138404c85c9098a131c00483af0c6a113431b87078e0e0c8a562c153052d2aee2fe89111576190c3d485fd11261784125809f100d2aee04885fd11b2128c19988a50fca235c2f887230ec21e6c51483ab87660edc2e485cd072e0eac422818102fe154c4954a298e461d84514499393261c8a3b2c5eb055e17f456287650c921c9c55d8827012a201c20783fd11fa23cc2288ac7872a0eba55dc3b7157623f42288826958b0abc2fe884512a6148c487890b0aae2b0e26184dc9583155c4224a0389860e541d98a030e421ef43cc4abf855e139255ec451156d28a651484e09577102c1fa88b911e62ae615786b6956f0abc1db4ab584160a72559c3fd0bd52ac620785ea955f174429684ec955b030411f4aab8a3213b252dc40d14b51c262b584ec8c770c8c31d87089553179406d87b10d071d6434149358ba2134c49a860c954f090411e80a704be253606d8293129a19fa4c4c16713112a960608240953b117454e4aa38aee11c42d683cb0f161cb63de872c954304e403f8060953f028c1e14a9d873e0f0a54dc481096d2a662c58a978ac216e254ac3a507c12a4e1cf83bc952308540304a8f8332142a537c5fd14dd2a3629985c095170b0c1de4a898ac21c0a543c38900c12a0605d83e28e0715a4198462f8c5e1c0c19143ab8b9e0eac26e4a758986137a536c22f031e06344a44a6b841e29a61b985ae82e30b8c29282de82db05b402b817094c714ec29e84dc94a70e541e74a3785de01bc1764a0f8b9a0eca4fcc187033224244fac4c309f927ce2fb825693cf171c30d47258b2608542df46b58f5a1c92348c27704611a2e1238a628d0f0e4c1f1402783f606ba002c2c709d500060138001000a1fba326c5770b4d18ce16e83e880971c14191400580d6009c000800b001a012c00281110fcd001634586430dbe009c000800d00d601b401487f3002201bc0538005100a0a7414c824704be08fc3f5442784ce1fb2002c535000a294c3fc400f8c9a1a42002c535075229d43f340018096029c0358029001a00440058025000221fc4fa89f113e60014507880e800b203c5368a550221000602580a700de01ac0148063001a004400580250002204c088868d0c8e1c9400288ab014a27f407380eb0266100c0b74005946e1adc45788ad07ee27ca000c9f907f6103401280a713e21a1c025806f00da01ac013804d0092003c00680110016001400084271032207440d86b714221c8c39282470c86191c05887530d6a19d425284a7101a20243198421089e075438289e6884f0444345868d0c86191c36f872514d2109c14c824704be08fc4294a69946e29b2528c247142128962438626943f09dc4494a0b88e2186a343c04b00da01ac014800d0022002c01280a70d0e289443f468794d21a1c088868b0c861b7c05384270532097c113823f10991a1e0538a69144e282c088868d0c8e1c944f9840d076e114447d442794d60442025c027084e012c3f3442f84be0a62213c025005201ac03780a7009629a40138049102627c440c842f0e46190c3a98a1f084e091c4074427814e000405886750c661a1c07c842714a2207253bca7905a129a64098a271049296e1be84be894717fc3008330884f10b421384a2943f287c2174a3d870a103425f442f8096009c024800d0022000435b80b30cea18cc34380f9085e109c1da49db93b61daa4f7c19500c127a610a81ae8f77134427546af8f721a2a025c029004e003c00889ef0fe6012c292852d0a6a20043ff8a691009012e02580f1014e28aa347c56509d906fe2a680fb888e)) (q (ReplayFast.packedGroup 6 0x13542a5475d89a6175a3acc34d06960f0a3a6c4c505111d2e26382888e87174c1e046db8c022c020b8c35d02e10b8e1ae82e285bf0d7416f42e186ba0b8216dc35505b50b661aa82d885af0d5416b42db85420b6a16cc2a105b10b5e15082d68d831b6c36046ad8db61ab21cdc74d073501563a6805480131d34004465b8e9a196a39ec74d0e951bd63a686f48c731e1431c469d8f4a1a72353c7a50d4d19de3d286768ce71e9433946f38f4a1bca267c7b7099d1a563db869480971edc02546318f6e18c239cc7b70e791bb63db86ec8ce31edc338465d8f6e1972327c7b50c9d1ba63da874280371ba400d46b98dd21ae2387c7ad0e1d19163d686448dfb1eb437e470d8f721c32335c7b90cd51b4e3dc86d28ccf1d64333465f8eb2197a31ec7590c791cd63ac87348e031d64380469f8f261a7a337c7930cdd07c63c981f08cdb1e4c33646638f26198a38fc7930f211c763c987708dff1e4c37f46a18f7a1a82218c7bd086105ee3de817a8b9f1e7c2e7471b8f42173a38cc7a30b9d1c3e3ce85ce8e1b1e6c2e745438ef2150a35dc77d0a851a863bb85428d3f1dec2a144cf8eba133a218c73908610e6e38f839a8d3b1c6c1cd46978e3a0e6a34ac71907350d0638683408cdf1c3c1a041f18d7607c20bdc69d02f519b6350817a8cd71a7c0bd41318d2a04c2333c697026101de33580768cc719b403b465f8cde01da02ac66700a9193e32f80548c97198c02a401b8c9e006a322c645003518f6325801a801318f400446398c720022599cb2716652b9600f8ae48e0b0d643824af5854a2bd24c1c01d13052c662998b1896030e7c580469184361a424f5c03913d5064601081908163007c05841938042064a1cdc2a30735133e15284ce8b0b0d642c2437786a60dda15fc29f057d160e1ac85828b0f0d642c3447f86ae11fa23dc35708f511f61ab847c85830a7c16042bd853e0af2018c01d006100be00e802e85b7008c16d42d980460b6216bc02305ad0dd61a9837486f30d4c1bc437b86a60dea05ac01f016902ce00f80b295430d7c550438f86b60e3a1c6c35b07190e461ad83908b330d842cc449386be124a2cdc3610b3512561af849489230d7c248459d86c216725abc57713e92d5616e850895ef0e5405683ce93a30b7457b46658cca0152191c47b064627443a24143810e050a318c631001118ae234862a96a71ebc4a284e48db31ba436c46d18f7a1b42524c07f14912ca6062823e930b121c1c283f3096d0a263de8984850f0a2402d82868e0b0c8c2c187050f6e1e0235fc9b30f4d1a6e35f87850d35261e4c38b2896a3031c11f4437886e10cc3134b4f81820f9a5a6c03901dd2d2e1a2834d0b792d2623c847713a52d1e1d683ae8d331a6402a4b45893a0b9c1e546998cbe1ed434c4b438ade16ea5a0c5950c492cfe2b785ac8ccb1e143324b3d90e221ec238886e967714742c785be967300941884b0d872a2c342ef43ad8b920eb42704b37872a0ec24f7c23f047a02f44f74b358172039a599c5bf0b820d342a28330966310d421983e0965f00e40764b2d85020a0c0304b2b8e5a1e9a594c03301092c9e1b0835b0b7d2c962e283ae96470e541e84b2186da16ba58fc58f0c452c762688b0a9637029c23483e29633085c58bc037035d2c561cc846b079518b63da862d00111bbe3d286ee9627078c1174b11807206ba3d5c7ab0f5a1e3a587c0a707a119663d28658961b28541d74b0b8b1e1422584c2ed079628ce39686f88e6328cc3984b078a6217ba582c3c3078a0e7420d470b8e160c8a4aeca2912ba0a5a581c39d07da0efa580c45d08892bfe1b782f0948f090411f81fb148d2bf61f1830107d128d62f28a350f552bee1ca82af0766293426e4af9882214d457bc039061d2bd626484cb12552bce122826104360a4c4ae8a2895d717141d84ae581522522561c18704812a7e1578ac294b70fd42f54a29815a08c249fc2d509fd1dae0aa84a68ec3028c473467f8f5a19fa342c2611589190e2fe88d90bfe0eac473893f0946174c2e8864315d62412321c5fd11b217fc1d588e7127e174c321864781460efa321c5fd0756239c32388fd11b2128c3b5890f0ad219244888a29100e224c12583810bfe24fc2e983ff07d60b7c2f087a90c861d8405183c3054e088c2e8817d149e242c28f850d033a1702328c6510d09194e10586528ed717f432388fd1452201c57283ab11ce224c422820b0c922444329c24b1421192620085ea8c8f2b942fe83ab11ce21ec3238911153e14d429585230a6222e4482890b121e0db426189dd11e60b5444988450aae082c2d7878b0f22194c324876b0dc613fc14c818714b519863308054953f17f432385e91221191e2fe88d90bfe0eac473893f0ba6191c54f4af184962bbe1058ac08c8f17f4514880715ca2364251887b0bfe0d2c1a18893104e21141258ac10bbe080c10587ab121e191c2e085bd0dc2147c14b859d03fa296a576c5fd11b217fc1d588e7127e128c2e985d115d715ac16483c3044213c2574c2d515a7130c27d4a298bfa2b9444985fd0756239c2e988d90bfe24fc05283bf0812244425183c3059224142ed87ab0c8e1b843d486430ec20a9c43d822302fa293c4858a2915a62184123829695cb17f446c85ff0756239c49f84a3028a2ba44038ae511fa209c0ad889295d3) (ReplayFast.packedGroup 6 0x15dc5ae861d0be62c02643c5f513a532162e484fa9907148c2f64c8189aa175a63fc45d077d31f629a82e098f717d430b47ad86e61eb263cc0ad145217341e74c638b92138a62dc95f09f507de2e085b903ee16725b0cbdf0dba1cb44d98b3d879e17145054aa39546254c43b4aa390c62a8c105882a95472b344338c7718b621c41b688630b3e2a8c3f6816118f216b43ca8757094a129c234844718c6183c59e89dd10da2d844064c6390f6190c31186270c1a15146314c7990c6316c4388aa30fda0584566886718ee21d41b6856f0aee21ec32186230c4a11a412f84a5155f2abc3ad4aa398ee21d42f4852b10e6130c2f58acd10ce316c438836d12ee0ff4436886f055e0b541ca8c7516122a8c2b78469167a190c3114c778a4617a263ac9db0b5931ce311862508d2097c25289c7053531c6234862298df155c2d44c6d92720ec2635c4710939276e4ed84fa98d313ec3b9876f0e6a1f041e585c51831319e1b68a21812a05542288a2098cb24e43974c5b98b617a2631c1ff0b31317e26e8c5d949a0eba62dcc5f18b6182c324886d14b621bc2a6853510ce3174295887298bb0b541ca84c3055e2bec26e875f0ece1cb438083d107960bb4177846906c6033425b840f0fd9316e62d864910d9316e62d8c5c98c304e424a4c5d8bd217ac207840b18ba1fb262fc52310e931764338a5b10de21cc40680950a4621d4617853110ed264e4c980da924b0e541d4892498b721ac49a852b125d2dde228836d02b62dda5bcc3cf16f2036a62cc91f15c9315e1ce85d698ab055406d4c53869213ca628c7350ee5313e2a2860c96ef129c5bb85ae989b0efc1a482cc989729e41664c1b9836188a624c4d10a19311e3218bda988b14a43474c43880e0f02620c26b187f053c14b4c3d853216bc61dc71f0dc530e61f78994986f07ec0fe8624982328a46088af69523085c5484c3580562522619c3f51863121c54a4c2f855e130c16a8afb0d6e1c84393895f0dfe13ec2d082ec985b0dd42d54c2b85ae30a637987069443288455b4c27870a0c4a612c71d0d911d0e3a183490ef5308e2e3861898430e644954c1f8156252260ec21d0c612b5e0568ad7046913be16384ef0baa0f0260dc56f09f530662388616982f0edc5ca82a913a530561fa85e6982713742e483ae98231cd436549e193c21272607c0c5074a2982606c6ff0e4d27560798147022509d62d785a906e60da44ea427384ea09cc3254c0b81ea2eb2604c6bf0bbd301e35f861a980b047c09684a0823b099408e82969807087c263870c823b047412c4c01898a13725ffc57d09f52e8e10d80a917452ff62e484fe97f7162c301862297f31c1c263894697ef1f2c40889d297d3121c5f44bf584ee18622bfc57f0c312fce3f288a513a52fc63f088a113a52fbe151829f075d2fb61a983590b4d2e365c68bb513a525f6048897c97d7231c44e87dd13a5253e4a7829497d30fcc25c4be78746175a5f2c1530ca52f8e2b884fa97c3086c1184ba384ea08c25cccb99174615540254bdf82c20a5a5eec8bd06612f6e2b2860c8e072f543814bd98f7215a44474bd7814e2b0a5eac5650ad62f4e46883308e072404464870297a30e1425d4bcf9046159440f4bcd814e08fa5e5c27f04fa1982251c7f709452f260ac84a696bf16bc5af83730cc12f1e0ad829697732eec5dc4bc58892128200ec01f003a037a5e1c46f09412f061a983590b592efe19b8335076d1d2e385862f0c7e1bac10f874b057d2ef61a9835709492eee1d8833b07652ee631d874108ad1cee5d7864f0cca1cec3a4847b072a1adc1d8833b08ad2ede1cb80f5089a2ebc2184bb585460a7c1d94bb38bee2eac28b80da9763053409680da975f0e5c21083b0975b0e5c224846d0861145e2fb812d0a2d2eae09081230c352ea62fb84750a2d2d7e2d785a906d22d7a5d3c5f704f215ec30c4ba5857618c25d1cb9909ca0ad402546a98ade142a344c70f0f8103e62fb826104360a5c36e895b0da226cc348822f13e609645ce861b0c3202a40f68175085a03e40c986a90d112e862aa8706973f099c30d4b9d84ce2dba5b0c15508a20db45b04ae388162b8a5cdc5770c2d2e662a784c509bd2e5e05380da972b0e5c22483b08a2f09ec30d42c5858a145c2754b9381e211a422249bf937e16a25c8c26715892e3e2b78624971b007c00e80dc818f031c1f24b8b84de09c43254b8986ee18bc3884b878376274a5c2ca410df52e0e3b484e0970317dc1338a0a96ff15142cc4b7d82c2054c40e4b7b90a20cc25bcc72d0cf5031e063849307c12d865b085ac96ef1d5c3ca4b75812a11441d84b73811a175a5b8c5f714152dbe2fb8b5c96db142428681fd0b352dae30b899f07952da6224844f0e152d9e2fb8267052a2d964cb8b5c96c70dbc1b28b0096c31e543ab84a696bf15cc0254b5d8aee18625adc64b0de60b625acc4c309fd2c06236847513a505ee0db84cb02f51ef641a870310811ee644183308f6f155c55f46818dfe1a023dac0a70d211eb61b489d28d63002435881bc8a37146c2f447a583761c123d1c46909411e863a4847a8f3f097c23486268f3b06cc4a4466986aa19a416d479b841616ba3c9c4d10f2313bc276834b05951e1601e836f0cbd1df62ca85088ef7174c1df47799136230c3ed89488eef19043a747718b2a))) (q (q (ReplayFast.packedGroup 6 0xbca6b4c22909fd359e15582b3125535966b684e09ac711c450585c50795346e16a82af0986033c27f4c0d848204f411e40cf8eda1dcc49c87350d6e033c5914a4b9116091442c42918a9a16ea06ac5c11a4216fa069c95301a631dc2f58291159a223c12280d510b928ce446824510b5150e10d84c3031a06dc0bf84ff0cd61db2256c3d10e6a1c6a1ebc5710376150a069c9e301a631dc2f5859f05222b34445824510b2035625683f507de0f5c6b840d38bd631dc14889e3159a35cc6af80d301ae3034446884905aa02b45258889080235d41578c2f164603545194a4b911a0b5426185fd0b3e125c1b684151496359468d86270c4615bc0ff84fb0eda1dcc520888d11021f4c43e85fd101e20b40aa8d629a3711a424889db02822e3a606cc7701a6035c2fe85eb0b3e278c122885b1016130c16a8c5110a610046bb836d1ace167c68d8c7494970b5406780d51ad1035e443824510a9034e2f5859f07ea0fbc6b884691aea35dc0698d3d048a352a069c36d01a6035406b8a4b156d034e1b682af181a0bcc06986fd0eaa127a6bbc857048a2222606c2af06da303455b4d7590a609144424d718bfa189c31181ff1ae135ce2fe8c770bd6167c56684ad1aba0fd41f783d70c4635c62cc8329065e15146b843d78bd60fbc1fa85fd18ee278c24683d70bae135c19485471ae3119c30644ad8bfa349463b85eb0bd2278c6b88223034206940d3823d04820a0c596808d0bae135c194832f0a92011c31184ad092135c663b85eb13c635c2256c4af095a02126b8c5fd0146022420a85d709ae15242a38623095218326b7c557187935b639a8766987b05841b68c3c9ad7135c4cc4d6999561be4396895f18e1358e05682d50aae0db42cf86830e021cd406c82ed12420f4c01582ab08d229d4311817f0b3214e46104c7189f60f4c2b78c7098a3025461749db85aa02b462884fa852331dc400895313c62b343ff88030fe6358c14885570fd10a463f988030ffa0db43f785fd0ffe130c1488a9f0ff227743fd82d513b6359e2b786250c4605042488d65864e0cbc22e856d0c19276e4ed85a685230db43b387630eae1e3c2d785a7052215bc6388c9e9ac717ac2008a5b0ff21fec3f382d5072a0abc26187f10f921fd43f48557153e2e143af876706ce0dc4396895f0e522c8c1e584fb075e04b42b88579089a274a6b0c6250c4605042484c4d989a0f026afc87f048a213210cc1ab1a1e08626aec195050208f26adc4c3055e1ad43b18ab709c2356604886369aaf15242eb4d558742021c1e14bfd97fa0f426a9c1750321354613785810c31030e0618a7a98db056c2288c6c9a9f056c3f34d4d84ee2dc26a5c451101d352652184de9a8f021c11f4d4585c60c326a1caa318ee2df42fb826711ee2d965b282989a83102c5034d3f95462e0413389e48d1317dc5c0821b0d111a3e0c2868e9a7b11444054d3b861a34e61a582d09a6f221c10588389a6b221410588369a672234105883e9a63222c105883c9a5f09dc5b74d1b848a346a696c893048a2182695c7510e5a294a5e5cbcb0cc211d430d4d298bee2a8a636cc6d0941089e238872d1366294c1138a0a9a4f24e459b4d2586c20d7c3114d23841620a2690c5450b39347e10d8277046d347610587e89a3720a4105885c9a3300e40d843b585460a7c1da4d17806e06c268ac87904ce2242689c47111e127361f589cc9a23120c30286269a1f06ac03d81ac86030c0416f4c69902e0cc25b5c2d508e231a42e185c916d5301e12385df04da301a4cdc8d513352a2646a8a889a1b149416e850e97cf18145f34d0b876634262e484dc9a0f112c23684a09a0b061c0d44d0386da12725fcc4c517f1340605c89f099ff03041f889c099fb112c236849c99f718b437582bc99f303bc09a80ea99ef079425384a100ea04bc32547bb8a261eea67ac58909aa2d52679c58909aa142a678c0b701cd33be1c285be950f2cec6758a86963b144c58e4ced890e188a675c58f0c460504312406b80de01ac2524ce986c616fa673c5330b7d286e50d8a7499cb14cc5994ce3806e0c32670c203035d337e0b0829c98fb148c63e4cdd80b200ea23ec74508f9336e1a182ca984b02b416a8cdb07a217342e48233184a13fa66dc7370e661b3438e82330b9613fa66cc5cd07a1335e30d89df094133560568cd385aa2c8a4dfc9bf0c3133463df8a4109b9037606e8ccf812e18c2666cb5d0aee26fa5c2c4dd170a0bb2665c76d199324e41d74caf8aee32ba584c2af1611331e0a280e68e631cc424e4cc58e3a1c9a661c0a70481306e2348c1a99830e6423b857705aa2daa65fc26f04e2274a65ec2a7078532ee2bd857313a528ce51982ee99730db43264cb792f20a6265ac5230a1d32ce0cc82e2930303144c04cb1830e1402606cc0d05e531b6636875287f30fe45034caf96ba26c42804cad814e2c8a655c2d505e12d163ab8b45075d1cc639883ca995315dc5694ae98aee2ba2653c17d1375329612385dc99470c2c650c2a709b910be0a2842e98a331441e94c9f86da129264ec08707c9326e5ae85c309f52cf636586c70e6a1f0459e4c99938e129264bc19904813256076808701dd270e4e183ae990f17cc6434c93872a0f2a648c2ed09f6257c37c4c8f84de081c14d4ba18a9e2e82646c0a701d9322e1ce83bc9913) (ReplayFast.packedGroup 6 0x26262c7850a92c303d44e9493588ca1ee246ac16119320a5a466c74f08fd0d6e1ce835a80bb017454348c980ba2a42198c05d0661231602e8a489183017459648bd80ba27ba454c05d148d220e02e893490d701744c4485180ba2682030c05d00c1205e1f98c0e8fef036c58d8c9e8d131174284c4651b390d8662583bc86bf066431a435d80fa020c0d7435b87da2452192c5ff0c023672063c90911e2217c6af88e5116e0b741928995018e10f42eb433789420cdc252432b88ba119463443258baa0b741f68a61132a031c21980d680bf2424298890680bb017402f85db11a9017e1ad835f06ba231402f88bd0802364a02fcc77119a0cac1ae88c50bd2017c3fb83250a5614d446488a918a2205a02fc05f064a0d6c1af840f118229cc63b84b7115214ac466844708c20b5446488bd19520abc1ca8cca86bb0cac02f888306ba0d844b088cd182e148c2848851098229143fb89c5117a0e54344886a948b25844668c1710a20cac0568a44938b148c4e24a459106017c4b088cd182e2144136835d06c232d40c3832b1486347c4354a4388e22cf24b0c32500be0cac6c88acd1151230629a841114890cae1ae835f118225841fe832a94432a7c52185a692c323043fb8a2112c22312510c35d06be0fd454a496187f222a4192836d06ba0d7c61c88bd13c62324510881680bb01744354835841e081c2a785551601017602e88d500be1e9c4af832518ee233441a885113c617a44648535195222a416a8961118120d6192805d11aa017c63b88cd0aee17dc3d389b317e901763d98941064a220c02e885110d620d446cc20b1bc501763d389b300ba017e54788d880bb21ac441832500be01743078b9d05162b444664de3848e098414a4d8985aa36226f0c2a70619377e2b9869e9bbb0dcc5e44ddb849228a24b0c35d06be2602351c3a11899060e5748961153d002600486a303052aee0c28aba9bb306644ac4dd785aa0f2a60bc1990a46305a4f2c9e516dd37561ca847118d9374605383d2864b374419248d1830a3112303c0b901d50cb60d18222864b0d841ad860711a20c942dc432b81760f9a192c8d50c0e23441ad8361110616f4192824b0fee06944c5432586b6181c1b088d10b7a080c195832d064a2a3c46c85dd0f6625046cf82670529374e4a785dc9b9b09845e344e982c61902182c3c3077e13a418282cc9b87086c6e14b53855e2d4c2f04b2794822a7a52bc4c305aa295c54f4adf89ea066a522c0391489181e44188d10c0e374446a832b065a1c0c41a8adf030e15341ae835f0a3e14cc0d088cd1152373442882230122028c4c088bd1b2e230256fcb27033a080c195832d064a088c6348adf013e1fda56fc24b15bd37464a988d08c0f181c41a4dc984960a52692c16112a1181e468832b065a181c3814a8f8bfa3492303cdc9119a153402f805d0c0e254c46a8dcd10a23494145823b151e373e0be89289b9b21ac441805f00ba0d7c1b082250436091c13082850c5223642fb8ca50f4e1ecc3d486d11282290412b8295038a29d26e5c15315e5372628f8c16941b0db45064d7791fe35dc47a4dc788160fd416f4921872a24826e2c3fd08220b7a6e1c277045d37061c983b09b7f16fc1a385ba89d70f0c582852709d536f62af8dbb8b1616f26dcc2af1a1536de0ff85bc9b6b186c0f786169b6701543c34db18abe13b2540c3a5150136be1368267108d36b6332867901691a6634c81648d871b0c1184dab84c221e26d4c39d193a3132354c1870d51369e2078b0689d717542754da58c86368e22e860c81f3091407c415f805a057a56bc24915ad2db61508b6c939b0e744e64c1786ba0d84287474b853e1d2a1dac3b5182d1cee1ab873a84eb2f0413a4cf7977a33da5b0c47116c1359e14f8d6696c70d5c5b14cbb86b232ea3d6c3530f59307e00f8c1e96930d5c5a44bb78bf62eda580c35716012db61ab8b6c81af175406b4cfb853e33ea660c5f5198130861518c2097e7235c5f94bf1919e2fc25fbc81517ed1e160ac8784981717ec605417b843e05ea067c0cb019d2b3e2688ace975b17d45d642c589a20b12334c0230cd133d628e8cf48f7715943dd4bd58ac62f523b8c6030ee11df626a877c9b4320d41984d9f90d60cc26cec8d5066121e65518878984f10346134be3872e18fc37b870b05ae2f8a38cca290d9a1c626cdc447075d366604380ec9b2f130c1ca82d5055e13fc662ccc50765365616a839509860abc270875f0ece1cb4380872907a20bbc1d980a7004a02440754d8b830e2d62664c75f09c11a0666486fa82bf0dbc0af82f10d02037a62ac0ad18a936261b682ec940f281c6264d77916236444754d5f91ca0e744784c8585aa3126396895f190a0f42525c199149530ae2a68ca085ff0fa417f83e296db11c42368c2a94971464624476f8ede1f045b74a3389a214245b683290a8a24da06bc087077d033e4a980d3159a357c6968d8b18ee28cc4f18a4b019e35dc1b68d9101ae27746ba8a211b11033e52d80d715d20b5406786491ae9364e23084b6819f0abc0674d918aee2daa6c7c0951579363626081870a19362e42e8245111d36264058245101d361e0dd86a09b0b0e841e14d83874a0314120823f011e065409d828a9b0315246bfc3a50bad35f61b78163094d35ee1b784a49af3130c49f4d7386de)) (q (ReplayFast.packedGroup 6 0x6c4325851f0cee242474b84c3075e1c6e394871a98531b1436586d30daf1d5c4f984a7036606ec5b144e3916e06a40d682030a3e0a644848d5b0dc1003e0be8221074a02ec04780f104b21b5436b86d10d6a1d8c00786dd075e045414c85c903a2138a5e5c20b16d32abc56449c79d2a09b45b4841305ca2f2c4f68471104a2f1c4e389b4979709b42ef87b312822f2c5e3881a9797177c3d389b30e5a256c1368471185238cc30e89e709f208ba5b4ce9504da032c1fd849911a61f8c45b882508a22f1c36e86df0dca256c4d989390eae26d46be8475131a240c15783af0b9a17141178bcb046112661e3826d01961264592c5df0f4e256c136869112a2056c406449992a2056c4068b25093239e2592c26d0bbe1e9c4d98ea712b63a143d887570f5224e45f78c051d5a2c9411785cd043a0ebc1d8801716d13ab63d887570f6625040b18d7d053608244184b259d4e2c941d885c517973a5c30c867903da1992592cea7016619d433c86710cca026c0f6801716492da631f86390c6219e4059804f009230145e585f316d13a9e1ac83570c393a566fe884910a63a9c4058aa31b5e3ab4583885d1a4611440ad82990dba26cc6058ba91d293ab61fe8e9d08e22152506c557041628343db4eab874a02ec2f68c7d07c93a9e6fe884910a63a9c4058daf108e056c22885f719ae11a42388a8110a93a9e6fe88291bfa217c424884b0f9e202c0ad84511b5e211c2fb8cd708e221541fd884d1d4e216415785db0f4e1ecc3d487b11366250452087570c320a6453184a7040a2d8a753c80b02b63a9c754c29914fa1b82753c1850406082c42e85290362039607282229d4b0b7c2874b1b9636186a751ca4f11193a86238824704da177c60387a70f62171c2e285f30bea256c39689b30eae08bc48e83cb0c3a12940f684f91d3f1eb42c187050f120dac3204e139c2616ea74ec45102b634a466b4681855e1a041764e9b9976321c30c4e99828a0a6274bc3950165270e66b84a10b8a270a74ac5f710961f3c14c86dd0dca26cc3ab8619174e15cc3d684a69d2715845ee4e9183c6079c611822e9d1f058c104829a9d1b17dc43c4e8b8cea02ca744c06f094d379622e8de4820f041c1d74e8784ee218a274c14f09d12c9659286189d0b007c01082348a2b146c28a4e838cee02ca740c2b5161a0cfc2724d8d843617dc6e18d8d0e1939fe0be84e09cbf01c472f4e7d8ade061c2874c29878e177c3d3872d136638c47198a0b06aa0b642f985f518521bc4227804a9cf720f415788309cf317dc6034e778bc20abc52f4e75855e293a510c57706da155c5104e738c0e39c601c8e6f814a1a8e11181850d4539b637f87ae8f23061429487908c0f027c3034e6994a639a2523c2d5148d39ae2508e519ca2176a734c3d305aa22aa733c5331cd1291e2ed8a470f4d38fe733883e9ba3206471f8e32948f1cb46e88a469cd30e241884e67907220c46c88840926b117449a4e65813e3982731c337122e274a730c0c101d603a403c88a89cbf01d42524e5d86c6129a72dc46d17891c3e38786d49cb31e042c24cc5872a0abc6628ae89caf23e42e7c4c315d21c742e74dfd813e088c05c823f0482067c07381371bfa0a2a72ac297052a01c410286989ca718c43528190948f26cc5234e518eae1ec2523c72d12be0f2c2e285c90c36291c27f4e4f94a6393659585de998f02446634c9d993a08ea725c1c909bd317626182af18ba13823e0ca7d0f8139262ef86bf1c59391e1b2849c9c8b209420488189c8723c420488da9c830a84151889908e20f2a71fc82105aa204a71ec01f00460f4a71dcb8110e538e63d385da9af705646bd4e378292055c32546f58dea1aaa71ac271187d38ce2388c9296b70d545ad4e3193661cb41508d63113138be00f802316461f62614c7b10eae1e9c4d9872d08e2282c6b18b0d093a17cc2fa82d9066a30a2716c81b17022032714c3491c510ee622e84650772387c1984b4793662e0255bc2af148224e45a38ab69c57053c2504e2985961eea713c5570f6e1da43b389410d721ca414c81dd02160eca712c47116e2267c52940e38332090460680e31c092d160cc895494670e543df87c512721cd45a245158a2a28ca711cbc71c43265c5c04e1f8bfe320270ec0c119fe0b8401c89f09c370bbc51b802e9677066411d4a7b87122cea05ec0bd14f52d063018b409c3302440734e1786c60bca70ac605091a188a709c083071938460a082849c1f02ec0754e0d84be0a5a05fc0e901de02fc705c03300c1382613482070529381e2fe86249c0b23244934e038b722cb604185ba963b2c742b287bb05be0bd45964e0180c223045a84dff918222f26fec05902dd37ee3ae8cb49bf300d40304cef8a6633ba6fbc92d118137d62fe86229be714440b8850a9be3147c2c7850e9bdf165426a85109bdb158c2784deb8c061d726f4c3bf05ee0f0a6f3c4d10bad379623283309b27153426e4c9d832a0182284c3e1193a1df42468509077d332e1f984bc9933118c64c4cb585920cc264cc56b14e1305e1c48b32981f163c6764bd9870a2cb259ec46308b63672596c58f0a3a16e2585c51d16152a56447856117b12a4646086270c4a123c547c59300c12a1e47a8a9f11ed29ce22389ee9493029c523c187148b097c11d49ef8a9a29c24d0c20b19bd) (ReplayFast.packedGroup 6 0xa5414b818d014e15040e381c501ea0404104814501ce1de44e98025055a006a1c8c57712be26cc64d4179801e22246fe885704da124c0bc8b0711f2320c47b898d10e223d42fb879b107505e600788dd111237f447d885710e2086c2fb824704da1f6c44d88c30bbe1e9c3d4895b136624e452083911b86301c30c839508ee07b438684f702f214f40c986a5009618c42678bbb002a3a02249c00f111237f442b849307fa10446e288e910e2207441d898d11ea22bc46e83950bee086c28d84ad18ee23da256c2d509861c34256876d1ad1146e10d85f711ba0e54457826d0fb6226c46189e311ea0abc51085cf11f2146c47b82d50986280c38684ad01321b1437d80af146e29b22e7c21b0bee09b410585cf052a23dc36e86df12b63632510c5230a62395c47b49e184162d9a4e2c4d31bd9124e00788dd111237f442b88fb048e177c3d387b30f52256c4d9894109260f1c1ca8413013e00e413688710bee086c6e186910c321c340c380a709ee039c47b81450a4a338414d4493801e22246fe88710723215c12385df0f6625043d389b312b609b43ed88c3019617dc6e186910c32145c0f6881d052e3a0c71b400f801e0e4405283a11bfa21244078863105a09dc10d89c50926270c1df8887088e11943dc853908e217dc3e9887d11022dc43e387c519ae1b643ab81450296056412c89f3093a03bc07a81b30072274c1b2887e938b17dc3e9887d11020fc4203888710fe11c45b887c70f8a1b643ab825913e635ec07980f5036606ec73189d30206391a4e1c39f18fd126616a851912110e460078dfd0932066e20489c5160e0e440cd8e6e8933003c6fe8a21138609b424989e1048e234c45187e311e2209443c847102b617dc10d8b8110861f1c3e289410db21d5c14c89f304b20824102849893c3003c51084931bfa270c13689e1170e23c47118878970f09b44b649e19c922092249c0a5073a0efc22e89e1150204e42494b2f844606146264a67904a28ce123895093c3029473880ee93872784052839d077e111c42385f71016056c6d789c319ad288600783a91bfa0fc420389e104da28842388a3302b6299c12388d311461f8c45b884310f217dc10d8b8119ae1f1c3e284530896250436c8757053209644f98d7b040a03cc5c34a6782b609b471182970dba256c4d98e311d0a3a9c7508878946737f400783f113c20ea472282471c912886721824712da206a4f0c85f0f5b215442387c117010dae28f836a8337102401c853515f20c44161819a8bdb0e441fc8c39138226dc09f8493064e117428ac2cd19150ade3b186b518c60eba007ce95056e2214136800f0a2a2c1c4718c8311c220645518d3502b6279228ac26d1176225c3eb83fd11b611c440c8aa3106e056c2fb821b170234fc3e387c50412081436c875713e6096424cc1bb01e6398a1c8cc7d0bd90ade0078e950932220443e87d307222c1c4478c83111a203c2bb8863105a17dc13b821b16ba1f1c3df87c50db224e43ab89f304b206cc0db81bb01e603d43d6845113c2129c0ac81011602192c1db82b7128d0e4624c800f1d2a0ff4208888710fe11c4407886308a23a1c5198b7083370e4402c819b06b9126674a826d001e12640ad8515160e320c7558e9d08e22a8c41c88ef11da082c4f2479b84161a3e2ab8ccc8a2b09b40ad845107fa104474e8471107222b45e5895311dd126674a826d001e12645838c830a2a206c41188211012082c6c88aa31a7e204c71281450072323228ac00f09322c1c64183f9136e204c4118821103e2884404449987fa10446e288091026206c71687c50f861cd438f8dd10a2a146c40f8823044f155c1b6879a8167204c1fc881a801f003c44282271d29003e0078e9509322244407845110c617dc13b80b308e238945b88cd7014e28cc0a28b2f10fd02ce431882d101e02cc71c43b5856a156c337436b89a21a3a059c21b04ee17dc4ad86d11366302c12c89f3036606ec7288ba9110e09dc2fb84510fa621f444080cb076a347c05986750cf2012c332836b17910ed630c856f0c361f4c43e8881030e0ed443f80391a1a22345ae888f0a6606bc0d688c9044233e21dac45116c6129c0ac8101076a1b5e49c8a668933003c74a8499048e209436b88789853080c10581b10a662432592c2211c1d271e30d89c388d22a0236bc5f708a2056c1368cd708d211c454088f08cc70b841f3449984da032c24c88d311461f8c41288791086056c10d8e23178e1b74371895b0da226cc605869113e62ea40d981b7037602cc33a8679009618c4332804106d600041048662893309b44a88b25028a056c05380ed1c9200e424c44e388ea38aa007ce95001e2214113c8e504da091c072c96d1031003e74a800f1122203c2288863044e0394416422784ee17dc4488413110e00e4238839509c638942ef822719ae029c39081451c320ec2271c3950f4e1ea43d8872d12721d5c52983b10942029c66340e587f621fc407845110c609dc10d898d11160abc2ed87a70f521b4449c8a41156e27cc1d781cb1a11003e74a826d138e091c421882502b6114443c85f7001e344c66b400f90f2086c2fb882508a2056c3f188a304da032c1fd88b7179624344c68903055e270c23a800f01ca138c0c38c291a3e356c14c86dd0dca1b4436b4d5b8fc6234c1018209040a)))) (q (q (q (ReplayFast.packedGroup 6 0xa2c02c803b070a2d92567c1990482029c2cf8acf0fe6149442882d305ba1fec2ed8b2b16452b3e2ab82af0bb61ea449c8a411a1635643db4a0f830625245678803141e1ffc5c3c1850aca220c6224a0f9292060c4028acf100608ec3f48a0f0fe60e1429985db0f4e26cc5c3854d0b7215bc30c8ba98bee1fb25c3c8050bb61ea452089390f4e26cc26187e90fea1fc43e4823b09be13740be818102fe0ad469f82230bee024430c89470fce2edc2be870696cb08f460688c900c207fc2df4a0f855e176c3d387a90da224e45208a4f153e05f40e58d3f044627cc0488a0e959f201411d8d3f14bb1f045b74a21809619d405841839292183c4a98acd10061fcc510880114b6278c3f487fb0ffe155c0c14a218a46320c6e38850940b0b542bb8cc10b5a16a427d833906e213244e949e1832e21ac6cc423b9b5e099c4a48a050fda097c11080b90476067c0ca89e0940b099c4c587ec93c321ac07349df84be26e24a4c01d0c1e003c3fe89df13c2252437089af1a12177c47d49e184ce21c24efc7fd049623ec4a988f91076082c6a1494996fa0a5a354c15d0cc1146e4ad89b31b861aa430c401d9442183c0078a05003a277c4f0816102fa092c1228d3f11461f8c469885f0bee088c4218091191a11446318cd708d211c423688f10a3624345678903030205fc4a482990dba1b7c37289b30d5e24e43ab81191b1e129c0208069180d25261028209129127866478c8c93bf00745028a210c1e003c4028a5d100a183c12387eb170e1fa43f3815b1d521f9c228815b0122073408c8a7d0d1900765028aa313be183c0078b65003a27825b2c7e7178e388c0ad84510dca1fec3ab83f912a61fcc564880293bf2814510817d1752033c5b28e9d08da2a8c1ab8223012205842fb845108e2277c28d846917952ea6307800f17512816510860f001e2c1c133817d1a7e1fb443c81610bbe1ecc111882b12821a4c048829d191a07345024d3f8fda092c43c4a218c1e0ea4510401f803e36b268ec99f13cd344e1d280c507c531fe29985b898531abc33e4afd9cba16f2510ca2115fa30a463f8153160e254c63b88f9107623dc10582990dba26cc5b78aa28e7b11ec39e86aa9a1331dc4a9883b11ee23e41058c9b96ce2a8a63fcafd103930a657e8a2111f6092c2ef87b3128220745c8887097732ee45754afd9442058457e8aa30bee099c5b2809508a2335c234835708da11c400e80cf18fe277e4a98acd18ee2104418883f1592277c5ae401d88a20254133801c96cb2a8c13385f702c220244a98c77104620841058b6493c32a8c404895318ee208c4f0882095fb28840b0800f191a02542288c9b048a092c42f88d31a2a21e442185f719ae11a423684710a3623c44868d8304422b3c4818c29010e022431a898115fa06641704c298fc6228c4698cc7030e06644848d09053230a420e88b705c20f841c98c5c9a1317dc36e86df136605ec3578d51129600f408c4cc7981a23240d44c9b991a02540b08c8f04be34546d785df0f6619445e680da991f114404a801d82c20072646c161104a2034125826712a131fe28d8bcb92a62b3463b8c7d11dd146e2fb816108a2318c1058bcb05321b7436f86e10dca26cc35789390cfe1d5c5d38119076e173c01f803d053e146c4c1801f01b131f61708980803b2f1c63e86e50eae0584631801c98fb1b84372867f0eae3a2407045e3841e0dcc2f1829a98c711d42718cd70ea624e4575401d894e396c36e86df0dc226cc49c867f003a3a9c07083b715d62efc14f8c6294270a74509811298c70bac28d8c06987306144814c0786ee1c4c388804b0c9e17cc2bf4a21801e28844028ba9960e1ff44a98acd10061f9c3f9815b08a22f2c3f44a219442003c3fe82470fd62e1c3f384511752097c6a34ba981221fa411087e70fda056c6ea85f70ff6335c2348ba910062f261058ea897531f9c0488acf17521ffa567c565159e14a462284f30baa021c4c083e305ee0b825d4c635033220042ed87b30f5225043498a41053204640e88a74970f1fb42fb82670fce056c2288cd708e2360c3fd4a21801e28844018953001e20140078427001e1ff452ecd4f12a1288600787fd14422c1c52e84510fcd2c1e1338aa294bb288400787fd0f921fc43fa8a5d01221f9c0ad8e9d08da11d423887fb07f21fcc56487510eb61d4c4d9894112720a6c64783b7041e0aa474d4a5d9442003c3fe89750ffe2a8c3f387e91c4628343fd83f90fe5288600788050bbe1ecc4a084271407347414a48c383d613f244dc5730e0d146e30c851b0c351f6e0e881108f772f6c71487ba8f37175c2238dc08b9f113c1b484a68a3711d465d44cf8c62195c01842ad99f22322007cdfd001e218444988fd055a133c4bb88e6899f254c4878827108a21ec105815b08a2098414c86e50eae2b2451388b8855b003c6fe8861112623f4488819b848e209c4b7887a82f30b1c52e411d828a3252007c00f1bfa05e408e819b11f504766fe800f10ae21c410d888902f202941368247023a39c407780eb028a029c4e7411d848e029441d881d10e209b41f8840705be22bc08e88f7055a23e4249c6e711b10ab62fb851f0bbe1e9c4ad89b31b8639f430c411d848e086c2fb826d0fb6226c46185e50f4e1ecc4ad86d1136625046e1869113e6096408e8d510c32) (ReplayFast.packedGroup 6 0x24aa256c2af030e0f5446987e311460edc1d98455089a17340e1863f0eda1c2c2be89f887ab130c0bf817b19910dc6125884304160dc41118d1502fa0614412890302a632dc3db43718496091442f89590496091442f88430416032c0cc8909055b20940a98d3f050f099c4f2423b8a66232411d8195035508ee29988c91a2e0182100c0e9019e25242f58a5b0816254c63b89e30402241c45a88ef12020b5415784c31a36061c1208959014e088c591817d1ac908064a489e318ee17ac2058201116620c4458857715861e2c4d98b9d1545080607480cf1292278c63b89530bd2296c100822302fa0684551824104ce029c11d88ff11da20fc6998821055e0e54713423b84ce2dbc3e287c30e6a1c7c6698c6e840303a4067894914b6278c63b8953012225640c38aa304ce080447f88ed104234cc55c815315c1080613385f716de32bc3e182d50e3e31ba0e1c2af09861b4c5208dd104ad067e5448d9d0307118c306410792a6200a074c23b030612b44b08ba912920ea40748793033e27aa074c2ad048e1f8c45189490752240c4128879108617dc10d810714ba10342928039033e06b40d7817d14760884592820305a603a407580ef15c6077c10a80a70a9e0e5448686dd0dbe155c39682890d6607741ea84c5008200f45a4419f807210342aa41078c1e0a1c4a483711b8a147c083898b044203a40cb8591042a08042dd8561038503a643580ef01d200cc05b8060820f25241b88dc5055a091c48182af05ca21e410d85f7104a0fdc16f8dad072a262c110819f0ade18643e387bf0db224e412c81071571067e28f892d0a1e065c0cf886b19e201821b8c2e5055a091c43c821b0bee210c41289030fc6228c4a4820b0aae26fc2b785a306ce0a640a2898b044203bc07481a7033e02ec75243678bee26fc36e86e30da226cc38f82590c3616bc07a812906e20d9c65d45a3855e0fdc6d68395180e2b6455f454f828a21ac14c819719c10ab64a483a90a9e3714156818509a227843c842ad8a9e371428f8949075221642d18a5d081a00e41c28c271a72027c15685c093c300e4206851f036206b446489e119f1168e42f884b109e1f3c4a482af0bb61e9c3d489b31016211c2fb861b08d2356c6d683f71501153e4a48dc714ba103401c854f13d615560cb886b13c203ba2a7cdc714ba0ea442f884b109e1f3c4a488591016211c2fb8ded1b5a176c6ea87a70f66153c2aa89b31282186430d8ba70b462d240ab82989bdb00e4292840d05ba28ea6eac5f7072a176c3d387a90da226cc49c8a410c32186c5e5857308ee0ad415d874a9b8f0ea442f884b109e1f3c27a82e51016211c6e388590f27061428c87929b8f176c3d389b30bee18645d387b10e021ea452089390f66250436882af1ab62f2c2d185a105320bb45d581570cd12f2e26e8d0b0b9617240838258975325240c184ad12c2103c64149618fd6091c63b8804895b060c11d8ba9179612b442d8247121112b64c689611b8a252430783a9095a271c52e4dc5921a091c42e49c7807214cc1c28c271a720b4419481f6895b25246e2824712063a3443c88430436371c2568dad138e0abc26187c70f7e1b6452089f31ba32a7c0e584e09b8f0fdc6d684ad872a12b26e2c7cf109e212c42f88591016176c42387a70f5217dc4d989391482186473a8a9f0afa05f41118829012205fc0c0855b1b832edc4954a5d909a091c45b49618aee297412388a30fc6234c43c88250bee2dbc10d88430f8e1f0c10589410db21c7c2d482990c2227cc12c85510ab205240d9896094bb217c52e88469b5b23c4123885497972f2c5d44d99881e26da593cac30aae2c9c3c64d6996de21e2637c8ef0aee23ac56188389753060c11d89490fd6200412388050bd62b343f9895310060fd43fd82d517522d7465787c504521cd45914ac3841631ba510c95f15862d62126c47908ee28820c1c183049a35a45a28d8d9292318c4594d7b92821ae414c81dd1c6e00fc4a34ae391e22b8c4564d69931a350c4a48c8f168a1f7c465889f11fe23b415785db10421ea46adc93914820e5435b83af0122026422a844d04462fe473f4d4392922ac45a28908980f1da43b389410e520a641d9810d075d09360c1823b180e09344c68d429a9f1f045ae4d43929232346478cc10bee318c4334d098a9a29d2660c94918c61b3e44a87d5116222b44098831072a176c3d387b30f5226cc4a089390c32354430d857d0c222d2433cc455056a0eba308c157198109360c1823b12920934647898d0163176c3d3895f0e5a089471786cf148e0b5405885c30c2213ea058c47908ee0b541ca85db0f4e1cb41e889b31d4e1ec438087a9148218646a8857d05aa262c0be8e75113a19e40584cc184120a62367c5db0f4e1cb471789b31d4e1ea452087b3128223ac44c886f055e293c54f881b107217dc0c0817f039e35444a38e37053109366038183044a252412686cf104a323c478898d17fd323e1fb8e6497ff240c15784c311a6228c1ca82d5013e088c0be84e118ba1d7c22a844d12be2ffc02546798cea19e40258665055228da646c8b718c7103401c8606980f060c5e5cab112912b3e15082a509f5283e1ca8dd6830725243078183100a1fa45078801033208f45958803159e1ffc0c28519135207fc10c4b2b8332303411e851f1c0a)) (q (ReplayFast.packedGroup 6 0x1fe44028a090fe6254c324880318ee1ff42f688011b221fea387cc8f0fb119164a48c8f01623302011c023004213fa1b8c21b13e606dc0d986dd0dc2256c34883710d4a1aac3188055013200fc0c082bb00021912361ce97051109364968abf049a217c361892d129206f443c821b1086209474688d30fc6125c0ef86cd92261b743088297052a0524102864100aa1d3c3c486ab0a7a1f1c36686d906e114f630c861b0b060c842a0853d08f627cc1ca870e9227086c4ad86d11366370c4f9861903da15041b885830d5a1e22361c92d129206f448688790436210c4128e8d11a61f8c40281df0c1e0ea427a8b87138e240c45b84c303860abc36f86c50f7e0a5c14a86911aa22eac71b86771d2e0a243af8a9f039e1382126c92d100a252455f88790d8620944218c8f125a24242fb8805044a06f4486894911e232345c3824d0c36267c507424d925a240c15782d5072a17dc46988a3100a11e448986dd0dbe1b44396893914822f2c59183af067e154c1264913925a234c3f181df052a18441028bff0cc11b0e27a8d42840f049400f41bd840e06f412585df0d861ecc4a08ae10e7b244c40446c3840e06f412585df0f6625040a98b91156a20aa103c92d104a1b0c27a8207078e2814496885f1292125c13681bd048a21e410d85f7158a1b744ad86d113662e8c12c8ba70c3603d439e8370929b1d1c32c80308d8724b44128a05125a242442f826d037a091443c8b9d132e2b122d1c20b1085087612286c313c1081e502892d10be234c3f188f10b4613d441281bd015a0e54136824502a602544a689e116f2083c103867b08f208722d1ca05125a217c0de88f1015a091448485a310f1285e4ad89b3184628a2502c92d104a077c0de892d0aaa210c1058153012a0a6c36e89b31ad22b54484455584ce21e219cc45102b62da20dec1df037a0ce437089af0bbe24b44124339837a252424b8339125a077c40a88250f96177c40687a70bee26cc2aa4a03823e2eac2e38230837b077c0de86e714060ce40ef8295052e3824105882b140606f419c81df15b6256c36889b31d0a3a9c71b86a7173a0dc610d85f706e2370a501c1bd14060ce40ef8a050f6625046918294837b280c19c892d03be217c43c87e31146234c10d85f716ca1b7436f895b0da226cc3578dc304ae09645d38b9d0c3205d42a080f503261a943538a170c62012c71b81bd007e115404c8118970706642e88aa51be5280e5018b830dba1b844d989af140a21e45ce8d429707280c19c81df052a2d940ef85dd0f4e26cc105882b173a2d1441f4b6583be0ce414a820b125a210a2aacba70c360a5c14a80710aa9280e19c8a0296b70e545f143d583420f52256c0930959178e0b185e287af15441eb49d18a4a2742593cbbd1cc529b67428a6c87ab06641ea44ad856612b2592c3591d3d17b61f785ec854b0a945fc43d78bf20f5a587c2671c4527461fd89d095d3008c5ad4ae3806e399a501c92d03be20142ef87b31282280a19cc33915c3099c406433984da099c19c8846940b077c2ef4339957e09c4137826704be077c4a484970fda21a443287d1191e2b44415886f10ea082c2ef8a110f4e1ebc0ab895f0e3e193c3888577140a16a42d6833906e92afe4968d1493f317144fc4a21983a08c24fccbbb190d27860a9809501b526c65ae84c319a1268e2f985f50b8a2ee2496c9e31259168e2d18b9c925b24b463b88ff1346254c48049a3925a077c6988c9a925b252449689b112a6268a4c9c153012a264c55c49b198ee3504459494d82a602544a649a3855e077c63b890718ee2c1c699883f0aae2a8c2fb82950dba1b7c368893914822f2c410492d9346254c496471984361c62496c94914b6252449689b11a82213445a85771a5227824f2c54709ad278613686190f861c7c5618830936324b40ef89b113c202b466a87370d9a1a4455149e190ba202c04a8cc4925b25246a0892d116a2c1c418820b0aae34a4666492d93620e5415784c312c224b4048875f137f39fc11149b191de15dc4d849a3934625224d8cb271071268e4a98d4115621fcc4018577164e1fa24b0c39515721c84496c2d50e5a2c3c51046a9829a1aa23c9cb5d13622ba23c8c56b1b411b4e22d8c688c1311e4325421d8c96256c3538a29046a08740c945a393461a422aac1230d310dc612b81750325080614f82a509b9077e4a480e904960914100885f06e222dc0ef82ad8a660e1415681990aa90ab61c285330c1e0ab411183d50aab2c645b243d5832a067406a42ad8a66088411d8057070a021c044823f115205045e8846308b6182430583310bae15242dc41df840203a41258371116e091442f884311a61f8c45189490c1e243410582ad121206642928851102e08f41208c0d12b20b4c478825f014e088c1ca8879051605f40c28b230bee077c41289030e6e1cbc2ab8c031af50ab612588430416032c156437181d2092c100824510be210c06589490c1e0b941b8890d1d1a2e1c4818d15104a21e40a98555044605f41ea8199047a30347028cdd05150f5604a82af1212130c25684e107aa1d9c31a8729157223c22aacdd9012a0abc4218909098612b41ea8958895b00fc0c0802b00362e0a1eac2af030e0f5426188d30fc6228c25687210e561c9c4af8693128a27e454f84e10afa156c0e98119089a) (ReplayFast.packedGroup 6 0x357c1f68646850f007415683ff01ae001442f887904362094136824d048a0ea45c886dd12b628a46af8646818f27143444005849a032c00e80d7055a0a1c19182c7104a031c2b2852709e6001411084d30d1213aa191c46107fe17b2143c0d7104a035c481832301ae210c06380d711f609340a98287055a035c3078d1510f217dc5f188f108e2335c2238516850f035c156801d07da23c4238859f049a054c46988a305ca34541928879040608242fb8b811376335c3e287c30442111c229844b0eae0e8425283c306ee0c1c3898927009624242628553037615f434f40c781ae23ec486860f0aaa168c1268153044a0ab41d4801d05ca0c9443c8287018d155606b82ad003a0fb447885a3049a054c192c0d71a2a0a6471088788647035c156801d08c20ffc1918325121a24c4544839f0c8e0ab2192c01d055a0ffc230824d02a6035c2aa85a3053221e436e85f7050e26cc30c89090ade070c0cc88171be50c8e1ff84610ba62a2c19242ad81ae2394156882501ae217c126815301ae06f4486801d12920e1413682451d1a21e4421821b0f260c8c60888f10f8e1bf414986dd1366187c2b78c7e8f8f2a243058a9a8f270fcc10e80ad11e10ab606b88e51292035c15688e486470e140a98469064612dc36f860b05261bf61018a8c864724e43578497012a234c4518469096e111c231845b166e275408981191b3a03d4020853906450ab606b81bd121a0ab400e46c7812a31b22f6c3a1122913be2968185014613ba28bc3a10c8d126605684710bd90f5666f8a2d03ad0d9e1de82db85860cc20e1c5d50c8d03e62bb8ac281af2b3400ec24d01f2035c47d801d0c1e345443c88250bee070c16d839d06ce2f1c36e895b13662f8c42f8dc30d22186c30c8187014e11a42b789a905c20fa21d9c5f701e611d44f38258803f007c05a81b30cea095c10f863085b703e406b894911c9070e07c8825108621e468a824d116e035c47d8161003a234c3f188a30c1e240c0e183b3178e1b7437086e30dca1bf438f87571a0e089c5f1885f0bee26cc30c861b12b6244c6e18d5109f215f40c682da8767070c00e80f9049a183c1b3c24517c6217a0e1c0f9104a210c43c8d1511ca077c0e140d781f200741e38367076603e40de80d6876703e4412884310f2345400e83d5038611841b8c39d17f1070e1268ac50dc219fc36f89390dba26cc36880f91206054c2fb801d078e22dc46987e311462394157809513c203841d9802d0b9a095c12c81c30a2e0dc40d9820687ab00741e380f903be0d9e4728d5f08c22fe200ec36710f203e4478801d11f62c3c41240d7970e243200ec24d01f220940a9836710f217dc133801d05be23c445b82970dba26cc24c8b8710be243452580d686cf007407c81df137a239206bcb5d1211007607c88b7049a23c416f87e31146032c1ea88fb083600740b0847111ca345443c8843104a17dc5c08367161e335c3e387c5121a091422389410e6a1d5c42f86110532081436389090a3e325c0cc80d70a191b1e23882d516d60f4c2be80ab164d17b65218a291a3a31e21eac0f9116e093447888d30fc6228c307887904ce17dc2f68793108620940a983d510be091410d80ad15e628a410282090d8e1b2c36a868313e6096406f81b701e630d21eac46101460e8411183c3059a15a41c083d5047a30344648db705151e4e43c80f9121a0d9e07c8267116e17dc48188f10f2624243f188a3049a210c412820b0aae054c6e5829906ce217c36f85cb0332290426f868f92b218da2f6c87904ce03e448188b7049a23c447281df104a025455c872b12822b1207cc8350c1e19242f68835137a254c07c42db96c6359c17640f9849a20d43248b0701f223bc48088f908e2058443c85f71702335c3df84471482028c1d08223078605f41538c77149e241a07cc8350c922c1c126887901f222b44578b8102c21f1c4a0883104160a6207cc64905be2144067868f09ea24b407c8b0f05b623aa07cc16101f2202a16dc36d02c217dc5878ac5117e22643ec885511aa1b743728c6f08da26cc3ab82db0c322464379889a925b148c06788e910ae285c36e8ac51039214616f860f0d1e148c428468f8bee35dc5ff855704161a3c61e88f6906b278c583824d1846254c61388790bee24b446f87d7112e23744718161106a31dc4704c6f84360db42fb8ac50dba1b8446a895b0da226cc37e846d1b8627cc30c82ed02ea15cc6b3483586da15dc5ae87c50f861d5c38f8c9f197220d42d64c23960e296c63b8c23125a236c46f88e110f217dc3c98c06984f22ac0de88b4984724b44554c0792a6238a5ffce3f107512665b2849916ca285c16a890897f30fac3234be38146360a1bcc64f0e220de25e5c4c909f52ee603e838e96cb02b44ad872d16c92ea64d9895b0bee2c6e58d8690965f028c5974b698e5a375a5b2ccd914512d8613680ad16c11a8e05186a295ab0fbc6d44a17815a256c50b8e7d04692afe2698db0956b0e7c544499f8da2257c4d982571af235446a9499793861184544877b12610936126860f132e267c472898f001d267e4cb8977133d281601c8c4c933f09344cb899f0c1e214c136800f081e369c6cc8c8311c6237c4708879106e34d42fb868e933f09343078997133e239473984031bf9267e4cb860f156237f24cbc24d0c1e))) (q (q (ReplayFast.packedGroup 6 0x13ae32c826104be155442a84eb11de153c478881b02a634dc508454f8a9e08fa275c07107560ea406586270c4a11a42c5850511e2206c36188e909d626d2361cd1106621a7e2b4846314e1141631286270a0a17ac2f484a90b6218322aac5550cb11a6e1cb83b08aab097c1308555165201c41d58a2510ae05843138d3d08d219de27584a08aab01c41d58a250cee1a6c2aa85a311f6337c370867f047e029c4f088248d3701c41d58a2510ae05843138d3d08d212843ad8941134220a233bcb290cd3170c42f46598cb217f412f886f144a21e443885df0f6625044d0882a8ccb1144089465990ee21bc12f86590bfa21c443c81610c4e18942ef8469091a162c3d88d9f0eae15a407d84a08cb317f4512886e8c8b002c4c14121825e0482266cab918ca283a095c9d3099a307a090c12102562de21dac8bf0769187e45187e311a6367419989d28a9f08f42a785e88c1311a45e68e4e8bdb189c312848b151d153e043854e8b87254c42e452f8a92135a282c23d047e189c31285e90bd630dc09f8505082a1244297832f0b31155611f862707b617aa2a7c1a104450c8e10183228a7b05845de84eb93561d5222bce4d19250ed644c87d913a50c7e1258245019e217a18bc84501a6210a0a6c827103a208c4108c0f103501c627587cb000a092c2ef87b3128213ac570829512921e9c4d9829700e2053424b8809040a3a9c3d489390da21aa439c83b50a7a0c5c18f845717dd14f6667880d09ef087c0db89f2876b3a9c5da83b489d7001412585df0f6619444a0815313c20a5c053825f047e36ba1dac9a30e76186a1bdc5ff0c020cc2191c03701090ab608e898d01d10a1e300845b17b5047607481bd10062e1c14340e98162206405887f9055a0a1c41b88df01d221b408e8853043617dc19280050bba1e9c3d987a90da2244c4a08a41064505960e48a74823b21b42fb80050fae22ec1128c8f11b62d144708c630bba22ac3d387b3023a26cc4a08165148d0c96002820b1ba503a63eb88bb000a091c4298c8f106e236c43685f7168a23840748c630f4e1ecc45589b31282047430d81659aa218443538608823b26cc4af8d51133e35e410f819081d3176c00240b1823a207c08e883d023a0a1c156800501d202c442c88c70fba125c43985550bc2086c2fb80e90f4e1ecc4ad89b312820a5414b8205029238dc33b86911b86186427b86c2823b04741bd82ad000a03a41438497064a177c07481bd0f4e1ecc4ad89b312823a147538295052e01c40b28a030b8e2c4c34c4325823a0dec156800501d20a1c24b85df0f4e256c4d98e851d4e1e9c3d9895b1366250414b8a031ca904761bd82ad000a03a40de811d0bbe1e9c3d9895b1366250429e411d823a0dec15680b1064a03a41438497076a13ac2f680050c1e271c3738533070a00e414a854f0406170a2f6c0e9114e1f544338555837a17dc10d86cc89d700142ee87b312820a5414b8611040608140a281490aaa00142ee87a713663a9c4ad8e850f52290427a889505c213ac30d86cf08d20fdc1f387b510cd0ed600280e9037a17744a787a70f661ea43d8895b1366250449c8a410e023a1475383b48b8728f4213c45b166504760de8841055a02c419280e9050e125c2138c270072103400285df0f66250408e8296884f06f446787e1000a03a42ee894f0f661ea43d889411272290438083b5852e0ed4213416580e218645d581e702c914f67538e85052a0a5c0ab81491d221af2275c5c3190e0ad42ad84dc86f70ab4058832501d20a1c4058005108e17dc1bd8c090c310dee42385f7105206f442e884b0f9e213c00284970c1e17743d387b30f5226cc4a08a410c220a5414b81e70292199402a86610e921e1c1bd85830a7a298c10f8ba486f713d410989c710990c963f5800501d206f42ef87a914821ecc4a087a70da21fb43f485f70436244c191c9f309860a540e28e4a8163183c002828706460c940de8901055a323c5a288ff138e02c445843258646001407482ad050e177c192837b000a323c5a288210162318c409437b8f621c043d989410f4e26cc39687a91d4e03a414a8297040605141bd84eb0aab28f41c2845b19c913ae00287d51062323c10288ad10ce38dc2fb86f30c8a0b646c68b23014e325a1bdc0051d4e290449c80e9037a125c1da870f084e323c1bd44278292055c1578213040a38dc334865905da386c1bc8099177d0ed61578ab9021a2c321bdc2af1d4e20bc6ad8838864b0ab4002828701d20c8c2ef87a713663a9c3d489390f6625043d780e9037a125c41188410c220a5414b8c8f040a0c945a28906864b05240de87e10c9e1c4400288a1016219141bd89f9190e042c08683b486470ab414387ff037a200c00280e90c1e1fb43f485f70bba1e9c3d987a9136625045208619052a15bc1018b2b1002084c67787f284272a7c0e78e7482cb084c34d8164855b099c4368daf04ce097c1438427000a03a4126880d0bbe1ea449c8a4118c621cc3e8886910ce24941578ab908aa11340488099054a26fa143c60f001e25243fc424d8fda2ab443740d798b61e9a00ec22f0462063c0c68ae4800b035c002885f04da093412282ad0752007443c85f7050e118447d8b6117be23c46af86dd07da256c4d98b1a850f035c002885f049a091415683a9003a0a1c47d8b6111e2) (ReplayFast.packedGroup 6 0x15344608063072a228c46987e300e20eac24b8009012a054c090846909062de44cd8d9d0156240c29c8547185e210c39d820b089a115414989d300961b8c2bc87130e3e30b2267c4eb0cb2230403187c711e2242445187e300121c3c04a8153024232644818843185e082c14986df0dc224e4520867f0d6e29d407082bb02fe133a32cc7c711e20e54038800909d60eac04a81530cb11f1e03884eb0e1e0eac2cf8487144a188c1408d810b311cee421820b05261cec2eb424f849e325a3dac8c500f206ba387c7c70e1d17b646085ec8e1f13ac038890d07561c3c2418b1f02551c3e00484eb00e20eac3da88f1030602540a981211512067c387860d0b160e2c22385bd0406205e1498d270dbd04ae3da82e30752032c22d828709063444538812b0c4623042d885b300f212dc20c8a7706191ed62438bfb033e116c3da42ff87d20bfc17047b5981e121c4c28c7c89d700240a984eb0f8a1e6e09087b510bd13ae00481530f8a01c4004879b075628942438df503fe21e43698285088e118c22d811b1b3a165442f89090436228c469809502a60484421820b05261b7436f86e112b61abc49c867f045e04641db80e1031e019400984eb13051f3e2998a988da71b4c5384749944a121c6fa81ff17f6303c0c18097050a1d2409e82e107d20e8c19841838ad2060a3cdc79b0f8f00240a987c48f27256c32887928f8b04844a8479b80120484038885f121a0eac3cd87b591e202b443c821b04391e6e2438c0f17f6067c22d898504a70b84129479389d6038239ec03f00390026004824b0196034c412470385061242369ca25090e1b4c09b8df503fe0a12369ca25090e2fa44998df5097616cc05946a98ade31ca213c38d0b79094e1d1848d12cd02ce1a3838e801300240908b7d12a2209406583a912a6208c14b86e30e3e202440e8415078e02cc4f18227103d06fe198856111f1068e2b18330829b2f5438185611201025e09b828480130484004882512a6208c40485eb0816204c10589e318ee207c1298820801304842ef87b31282002404b80710bbe1ea452083ab0752109c048814d10261cf41c28b870a66088c40f8a9902fa29dc0df8bd90b820b8c0d1830c837f15342b48a7518d22084241858f1be9053603885df0f5229041d5814d072a177c3d48939170e088c40f817d055e2d4c0df83ae829b167c24b83ab103605342438bfb0f8a207c54f854d0da61832213c59f148224e403883ab0d521ddc21388128e7b121c4c28bfb0da7118c3694427870a14cc54c842710362cdc35b8447054e29c42b48c691a220a0c46088c914f600dc6a244278a660e143928e01130a085c21346a9979e207c30688830f3500262ef87b31282048400480978e7a208a004c0711016177c3d48a4112721ecc4a087a712be20543e58811092e0eac090859f0f26206c0a6848719da2fec2b787c5103e130c3da84fb09fa025c169818f031a30c466783f30d52204c1498e75042600223e2cc99050e31a23dac7770986204c27d83f305a630c23c9c5df0f4e256c0908ddb0f0f086c4064777855e36e40df83b68cdb2bd427e85410cd91d261c2848719951c3e6ce88c10c0617b2275c02d00560072129c557153e25e414a412b97a2106425c41218e1e01c4275825f024204ac18f8c77159a08f448588b9030e346c565412b8e9201c4090870f09d6097c095845110f623f41308861047e17ac053840b1172264c565412b8e920254038870f09d6097c43d826110c208fc05389e11a4e19f2090c70f09d601c4488824b0756097c3a48153012a21ec422826115ba21844878121088e114447e8c470c1a24142a6812a849f029c4f0412b878e2b4448582e30986178457d87b30f5222e43288939070a14cc07086b7004a3782090c26304961c3c1ca80950242054c03884eb114a235c3f28b370e421cac328869313c20384089811904a603d4127800b00ca010409582888e9313ac03888268e770e4c49d411382a602540894207812a194410380e08e1f13ac038825f0e1e2ca44794711870a12da103c09502a6194434989e10226046403282068e1f01c4275886104c221ea367c06d1305141664f802d0a0913ae275831f04be08fc03883ab15a214be3128087011a088c2eb81850a5d1b3604a84510e451b1e438826110ad18262d684a50ade18aa2aac39316e914163bb847e89d7141427544158bd217ac29a84148a0b14142aa80710756097c30486268d8710ec2eb45558a0a15543638261072a21c4361880c8d8f0e5442b85df0f5224e45ba880a8d3f02b4727455580e214141d5825f0c4e189468884690d3e202c2aa815315ba20a234fc261015a2bdc40687370ca227822aac85d0b161a7c5bd45058a0a097c03883ab0a9e0e543138469104a054c04a85548cd3058404a89e118521992282c6cd00e20eac1ca825f015a189c234880b0a0a1b1c42b4505815a01c41d5885f04be381c31385051a2219a42a28a71095217aa334c07107562dec2318c990c1a21641a38c77101602542cf80cb10b616646178059109a102c542450584be19a411f80a70a0a153c486450580e20eac1ca83c70752032c2828627104a11a436746698cd21b3612f807107560e5431384690d9a1b3e0a9809516f11b366d5880a8cd302b433446c38bbe28545ba46598c4e11a42aacbcd16f1)) (q (ReplayFast.packedGroup 6 0x241c480899317ae365a05ac025002617ac2058a5b0012054c09088ef115a23b44f188eb107234dc02ec557052625e454f401f802631dc0098d41002601c41d5802500ba002404a89e3016a007c42d85c3109a30bc42c401f803e2a8a05ac0130bb2002404a81530242215445f889911de22b447688eb09860abc43c821b016a111c1db87210f261caa05aca710a9a137469b8a1c80bb121c1fa8c33182a28946fa82e103fe0bec04b84bc804b254c009401f8242086c056821c8027004c125831f001202540a981210752032c01288fb08a2007c0cc8ad1192e3034460805d121a168c14c83390dbe22dc49c80370a4a0edc1ae82a70626031420b405d8b1e147c464835d0b7d007e00480130496009447d8451063e054c09080710752032c1d58317003e24346b8820b08d22abc250401f921202541d480cb003e15342b285611512240c261805d11820adc20b88f105c62b8c05a405d8c4e2794361401f921223ec1d480cb0c1a011c14188c11192007c311856f12ae240c2618085116e01746c788f10e420b5462d408587122a3202ec41d1a25011e21b823f0c4e04fc5948490804b004c18f824b001202540a9812100e2032c012890d008e06645688c971182029c43c80630756168c18b805d167a29c42a6835f11e22564111808d02fa06142eb89030ada1304193838302121ed425d8621072a0254311850f08d20b4c1e6872f12722cdc22680848213149405acafb116d021639b899d0d7207740eb8109037606cc098861e80bb165426a8e1f1bde188c1ef8df2808f004c1258025121a0c7c6ae8009012a01c41d489090756011c460805d16fe188c243848311e20b8c4cd890313ca30bc2eb88b7070e00dc044808d14ee0196111824103420c3202ec013063e092c0658009004a01c41d580471182018c43c8317121a168c48488a311a61f8c04a860d088e118c22d8d9d0a72017404a815302421cac3938693022604644ea80f5007e01044e9892b0af2062a02ec45b08c636742238b37076223c41c984870bae15246fa40478a5e08fa012c013063e00942c78ad10a3e37da012c01304960c7c03883ab0bda04ac1c58217151236ec0cf40138012054c3e28012803f18842198b4b08cd004e004824f02a604841d488fb00ca004c2cf82970dc21b9433f875713c226d40538469192e35c2009c06500e2002412783ab11f6054c486801314de163c67582810c4611a4464858f08a20ea402e88b70f76240c6c786b50eaa147c674849e8027002412788fb08a202540a98121002623c440b801305c623c412783a90196105c484890d00ca002447d8451012a007c012854d0aca2a244818437166e23043938ae3128a2a7c45b4025921a242400988f1003e01940388009049e0eac47d80cb02da011c5fd86270c4623042b78879004a367421a85d712ae135a023c43309220a0c09f823e803f002412788fb08a2234c04a815300e229c4623854d1206210c59b820504121cac39386510d2625144f080e102322a7c055864480272434032822500e2002412783ab11f6114445188d30fc602540a98121078e2a44031804705261b7436f86e10da21abc49c867f0cca046457583b713c2049419e8013016a19d432e8043003e21e2023c0710012093c1d58065121a133c54883c7044a23ec22888d3019605b40a984eb0c4602142b485650b66210c4818205040e1cac6c788b7008e0c8a042c06500e2002412783ab10f2188c2b78bfb0406133c5488063121223ec22888a311a61f8c065816d012a054c1d480251b3a107c1d18085014e27843348be70cfa1a0c07984c10d5e24e408c8aeb076e0cf40e3408587c60fa417f841d05f21702012c20300c6114445188d30fc602540a98333068a0d3c042802501c219f434186af1272199408c89d515d60edc07a801315ea071e421820503a2071c35d89d289d7080c127890d00ca0ea424684671696188459444cf94e2311c2b08a89056f135c5f340658012093c47d8451012a054c09080710f360f1c032890d0bc60a5c36f86e10dca1abc33f87570cca04644f080e115921284602800b085a253423f40658012093c3cd807107560ea407e80650b1e33ac70a846711922d2a032c85f0012093c47d84511146234c04a81530242242415b82930dba1b7c370895b0d5e24e433f811901c2002c032801d0b9a2dd215bc009049e1e6c48484eb17f6133c6ce83a300e20eac31185930ade189c42f88fb08a2228c46987e3012a054c090820310f20a1409e83e905fe0f8c16982e105f217042a685651086240c102820909860adc36286c90d5e1c744a5818d0a050ade10d8095045e00740c681810576252c15b868c899f2424275885f0012093c03883ab0f3603f447d84511146234c04a8153024215a41a2866305261b7436f86e112b61abc33f811901c2002c03284ce8cc701c41d586230b26189c06583a9050a04f437e841d0cc513ae004824f08d213aa32cc8c90b7913ae47d845102a627240a98121052d133e43c821b003903f65388a891c2a0e8c2468593088a189c07e8284849f00240a987c5024200240a984eb0e1e133c2d182930dc219fc127418b8366062c0f844cf80121c3c04a815302421f1c47884cf088e168c40b44cf89d6196414087c711e22424038870f0756167c538854d099e1cec5bf86228e77) (q (ReplayFast.packedGroup 6 0x11e0af804701fa031c63b85fd0bd219244f1860f0146088c1d081a10bae30344f284d71b4a1524248862282bf011c4ee80fd8012011c0638c7701fa236c470881902a620dc06589e311be130c20a8c071a82082c45582d50a9e097c14986dd0e5a257c6bc84fb030e15bc1208df5014e11a41e940fd801220dc023800902be301a023c0c701fa2094421800911ca17f447881531146234c3f180cb10f2028c1d0822302fa06144818047121a082c2ab81b911f626841ea86df0dca06dc0dd86b30eae077448b8919007e24aa0dcc4611262191c1e187590371011e2fe80a3044606141d085d703e2081c20d821d08ba011a10eca711bd2062c4f242078bfa028c1d08223030a07c41df89c3008f1a24023870317f507c62308183132e0f0c0dcc3ff0599062e0cc8df081fb210c063800911ca062c486820b0bfa20940a981b911f62684371871f03e20fb407e88b683e3357470080570012239443c882503e202444e180ff018a27ea0f8c90d13421b943ab86e30e3e1b8433f86df0d5e082c00488e5073a054c45187e30fee22dc27789030aae07c422386891426275470f80f504ea24220f8c39d0c8d06e66ae85fd090e24c41af8b7f1be9062e2fe8a91042e183c1af84cf0d12182c2c585bb014606261118125834218d207ec36d167e31ca063c0c701fa04940a98189031617f463b86490bd6278c50481b91052213442a885b10ae216410584c305aa0db43548c74837321e4130821b0372257441c41b990f20984004820b045622b41038d6f11d5062e0c481530012214c69a822b11b5062600489dd106e057e00483f91156278c52d88df036a2372092c0fd018e002440c880910160874105816113ba08ac40d40fd818e17f400485c312a631dc2f485eb13c6238c02f853507de240426188b511de21e46d580ad05aa086c51486c90d961c7439a8c70818f210c41280fd0416054c42f82fb10be049447d815f13421b8c38f86df14820024472839d018e240c2ab8227116e0fb40dc890909860bdc0c4818a83730fb41ce82dd0a11062e4d086e10cfe093a0c4c00911ca2684371871f044e22dc1f68557073a1b7c35786dd12be256c10581531146234c3f180a70152270453082d31212130c13a84ff14d6112c0c540c7801223942fe818503120d6c16380c683130024472839d078e23ec4d086e50eae1b8433f86e302a6217c45188d30fc6183c06588b715922464223844b0312024458282c90bae1d7426882531b39062664f820b01c22ec4282802b08fe09a43a38745128e012c0c481b90aea07c20afc20b02a6057c17dc8f104572bcc43c415f93421b943ab86e30e3e1b8433f86df14821b744ad820b02a6002447288a30fc60e740af89030aae089c45b852507da2424261822b049e0bde0488ca10781093e0a980da84570e7405380a905fe09d4234844b0941062e116822b0e7a04620afc00911ca0e742fe852d0a3222dc170836d193e1824234825f07d2029c5f08878824b082c00488e508c2217c2fe88790da6372c47840fd801223944868825024a125c42f88d30196057c07e824f10f223c40c582e5015a054c6e582610436081411886cb0d06315406f80930d9e0ade23980f30ccd062e2fe818b08ca11743448a891532162c709418b8c1a2ad40c5424f830a04c455f868881fb17f407e845d0d122a242c58bfb0b76123c464415f892e209400488e510be032c28f8533121222dc127841b11e202b416a815f184a06340c784970012239445188d30fc636ac5b2867b18aa024404989c3128e2a243258a7102361a242488bfa849f17f407e846508ba1a24544858b17f6189424789331192109a092c00910be23ec092887902a6098410d89ce843b2064324881c840f23741f788e8838f05fc4a341b59342067e61d82268317106c1b041318bfa2f6a095c4690ade276a092c8e5014e02b44788d5f07d625fa090c21b1bb5044e10286ce8213300c15f40718bc225cc6ed405d8f7a1584420404387c60bdc1f4400b874612341f1400980e20024005824b1222254c566890f117221144138c770416025448589e3120a155c6178b7711e6296c47e40258bc21ea449c8a410eed002e038800900162b9c3e2400b80e2002402e88fd004a243c413816102420a5c37287570b9e1b8433f86df12721abc36e80710012229446b809508a2199408c89b501c22ec42f18ac9076e2bac216800b0062260c32b865d0dda012c02182bf098a154c0da85750d410176004807100ba23cc012890f1222278c6a08c77104e241445c8c5112150176004807114b62442012c0710012254c488401f88761252009c9a70bc10026065801301a6004c00f80090752032c20a4009802631dc012801f0012054c09083a900ba23dc2288d7108d202d202ec025003e004c004815302420ea41fc89e31ae211a402e8451016b272414b405d915e23d447c883b0416017200fc01318ee007c00985eb081617640048025016a153c460887900c60e5404a81530242278c08481131166229c41888b104160a4c55386dd0dbe1b840c3895f127219fc4fa8bbb176e27842b8857901562e32089c09502a604840898c2f157234cc4a14113872a02540a981210fba227469888ff118e0a4c55382d50dba1b7c370818712be24e433f84ff01c2132c264802b17763702084c095116a) (ReplayFast.packedGroup 6 0x1cf61f683e08e7714cc1c48ce28aeb0b542bb8c85014e29141c844f58a3e0664286428789ea0a1a10ec4f50439017e2ba805e83e307c402f43338666017a127c4f5049d08ae115805e8e6f262402f471589ea2dfa17fc4f505fd062e0c5805e8a37146c02f4711942e017a06ac4f501a91c3e5a2805e8e072e0c02f46fd89ea279237acc9700bd1ba6525805e86d70dac02f40e381c6017a1dcc3b900bd1b4e70f805e8d9f2b4402f46c989ea2a1a35dca7b00bd1abe702805e8d532cec02f46a19bde017a346cde700bd19fe585805e8cfb2c7402f467b93a2017a33acdf300bd18ce319805e8cd3343402f466789ea35c20fbc4f503ed19965aa805e8cc733d402f465d99e6017a324ca6f00bd191663b805e8c3f33ac02f42c5858a017a2cec77d00bd1666530805e832f065c02f45078a0e017a16ec2dd00bd16462c8805e8b2f165c02f45958b2a017a2c4c58900bd06660cc805e8a3f147c02f45238a46017a292c52500bd1486290805e8a3b147402f458f89ea1662288c51100bd143e287805e8a17142c02f450d8a1a017a2bfc58f00bd135e27a84d689ab135402f44d189a2017a171c4f505c514de27a859c8a2713d429b42e189ea0b82249c51300bd0fa64e5805e86e30b6437a819285f7286c00c84dc855b0024156428783fe16720f2ccbb03ca16a210ec38900b214cc2df8d21010902c61ce83f1077d017e058805f121102c6446821d10b621d41308247016215fc47b418389a62342058c88d043a216c43a82470c92223410e885b10ea091c32282fb0a9a20040c180b111fe0fa4623828712162bb42318663066102c64008183016223820c1c931080602943a1837a8163136410e885b111a091c1d480b112160eac5388749030619741ca88ec85f7223410e885b10ea091c130821b1196227c3ef861f11ee0dc447080091002124c47f80b112160eac41082fb120e1d240c188ed072a197453885610662107c24185e10f4e1ea44ad8939148208bc33288b3004a2d4c157809902e60ebc60084551255199620687108cbb111c22d83310bc21ea449c83af055e22cc1c287ce85f7223410e885b194a1ecc4a082fa892721d430f88f706e2223410e885b048e0fa44858aed1932197422d83310c1620fc3318493120d198e269858b0a9607e40e0862903e612ac6de465d8c3e23dc446821d10b621d41b883e91216091c0988649920e124c41f43e9911a238400483e88c8b17943d98941111a087442d824704c22b144104371911a087442d846104c2086c32280a5100219243d3895b1bb60dc44764649843a216c652888c8c8b223410e885b048e098410d89cd11da263c03888008c3f223410e885b10ea091c130857f92da208217dc8d9107d051e2fb89d8815302a40a380da85d70bec3db42bf88a2092404a85df0f4e1ecc3d487b11366194449c875701c2036c5188b9515d6128430482eb00de02a40088335057e1bac374864f0c5e11fc13e857e8c1311443b545ed8492177a213c6b5084d0ff653b830a843b22342f688e1001220041fe821d11ee35746ff886b0066180e04f8b348bdb017c48489bd07fa208410e88f7111a11842fe860d107e180c2f68547135917b62f683308c0711841a58569120e2f944fb88008bdb17f46b543fd911a0ff402f89090496242c41085df10ea178e3d9894117210ff6485821d11ee223440083fd01d2100c73943e9855a238210ec88d00be242410e860f092e003c400824b104221d413ac26706bd087602f888d092e242c32185e3043a37fc02b8033013e262c05c860712ea09040738a770342020413a83a507f6023c17080ff087e0fa213ac2e3061a104a10ec497014a37fc70e83a112ea015c2eb821d04ea135a2f1c05f12122004410883f0bc62bc448345e38c86200400488e102c2017c484824b0bc615a42b085651ad60cc22f1c643121618346d2844708ca0e841988bfb0a0a02d6234825f0169017e02f88f70bc6192447045e38bd6017c47b840f10020024446405f8bc6017c47043b384f60eca2f1c5d9111a001448589770bc50ff64c6880080bf278c4468009100217642f583fd11da0e54410845102b6104445985e911fe0abc1d786b50eaa2b2402f45e38bb220042e1c0d3008d15d62688aaa8a9f1024448452f807203044f845198bee06ec6ef43e5874a02ec1f245098bee09644f980f30f3914163018d570c4913be01b830a89d7270c198433d8ab6077419e84e4899f002402388e711e6277448844cb84ee2ea2247c5f717e90f661ec82de886b161427e44278eaa269220acacd10fd10264a9888e869f0d3c4bb8884869f2634513888b1562003c43f8889055e17ac1fe8887072a352c1d78c770e420ea41a743f98dde1c521f1c3890b7d007e09c801e823b04743fc43df8ae22f2a1eac15b05390f362b5833086bf25b4002435b847a2c64460434f8e5a22144468a0f08d2254c6b843338ee207e45a041e984f2095c0f4861886470c9c197856c862f02dc52c42fb949a2ae217bc3cf079602bc57441e58c2e18740f28c868593102450342c790ae091c44442758a92188a129ca5f0bbd093e751888a8457180c640421d892210f41978964840f05a40074013802635e20f8cad10332062c460863516320b7a0dcc3591b6616120afc2a105460f4207ec21b04c2376a063c39d165d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x369424884608cff2a741e084910805194e29087f5117e1914469888106ae0d541e5872d0f4e21d42f0459d86ae0d541a9881c87d314843fa8179114e21a418e804d00a6014418a831b17ee2204419835506a6167446989770bd60fa455988bb081e231c45f8451072a1a022cec20b17821e2c3cb872d1282378c29ec84f06ae0d540cc86f5154a029c1e988be8a430c74026805300a20c5418d8bf7110220cc0a985210a7a194c467453d8a4217640bc8881001222ec065822b11ae17f42bf836b0efa188c30585690ac20cc41cf848d0906106c1b04521910208ac46b85c311a5115e73685da845708ac1dac35706b2220443482670f821872162c84f1ce61fd2115c64511a505e62928179058a2204290822b117614f44e183a107821b4c16d42c582f208ac05188ba84572204290831d06360c540298051009a077c0048457076a1fd20bcc88106ae0d541a98179117600243fa82c5045610341fd88bf072a1cc42288814858b22040bc88bb0012027c3fa422b91ae05e445d82c50bfa08ac2eb84c109a2167446343b5858e0ed22cec1791176235c2fe8881063a0c6c18a805300a201341ab835506a6088c0be883317ee1674467857f0eee15a43118331091a120c45f8451102d167644185571a910b1644080090fea148418e831b062a014c028804d0baa21d422b83b505ba0e8c2ce867f0662233c16288c711061e3c4d78ca51cc2213a441c359158620ca22bc35706aa115a43ac2470e1e213a0bcc8d71102148429e8883014a270c43a8179117d21d616e839d0b3a21d20bcc521110214f40528179063a0c6c18a805300a201341ab835506a62fdc446815b094a1d4439683cb07a60e4c0538a0501d5223644085210a7a222623089909107235c18e831b062a014c028804d0fea2fdc419888102a614841258add037e233c12f864890eb0b6c1e0453d880e0ffc3fa824b0a79148646985210bd121c622d833083cb2fb40f242bf82aa0afa0f4c5f703d120ee0108e5286cf0ffc1b345c38196170a25ec3ff1075125e23088188827125c209441d892e107220bc497082d05be24b816e88cf125c233441b892e106a1c6c497071905b624b816c8923125c248400f897a003a25dc4bb001d12e625c800e896f12dc00744bf897e003a0b4c169001d059e0b3800e89031204007445b88b6003a257c4af001d0fae1f5800e87ef0fdc00743f387e6003a206c40d001d12d625a800e896712cc00743838706003a1c5c38b001d12c6258800e870f0e1c0074385870a003a255c4ab001d1226244800e8917122c0074485890a003a241c483001d121e243800e87030e04007445f88be003a231c463001d0df61be800e895312a400744038806003a230c461001d103e207800e87eb0fd400744018802003a1ffc3ff001d21ae1a68c5290b7158442bc569066121462c48a96858b15ac162483f855a22ea41dc5d30bfe18041b3483585ba14323efc7df0fe9208673682ec8817102c007481d872a2c2240bc3950e6120061ac835506a6130c1578c908ffb1cb44af83cb0fef17243ee47df801222ea3eec35506b213ea3e7cd3511c5146e13b851a8f8f185425046bb810a342435d47c58a6634623dec63714351de61f0862905c215fa1fcc335057a0fe41ba47378ade1442163c3fb058d1b261f88e6e8d8f062c357803905bd0d260f78584868b0d241a283128ccf124c268873685fb15fc312400f85fa003c4f188fa85fb003c47d8953001e23ec444800511fa0bf44bb85c30ff90bf647a88f91076155c00788fb1112001447e88dd00121ff455985eb11d210441ca88af0c8a199c364846916d21d7a163c2dd07c907261f88e60824b15fc311400f911221c441d87c710ae003c0f888d8801f04943e38857001e222436382c70f8a061447a822102fa20ec438881d039223e42fe879b0a3e19242bf861f0ad224cc14288c903f61c940d7850f05fa0e320e4c21b0bc21e9c3d4895b148208bc1188a4f031e063405381c9028a05240ab80e70ef200e415988ae8393086c2f087a712b608bc0c6818f0f52290452784c309be1ecc4a086d105261ef410481c911ba095415d80f30ef11f1e3e28185024a088441d888901721bd400785fd1bfe090411f8033033a068412f80e7028a02045e488f91532170426b85690bae0e9c19847c59316049644481250ffa092c41d820b16fa2842275c51f0a1d0c0e1f68598837f092c3738ac4824b22243fe800911ba028c1d0812510ae1b1c11188890ffa002446e80a316fa207441d887111f2092c2ec817d030a23d42f188fd0c861ef43cd851f0afe187c1158569037e23242758a9d1c2a16fc181841a8f7b086c2f087a70f661ea44ad86d112822904118829314ea029c0e48a2b01e209522f1c24b172207c637089af1949049644487fd00122374051881d10e223e4111812503e2178a092c8890ffa002446e881d10e223e40c283a10bc617f42eb84d70dfa0cbc2c58777024a35822f1c7fd049623f42f185de86cf37941b347bb8bfe13542c4854a8f3b0e84346450989ee1422297c52f05c233fa3cdc5fd0ef91e4e1328149052d1df62bf851f0eef189431185bb1c0605040fa88c1050915d64af857705aa32c42ba4771814a02c23b5c2d5164635b454f402d805a2bfa3aec72d12be2ff23a4c0a30eb11d0e23a8bab0941) (ReplayFast.packedGroup 6 0x373443643e587ee0f9200ec2470bc21ecc4a087a712b6130c44b881910da054c256821b04c21a2c104801c8d0b2064342886c9103221400988db05ca0b843e788e5064a055c4738643103222043068447130211a4243815b1cd52206434848d1301055e44287cf11ca03a412585db0f6625044408818802722140ab88bb11be130c3e788e5064a167c41b801304961fe44aa8187058a24fa3ebc4630c19004e47382d505ca130c3eb80130bc2061c3d38241047a1b44396895f10da029c12f88c109f639a41e8806303da17342e2825904ae04a40dd81b89177055c16a87cf11ca237c2618325113622142ed87a70f66257c4a084fb1106092c4578a47092e185456248af88e2291a44dc0e91109055e46f87cf11ca214c2618837113617843d387b30f52256c4a08a41110a21b40ab84f183020acc2704157912e086c1308231015e13c440c815704121a2a44dc8530f9e239412388848f9f254c192c325110917be29a840b0bdd0c9619288e5000a239c44d88df064a239400288e3106e17ac2078a011156089c3cb879512821d5c41b88e7041620643cfc15b0532327c321879e87f3089c61d8298864b21b44718837064a214c2ed87b312822364442432591c60c9446f83f904be22143e7881902b63aa21fcc8370d9e176c3d387af13661c7c4428b9d1586239c3218b8e864b0c9447188df106e22143e788bf115e239c45d87f91ba6098442986cf1bfe0fe42ee48bf848e092c42989b90ff10c9647188df106e097c44287cf064a239c45d87f91ba6091c42988c1117e176c1fcc4c300c617642ab87a70f521ebc4af8a410e3e29d426e85af02fa06041fc82e705ca2d6428981871a1d22fe123870f10a522ee41b8be510310c96074824b064922ce07a87dc915f099c19248a78b2215fc145489f84ca30fa1f3c3e70445227626f84c10bad226e2e187f8911b1afc30b48839032001443880e90496177c3d9894111032e444364875890212da438c3cd17b521a62b48e9286230e14188484f87020e2c0308bdd0b1a15842dd483f97f62f72290c5330a4120ce24386268c4306c40198dfe8acf122c31088c90b7d157e2af856717b920866048b5c903b10042f541df873a077a40bc6ef0c9520560e18c5690030b541b687010e6a32ac1e9802b08e61ff64a3859c8fef103c2f5450980b214dc2de404d809a142215fc04d057d1fd60268ba08fbf01345c4466d809a19b2089c04d02251f76026892a86f301341bc401d809a00723c7c04d197d1af602686bc8eb7013464342a5809a0a92274c04d09d11a6602686988e9701345ad4747809a322239ec04d18411cc60268c588e1701345af4273809a09ca384c04d17151c1e02689d28d8701343a5467d809a2e62331c04d171918be026862e8c77013431d404b809a012a330c04d0e15190602686408ca701343304055809a0152327c04d0c9d192e02687068b3b0134325451b809a2b92278c04d14d9117e02689828707015c1c184bb097e0fdc24a4443891212ea220c381097d10f628d87a6879b06141e643df84921c8a1e6caed079a001430085ff0ba222443dc852b0e110f3611185d106f615ac1e68aed07be21b44428c4500be238c3e78b6704960f9e04f87f887bf17441bd856b079a2bb42f882ad10c6311402f888f1a9e097c13b8d4710910f362ff8601196a17440c283cd09e10d9e1c3830a86b3110422185d686af1fa4004882c86ab061441e435388fe01343a387450de6012c16b83de863b2a8425b431b87da070c16e866316620b6a18ac43d0d850b164af8e3884570e0422f84b683bf0b7439e41798972020425b404d91020d5c44081df04560d64467804d08c2167441f88d700a3121c5fd404d83be2204115804d090e235c41f888103be08ac026848106b2233c329839d19160b14153805300a2229a029c367097a1584306405186aa0d4c41085e4809b077c1ac88cf0ca608ac0bc84b9096e02041c282e107ce04d4026839d077e02940b5404d83be0d644678653096e0e14453817911020c7418d831500a6014402688bb10022fac41f8c468ca722040ef822b07ee0fac3ef459d83be14f6231887086b322041ac83531066082c53f450387ea17aa0efc88103be0d5e11588d3000a235c2e18ab30fe9077e1158179063a0c6c18a805300a201341ab835906aa14f4123824b109e1fd42978aa511762fdc0c381df136a0e941d587510bae257c26085028a7b177c3d887570b3908ae1158881117e05e429e87510b3b2ef40ad881487d3118425b83b58b66188a162c24704960b12115c3e904560ed446b43e98456235c0028880845708ac46985eb081e10043fa88bb00122202115c179117e08ac453853d0f4e0fa229ec35706aa1ff21f4c5fd06ae0d541f4876d0ee6290439a8c93079622ec1c985c907fe118448a860d077a30ac4634521870a17021f4c179063a0c6c18a805300a201341ac83550bc21f7428084c3030e2fac440824b13d61fd2115c179117e38e41ab872d12be1fdc6eb41798456235c1f488cf0c8a234c324825f0bfa15fc31185210fea0c74026805300a20c5418d8bf7110205e4243815b177a1d443ad872d12822f1c123853c82f305e4453822b11ae0fa446785fd0afe188c30f85210fea0d541a988bf0cfa231c2ce88bb014a194c1c985c90cfe0a9c5c2854d0c1a)) (q (ReplayFast.packedGroup 6 0x1ae416c85e300d6056403382f306761c1431d862f0c9616bc3a0877f08b20abc158855d128e05cc0ba81d480d3019c03484a480e701cc24e42d9809211c41e385e50f4e1ec43d7872d13661d5c38f8e41141618742f185c50bea17cc1e58b2505b2127437886f300961e0c19f85af0b05178e2388e5e8b431f9c2018e728a3718ec3d041d1872a0b5434040dd8a36037432940e581ca201c449800911ce07444de89048a770e7c20ec0a30c8e0f0c1ff82cc83a3224c07288070012239c413815310f6211429d85a10742088c0be841d1222092c2f08a111436094c0df87b3040a08242a9855b03a20a9c132869317e60f0c07a844702291076072880711260024473841d074214ec42289531412243c45c8b2f0416155c1f78401164230f4479878b04be0b544af8d8b047916860728807112600243b0453b883a1914367891104be0394403853b1125159e0cc86348abf098410d895c883b0394403841d11ce34b4449886110f6209c130821b158a1b744ad8a2911e627740df89108a7706fc413441d81ca201c004889287cf0b5426182af0f4e1ea43d8872d12be29043808a0f164635e427d8a9f146e0bb409681ed14c616840dc419b95b2137a0b8c3630b42328a072c19b12221b5c04f819b12220f9c45c853b0bb61ecc4a08039083a0a9c0728171121e03bc0a28207112621ec42288d91792218412f88bc82e314cc1c2831281cb039447383e7117214ec4138451083a0a9c01c819b12222634482889302b6211443d85db0f4e1ecc3d8895f12821d5c253836306260c2c299852505a605c448784c309fe23640c38aa510c114ee1f388b900720394473840d07f623cc4138451166e024429d88610172039c10388a88a77066c488889312e221ea293c19713d1131e0cc8c0d0d5d107641383e71172131c4c6890501ca239c45287e50a4e137420e8d0a8a4f066c4ff8910898f00e407288e7098e0ebc1db8395012223cc1fd8e0e8a03156c2a98324898f153407288e7088e0eac30643e781ca239c4c68905114a1f9415783e70f5224e452083ab108a209c21b854d0ab6154c07d836a886f0abc26e8db9083b139460085c9098e00541d7863f089a115433043e78336176c48843918a3e20fa1b5c93914820ebc1db839701320eb4192c17f0fb90b2649c8a411825072626e80990549066e4c58893108a05f4072898d144e22e447389050bd6254c2078a0d121d03964c680a507420394164891081cb262c422817d014a263448288a501ca39cc0e480b91126100c20388f30dea22e426182d50bb61e9c3d487af0e5a257c520871f162a35e427d8a75044e07b42ad853b01fb012c72c40e5931a02941d0886111260394626819b08050396052803913e2101c05b899101de081c0b7846081af118430640478aee257c624839114921402021c5e105aa035a005c0fd0ff22064005888511c6010c5f28836808703944f188e4803b06142948dff042e1882005c0e50aca039429480e5064a239c098801d0016214c3bb858b030a255c43588c1086e2f7200ec32511ce03942e886050abe24bc29480e480170c94473804711b608940728565079a04c400e818512a614a4622898d09e621ac3bb85d508ce164c2198437050a04f400580430839007622d84870039011e02387f901fb26340724047844a221419288e71aea011c1128d75110a21b407e895b0dba1a12192c88510da099c2b380e50bc6149c002836b064a183c0c28abf03ee0e1469283e68bc70c9407285670c1e061429484f3157e336c0fb436b84960daa2b3c56501c90dae4c687f8864b0dac072c0130f9e239419280e5110a092c12387f901d2214c47380bd0dea030436340e58bc61a2c2b380130f9e2394192864904be039444245678bc6004c192888501d2159c47345e38e4a0c94009856711ce147c3e788e5110a206443688830bc614f4429883f89aa16240cc850a8acf147c2fe8649024a187c24185671192213a392c0130f9e23941928885103221b413a88e70c92055e12f81be803b118c41f4013910a055c307801d0ff21f3c47283250496190c43485e102c21ecc3d889410eae0a5c12f801306c6129c252844708d218342d9862880271f3c472801d0ff2092c19288df0bc21e9c4af8725002622ac29984c30b8216fc2a6856f143625a427e486982ae00743fc87cf11ca092c3928325002622ac29988df09860e1429085bf10d2182c2b78483096e21b41f985e111b61e9c4ad895f01fa13f4429818706b51c960ab801d0ff2004c45587cf11ca0c9410188c9110a092c508814502c2054c1c2848b092e12ea10ec21704390a460be823a82af055c473401d802622ac192801d07120a443928dff11cd0a464298325002622ac3e788e511be14cc01c872511ce221412382911192085444b8adf03590a4601c85330f8a06bc0be8adf1436164c14847258196226a00ec0cb003a1a2e44d88e6803b007402d801311561f3c47283250a6600e439288970d1606b244bc885040600e40ce831706b6051452888528e4b00e4299805b035e1a2e05e8ade803b004c45588df09860c942998039119200742df81af036201842b7818702fa258c35d401d8a661c92009c8851102214c3e788e511be20dc009801d0ff1004e00988db0f9e23944408853048e0b9417085e10f6625041f282471032) (ReplayFast.packedGroup 6 0x544028891001223940028911003a0614041c3a10bfa175c26b832f01fe28ac11c850480f700544028891000a24446ae800911ca01ec00e8c0d00c200dc0d481af030a088431a83a10bfa175c26b8329065e152418284610922188a03dc01d002a201410180af116e22440028009122223940ce835b1aba303411e8825121a018412f8153108601ec04182c31206155c051822302fa069431a82e3061a0a9c16dccb709c90b0e2968185043102be00a880511220024472819d181a02bc464890c833b06744dd40af84062aec448800512220054402800911ca17f4421823d04be090400e859f1aba0b9448185130aae086461e822108c2023406b87590839007600a8805033200742cf8891000a002448888e50dea1b3c12f80af0406210c2fe879d1206155c16188b7187a118406b86490ada0d2c6aa42c39122001404686d30d12355416182db0ada3692057c891000a244436788c1033202bc45b8525162d02be402889100122394367825f000a24442cf85a30bfa210c3ce89030aae30f423080d7015e0fac40a40af833202bc2a285470ce902be344856d06963554120401d921a066431a8891000a24440c5835b05bd005619e890d002a066428f877e802b0cf44868015116e14cc3bf819502e20f1c171801d1122001448880bd074a232403083890e7634e42e04015867a00544868171078e007448188431122001448887e311460b9416a8955030e06546bc876d0ee6290439a8b15017a232403083a500662394209843f14ae02bc73a43a59122001448880a1817a02841d080b913f617f407f838b8bae0cbc26b4015921a05c41e382e3003a240c44880051222095445b80151bfe090401982170716029c66383a502fa100c34f88e48eff2244002891112f637fa12ac53304a900560c3890302e2210c448800512221f8c4518d790eda1dcc49c8a410e6a37fc10b838b074a100c472839514ae0abc55c8e75141e156c2a983af002a05fc21087dc803b2244002801d12210cf644888791316001448881711bfe00cc05c8955047e066412f8c39017220944aa8187108605f410587e31146155c04f80e7028a05a414c86dd0dbe1b944af817b0d6629043ab89f503ba0cf448b8571007e1f723bbc4130c0d1d860198a588e4b09844a84705848e208c4b788768de317943d989411bc62b0440641a38ad6068a33ec48308b612ea2e3c2d319862c8a076c0611bf205a41b380ed05a632b223ec20702dd10fe6ca8d9702fa34121d2c1690e090c465dd8baf009611f212ac039081a0c420d8c0f501e61c1a0b2c2550b8e096a060c1b102ca03041fb8aa5032a066416888a900c21a2c0a082e1169d0b46019816901d906c6556816482e3059409dc0c10dea08fc04f8e6107f60b8406083a5011e260409d843f01fd05964aa898b036226340b28dff00660b441a1834b00c606641718187107223ac44381a1033a17043928a2311de23c4105855702e2176a168c2cd1a020b422bccdff006619f20b8c2e5098622643ec87a70f521ec43d7895f14821d5c38f89f509fe13742d785710af20b5c0b883350de21bdc203840d0096190427488db08922f0a0d8c1b10eb725540d0898a836306c4392c70f131a1c942f488f08e4b05946ff805711d620e439288ef1192176401980b90c0e027c07381690102104c2e089fb0dfa0d6407f4725806622b4443830f0cfb05a4301430f8bb61eac11341b182ca37fc39288ef131a23ac443870f00c600e417288990fb20b8c2618af9061e0c344788407081a0d8c041835d0bb6236c0d881870f4e1ea43d8817d12be29043ab84fd09fe15e416b86f10dee19f432084e908de1292392c1651bfe0d6c659873a82cb206c44388f3000a032c39280e911d602947398223080605f40ad8839017227ec37a80f10bb621bc3d387b30f5217dc13386d11282290412d816505311c964438975014a0ab446d452f90fe032c39280331bfe22e44c680e90a5e39cc45684030bb61e9c5a388668e4b21fc4c680cb0e4a03a445c8dff115602e42ec82e10c0e027c07385db028a05a440987b1082611443ab87a313011c964c688b1017202844fd80e70266176c3d48a41044605f452782a7153a03fa382c987097d1b1e155855b17091afe34284028d3f0b545918d6d1ce91a2e01c840d01d91a162ed86bf16e1195621984908c9313542a28c570ce918fe0b4816700c10eae00483a907560f34074460587ee20cc31181790c0a12e2310c6230c4e181646081ff012d178e231845b17a5160e0b48387001d15761c384be89f30824102859c893312ec25c838508310f2e24a84ba867f0ffc1c284be86770c9c1c084bb0282125217bc2f70fce02b412485df0f4e256c348880c85ef000c065880f1316061407482f38806222216cc40d16990ac6124869e80e701cc2504193893a12940ac84588007000c1368e86815f005428040678072101c07740038006091c43187c11a99000e0018ada805f06ec0d987068007126423883c712b61cb44d98e851c82246c505861d13ce02bc2e285f50be608bc2ef83cb03da1ec427c87010eae2c9424e80670c9e015417b875b0caa1aac19d82f3005e000c0c9406788e226cc50585df0f621d5c2fa895b1d0a0f1c3968e410c3a17cc48d80af13ce08bc0f685c5079613e4592849d094a1ebc38f87010f66))) (q (q (ReplayFast.packedGroup 6 0x1374150855b0aa613840e7817f03021e9c4af80230f621d5c38087b312820c3c508829914a2092c12f83c505aa132c352878104c60fa41db8451093618ec3a081eb09fa0d243c7861506de064a0f5c1eb0321098e1338263032210d2265c5db0f52290426184e109ba1e9c4af818102fe0a8401186308937112c1db43e98496093440543c58472386c32d86aa854315342ed87b10e021ea452087b31282130c150829f09c20bb40e783c5088e126c538829901ca099c43243c590220ede2ed87b10eae35f42a984c30f4e257c01187a914821ecc3498941061e056c25384a1076e0a8414f8acf16b213840f681cf053204bc30a81b8876f156c2a984c300460eb417384e10302074c08a842d0a010eb6261802316b213ec0f68b010b0a06e43c0846f00950e262ad855312720abc5f7836a86d30fac26543578bee096427b88b286ab0e5c22683ae822f0abc1db872b0e4e1a4c4a28e75153e06040bf855b03a622cc08b4333965a0e32168c9ff11390b0e1068a6884d315dc16b86f70de609a432685a900ea0da4320827f0e8d09a62a8855916da31ec32541e38ab2169a0dec01510bd05ce04f82d88263086c13b85f704b22e4c0a3405d80ba20b2059c39d07d60efa050c95f12b6247c0c782691245004615e80170022038202ec82b014220a416181f100b9019e052806680bb028441482c3048e01746e6880880bb168c02e844708b6118c2308da1106e0d5c05980a11052098410d82c3048e329414b87a7028a256c49e868a816720dc29c8809014220a413082c3048e02cc0c282cb138902ce16180a11052086c41787cd107a39ec2f087a70f52256c3688939148208bc1d783b703c6171404c83ad04ae05cc358405d80ba2114059884110e204c441b81a9801203a2098c0b310820b0c02e8845014220a41308247078a20c414b8145067d02ce02e8845037a04c441b405d8b46080c050882904c2086c1618247105e1f342fe805d0b3e04c441b835701660a5c20681450bbe20c43d387a912b624e4520822f030e2024306854d086e20f41aa83890ad606a45dc867c816704c441b8357058601742cf85fd014220a41308247052e051425f84b908d2121c41c8e4f014e183434582d1016504c616180a1105209841238809158a0bcc3f4405d8bfa2104098883d14e2017424185a5106e0ccc1f483ff1061169616181250c1e028441482470f9a0d5c302883905c617841f382551061168e05088291bc60b0a199c82b0666168c3f443c586661fa40508829058609dc1e2882c8b470b0c0508829105a09841e2c1bf10110cce19980a51b090cce05283a1078a20f415383cd066621043b88839077e100c1b685a30f621c0417682d50d19168e050882905861794123882c878b20b41618333108202844148ca50f5e1c7c2d288450bfa13641728771078a168c5388a7906da15b41978634878b0b0c1998841014220a465287af0e3e02942d288450ee20f1454e840306da29c431ac5fd0a9a169c2b786230c4a0504248458789ba300426185868b4b0b0c17287711072028441480030a2d168e20180a50ef6312c1e2433390e220f405282e50586028441484d9066620b4404897110550cce2cf84030ef60d6c1994517880639ba076c5db156e1ea201ac395081a016401a80ed12fa03ba27fc18713ea066221fc4c30aee32a426e82e70b4d0ee61f58c8a8667017406b423989f613fc0f6819082af0a9c6c240a1847220dc41682c3014217f4422882b04ce20240df87e91ce61afc0b840a1847220dc1d0882d047220dc0ab80a1108a20c416183330fd21c3c0b888af05e50cce11c8837105a055c05088450586092c2f087b3128210fc41540a1858617642eb84c10a2e0284199868d01460ee441e83c3054e1c3c3f4841b049617843d480d71482364a050c5a30fd202944ba80a08b470b0c28b85d90196139c20d80a30782270c6fd8c4c89cf175c23080d701461bf427383c28a2f145c05189750186020c31a45178bae130416183330d1a028c1f883b9107a1fa41e1824b0bc20a9c3d48a41137d055e4168239106e103c0ab451388c20ffc28b443f972220220abc2c30fd2092c404882b02a6028c11183a102fa0d540ab82c30f9a17843d987a90f6225045208757149e29d415383c107860ffc2238bc71582227c253826300ea169435e41578586055c367440f880e39ca11cc82d05860ea41ab840f055a211405e843f050223046fc85130472027c4c5860712ea039c0be83fb107a02040cc81a105c60c342ed82a714bd144e4aa8356887f26e41ab440f86ae0ea441682c30bb205c41e3840f108a35746ff80331316088430380b9082618fc073440f87520ab21d2c1990d410cce323846508ba1b4c6d042c385860cca1c4c5630f210d0e6458515068612fa161c2c310590d860a0865486670ccc3f4435b88ba18041cf8360867b1174549433390860cf41998844867b001441643338c8a278c41e8a271062130c4bb88371cf6254c55985eb108220e420782d5072a0db4340830594e62e12161c843000a170c422419d8c160cca057c03f007a01ee10d804c803b0b844c04015802a2014448800911ca26ec057807b112200144888015100a0024472801d030a088431a83a1189a17f420d85d70dfa035a057c015100a224400488e5000a244405182230186) (ReplayFast.packedGroup 6 0x130c03582af0012176c3d387a912be24e4520802309e239d41098a9f02fe29442a685530ab601a41db83ab01f501ae02482e50bb61ecc328809d14222544105806b018223bc46d814f11e6099c437414f84be01242fe86270c4a120c2c583310ad2035a060c25f009203042fe883282530fac4ca40c18252012426c82e50182220442940c185c20fac23089c1016602445cb406b85c201ac060825f029e059428b88da82cb0fdc24383e10ba620ca0a7c1291b5e2182094c26d01c9030612f87eb0ff21fec063880304da0e7440384870ef10276123824b013a01ae03580c1018f1fe41f587fa813b1fac42a86c910a501ae06087f9018e1fea034c84b01821fc2027c5530ab6012a024c30f0bb61e9c3d987a90f62257c4a08a410eae064c14f82ab009e056c0248205041201a45e3824700d6027407e832107d20b9c1d640fd8986008c2ce86a70c821d3c383855314ea05fc0c88d7909fa15f423f409d8986176c3d3895f0046167435382ab053e1ec43ab87a914821284252844b05ce1c1c11c855302fe29d2035c04f02b6176c3d8875700d6112c5e1406b8bb61ecc4a0804f00d22f1c1258247009208140ad819305660aac157829f0f621d5c3d48a410d261e9c4af86d1098601ac27d84fd05aa0b9c2528129013a154c53a81c502ca053a04ec04b0c961a94339819102fe02743ed8a7480d7176c3d98941009e01a45e38049040a056c0c982ab053e1ec43ab87a70da20c3c03582d505ce129423a812901fa091c29f854104b6053e42381711a7d01ae18785db0f52064c14f82ab009208143d98941009e01a45e3824b048e0acc52087a71366257c39686d116b201ac2a9814f14e901ae02587810b0a0ecc6b18263108d01a60248205009e056c2ed87b31282064c15982ab053e1ec43ab87a914821e9c4af830f09860a34034806b1c6a138c09784a505ce2d6427d814f14ea154c02587810691053e0bf883a80d3176c3d887570f4e257c26183e904d601a2035c4c30bb61e9c4af802303260a7c1598049040a08242ce82ab0f5229043838553038e29d2024c04f02b6176c3d989410326130c3d3895f00461ec43ab830f053207bc0248b591af213f417382e904d612943c2812f0c2a01aa024c4c30bb61e9c4af804f02b61ecc4a0829903de2944560819305660aac14f80230f621d5c35c814f09b605fc0c886a70d5a01242ce803d0f0a0dbc0ec82e90cc2150427d404984be092c02482650b4a0934423414f8986176c3d3895f009e056c3d98941053207bc528819305560a7c01187b10eae1ea452086b9061e29d42a9849b00961a943c081eb02ea075401e87070f1e04bc1a484a500d30b9c27d404f8bb61ecc4a08193045a01a410284c30f4e257c0f7814f02c2013c159829f0046256c21a87e702e2202c0c78235045e3074745414f886a0a6a034c22d03260aac157829f0986176c3d3895f00461ec43ab87a914821ecc4a0806909f613f4173814f0d4a0a8425383e908b210d43a0863b0aa629d40bf81910542294462082090ca5053e2ed81930f4e257c261806909f60b9c27e822d05660aac157829f00461ec43ab814f051e1aac1cd828902ee18c21f4c421094d0e6e2ed87b10eae108c1cd428f8bb61ec43ab84c30f4e257c0118193053e0abc155822d00d213ec173814f09fa0acc1f4828908461a520a7c739051e012c2f98459094e12740a784e91199108e214842309390fa60bb8c1d03210a3e2158425093906e62368c7a80d30c3c2ed822d09861e9c4af8023136601a4190843508de053c0b18161037211b42fa861b051e0fa2237c1930bb61ecc4a0830f04d60a5a21ac247049610d2135c5db0f621d5c1b7832109861e9c4af80230c6a1a9c13581b90c2a184c13684a1094a108c173828916b205dc11c426b8bb61ec43ab87a712be130c237826b09421294212842305ce0a240bb8b588c6b1e0c384858486df35f41b7842188421292135c12f04d6129417382388543053c0b1865280d719044664069861e176c0c9829f05560abc26187a712be008c3d887570f6625041508553061e176c3d989410f621d5c26187a712be008c0c9829f055e0aac3d482a10a8215f411682b3148229d40bf806912be008c14f863080d3176c3d3895f00461ec43ab86a50e8a18d423f865300d208240b1836f00d6197a31ac5db0f621d5c3d989410f4e257c368814f09c608e417384a5025e04a44a881650496098c40544e3848e3102150c04b0c760a843c087410412161422c84e30e0d08b62ed87a914820c3c3d3872d13661ec43ab84c312be008c0c9829f055e0aac16a84fb162a35e40f686350aa629d40bf82b30f6625044ad822d08e618c40f686531afa11644a3873e845b0b541e986311076091c48e822d1d1e194a31ac04b0c7619843c0874109d2161422c87c71ac516962ed87a712be0b5427d81ed0e5a008c4ad84cb048e24743fe44cb85aa13ec0f6883a8543012c31d86610f021d04274858508b20a646be878e8327130c2ed87a712be008c3d48a4109c213740c0817f039e0a840c986310995168e22483ae87d30fa440582470de1132e0b08163029e056c2ed87a712be008c3d887010f66250432b86531c360b540f78295048e10d640583e982e21f9a1dbc3af072e1f72131c1710fd907be0f788c28327130c2ed87a91482)) (q (ReplayFast.packedGroup 6 0x1fbc2f485350fe601740cf82c4823b031c3f740698fde031c403806911820a0c0ab8803119204fc08e817d030a1fcc3ff89ff0d75055e031806904be01743f3815b179104fe141823b023a1fca034c0c7100e1b3c11f8d5d0bfa018c3128627027e01a42c58b29010e12444ba84d7062901a62fe86270c4a163c38a8329065e14143068467073a1242031c0690032201c32180630c4a055c3f5823f1aba1b3c2c7808d0a09055e0bb88050fde1fb4123826105d9018e12f87ef0032190c4038177100a01a417682470fd60a0403181571bd61a3429e858f0c1a188c2b584830661055e044897480c71fbc0bb880504be0bb412387eb00d2200c02e8019100e230419087f90ffe018c0ab80890445055e0be82b3011a1fcc1208387006e06840c5406380ba01a440187ff0aae05dc4028019100e1fbc12f82ed048e1fac460806304161fb43f386430f921fc42eb8157044605f444e876912821ae414c81d703ba05240d981b7007e1ff20abc177100a097c17687ef048e1fac190822101221ffc3fc8019100e23043f687e700ba190c3e487f114ee021c37a86fd09ae183429c8549088e045c31187f3095612a40ab84ee86430064321806901ae0c161d085d70a8e26f43a4856c85db01a4401805d0fde082c0bb8dd310090ace4ff87b6833b120425c417780ba05dc40e87f882ef05dc2f787f282ef278c03488030fde031c32188070ffe155c28187fb0c8a01e6261807880d301a4403801980321fba034c19d00d214f454c84ab17f501a62fe8bdb0ffe29c42b485610662120c09284c30a9a067417684b700d22014205817708021fcc3fd87f900f32a7c0ba875e80d329c42b485610662120c17687ef096e19f42fe812517b61ffc0ce859f05661fac03486270fe623041ff83f300f20b8c69d42ed8ad2158419884830bfa0ed20cec19d0bfa29c42b485610b620cc42418622833b06742988804833b14cc3f9853d0b1617f40ce87eb023a18920cec4610ff214f402887fb0a661fcc3f7860f0f92091c2f0819d07ce14a43ff429d8f661ec44a08757053a080c18242b3848e0acc3d985de8567091c40182ed06420aca176c24705da177c3d9832192821f9c6e687ec85db15943ff85610ad20cc42a680c7100e091c3e487f10bc21ea449c8a410fce1fb421b82610fe60bb41c281450cf90bb651987ee856715842b483310ff20e7c2b2860b0839062e0cc89ff149e0a9c186831307e60b8a0abc8c102620b8c2438d12826306642928d0e823b230403487ff0aca255a034c069023a1fbc024805c80d304742fe87ef00d2035c3fc82af026101a63f785fd023a15842b4805d0662120c22d86230ade16cc25d81450bb601a43d382d5056504c6538805d08b6118c02a833100a21fea08ec2e5023a0b7c0c5411d8afe385442d879a81e3147433240c78032183c3f380f105da1ffa00cc11d0032174c251874900321fb400283cd0ffe04742ed82670be21e9c4d986190ade186c23487a914821ecc4a084a308c2017406388030aae055c4dd40c7870216f425d82031d31006608e846100321ffc5ed8803000a176c3d389b3018e00643ff84d1023a035c2b1856b13320cc200cc11d08c2001426c80190642200c06b85610ad20cc41cf87ed0bee099c28f834f06b60fac2ed82df0f4e1b444d981310c321fac2b781990a1d0d3e08e84610642200c06b85610ad20cc41cf83ff0c8d0c86190805c82af05f427280a302ad0c862ab80050bb61ea4520811d04b70e84653889c803300142ed87a71366006440180c7973a1fb200cc0050bb61ea452087a71366257c36884c3023a11841d487f101ae15342b0856914ea137402e8331003205fc153839f067a0ffc06387f30fda24fc09884ca83cf329c26f40f1900e00142ed80050fda099c2fb805d02b604743e487f10f4e1ecc3d886d1136625043ab861b0c320a6430884690ade079c101820b10060c845a185610ad216fc19883630db6129c078845304b606ec58043218a66147c02487f2860b111c57e42ed937a0472162c20b13420f543f342c18b5e079c2d342b392be2b4a0eac38503a90a8e2438604853f1194538429b911a176a147c90f000a1022146c45b08c63672135c0090ffd09962bf850e84c7246438342398b7e36fc1c6835d00b22b7a11ac34f0fdd08b626483d683d70e1425b41d58c7e003a0e8c21b04ee27ca0e2c38510ea014a0c9c2f5096d06466da80730ca505de1fa85e682eb0b54396895f1836283a0b2c3630975057e16a8701005a3094056818d031e2002050ce0901421b720a7c2d509860abc18281d0825b130c15782b50e9503ee1ce836881830a7c40b82c080ab130c02a89ff09e101562618a6505aa130c0bf82c500aa1ccc39686ff0f4e1784123824b0789015616a805508ae28da02acd7905aa130c27d81ed02fe012402a82470bc21ea40608a410aae137202ac2d509f607b4011823909961aac151815f00aa04b46eb40c185aa130c3d387a90f621cb44af8a410e02008c27d84dd05da298c2ad873d06f2375c09683d081570b546eb83d3073202ac3834013898601a42ed87a9148213c43d3895f1af22844009817f039e080426540138bb61ea45208a4f054e01a42ed806b0026012405184611b0902761bd80d680271364009406b89861e9c4af802307520ab41f340698092) (ReplayFast.packedGroup 6 0x14440c81030f52290424b89ef03cd047e0288819029e209412582470fce103c4054103829e176c41240d189be13740c0817f19f5026e0a7809b104902c602889bd1031026e123880b00a220640a7882504961682034c80f00a2206403488230a3e203404d880b0d9e066437a8391098e04f4453832b0a16143c0e183dd0601026e02888190a3e053c412824704c2086c2ef87a712b608bc0c3865d0656026c05283a101620efc40d84070d7e0b7c13288268137053c412824704c2086c2ef87a712b608c405387b10e021ecc4a0805110321f9c159839d0606204c14b814501a2058416c40698136207c407814f104a20242ab820b101a040c40586cf0332097c08f86e11b922554034411f8dea04f40288819101e053c4128763135e096c2ef85fd04960a2c03481ff0e05040e0f88de28137014440c83cd0f390146028814f104a203c00487e70206091c04d41038752203c156882700121f9c1d58809101a01440a788250bbe1e9c3d9895b1282040c4058261043623641178823030e0bf430f828500a20bf40fa8667103e053c412851f0efa149c0d5854d007205f45a988128207203c00487e700a21c3a050c5f90e99026e387880a80d711ac5e2405180a2203c081826110190146407814f104a040c12385df0f6625043d3895b12a20a540288787045d014640780090fce080c028816300d6167c0a788250206091c2ef87b31282138c3d48a410f96061c0c782a10d7a026c0d587c50a52204c109881e80d7203c0a788250206091c2ef87b31282208c40688d900b90146407814f104a040c123800900a2208c050880d029e209412385df0f6625043d3895b0f96098410d8de30462299c107811f0d310146028854d029e20944078103048e177c3d48a4107520ab441380090fce167c2b08569179e31a454f845b0906204c20681ea80a3203c1d482ad104e053c4128103048e177c3d98941075600243f3805d0c1a116c231880d18d2236441181f900a2207c40d82e300d609544094103901e0ea415688270206202c40780090af21f9a081c80b101e00243f383a9055a209c0a7882502e201741e38dff05c600cc182817d030a207c2618049013e02e44aa881301ce06840814305901e00244c587e6813719c40a788250bbe1ea45208939101e0024408817d030a207c50d8a4f009e0aec04d8b9485db07fc31f414f8c8a203c2ec8005104e170c3f3897713c6207c40782ed0bb2001441385c30fce20640a78a271025053e4a9882306da2acc0a7881a85db203c2ec8005104e170c3fb87e685b30fac1dc84bf054e385a115c3bd059a0c9c1c0822b18c212fa16bc17110a90a7e3078da5053e0cc2154c7f3001222aa151cadf035d0a6e0428d390e7509d662f809f054e0abc43f840d007209d416c428f888e0f1c17183950fa61c8c2f080910f520f9c49c887f075e103401c82d9054e09d625a830a84d715ac0dfc46314e101c612480708323116c3dc4175884e2cda0a4c84910a600243f5412d81da237a084c2bb0259040618f884d0abe22b2076c26b1115030e1a5834d077902f61c7800e810707fc2c74079812a0f7a01ac88f006a01e44868877017a03b4041870510b9020e03c890d1202208c08088030496020c13a890e810701e44868823018606fc12f86cf010608f2080c079121a39cc20388b500ba02e402486f481db01e448680bd1202223c411803511c6002422882ad1006243c382885d02e237fc1e380330202088c0be80ed0172255445a86f501ce068417184c3020702044ff8de109c10406004809f100502f644789bd11c600240844035911e06444718009055a200c487857910ee0644471888f055a243c0048803075602f442e821b111e04042fd85f9006902f6477817107ee121c41982a30c4624cc23181ff0c420184007813d0d160e3a01ac009100601e4486805d104600d442e824704c232944a787a70f660814104895b128208c43c98297014e2fc40a2868b08aa22d41548b0c806b01e448683c7121e208c45087e1044a02f46ae80348203223c004880300f2243402e890f104622843f0810110ba05c405e8d5d078e00d66ff863f0bb61e9c3d4872d1272290401a88b505be040c37483a51202178c4f78436820721740b887e107ce05d2080c009048e086c1308ca512a21e9c3d987a90292256c3688941127208c412c8de30206040427c8b371d05064617988030322118448785fd060a29c20c8c88f104601e4486824b10ee099c56286e1135e01e42ef890c82eb26344804109931a200a03cc88f0bb20a3c2e188030bfa25dc3228a271566278c47188b511de24041ca8079055e130c2a6817514e21c846cd40f78ede2d5a039c1711091005e1cb846d0bea0c6414d85db0af61e9c3d487b113662eb449c87570e8606445ca85a31a0601cc250859d0dda28bc00b8101128e042407b42c58bfa2a5406b42b38fce02b440d4269814a02ca11dc261143d08461c2840d08c2029419f84b71386059c24a41f989a6190c2c5854b038207e40f98629095636f20e2c009076206e604a880e833f11841ce81c48317190438b4177898615dc3d387af12be26cc38f8ca9123e06e416b82690dee1bcc36087f50b4e16a41b9821082af256c4d98dc30c32061c39b413f86ca1b1a069c06300d220144a98803023a201c06989e30ffe)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec03f801f01f2014c0c1807f02d604cc4fd83bb008a0d420c1ca83096d03e642d802901ae118420180a50ef5007e043807b003e231446481350d5102ce02d816a80f7021c00e80e510b600a406b85f10ba2118404e838100f6007c25f84bb08060fac23483d9003213d4059851f0b7102ce0728953029e15bc2da850d030e02cc30b824b181102ce4318887109208ec56b408790b600a404e8381003e03e2029c135010e02cc0644029803e014c1988381005203e628f85c080530074072802900a60cc429e800b0352060c0318381042e085402280f906a2103416741838c1a17c42e8804310c60e0400f80950a3e17040cf88c90886060a0cfc01d01ca254c0a780cb003e01fc0b581350dea147c4248249087a17820c1c887003a03944a9814f0702007c08d84bb067611a4367884902d308ec10d82491821046e0a288c50d9e212408bc0ad0476086c12489d681f30e0418e844080a7007c28f8052817f24e452080f880a7007c2c487bb0b7607cc0e04029803e21c42b284d10926118c230853d02d224da00fc01f10e2060c29e401f803a00a41c280bf08c20cfc1ff8053096e067c00f40bf80520e1400e80e50b3e002c0d48a95017e14cc0fb40bf803a039400581a90fa621f403a84c300ba14e42ff860d088e218c40781bf017e221c1f980950c1a111c1c2801d01ca148429988c90b72046c2b7848901fa003c169814509f61dd43b686d90d2624e408c81c50d36010401e803f0b9a0d5c13c8706817f02542fb87d310fa130c1ca8b370e421c9c1448945043e045c0d880f5017d045e1ca85f7056a0aec08b8190837f018c0df82e304a906fe2068521042a232424481d483631f4c43e84c3049e13740d5c1810a0101ee25e80d68053007401483310ad201ec00580d70ba60e040fb853d035616f429b805900b606c43b883eb037d06c600e822b080605ac1e541ab834a26ea03dc01d01ca00a41988569070214f417083a9035201d443f807b078e06ac1678351008a081c1c141ab92a610640df407b8ad20074072853d10c617dc407805d0fa621f44a9814f0702221c03d8019037e06c425d848907b623242de8537050e07f41218849043609240d541b1803a14f430685d303ee12bc17f8135036106fe1c08569003a14f422084b7027206c6464850902d501ee1f288868053007407283290a7215842ff809d00ea002c0d4887d0fa621fc157805d0c1a111c431880f02c6024404a809900c606fc443807300f608ec10d81b1042a16343af87690ece1d8c2de86d10d720d8c4f98357015e00a40e58340837f17dc15784c3072a317462f83af02fe156c2808721022f22cc05fc477086101ee31f83f7017d01d644581a911bd00a610d827703a202bc0df82af0bee0774014807b06ae01d422a834080530abc04c863d022e00a422a8124837f0abc2fb81cb0ab60d5c0928099005218f20d8c2af098639d42788a9f02fe072c2ad81d10daa1ad41aa87dc8357130c2f08e770f4e1ea40c08289127229041cb8501086d064615782b505761b0a0b4c3850a3a21420aec095176d049612b8259036606c200ec125037e0072092c569003b00740ae85fd0662120c22d84b902f2188200ec15d003a120c42b801d095229c200ec5fd003a12cc31185b314e100762fe86270bfa04940ae859f0356079c0ce84bb02d2231400e888503860b1200ec3a90bfa04940c8893303d60fcc00e41eb92a60b8c14d841883cf06ac0ae81e70012018c0b4853d0975079e0ae81e7053e002a0f3c5fd024a05742b48331038717f4005839f09cd06ae0ae853d0bfa188425d419d88b6118c3dc419182ba17f45ed826b032105762c585fd0c4615842c5815c82c721f43e98863022e222a0aeca710ac2122c2558658829f0014448412389760d1c2b6411f81ca1e5c3ca89410eae1e7a081c2d50eb903f653b830881f30e2421b40b18982130c27a409b92a600d2034c45b0339014629983e28087203c08f809b02c6209c08181c30f4e26cc021861b0bee2032021c06902c6209c0218581023e06ac0a2880f0162207c404814f104a040c3d487af0e3e03e44118051092e206419f881314821e9c4af881108d2048c25c83eb0806206c3f382f700aa11dc0ae82ab01f9010e08f81ab028a203c058881f02c6209c404814f104a040c03487af0e3e03e44118051092e206419f881303861e9c4d984c30c3a010c234881b07d612e20e1c80f02c62b8441341ab901e058c413814f104a2b844a8411f901e053c4128163104e040c3d48a410f66250440480b1103e01a426188110f960124409811f0386137c17d817f035608141048e350ff906ae0a78825101e01a4058881f10120124409811f03561f9c0b08a108387203c0d587e702c2053c41288090162207c03480491026047c08187a914821ecc32880510ab6070c0088a4f039e28420e1c0b1103e20242a9855b101e058c41381030f4e26cc40886eb0c5e17d42368b9f101906ae058881f00d2053c412880f1012014402488131032058c052840700ce00e467c847c82c72024058881f00d2203c0288819029e20940b180490206204c0d5854d0aae27bc411832b0b16070c3f38407014a14cc03380391c0633e40b741c38496058414e41ab8162207c03484c302061ea452084df02fa01444dd881882c702c440f80690986) (ReplayFast.packedGroup 6 0x1544025426f86ca09e2136c7dd116617ec12c40b5842e02d40724267806a094e0e0820b1b9509364a9841b0031072e499821c81d707cc19840c383e2085a02ac3eb0185004e0c180050026091c125811d014a0e8402a84070072103c1df80eb1b5e211c23080bb0d0a215202ac183000a092c08e8e6f03060014021805d00aa11840ad8447049604741f881cb02e211c425080b90ea21bd44d9852f009238ea02ac0050306092c08e80a507421dc41e183bf054e100c0e5817101721bd429780550f8238ea0e5c005048e1eb2009c0430026001402e81618dce031e5e382950032082c01a40138086031c6d7826704da097c002805d0d9e219c43980490026177400c81530f4e00d42ba824c818f00140c1825305560ab402e840f018e010c0b0835f04de09c413388730fa221942ee81cb0f6208243ab86531a0e028c02787bc855b094c15681828557094c0c182ab055b0014156811d080e0294033803907420efc0a28cf900ba182c0b78add010a00d2156cdaf1a4a0012155c2530d9e097c1af804284a7144c0c1401184a6286c2ad8010854302fc50c429f8012002a14ec0d501c904a606a81288537086c03842979c1a0872148c9530b3e041c00488908517033c3f787eb048e2012143c7ff0496222a141c4d70bad0a0617a82f9067909e62ad845300820aac337427593662dbc12f823c84d707c4275426987f60b8a132c469014e18ca0dcc1190105030e1ce80c30a2904ae09581b90016102413289b7079a10141f7840110fe221c6c8879c84cb105409581b900161024172864505c22b544438d91103909562b7846901c904ae2f481b9001617ac20089dd0c86148c295812b0742028c2eb82230dfa135c0d08da50a9230340afc49101c904ae291852b1116130c2f581b9001610044bb87ef13ba221c504887f0c86102443e87d31092033c095815f04be1b2c514821b10c504ae10e812b042d08ee234821c846b0e5457483d08373191456681b881070394041821c8373278c11a887f00ba10244458557153e03343b388870e5206e42818abd101d06e60dc8234819b155c54f87670e020abc16a8c2f04760334177424385a60b7449088868477155c3b542319192339a117c1f30b7908ae307828a843f183c2cd40e58c46039210ec62701c9085e31280e4842718a4072421189160392107c59501c9081e14080e483fb0a0c07241f9891a03920fbc59701c907d62c980e483e7162c07241f18afe039208fc20b023d02ae71e80aa800f001c33641eb853a00620f3cbb50621077e10b829a83af130c17d41d59d0a28820e5ca110009071e122855e822f114408b407f8bf201fa0e2c2471b99070e1d0841c8383001426741bf8aa21462028c21700a106a62068582833f147c2934085842e02120c5c9531511033e18f80ce830706a400540cf9092033c124889082f30f9c2ed41698a4a2c420abc4c3088e09d20a7c0190069049600c890d0aae2244105804310f2086c130898b02fa0bcc472839514ea1d7c3b486d101421ae43f188a302fa07740eb803d008200fc0db81250bf61f7209ac8b712a622d2090c56f0c56039208dc94709f1046624180e4820f041c4024117812a055408c410f80da35ca07cc03706cd03a61f6839d0a3a077c16e859908d2029c25280df06c62ce206ac48701c9005e2248016816709242f687110f4d02c616388f0813b0ccc2dc408b8b2207ec287408783160dda03fc5531b0d00be0ee81d7008200ba03dc5d50bee055a034c4b706fa0cc2029c2770241007e26f84ad038d00762e5821f095a251a00cc01d01ca254c0a7801f08b621c4300832f00a6006424083a3088a01a41ac80c509ae1bd2034c45b090218041d184450196010c193807f00d20fac1f98075001605240d48095049201ea03fc0cb008604cc20e816b00ea002c0a481790352025412483f300f7009443f401980a6032c00f845b008600740728953029e21c403d800b03520254431888700fe11a424c81450032045c0a44019803e180422d8053019601fc234895300f612640458871003a039400581a9110e010c04a80750c1a153400c86f509862bec043407f80f6254c00f845b10e20074072800b0352221c300886300a6010c04a8075019600640a78169109201fc24c808b0dea1334043c08710fd022e04583a70889021e1c285330dea035410e80b280ff007400f860108b621c4072860d0a9a014c03d8075001606a4443843b090a010c04a8019065e01fc3978c9314a60b4c05380b10dea2bec43f83850a6608742df8287193901fe49c8a4115722274148887e80f7007c22d8871064e14ea029c01f08b621c400e806300a60e7c2018269042208aa029c063003e116c00e80e510e201d4074800b00f62b64029407b89020fdc5404053803e116c30088630c1a1534021805d0032107c443807b10fe0954171805280f71f4c43e804480a7147c1c28255007216fc28381ae808b0e5415784e50ed21d9c35c87290d6e19e41d78099021e076c014c1b703761f7200cc01f08b6180400c860d0b6e12ec24288c8803301fc462801d01ca254c0a7801f08b621c43008043005200640b58133026a04e422286db07260e8c03a800b0352025443188870236130c022823f1091011607285f7049208ec38c4029842a18fa00fc85b0052118404e8381010e)) (q (ReplayFast.packedGroup 6 0x224072820f051a048a044c015042205340fb8b730451020e157839518be043457d4077855e0e5436f80719272290455c83550cf20722034c643043a085c108823c80cb0ab405e405585be14bc135404583e2147c2df401f803e190c06b846107421d240e1401f803e190c00c804501aa0a7410e81ff00aa183438a856680ab190c022829d1b020672022c02b00ba011400f80430016006401a85570c861fbc04a8887032a0154306806910fe019410e80e503fa1c54030852503320e1c3da84ba80cb065401584690422018401b838700e20b8c37e85d70112023469c806480e31bd409880a7011a05f45298d6d113901a606682eb03321a3a02ac8870fde006401a8643088e067459b87210e5a257c02a80e50ade152427f85d7011a090202ac447032a0e542ab8469042212a45298c9300c2029c16986f50986033462f887f054e03e2012c1fd16a1007e01280450c86006423080d70646007c1ff805501aa04a40c983b880ab0ffc096864301ae118442487ef110e218c10d807104be0154109854500d1015610880c901fe28aa00fc12d0056006401a8643004a035c2a6846100862124095804505161fbc02e887d0fa621fc02a85e1110e1e9c3d489af10c6290410d807104be08ec39680ad079e0f4c2e4801f09ba09cc17482e7007a08340a88076804b002c00c8035008600ac02287ef012a04b4095828b109217843d4893900ba155c5208d0b05760ad43d9865101521e9c39680190c86009443f8083110e02b41ca8af70e46036c23481e7088e051429c860d046612ea041c643109203541f9829d043a07fc04180970971020e06a8095025a17843d9865101521ea449c87a712be1f4c223819d0d36058429c820f054a054448f8662804b04b43218025012a010a022c2f3008a103401c8607008a10340158019006a01742ab8643001621f43e988490086218c1568887072a020c17181570c1a0c8c0bc82b3096e0df415f87b882f3130c1ca821b0aae1cbc4ce893914821c34116867909ba29d42fd82bb0649020e022840d0c86020c07281f7041e18fc0ce84b88107002c3218045055a221c0158019006a01742ab821105660a3c39784c11482066a022c12d0056002c3e9887f008a05c40bc870e808b21fc0158019006a01742ab86430106002c43e87d31092010c43180bd110e06a4022828f02ce0844072820f033a048e091860c851f2dcc0a681f70c7e08a63b08060829b085c33a81fb050901161ca82af0982317c4c5844d02fa011205ec0190c8603541fb814d053a087423181ff012e24cc05e41a98ed608a452b408380160174015812d10fa1f4c16281710c86006402180350aae0a542f0887f0f4e1cb415981a9051e03946278082858b002c02e802b025a21f43e98643003200d42ab8043052a21fc20682ad110e17843d3872d05660a3c30684b7068e15b415fc54501c90a3e0968643033a0a3c10780e485670e5401c840d08d2324c1e782d3014e1a2c25883fc855b035414e821d03fe025c1428297827a1a2a14ac5e1050f1ea449c8a41086d06560ca829484d70664135423d881a07dc107863f00c20a342ae423386fa15b20d4c0e5043a06a40fb81eb83fa01820e3c9611ab236520c3c2e3061505863d987a90ca224e406d83b1014e1a1a0a6c64301aa0a7425c82ed043904b60958890820707dc31f40ed831a05ea060c6011b4500ae015888a816b092436682be80eb092405685e112e608ca015c075005602d43ff831f038201d4021805d1206254c480820b016a1ffc01588591b9621e205ac02b10b2017403a890312a6240410580430fee25dc00585eb082222c46d58338805701d401588eb02e2240c4ee812c805701d448189531202010c01586e50eae02d43fb815b12ee002c2f584511592104445840b580ea240c4a98901000a010c3ff812d02a62b341d088b1014631342008ac9088e190c30685d70dfa1912015c075120601744a989010416010c05a87ff025a03b40a9829904be2b3436783a1047e08f445880a3189a029c0c382d50802040c1b686f90ea21e2c2d783e905e2362448c85510056030205ac075120601744a989010416010c3fb815b13be0a6203ac8730086017403a8859048e09840b04075816a04b44dc80b5025a01d40fe820700c200cc0a6863f0c05053602180b5025a176403a820703fa018453e86e10066097c0b883c700ba056c14c820b1202131c17181df0eed02d602e8043050e07ac3ff815315ba0a5c475804303d61ffc0a980b510b2071c43940b592020a5c0f58013016a17641d080a30c8e0f0c156841b060e190c0a6838b098d0ab600c89008557175c10b81f309ad0a5e0f587ff002602d4021805d052e07e45f2814d8c86053430642978026010c0f587ff02a60a1c32185e50f66250414b41eb816a0294143804307420f0c1df8407080607ac42c896f10e50a1e05a8247050e216405283a1081e0f0c0f5c2cd064e02e44fe8765047d02d6230804302b607ac143801308ba11941988643088e0e842eb8549016907ae00982ab10b2091c0f542ab88ba119419880a50c860e842eb8549017227ec3b2821683d7117423283310026010c0ad805d03d62b7448041eb8ac207cc0f585e4852b081c11e427982aa19da138c5db0f4e1ec43d786d113661d5c38f83b3174e377438586530ab2) (ReplayFast.packedGroup 6 0x30c072825f08d2050406388c90dca01143ab83630949009e02482a90752009a011c009001e0034015804300ba056c0114055898e1b3c0ca81fd1c15008e32180230067147c0f880c301ca050446480451b7e0e3401980bd1265008e2ec80490a5e219c02a8a5d0e490026007800d008601740ad8009004601960178adc804700e4004800d00860174007802b0c86008c29280650016029420383a1138626441a286d3066101960ad84511792176c12f87b10f5e1d5c38f84a102422b0a011c02b0aae008c00580a5006f373c11140238986155c0ad84510bb62f2449487a70f521ec40bf818112be24e43ab802303de2fbc6ee84a1128e04bc2ce4009801e003401580430012017200ac28b032a00da004c0350a660b940ad8643002a0024005802f00ca009c508854d0406030430685bb08ca03aa032c6430a6607c406180e500a2028c0a08061012e08c404582810921009e0ad84c30bba286c50889510f4e1ecc3d48181039a0814104802712be1a4c520844708a6008c26e860d057a0a9c2b485610dd602243278091024e0442017c5d90496034c14540278986056c2ee895114361e9c3d987a902fe06040e6895f0d26290408a80230402049c08d40098bb2056c1d4800908a21fc43e480d302920a2c5288a3504060d8c2e0854d00e100562998039002a002c0528067080e0e844e183bf19f2232460b816e802b00e4321853308a200542a6855b0aa6183401382c700c9009e22884c30bb61e9c3d487b112be24e43ab802317de129c1b58363054e03c200ac0390c8614cc00a88c9004e07c4061814101c9009e2ed87a90f620b243ab82a7094e0d8c07840158072190c29981af0f8a05f449481f10332030c0cf8068801b010c02e800f02b600ac3218027001a155c1058015005e002c035864513ba17a443c80a30742023c3f981010446175c0d084d7181a0cbc2a4815e811f047c113406b837a201445b8245036900be1d48b770551005602e800f0086009c0068acd10f220140de824504a500360ad80350136041c14881bd002a002c12281c1078e02b443c8af3043609841018a290d961a0c06f8c55001a024415b811305ca093406d89c30315009e021805d001e056c0158027041600bc035800b12ee06f445b887904c20fe2035c02f00ba009c105802b0aae010c007806b0c8a17a443c8b770faa2254047875b109901ae5bb88b6805f0174013820b001e00ac2ab804302b600bc00580a512ee0e840de8c4310f20a9c111826102fa0b6a017c20b0056155c0ad8451144e06f445187e310f2086c13082990dba1b7c372872d0d6624e43ab808f01620e540438ac700d637742e780a105760c94017408f8416056c13082990dc61c7c36f8a410dba1b4410d8557098629d426e817f03022b0c15a857104d9009e01a80270176002c05283a101ba23241968317016e04cc04740bb804e04d40078643006a026c00a80d70086114404f80bb131600ac0be8c5d072603be32182aa817704d404d80350176232419680d48177010c00784510752190c00a80d7005602ec111817d034e317411c839303e60a0a05dc015126603540b780e701de02ec20940d5827a04dc0734027806a003c01c8027001628040528067138633e40c5805b810a05ba013c035001e190c04d801501ae010c0ad802701aa016a078c31304d20c3202dc4510a6600e400a87c50546088402c805b03ea05bc1188213192a039c1b1846913da029c695849e804f14cc01c8015004e035610a8adf01a90376052800f006a026c00a80db0ad2062c1668a9c81b7190c30680db0d1224cc0f9821681b7190c30684650d120e341174027804e0a8a06bc51f03e2030c07289330282232403080451b7e065c0b4838c81ab00e429981af11920c5c066c139026e0872064c45f01b902f606181fd0d5d00de26386cf006e07aa04bc39d07da03c418d83c080ab213409d805481132a741984087980a11cc5294083856a0b2203bc36d193e09542d3407182b6179456087b30f521ec41028209128202fc1648757018e0ad44da84a7025e021a034ce1101c901960f880c306c2039200fc88f0ac22a5426b8998801f007c0078065003200d4021805d05e62f940314065801e019400f805d003201a40318043048a099c43c406985e6003a032c81d0379003e00f800b0012190c031800f078e05c4032400f803200d4015806900ba007c105855700160024031864300ee0b5c2ed87a70f661ea43d7872d12821c7c71785af15860d8c2b7807105661034007842f042501c61ca807101ca11a452980a70dea375c2974071901601c44264077803200d43218ca50f5e1c7c561856f048e082c6e9825f042d01a600f800b0012018c3fb8643002a019400f800b0012018c3fb801500ba190c01588f100ee29dc0348083024a217a034c039081a05cc25881870c7e00e43fb852500d2065c46281ae81071fdc321806901ca08f40b3829680ef007c005800900c61fdc00a885f003200d402e88f110f2098402187e3041600ac2ab8643116e020c03b81a900e21cbc3c6808901ca15bc0fb820f0b5618fc1468164811323c400584690422046452980ff014e28e410880150112040c0a64071855e0e54038407780ee0a4a041c019003e002c00480630fee22dc01a805d11e2010c01585570c86051404184c10986))) (q (q (ReplayFast.packedGroup 6 0x1e9c16e801f9366256c13b81470d2201ec132401d800e00142a7400f915e09bc00780070bee00ac325801d0d3a0a2200ac54106ad003e2be807e8013113c2ad8082800f003c015805d00860024003887f002a008c3d48a41003d008e2ed812c803f190c00f87ef18ce002c2ab825a803f0db4096855710fa1f4c2ed87a90f621ebc49c8a410eae1c7c32184370586169c160800b0ade02941d0807701ca052c2348641093a1e242238cbd0b0d00560078007002a00d40f8851f0c86030c0728141119201146df838d00fa01642638284802b0024015805d0086001c43f80150fde003c095801f0016008c20d86a2804700d4004802b001e0174021800710fe008c2a680150fde007c00586430c1a119449a81f3013a085c07281410cb2028c1c681891265008e004802b00ba010c003887f002a003c32187ef003e002c26182e1025621f4012888708360b541ad813f152a183449a853900461d7c3b3872d12be1c046bc8ad3005a07b41d680aa804b04b4095802314821ea42f0828b004a028c062898113f607e407f4023994e29d200fc4c31b1e0abc39587270d26251473a84dd03a6045a00ac035001e001c3218033006a003c00480070056190c00a800b014a0e84364801f0a9a1834232893503e6027411182cd034a069c2de838d00ae020433f86031266084a00fc0a5006e04b200ac009000e21fc095804300ba003c01583a9002a212403983c70826071a00ac86310fa00ac3e98451017e1bec3b682af0986086c00a855b0aa6058c04c801f035606c43ee80ed0ebd007e1cb83550bf61c6a00ac2af08a2130c54f8c5f0ebe1da43b387630b8a0e5c36886b90e522af404c801f0052097412b8015020a03cc0f7817f03b2043c3fe401f80820d941a0401583b6041412e40078012010c02e800f0056001c09685570c86005400585db0f52290412d4015825a00543f78643001a14942ab859f0256007c14586f50332065410c817d011a0b4200fc09508a2055409686cd04f21794554888708d21ea405386331272155200ac643001a155c01c80110016101c16380a500ce103c4e18cf902de12440e5401180720b9409687d308a2176c3d387b30f521ec439686b9127229041648757054e0ad415d867b110e2cdc04886370122114404384df0046245c152400d825a0b9443e87d3002200343f740118986155c0aa85db12521e9c3d487b102fe257c49c8a410eae137448c80d102122dd2006c12d0986155c43e87d3001a002c052840707420f0415389ff09b900362ab84510bb624a43d387a902fa05fc4af8939059204243cc83b0800f00240958035001a1fbc0038015006a07c4299864301860144072825f028211a44648061046216ec10381fb01162a5442488630cd20a0410d88871822002a003c009006a190c003800b00220e8400f819501de02140f540118012017402182e5001a1fbc0078035000e002c431812b10920a2c018888701460042018c12d005617843d3895b17461ea452087b30ca2257c10d84c302aa21f43e980ad0536315403a80df03de024c0c6845f0c5a00f4036806f0dd600c42258453057a06c2018c7b10eae1ea452087b30d721a4c0aa87d30056045424f842d04a206c40ec855b19f500463218533073a2c0c2eb89350c16152410b80e50b7605044644007806a0024015805d00860b9400687ef001e190c0aa853302560ea42288095000e06540088887082e0b8c59b80fd15c61ad41b180610eaa127c0fe823a80230654321802500c2021437e8d7e800f1fbc04a8451025a0554095887d0fa6212414580790bc228fc3d387b30f521ec43d782b50576257c32889390eae038405483b1172a17340088631009605fc0c680068023195c3a2803108fe01bc24f400d806a00e40068055033e027c0084023828a056408580e703ba076c05381e10469004632180c301aa0a12006c009007200d40078027001a008c0b8400d8086003c0048035004e002c2288863005621f43e9805d1092003402488870022156c2a9804f02fe06040e984db11662b1c52a8114809f00d4321802b001e017402180090fa621f44318027001621240068049110e00442a6860d0aa6156c1ca821b098600e4299804f0e421c9c14489450bf6093c32582bb01da251a027c5530ab6086c22884c3166e2b1c04c82a701e20d8c1bf8467083e013c3ee8781036e06342a1866b0d8a1db43a984fd093e0d241e4823680230e5422880390a66016c2618c5f05760ad410d8a750ebe028414485fb0021012632180390a66012406688c902de0164151400d8012218c424800b0086003c321812d005600e4299887d0fa60174032800d0bb5019601c85331252016e0be87c5035a085456f404980720fec64a4027807200d40528067080e270c67c8a9500b5008e1e382e303be02e44548602802303b43ee400d82b2052c22883a90f521e9c2a6855b0aa618341b582a709b60aec078837f08ce107c38387dd031e05ea004c04300ba003c015815b001a0024008806502b6008c5778247004e0c3c42640278d9e097c5e440238bb201242978a5d15b9004601a80230012003c006802b008601740ad8643005e01a402485dd004e1f5415487f3142225443d987b10a9a0ea40e786510eae183400884470dde33da034c00d006a008c0178643001e010c0ad805d03e2) (ReplayFast.packedGroup 6 0x1c005880f0256224400880950026003c00d82a7147d000e002811d0076010c02e80030496054c56e8034800700a4002803b111e15dc3e9887d023a010c02e8007001602542ed87a70f661ea43d789af1366194449c871f006e000c06788630bee05745d38b6f04f608b45cd8707009608340a88745002e16b423d806f008e0f2406c4003805200ec447857700ba0014003800b023a176c3d48939008602543d7871f006e1ecc32887a7136626bc43e80030056212443185f702ba2e9c5d9822d1736198c28d8151008e0f24554402b8076223c00285db0f4e26cc0158862800700a408e8005000e002c01d888f0bb61ea449c8043012a1f4c43e815508a2000c5548aeb1092029c410825f047d00ee2cf814f000e0044002800b023a167c007801300360a9c02180950dae28c201cc029065e06e201bcbbf03c500ae6978028802b0054198401788a2005c1384029805200ac019896b0001007e019801f0fad00ae007802a8027004c01a4003800602d2000c1a3000100ce1e680008063278c000402d90d60002015c05f000100a62688000804f25d4000402592ae0002011c9c5000100864388000803f15ac000401d89da000200dc4f3000100562698000802714a400040118aca0002007c185000100362968000801326340004007937a0002001c4d90003017400082e5000e004c00480150056155c001800f0bb61e9c3d489b31482003400584610022006c36786f50332096c12f813d0ba217c430c822b0ade0164288867502d60f741a1401b800e005401580090002004c0018557001e018c2ed800d00161e9c2ec88490516218c4ad805301f6221a008c7af0e3e1ea452087a712be0024003802b0aae10fa006c007002a00ac00480010026155c3e9887d001a010a007c7d310fa0b94407800f001b0a1c2ed40038012001c00a800106da00ac2ab85db0f5e1c7c2d3857305820b0c3d887570f4e26cc36880130fa621f4407886304de33f41d98b0103c900060018007002621fc0008849001a001c00980150012167c2ed87a70e5a004436786f50a4a066409e801b110e171c28781ff0455006e29288350cd213540ff821e8023257c0038013001200ac2bb84ff04ea218a000c007002621fc0018001001b144c00540018056005400480070bb20894000828b0bba1ebc38f87a70e5a000c031801310fe1f4c43e8557004a1494121800d110e0ac405680b308f21854591827d0b520834574400d802a001c2ee87a70026007a000c007002621fc001840d000222240054001800e004c4318277043617dc43f80390006103402187d310fa005401583a9003a14941638887072a28ec2ed82d30f4e1ecc3d486d10e5a26cc01180a11272300c12c81e9015e324c33c80f511662d240c881810132000400d40038006001c0098009002a00ac2ab887d0fa621fc424800d023a176c3d387b10f5e1b444d987570e3e0b0c407886302aa0ecc0108ba71a0e098a006c557081e002c407800d0021000e00380150006089400980090056176443e87d310fe221c013811d051617b43d3817705ba007e00f8862804f203c00682c6804b005400480070056176c3d7871f0f5229043d986510f4e257c4ad85570aee130c49481d7123e16a42d384dd02fe083419a83750e620324389827f03a900860048007005613140df401d80560024003827701ee008400e402392b61b443968d1f03a213dc1e881b306e1007601580090986086c00385f70aae2dbc07b89b10f7e1f0c0c6870d0e3a042200ac007000b0014096400f8a2e002a004c035003200d400a80cb0012001c0098043003a002c01188490742218c00786cf03320e442638c0d126a229c11584eb00b2028c6f4803a801f1f4c43e8155000e00ac26185db0f4e1ec43d787571a0e0094007887e804b001c01585db0f621d5c3d48a410f4e26cc26185f70fa6002c0aa82e50a66009444384711832129419b856f06c616e42a680d0804b0e841f680a304460f040be82a7049d008e003801310fa00240058043002a055400e802b0492000c2f688870f4e1ecc3d887af0da226cc3288757004a03a443f826f0046218a012c00702aa17b43d887571a0e1ea452087a7000600ac26186d10fa621f400388630bee086c13b81d1051213dc0dd869d0d2e06c432582b90c71005600380130012002c021801d005621f408e8863004e21fc2ed87a70f5e1b444d9826f002a008c42480e31ce5008e0a3821b03a2123c23681e90f49005601580070bb61ebc13787a914821e9c4d986d10fa621f426184f1002a21244578072802b086c13b81d1002a123a004c0070752060c015801d008621f43e9802510fe14cc014815508a202540ba88870196218c00482dd00461bd4367813d011608aa011c3a90bb20a2c011814880130554015801d000e0ea40c1887d0fa6009422884c30bb61e9c3d987a90f621b446058693127200243ab811716ea1824250803f007a173402687df0c2a01fa014c007023a001c1d48183003a010c43180070752060c015887d0fa6009443f8533007200a416388870006131c4244029800e0ea40c1802b10fa1f4c012887f08a2176c3d387a90f621b446058a4100121d5c0d882a7057603c4014836303a231ac039402588a2176c05f87a88047001c1d481830006221c3e9887d08a200ac15085df10fe)) (q (ReplayFast.packedGroup 2 0x1ee400682cb00450046014812b112221f42ed87a70f661ea43d8804310c6257c34989390eae0554228815d0b9e2b242508b3713aa0d4a000c01f006600e40008015003900164478019000a1fbc0678003000e223c0098195001e009c0b6801100420094016806108ce07f42198439028500160a7888f0fde) (q (ReplayFast.packedGroup 1 0xe001802f0001000e0038001053e018c2ef80d30f6605244a08043038a1fb2000c0030fde00142cf8027001e001c048800b002200cc00f80390002) (ReplayFast.packedGroup 0 0x480010006001c14f80311009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h52 h58 h59 h62 h64 h73 h84 h90 h92 h94 h122 h123 h126 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3955,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1177,Z2261,(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨(R u71 Z369 71),(R Z4068 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1597,Z2409,Z3436⟩,⟨⟨Z653,Z4154,Z653,Z653⟩,Z1853,(R (R Z2619 u52 52) u59 59),Z3658⟩,⟨Z883,Z2051,Z2824,Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3975 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u94 (R u90 Z1331 90) 94),(R u37 Z2278 37),Z3257⟩,⟨⟨(R u73 Z470 73),Z4095,(R u73 Z470 73),(R u73 Z470 73)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2458 u44 44) u64 64),Z3483⟩,⟨(R u7 Z713 7),(R u37 Z1885 37),Z2681,Z3707⟩,⟨(R u84 Z1000 84),(R u121 (R u73 Z2100 73) 121),Z2862,Z3840⟩⟩,⟨⟨⟨Z267,(R Z4013 u86 86),Z267,Z267⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u101 Z2320 101),Z3328⟩,⟨⟨Z529,Z4117,Z529,Z529⟩,Z1737,Z2488,Z3551⟩,⟨(R u71 Z751 71),Z1931,(R u37 Z2716 37),Z3746⟩,⟨(R (R (R (R Z1070 u69 69) u81 81) u86 86) u93 93),(R Z2167 u122 122),(R Z2911 u128 128),Z3883⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4049,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1554,(R u126 Z2367 126),Z3384⟩,⟨⟨(R Z572 u44 44),Z4135,(R Z572 u44 44),(R Z572 u44 44)⟩,(R (R Z1814 u67 67) u97 97),(R (R Z2565 u52 52) u58 58),Z3616⟩,⟨Z777,(R u101 (R u71 Z2000 71) 101),(R u126 Z2781 126),Z3776⟩,⟨(R u7 Z1132 7),(R Z2217 u123 123),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3931⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R (R Z3961 u78 78) u86 86),(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,Z1196,Z2265,(R u126 (R u94 Z3194 94) 126)⟩,⟨⟨(R u73 (R u65 Z422 65) 73),(R Z4072 u96 96),(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,(R (R Z1602 u93 93) u96 96),Z2415,Z3446⟩,⟨⟨Z661,Z4159,Z661,Z661⟩,Z1865,(R Z2641 u123 123),Z3666⟩,⟨Z928,Z2056,Z2833,Z3825⟩⟩,⟨⟨⟨Z154,(R Z4000 u86 86),Z154,Z154⟩,Z1349,(R u37 Z2287 37),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z499,Z4104,Z499,Z499⟩,Z1723,Z2462,Z3503⟩,⟨(R u7 Z720 7),(R u101 Z1892 101),(R u84 Z2686 84),Z3713⟩,⟨(R (R u84 Z1017 84) u92 92),Z2117,(R (R Z2881 u52 52) u64 64),Z3859⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4035 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1404,Z2330,Z3335⟩,⟨⟨(R Z544 u67 67),Z4121,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1755,(R u57 Z2499 57),Z3577⟩,⟨Z761,(R u101 Z1936 101),(R u101 Z2738 101),Z3754⟩,⟨Z1080,Z2188,(R u57 Z2926 57),Z3895⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4054 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1558,Z2382,Z3390⟩,⟨⟨(R Z595 u92 92),Z4140,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1822,Z2583,Z3620⟩,⟨Z802,Z2025,(R u126 Z2793 126),Z3783⟩,⟨(R u7 Z1145 7),(R Z2222 u123 123),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z3941 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3966 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1203 u20 20),Z2269,Z3225⟩,⟨⟨Z440,(R Z4076 u96 96),Z440,Z440⟩,Z1623,Z2430,Z3456⟩,⟨⟨(R Z673 u30 30),Z4166,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1869,(R Z2646 u123 123),Z3689⟩,⟨(R Z938 u20 20),Z2061,Z2839,Z3829⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4005 u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1364 u59 59),Z2299,Z3319⟩,⟨⟨(R Z514 u9 9),Z4108,(R Z514 u9 9),(R Z514 u9 9)⟩,Z1727,Z2470,Z3524⟩,⟨Z728,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u84 Z2691 84),Z3719⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z2140 u44 44) u58 58),Z2886,Z3863⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4040,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1461,Z2342,Z3339⟩,⟨⟨Z551,Z4125,Z551,Z551⟩,(R (R Z1763 u66 66) u97 97),(R u121 Z2516 121),Z3589⟩,⟨Z769,Z1957,Z2757,Z3758⟩,⟨Z1092,(R (R Z2194 u44 44) u59 59),(R u121 Z2939 121),(R Z3907 u93 93)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4058 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1563,Z2388,Z3413⟩,⟨⟨Z599,Z4144,Z599,Z599⟩,(R (R Z1843 u44 44) u52 52),(R Z2592 u122 122),Z3644⟩,⟨(R (R Z810 u78 78) u96 96),Z2030,Z2807,Z3789⟩,⟨Z1151,Z2253,Z3105,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3971 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1232 u86 86) u96 96),Z2273,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z458,Z4087,Z458,Z458⟩,(R (R Z1630 u30 30) u64 64),Z2439,Z3469⟩,⟨(R Z678 u30 30),(R u37 Z1875 37),(R u84 Z2677 84),Z3699⟩,⟨(R u84 Z952 84),(R u57 Z2076 57),Z2855,Z3833⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4009 u86 86),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1384,(R u101 Z2311 101),Z3323⟩,⟨⟨(R u73 Z522 73),Z4113,(R u73 Z522 73),(R u73 Z522 73)⟩,Z1731,(R Z2484 u128 128),Z3534⟩,⟨(R u71 Z740 71),(R u37 Z1908 37),Z2700,Z3733⟩,⟨Z1030,Z2144,(R Z2906 u128 128),Z3875⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4044,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1470 u30 30),(R Z2354 u62 62),Z3353⟩,⟨⟨(R Z568 u44 44),Z4131,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1788,Z2541,Z3596⟩,⟨Z773,(R u37 (R u7 Z1974 7) 37),Z2769,Z3763⟩,⟨(R Z1100 u30 30),Z2201,Z3052,Z3923⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4062 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1568,Z2401,Z3427⟩,⟨⟨(R (R Z621 u5 5) u9 9),Z4149,(R (R Z621 u5 5) u9 9),(R (R Z621 u5 5) u9 9)⟩,Z1849,Z2613,Z3652⟩,⟨(R u1 Z827 1),Z2035,Z2813,Z3805⟩,⟨(R u71 Z1169 71),Z2257,(R u57 Z3123 57),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3956,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1182,Z2262,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z370 71),(R Z4069 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1598,Z2411,Z3437⟩,⟨⟨Z656,Z4155,Z656,Z656⟩,Z1855,(R Z2620 u59 59),Z3661⟩,⟨(R (R Z885 u20 20) u26 26),Z2052,Z2829,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3976 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u37 Z2281 37),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z4097,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2459 u64 64),Z3495⟩,⟨(R u7 Z714 7),(R u37 (R Z1888 u5 5) 37),(R u84 Z2682 84),Z3708⟩,⟨(R u84 Z1008 84),(R u121 Z2102 121),Z2863,Z3841⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4014 u86 86),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1393 u89 89) u123 123),(R u101 Z2322 101),Z3331⟩,⟨⟨(R u73 Z531 73),Z4118,(R u73 Z531 73),(R u73 Z531 73)⟩,Z1749,(R u57 Z2490 57),Z3572⟩,⟨Z754,(R u101 Z1932 101),Z2722,Z3750⟩,⟨(R (R (R (R Z1074 u69 69) u81 81) u86 86) u93 93),(R Z2168 u122 122),(R u57 Z2923 57),Z3884⟩⟩,⟨⟨⟨Z334,(R (R Z4050 u93 93) u96 96),Z334,Z334⟩,Z1555,(R u126 Z2369 126),Z3385⟩,⟨⟨Z581,Z4136,Z581,Z581⟩,(R (R Z1817 u67 67) u97 97),(R Z2566 u58 58),Z3617⟩,⟨Z778,Z2011,(R u126 Z2784 126),Z3778⟩,⟨(R u7 Z1135 7),(R Z2219 u123 123),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3963 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1197,Z2266,(R u126 (R u94 Z3204 94) 126)⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R Z4073 u96 96),(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,(R (R Z1603 u93 93) u96 96),Z2418,Z3452⟩,⟨⟨Z663,Z4161,Z663,Z663⟩,Z1866,(R Z2642 u123 123),Z3670⟩,⟨Z930,Z2057,Z2834,Z3826⟩⟩,⟨⟨⟨Z156,(R (R Z4001 u86 86) u93 93),Z156,Z156⟩,Z1355,(R u37 Z2290 37),(R Z3263 u123 123)⟩,⟨⟨Z500,Z4105,Z500,Z500⟩,Z1724,Z2463,Z3505⟩,⟨(R u7 Z722 7),(R u101 Z1895 101),(R u84 Z2688 84),Z3715⟩,⟨(R (R u84 Z1018 84) u92 92),Z2122,(R Z2882 u52 52),Z3860⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4036,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1413,Z2333,Z3336⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,(R (R Z1760 u66 66) u97 97),(R u57 Z2503 57),Z3578⟩,⟨Z762,(R u101 Z1937 101),Z2748,Z3755⟩,⟨Z1083,(R (R Z2191 u44 44) u59 59),(R u57 Z2927 57),(R Z3897 u78 78)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4055 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1559,Z2383,Z3394⟩,⟨⟨(R Z596 u92 92),Z4141,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1831,(R Z2588 u122 122),Z3632⟩,⟨(R (R Z805 u78 78) u96 96),Z2026,(R u126 Z2796 126),Z3784⟩,⟨(R u7 Z1146 7),Z2250,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3968 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1205 u20 20),Z2270,Z3226⟩,⟨⟨Z451,(R Z4078 u96 96),Z451,Z451⟩,(R Z1627 u30 30),Z2432,Z3458⟩,⟨(R Z675 u30 30),Z1870,Z2674,Z3690⟩,⟨(R Z940 u20 20),Z2064,Z2841,Z3830⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4006 u86 86),(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1365 u59 59),(R u101 Z2304 101),Z3320⟩,⟨⟨(R Z515 u9 9),Z4109,(R Z515 u9 9),(R Z515 u9 9)⟩,Z1728,Z2472,Z3528⟩,⟨(R u71 Z733 71),Z1905,(R u84 Z2692 84),Z3721⟩,⟨Z1025,(R (R Z2141 u44 44) u58 58),Z2888,Z3864⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4041,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1463,Z2344,Z3341⟩,⟨⟨Z558,Z4126,Z558,Z558⟩,Z1765,(R u121 Z2519 121),Z3591⟩,⟨Z770,(R u37 (R u7 Z1962 7) 37),Z2760,Z3759⟩,⟨Z1095,(R (R Z2195 u44 44) u59 59),(R u121 Z2940 121),(R Z3909 u96 96)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4059 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1564,Z2389,Z3415⟩,⟨⟨Z602,Z4146,Z602,Z602⟩,(R (R Z1844 u44 44) u52 52),(R Z2593 u122 122),Z3645⟩,⟨(R u1 Z814 1),Z2031,Z2808,Z3791⟩,⟨(R u71 Z1158 71),Z2254,(R u57 Z3116 57),Z3948⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z3972 u78 78),Z61,Z61⟩,(R u57 Z1248 57),Z2274,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z461 u9 9) u26 26),Z4089,(R (R Z461 u9 9) u26 26),(R (R Z461 u9 9) u26 26)⟩,(R Z1631 u64 64),Z2450,Z3472⟩,⟨Z705,(R u37 Z1879 37),Z2678,Z3701⟩,⟨(R (R Z969 u67 67) u81 81),(R Z2086 u9 9),Z2856,Z3835⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z4010 u86 86),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R Z1388 u89 89) u92 92),(R u101 Z2313 101),Z3324⟩,⟨⟨(R u73 Z523 73),Z4114,(R u73 Z523 73),(R u73 Z523 73)⟩,Z1732,(R Z2485 u128 128),Z3540⟩,⟨(R u71 Z745 71),(R u37 Z1910 37),(R u37 Z2703 37),Z3742⟩,⟨Z1032,Z2158,(R Z2907 u128 128),Z3880⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4045,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1471 u30 30),(R u126 Z2358 126),Z3357⟩,⟨⟨(R Z569 u44 44),Z4132,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1791,Z2560,Z3613⟩,⟨Z774,(R u101 (R u71 Z1988 71) 101),Z2772,Z3764⟩,⟨(R Z1101 u30 30),Z2203,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3925⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z4064 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1569,Z2404,Z3432⟩,⟨⟨(R (R Z625 u5 5) u9 9),Z4150,(R (R Z625 u5 5) u9 9),(R (R Z625 u5 5) u9 9)⟩,Z1850,(R (R Z2615 u52 52) u59 59),Z3653⟩,⟨Z833,Z2036,Z2815,Z3806⟩,⟨(R u71 Z1172 71),Z2258,(R u57 Z3124 57),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3957,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1184,Z2263,(R u121 Z3143 121)⟩,⟨⟨Z386,(R Z4070 u96 96),Z386,Z386⟩,(R (R Z1600 u93 93) u96 96),Z2412,Z3439⟩,⟨⟨Z657,Z4157,Z657,Z657⟩,Z1858,Z2627,Z3663⟩,⟨(R u90 (R u84 Z905 84) 90),Z2054,Z2830,Z3823⟩⟩,⟨⟨⟨Z141,(R Z3977 u78 78),Z141,Z141⟩,Z1341,(R u37 Z2284 37),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u90 Z482 90),Z4101,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2460 u44 44) u64 64),Z3500⟩,⟨(R u7 Z716 7),(R u101 Z1889 101),(R u84 Z2683 84),Z3710⟩,⟨(R u84 Z1009 84),(R u121 (R u73 Z2106 73) 121),Z2875,Z3854⟩⟩,⟨⟨⟨(R (R (R (R Z294 u66 66) u69 69) u78 78) u86 86),(R Z4016 u86 86),(R (R (R (R Z294 u66 66) u69 69) u78 78) u86 86),(R (R (R (R Z294 u66 66) u69 69) u78 78) u86 86)⟩,Z1400,Z2325,Z3332⟩,⟨⟨(R u73 Z535 73),Z4119,(R u73 Z535 73),(R u73 Z535 73)⟩,Z1750,(R u57 Z2493 57),Z3574⟩,⟨Z758,(R u101 Z1933 101),(R u101 Z2729 101),Z3752⟩,⟨Z1077,(R Z2169 u122 122),(R u57 Z2924 57),Z3885⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4051 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1556,(R u126 Z2372 126),Z3386⟩,⟨⟨Z587,Z4137,Z587,Z587⟩,Z1818,(R (R Z2567 u52 52) u58 58),Z3618⟩,⟨Z780,Z2022,(R u126 Z2790 126),Z3780⟩,⟨(R u7 Z1137 7),(R Z2220 u123 123),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z3964 u78 78) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1198,Z2267,(R (R u126 (R Z3205 u122 122) 126) u128 128)⟩,⟨⟨(R u73 (R u65 Z428 65) 73),(R Z4074 u96 96),(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,Z1611,Z2420,Z3454⟩,⟨⟨Z665,Z4162,Z665,Z665⟩,Z1867,(R Z2644 u123 123),Z3674⟩,⟨Z932,Z2059,Z2836,Z3827⟩⟩,⟨⟨⟨Z159,(R (R Z4002 u86 86) u96 96),Z159,Z159⟩,Z1358,(R u37 Z2291 37),Z3317⟩,⟨⟨Z503,Z4106,Z503,Z503⟩,Z1725,Z2466,Z3506⟩,⟨(R u7 Z723 7),(R u101 Z1896 101),(R u84 Z2689 84),Z3716⟩,⟨(R (R u84 Z1020 84) u92 92),Z2126,(R (R Z2884 u52 52) u64 64),Z3861⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4038,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1418 u20 20) u26 26),Z2336,Z3337⟩,⟨⟨Z548,Z4123,Z548,Z548⟩,(R (R Z1761 u66 66) u97 97),(R u57 Z2506 57),Z3579⟩,⟨Z764,(R u101 Z1939 101),Z2753,Z3756⟩,⟨Z1088,(R Z2192 u44 44),(R u57 Z2928 57),(R Z3901 u86 86)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4056 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1560,Z2385,Z3395⟩,⟨⟨(R Z597 u92 92),Z4142,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1839 u44 44) u52 52),(R Z2589 u122 122),Z3633⟩,⟨(R (R Z807 u78 78) u96 96),Z2028,(R Z2802 u86 86),Z3786⟩,⟨(R u7 Z1148 7),Z2251,(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z3944 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3969 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z1215 84),Z2271,Z3231⟩,⟨⟨Z453,Z4079,Z453,Z453⟩,(R (R Z1628 u30 30) u64 64),Z2434,Z3463⟩,⟨(R Z676 u30 30),(R u37 Z1873 37),Z2675,Z3691⟩,⟨(R u84 Z948 84),(R u57 Z2067 57),Z2843,Z3831⟩⟩,⟨⟨⟨Z185,(R Z4007 u86 86),Z185,Z185⟩,(R Z1366 u59 59),(R u101 Z2307 101),Z3321⟩,⟨⟨(R Z519 u9 9),Z4110,(R Z519 u9 9),(R Z519 u9 9)⟩,Z1729,Z2476,Z3530⟩,⟨(R u71 Z736 71),(R u37 Z1906 37),(R u84 Z2693 84),Z3722⟩,⟨Z1027,(R Z2142 u58 58),Z2892,Z3866⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4042,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1468 u30 30),Z2347,Z3351⟩,⟨⟨Z560,Z4127,Z560,Z560⟩,Z1773,(R u121 Z2525 121),Z3593⟩,⟨Z771,(R u37 (R u7 Z1971 7) 37),Z2765,Z3760⟩,⟨(R Z1097 u30 30),(R Z2196 u59 59),(R u121 Z2942 121),Z3915⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4060 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1565,Z2392,Z3424⟩,⟨⟨Z609,Z4147,Z609,Z609⟩,Z1845,Z2594,Z3649⟩,⟨(R u1 Z823 1),Z2033,Z2810,Z3792⟩,⟨(R u71 Z1163 71),Z2255,(R u57 Z3117 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3973 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1250 57),Z2275,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z464 u9 9) u26 26),Z4091,(R (R Z464 u9 9) u26 26),(R (R Z464 u9 9) u26 26)⟩,(R (R Z1632 u30 30) u64 64),(R (R Z2456 u44 44) u64 64),Z3477⟩,⟨(R u7 Z707 7),(R u37 Z1880 37),Z2679,Z3703⟩,⟨(R u84 Z997 84),(R u121 Z2093 121),Z2858,Z3837⟩⟩,⟨⟨⟨Z261,(R Z4011 u86 86),Z261,Z261⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u101 Z2316 101),Z3325⟩,⟨⟨Z525,Z4115,Z525,Z525⟩,Z1734,(R Z2486 u128 128),Z3545⟩,⟨(R u71 Z748 71),(R u37 Z1912 37),(R u37 Z2712 37),Z3743⟩,⟨(R Z1046 u5 5),(R Z2164 u122 122),(R Z2909 u128 128),Z3881⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4046,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1472 u30 30),(R u126 Z2361 126),Z3373⟩,⟨⟨(R Z570 u44 44),Z4133,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1799,(R (R Z2562 u52 52) u58 58),Z3614⟩,⟨Z775,(R u101 (R u71 Z1997 71) 101),(R Z2778 u62 62),Z3767⟩,⟨(R Z1102 u30 30),Z2205,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3927⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z4065 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1571,Z2406,Z3433⟩,⟨⟨(R u73 Z638 73),Z4152,(R u73 Z638 73),(R u73 Z638 73)⟩,Z1851,(R (R Z2616 u52 52) u59 59),Z3654⟩,⟨Z864,Z2048,Z2817,Z3808⟩,⟨(R u71 Z1174 71),Z2259,(R u126 (R u121 Z3132 121) 126),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3959,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1191,Z2264,(R u126 (R u94 Z3193 94) 126)⟩,⟨⟨(R u73 (R u65 Z415 65) 73),(R Z4071 u96 96),(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,(R (R Z1601 u93 93) u96 96),Z2414,Z3443⟩,⟨⟨Z659,Z4158,Z659,Z659⟩,Z1859,Z2639,Z3665⟩,⟨Z917,Z2055,Z2832,Z3824⟩⟩,⟨⟨⟨Z152,(R Z3979 u78 78),Z152,Z152⟩,Z1347,(R u37 Z2285 37),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z493,Z4103,Z493,Z493⟩,Z1712,(R (R Z2461 u44 44) u64 64),Z3501⟩,⟨(R u7 Z719 7),(R u101 Z1891 101),Z2685,Z3712⟩,⟨(R u84 Z1012 84),(R u121 (R u73 Z2109 73) 121),(R (R Z2880 u52 52) u64 64),Z3858⟩⟩,⟨⟨⟨(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86),(R Z4034 u93 93),(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86),(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86)⟩,Z1401,Z2329,Z3333⟩,⟨⟨Z538,Z4120,Z538,Z538⟩,Z1752,(R u57 Z2497 57),Z3575⟩,⟨Z759,(R u101 Z1934 101),(R u101 Z2732 101),Z3753⟩,⟨Z1079,Z2170,(R u57 Z2925 57),Z3886⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4053 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1557,(R Z2377 u78 78),Z3388⟩,⟨⟨(R Z593 u92 92),Z4139,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1819,Z2573,Z3619⟩,⟨Z791,Z2023,Z2791,Z3782⟩,⟨(R u7 Z1139 7),(R Z2221 u123 123),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z3939 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3965 u78 78) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1202,Z2268,Z3211⟩,⟨⟨(R (R u73 Z436 73) u89 89),(R Z4075 u96 96),(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,Z1614,Z2427,Z3455⟩,⟨⟨Z670,Z4164,Z670,Z670⟩,Z1868,(R Z2645 u123 123),Z3675⟩,⟨Z935,Z2060,Z2837,Z3828⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4003 u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1363 u59 59),(R u37 Z2294 37),Z3318⟩,⟨⟨Z512,Z4107,Z512,Z512⟩,Z1726,Z2468,Z3519⟩,⟨(R u7 Z725 7),(R u101 Z1901 101),Z2690,Z3718⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z2138 u44 44) u58 58),(R (R Z2885 u52 52) u64 64),Z3862⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4039,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1459,Z2340,Z3338⟩,⟨⟨Z549,Z4124,Z549,Z549⟩,(R (R Z1762 u66 66) u97 97),Z2511,Z3582⟩,⟨Z768,(R u101 Z1940 101),Z2754,Z3757⟩,⟨Z1089,(R (R Z2193 u44 44) u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3905⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4057 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1562,Z2386,Z3397⟩,⟨⟨(R Z598 u92 92),Z4143,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1842 u44 44) u52 52),(R Z2591 u122 122),Z3635⟩,⟨(R (R Z808 u78 78) u96 96),Z2029,Z2806,Z3787⟩,⟨(R u7 Z1149 7),Z2252,(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z3945 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3970 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1227 84),Z2272,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z455,Z4085,Z455,Z455⟩,(R (R Z1629 u30 30) u64 64),Z2435,Z3465⟩,⟨(R Z677 u30 30),(R u37 Z1874 37),Z2676,Z3696⟩,⟨(R u84 Z950 84),(R u57 Z2070 57),Z2850,Z3832⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4008 u86 86),(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1367 u59 59),(R u101 Z2310 101),Z3322⟩,⟨⟨(R u73 Z520 73),Z4111,(R u73 Z520 73),(R u73 Z520 73)⟩,Z1730,(R Z2482 u128 128),Z3531⟩,⟨(R u71 Z739 71),(R u37 Z1907 37),Z2694,Z3724⟩,⟨Z1028,(R (R Z2143 u44 44) u58 58),Z2901,Z3868⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4043,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1469 u30 30),(R Z2353 u62 62),Z3352⟩,⟨⟨Z563,Z4130,Z563,Z563⟩,Z1787,(R (R Z2537 u81 81) u97 97),Z3595⟩,⟨Z772,(R u37 (R u7 Z1973 7) 37),Z2766,Z3762⟩,⟨(R Z1098 u30 30),Z2197,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3921⟩⟩,⟨⟨⟨Z360,(R Z4061 u93 93),Z360,Z360⟩,Z1566,Z2394,Z3425⟩,⟨⟨(R (R Z620 u5 5) u9 9),Z4148,(R (R Z620 u5 5) u9 9),(R (R Z620 u5 5) u9 9)⟩,Z1846,Z2607,Z3651⟩,⟨(R u1 Z825 1),Z2034,Z2811,Z3801⟩,⟨(R u71 Z1165 71),Z2256,(R u57 Z3118 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3974 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1253 57),Z2276,(R Z3237 u59 59)⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z4093,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2457 u44 44),Z3479⟩,⟨(R u7 Z710 7),(R u37 Z1882 37),(R u84 Z2680 84),Z3704⟩,⟨(R u84 Z999 84),(R u121 Z2096 121),Z2859,Z3839⟩⟩,⟨⟨⟨Z264,(R Z4012 u86 86),Z264,Z264⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u101 Z2317 101),Z3327⟩,⟨⟨Z526,Z4116,Z526,Z526⟩,Z1735,(R Z2487 u128 128),Z3548⟩,⟨(R u71 Z749 71),(R u37 Z1913 37),(R u37 Z2714 37),Z3745⟩,⟨(R Z1049 u5 5),(R Z2166 u122 122),(R Z2910 u128 128),Z3882⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4047,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1553,Z2366,Z3382⟩,⟨⟨(R Z571 u44 44),Z4134,(R Z571 u44 44),(R Z571 u44 44)⟩,(R (R Z1813 u67 67) u97 97),(R (R Z2563 u52 52) u58 58),Z3615⟩,⟨Z776,(R u101 (R u71 Z1999 71) 101),Z2780,Z3775⟩,⟨Z1129,Z2207,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3929⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z4067 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1572,Z2408,Z3434⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z4153,(R (R (R Z649 u69 69) u78 78) u93 93),(R (R (R Z649 u69 69) u78 78) u93 93)⟩,Z1852,(R (R Z2618 u52 52) u59 59),Z3656⟩,⟨Z871,Z2049,Z2821,Z3810⟩,⟨(R u71 Z1175 71),Z2260,(R u126 (R u121 Z3136 121) 126),Z3954⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
