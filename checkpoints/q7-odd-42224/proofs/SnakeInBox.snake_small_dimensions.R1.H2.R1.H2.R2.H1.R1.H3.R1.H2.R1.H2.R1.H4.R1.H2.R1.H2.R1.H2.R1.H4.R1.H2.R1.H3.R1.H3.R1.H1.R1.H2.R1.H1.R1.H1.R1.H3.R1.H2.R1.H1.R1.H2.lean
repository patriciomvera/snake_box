import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2354729 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 4161060886) (lf 1957999) (lf 141839281831940)) (node (lf 1237139) (lf 110514274869385) (lf 69827176415294) (lf 1237139)) (node (lf 2080595991) (lf 9076798002144061571270) (lf 16912539772) (lf 2080595991)) (node (lf 1035923583015338118) (lf 69825364418591) (lf 1867956) (lf 1035923583015338118))) (node (node (lf 1613957) (lf 68723570860077) (lf 2056439) (lf 1613957)) (node (lf 14295441541) (lf 1925339) (lf 141304291655872) (lf 14295441541)) (node (lf 53328528793625) (lf 1008925627905638552) (lf 94568469331996) (lf 53328528793625)) (node (lf 1053944579064422562) (lf 53332622835744) (lf 15033958496) (lf 1053944579064422562))) (node (node (lf 112711552966797) (lf 140200551866543) (lf 8389615723) (lf 112711552966797)) (node (lf 963857191810515078) (lf 1695943) (lf 3227973) (lf 963857191810515078)) (node (lf 123708011454609) (lf 68725987057755) (lf 1573032) (lf 123708011454609)) (node (lf 11879702695) (lf 129757741858980) (lf 1695944) (lf 11879702695))) (node (node (lf 927837191354318982) (lf 1859779) (lf 2072701) (lf 927837191354318982)) (node (lf 120409073868947) (lf 14430134419) (lf 10201653272) (lf 120409073868947)) (node (lf 99517413531813) (lf 139103053766813) (lf 13423181868) (lf 99517413531813)) (node (lf 797232803100295312) (lf 16846266603) (lf 15302656096) (lf 797232803100295312)))) (node (node (node (lf 1597573) (lf 106115288604825) (lf 140203773485287) (lf 1597573)) (node (lf 10403111059) (lf 972888033719779464) (lf 140204310388959) (lf 10403111059)) (node (lf 6375858207) (lf 9076798002144061472918) (lf 94568200896536) (lf 6375858207)) (node (lf 828759099802173576) (lf 123710025195735) (lf 12886425658) (lf 828759099802173576))) (node (node (lf 1368199) (lf 1564735) (lf 2056419) (lf 1368199)) (node (lf 14295670941) (lf 6241787981) (lf 3326221) (lf 14295670941)) (node (lf 53328528744465) (lf 8255168603) (lf 13087506460) (lf 53328528744465)) (node (lf 270242368941539340) (lf 8302034753247350751392) (lf 17047224446) (lf 270242368941539340))) (node (node (lf 647185) (lf 1144019321196232862) (lf 8523833435) (lf 647185)) (node (lf 17593863946248) (lf 6510223377) (lf 3162443) (lf 17593863946248)) (node (lf 11476967587) (lf 68725987057749) (lf 1695912) (lf 11476967587)) (node (lf 12819226795) (lf 131407143526567) (lf 14228774996) (lf 12819226795))) (node (node (lf 2214731785) (lf 125907840344261) (lf 8389361724) (lf 2214731785)) (node (lf 981886983952621714) (lf 6174711890) (lf 1474695) (lf 981886983952621714)) (node (lf 125905424130181) (lf 139103322218701) (lf 15302230060) (lf 125905424130181)) (node (lf 12550840499) (lf 9224444023324234498218) (lf 17047519358) (lf 12550840499)))) (node (node (node (lf 1597587) (lf 4501284810151336230938) (lf 1144045712696787118) (lf 1597587)) (node (lf 14295441555) (lf 1486246157188972620) (lf 9445881521099733975230) (lf 14295441555)) (node (lf 12819112095) (lf 119311441764505) (lf 13087473688) (lf 12819112095)) (node (lf 32438613270563) (lf 140202833862815) (lf 138550948364346) (lf 32438613270563))) (node (node (lf 110512261177481) (lf 8523341871) (lf 1859763) (lf 110512261177481)) (node (lf 1237015) (lf 15906480325) (lf 3195163) (lf 1237015)) (node (lf 106113677910169) (lf 16846135515) (lf 117658213859356) (lf 106113677910169)) (node (lf 792728653582860428) (lf 9445746396616225063072) (lf 14228676692) (lf 792728653582860428))) (node (node (lf 1187975) (lf 869299194036617376) (lf 16980599019) (lf 1187975)) (node (lf 7969822190145161576584) (lf 1728595) (lf 3342667) (lf 7969822190145161576584)) (node (lf 8338730055520019054755) (lf 68725987057693) (lf 1867944) (lf 8338730055520019054755)) (node (lf 16040583343) (lf 1071983720075411622) (lf 1884367) (lf 16040583343))) (node (node (lf 5436219409) (lf 125908377247941) (lf 140754468946156) (lf 5436219409)) (node (lf 414364153214640140) (lf 14832804037) (lf 1638535) (lf 414364153214640140)) (node (lf 6641602578041397330052) (lf 139103053652125) (lf 1573044) (lf 6641602578041397330052)) (node (lf 12550824083) (lf 139104127590605) (lf 12550824083) (lf 12550824083)))) (node (node (node (lf 4630585349) (lf 1126004372998078618) (lf 1007699) (lf 4630585349)) (node (lf 10537345157) (lf 1794255) (lf 141304359002337) (lf 10537345157)) (node (lf 14966579355) (lf 123709622493385) (lf 15302066200) (lf 14966579355)) (node (lf 129204361715875) (lf 1843297) (lf 1572943) (lf 129204361715875))) (node (node (lf 24740957921293) (lf 106115691405471) (lf 17114783959) (lf 24740957921293)) (node (lf 5838725143) (lf 647239) (lf 3195197) (lf 5838725143)) (node (lf 123705863938193) (lf 16846119067) (lf 139648446742556) (lf 123705863938193)) (node (lf 4228259887) (lf 15772475619) (lf 1884355) (lf 4228259887))) (node (node (lf 1433735) (lf 1153027619828400288) (lf 17114816731) (lf 1433735)) (node (lf 50031738724379) (lf 14430150867) (lf 3342687) (lf 50031738724379)) (node (lf 125905424130211) (lf 139103322218715) (lf 12081004588) (lf 125905424130211)) (node (lf 106114751766697) (lf 7449960547) (lf 138552693194836) (lf 106114751766697))) (node (node (lf 11879587985) (lf 21878128711) (lf 2089087) (lf 11879587985)) (node (lf 990879889489084556) (lf 51682885648454) (lf 14362402902) (lf 990879889489084556)) (node (lf 96218610196643) (lf 69825498701915) (lf 1695924) (lf 96218610196643)) (node (lf 4228276247) (lf 1135037413930598572) (lf 4228276247) (lf 4228276247))))) (node (node (node (node (lf 1106053) (lf 106115288703145) (lf 8523735147) (lf 1106053)) (node (lf 1269907) (lf 119310502109321) (lf 69826371108926) (lf 1269907)) (node (lf 6375596059) (lf 8191327264458147414166) (lf 17046757502) (lf 6375596059)) (node (lf 6789194545579406164104) (lf 105784551419033653416149022) (lf 1884340) (lf 6789194545579406164104))) (node (node (lf 13221798021) (lf 68723570860061) (lf 2023651) (lf 13221798021)) (node (lf 14295670937) (lf 1053962173398220994) (lf 3187075) (lf 14295670937)) (node (lf 18143888220177) (lf 1008925627771322520) (lf 12080873500) (lf 18143888220177)) (node (lf 1417261) (lf 53332488618016) (lf 1867968) (lf 1417261))) (node (node (lf 774704907479523460) (lf 140200551866527) (lf 8389615707) (lf 774704907479523460)) (node (lf 1253401) (lf 1827023) (lf 3211591) (lf 1253401)) (node (lf 7084274890716363292816) (lf 68725718605909) (lf 1597608) (lf 7084274890716363292816)) (node (lf 12819243183) (lf 125909249589412) (lf 14228717652) (lf 12819243183))) (node (node (lf 1187857) (lf 1613893) (lf 8389607516) (lf 1187857)) (node (lf 837756402579759250) (lf 14698569875) (lf 10470088732) (lf 837756402579759250)) (node (lf 125905692598437) (lf 123709890928845) (lf 13892943916) (lf 125905692598437)) (node (lf 1466419) (lf 15906726059) (lf 139653010145376) (lf 1466419)))) (node (node (node (lf 1204359) (lf 105565532782744) (lf 140203773485231) (lf 1204359)) (node (lf 14161240211) (lf 647245) (lf 140203773386943) (lf 14161240211)) (node (lf 3468267126628559306774) (lf 9076798001593970114710) (lf 12080840728) (lf 3468267126628559306774)) (node (lf 828759099802157192) (lf 140202833862875) (lf 13087752250) (lf 828759099802157192))) (node (node (lf 1630343) (lf 4228341791) (lf 2056403) (lf 1630343)) (node (lf 14295670917) (lf 6241755205) (lf 3162383) (lf 14295670917)) (node (lf 10625473221738958618640) (lf 4501428942933745877018) (lf 13423050780) (lf 10625473221738958618640)) (node (lf 97318390292645) (lf 9445746397716005191840) (lf 1638595) (lf 97318390292645))) (node (node (lf 647199) (lf 106115691389105) (lf 8523833403) (lf 647199)) (node (lf 2147688456) (lf 123709085556937) (lf 3195211) (lf 2147688456)) (node (lf 12013838499) (lf 53332555767837) (lf 14228455508) (lf 12013838499)) (node (lf 16040452267) (lf 135805189808295) (lf 14362992726) (lf 16040452267))) (node (node (lf 5435957257) (lf 125908377215173) (lf 139105067180253) (lf 5435957257)) (node (lf 1286173) (lf 5704925252) (lf 12483354682) (lf 1286173)) (node (lf 99517413499013) (lf 139103322218653) (lf 138550008840236) (lf 99517413499013)) (node (lf 12148170915) (lf 139104127639781) (lf 139654889193596) (lf 12148170915)))) (node (node (node (lf 1597603) (lf 4501284809600976371738) (lf 909393) (lf 1597603)) (node (lf 12147990675) (lf 1695949) (lf 9445881521099197104318) (lf 12147990675)) (node (lf 14966595743) (lf 123709622509769) (lf 13423018008) (lf 14966595743)) (node (lf 102816082665643) (lf 140202699612375) (lf 139650460008506) (lf 102816082665643))) (node (node (lf 110512261243017) (lf 8523341855) (lf 1728691) (lf 110512261243017)) (node (lf 1677910035) (lf 15906611405) (lf 3178785) (lf 1677910035)) (node (lf 123708011454623) (lf 14832853147) (lf 123155772080156) (lf 123708011454623)) (node (lf 1062946280693907620) (lf 15504023779) (lf 14362894422) (lf 1062946280693907620))) (node (node (lf 1302673) (lf 1153027620231119024) (lf 16980599003) (lf 1302673)) (node (lf 1269787) (lf 5839167571) (lf 3162463) (lf 1269787)) (node (lf 1351717) (lf 68725718556749) (lf 1884328) (lf 1351717)) (node (lf 97318524526761) (lf 1108012517094375590) (lf 16913129596) (lf 97318524526761))) (node (node (lf 10805715085) (lf 125908377182341) (lf 140754468946140) (lf 10805715085)) (node (lf 10537361549) (lf 990910679573217476) (lf 1105999) (lf 10537361549)) (node (lf 8412490009117514285188) (lf 8265136760400524181660) (lf 1597620) (lf 8412490009117514285188)) (node (lf 837768498751226002) (lf 139104127590573) (lf 837768498751226002) (lf 837768498751226002)))) (node (node (node (lf 2483134469) (lf 1126004372998013082) (lf 1007667) (lf 2483134469)) (node (lf 12147990681) (lf 1925327) (lf 141304359002305) (lf 12147990681)) (node (lf 14966579351) (lf 123709622493337) (lf 138548666662936) (lf 14966579351)) (node (lf 129205167022243) (lf 53332690051105) (lf 1695936) (lf 129205167022243))) (node (node (lf 24740957888517) (lf 140200686117051) (lf 16577781975) (lf 24740957888517)) (node (lf 118207768879251) (lf 778319) (lf 3326271) (lf 118207768879251)) (node (lf 123708011454621) (lf 9224371956933029675162) (lf 11544100908) (lf 123708011454621)) (node (lf 4228243499) (lf 15504007331) (lf 16913031292) (lf 4228243499))) (node (node (lf 1433759) (lf 1614019) (lf 17114816699) (lf 1433759)) (node (lf 10404368998033204142098) (lf 14698586323) (lf 3252619) (lf 10404368998033204142098)) (node (lf 99517413499043) (lf 123709890977949) (lf 102266124582956) (lf 99517413499043)) (node (lf 97318390276241) (lf 7449960491) (lf 139652204838996) (lf 97318390276241))) (node (node (lf 14027071633) (lf 127008023060679) (lf 69827243663423) (lf 14027071633)) (node (lf 1302559) (lf 51682885648406) (lf 15033491552) (lf 1302559)) (node (lf 127004935774371) (lf 69825498701911) (lf 14228553812) (lf 127004935774371)) (node (lf 4161159206) (lf 1067481769849749676) (lf 4161159206) (lf 4161159206))))) (node (node (node (node (lf 1204357) (lf 106115288703129) (lf 8523735087) (lf 1204357)) (node (lf 1466515) (lf 972891882211819716) (lf 141304358985967) (lf 1466515)) (node (lf 4228112407) (lf 9076798002144061571222) (lf 85772107743256) (lf 4228112407)) (node (lf 828759099802173604) (lf 105785658228184424664121374) (lf 16912908412) (lf 828759099802173604))) (node (node (lf 1122439) (lf 68723570745373) (lf 2023635) (lf 1122439)) (node (lf 12147990661) (lf 1679437) (lf 3195139) (lf 12147990661)) (node (lf 53328528777241) (lf 1794139) (lf 102265050841116) (lf 53328528777241)) (node (lf 270242368941539364) (lf 141302345490641) (lf 1884352) (lf 270242368941539364))) (node (node (lf 918828892453707908) (lf 864796144299262110) (lf 8389615675) (lf 918828892453707908)) (node (lf 2147688470) (lf 1958095) (lf 3227975) (lf 2147688470)) (node (lf 2617548835) (lf 51133398294557) (lf 1638568) (lf 2617548835)) (node (lf 16040468655) (lf 1062975421309026468) (lf 14362935382) (lf 16040468655))) (node (node (lf 2214731789) (lf 178125984538628) (lf 8389607484) (lf 2214731789)) (node (lf 981871590655615122) (lf 8043744303020015894674) (lf 1376391) (lf 981871590655615122)) (node (lf 99517145063557) (lf 139103322218709) (lf 116559775957036) (lf 99517145063557)) (node (lf 483379) (lf 16040943843) (lf 1884388) (lf 483379)))) (node (node (node (lf 1335431) (lf 1531963) (lf 140203773452463) (lf 1335431)) (node (lf 10537345171) (lf 745551) (lf 9445881521099734106334) (lf 10537345171)) (node (lf 10805829787) (lf 123709622509781) (lf 102264782405656) (lf 10805829787)) (node (lf 1400875) (lf 123710025195679) (lf 13893058618) (lf 1400875))) (node (node (lf 92918464454789) (lf 8523341883) (lf 2056371) (lf 92918464454789)) (node (lf 954848893111255172) (lf 14027432077) (lf 3211535) (lf 954848893111255172)) (node (lf 10625756950164884652048) (lf 14967087323) (lf 13892812828) (lf 10625756950164884652048)) (node (lf 130303739125901) (lf 9445746397716005126304) (lf 1597519) (lf 130303739125901))) (node (node (lf 647215) (lf 106115691389089) (lf 8255135803) (lf 647215)) (node (lf 10805780631) (lf 123709085524113) (lf 3244363) (lf 10805780631)) (node (lf 11476983971) (lf 68725987057741) (lf 14362673238) (lf 11476983971)) (node (lf 12819226791) (lf 1108016365720846534) (lf 15034081376) (lf 12819226791))) (node (node (lf 3288604689) (lf 117111478853765) (lf 141304224653533) (lf 3288604689)) (node (lf 51131384602653) (lf 6174711876) (lf 1572999) (lf 51131384602653)) (node (lf 125906229502117) (lf 139103053717709) (lf 139649520484396) (lf 125906229502117)) (node (lf 12148170899) (lf 130307900350637) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 873787397950718084) (lf 855786745484361882) (lf 909361) (lf 873787397950718084)) (node (lf 14295474323) (lf 1679555) (lf 9445881518900173848766) (lf 14295474323)) (node (lf 10671579287) (lf 123709622509721) (lf 13892780056) (lf 10671579287)) (node (lf 102815948431523) (lf 8265145767599913156766) (lf 1597632) (lf 102815948431523))) (node (node (lf 6198790635083801870468) (lf 11732696719070832476190) (lf 1126035161941164210) (lf 6198790635083801870468)) (node (lf 2080579607) (lf 8707854109071898083468) (lf 3244321) (lf 2080579607)) (node (lf 106113677893785) (lf 14967070875) (lf 15302098972) (lf 106113677893785)) (node (lf 1062944631225090188) (lf 15772459235) (lf 15033983072) (lf 1062944631225090188))) (node (node (lf 1433745) (lf 1153027620231119008) (lf 16980598971) (lf 1433745)) (node (lf 32437673631771) (lf 6107603027) (lf 3211615) (lf 32437673631771)) (node (lf 95119098552483) (lf 68725718556701) (lf 16912810108) (lf 95119098552483)) (node (lf 106114751783085) (lf 1108016365720617126) (lf 17047347326) (lf 106114751783085))) (node (node (lf 10805715081) (lf 7822338331541218279556) (lf 139105000063196) (lf 10805715081)) (node (lf 14832345243) (lf 1761367) (lf 1695879) (lf 14832345243)) (node (lf 1368103) (lf 1826911) (lf 1638580) (lf 1368103)) (node (lf 12148170917) (lf 130307497500845) (lf 12148170917) (lf 12148170917)))) (node (node (node (lf 1122437) (lf 1126002723126591642) (lf 679987) (lf 1122437)) (node (lf 14295474329) (lf 1794243) (lf 141304358772929) (lf 14295474329)) (node (lf 8191210140627843104918) (lf 119311307448473) (lf 139648178307096) (lf 8191210140627843104918)) (node (lf 1053937981860438178) (lf 53332622934096) (lf 14228652116) (lf 1053937981860438178))) (node (node (lf 9887797112474236461060) (lf 140200686117039) (lf 2056315) (lf 9887797112474236461060)) (node (lf 711652314142883974) (lf 909391) (lf 3350935) (lf 711652314142883974)) (node (lf 106113677861009) (lf 1810525) (lf 1474728) (lf 106113677861009)) (node (lf 4228243495) (lf 15772442787) (lf 17047249022) (lf 4228243495))) (node (node (lf 1695903) (lf 1630403) (lf 16846250171) (lf 1695903)) (node (lf 102815008792731) (lf 14295916691) (lf 3187075) (lf 102815008792731)) (node (lf 125905692565667) (lf 139103053766869) (lf 12886310956) (lf 125905692565667)) (node (lf 106114751766673) (lf 16040960235) (lf 15302574166) (lf 106114751766673))) (node (node (lf 14027202705) (lf 7896134315035445444742) (lf 69827176546398) (lf 14027202705)) (node (lf 4228128799) (lf 47834259308566) (lf 1867911) (lf 4228128799)) (node (lf 127005338443943) (lf 53332690001951) (lf 14362771542) (lf 127005338443943)) (node (lf 4161159190) (lf 1135037413930401964) (lf 4161159190) (lf 4161159190))))) (node (node (node (node (lf 1335429) (lf 101716973658265) (lf 69826438324271) (lf 1335429)) (node (lf 1728659) (lf 7969930299079227113608) (lf 141304358887615) (lf 1728659)) (node (lf 6375596055) (lf 9076770979996205891734) (lf 11275534360) (lf 6375596055)) (node (lf 828755251310133384) (lf 105785658223678075989245982) (lf 17047126142) (lf 828755251310133384))) (node (node (lf 1237127) (lf 1423171021246398492) (lf 2023603) (lf 1237127)) (node (lf 14295474309) (lf 5436448837) (lf 3285391) (lf 14295474309)) (node (lf 53328528777233) (lf 6376104027) (lf 12886179868) (lf 53328528777233)) (node (lf 216197523944275980) (lf 9445746397716005191888) (lf 16913006716) (lf 216197523944275980))) (node (node (lf 385041) (lf 1144019871287591070) (lf 8523833451) (lf 385041)) (node (lf 1677901832) (lf 6510223437) (lf 3342663) (lf 1677901832)) (node (lf 11208532131) (lf 53332555767885) (lf 1376335) (lf 11208532131)) (node (lf 11745452199) (lf 129757741613220) (lf 16913072252) (lf 11745452199))) (node (node (lf 5435957261) (lf 117111747322053) (lf 68727664771132) (lf 5435957261)) (node (lf 981886983818403986) (lf 1744981) (lf 11543830572) (lf 981886983818403986)) (node (lf 125906229469349) (lf 123709890928797) (lf 117659287601196) (lf 125906229469349)) (node (lf 3959840803) (lf 16040943787) (lf 16913301628) (lf 3959840803)))) (node (node (node (lf 1335443) (lf 4501284810151336230954) (lf 1076488969238724782) (lf 1335443)) (node (lf 12147957907) (lf 876623) (lf 9445881521099734106302) (lf 12147957907)) (node (lf 10805829783) (lf 119311441764553) (lf 12886147096) (lf 10805829783)) (node (lf 32438747504683) (lf 140202833862871) (lf 15302344762) (lf 32438747504683))) (node (node (lf 110512261111941) (lf 69823216705583) (lf 1859795) (lf 110512261111941)) (node (lf 954862087519223940) (lf 14832738501) (lf 3244303) (lf 954862087519223940)) (node (lf 123705863954589) (lf 14832853203) (lf 116558702215196) (lf 123705863954589)) (node (lf 130303739076749) (lf 9445746397715736690848) (lf 1695939) (lf 130303739076749))) (node (node (lf 1216014783430770704) (lf 141300197744825) (lf 17114833147) (lf 1216014783430770704)) (node (lf 10805780617) (lf 941365585509941392) (lf 3260747) (lf 10805780617)) (node (lf 12013854883) (lf 53332555702301) (lf 15033761888) (lf 12013854883)) (node (lf 16040452263) (lf 1108016365720846502) (lf 1867855) (lf 16040452263))) (node (node (lf 5436088337) (lf 125907571875973) (lf 1153060609606910172) (lf 5436088337)) (node (lf 414364153214640154) (lf 14295916741) (lf 1597575) (lf 414364153214640154)) (node (lf 125906229436549) (lf 139103053717661) (lf 12483723322) (lf 125906229436549)) (node (lf 12550824099) (lf 139104127639725) (lf 12550824099) (lf 12550824099)))) (node (node (node (lf 1089541) (lf 1126004372998078634) (lf 7382630448) (lf 1089541)) (node (lf 14295670931) (lf 1925325) (lf 9408965512754617893054) (lf 14295670931)) (node (lf 12819095707) (lf 119311441666201) (lf 116558433779736) (lf 12819095707)) (node (lf 102816082649251) (lf 9371954918371161129118) (lf 1638592) (lf 102816082649251))) (node (node (lf 7379382255801213173892) (lf 106115691405487) (lf 17114783975) (lf 7379382255801213173892)) (node (lf 5838675991) (lf 663631) (lf 3326247) (lf 5838675991)) (node (lf 106113677893777) (lf 14698569883) (lf 138548935098396) (lf 106113677893777)) (node (lf 1062946280693858444) (lf 15369789603) (lf 1867971) (lf 1062946280693858444))) (node (node (lf 1302663) (lf 1153027620231053472) (lf 17114816747) (lf 1302663)) (node (lf 32437539397651) (lf 6107619411) (lf 3277151) (lf 32437539397651)) (node (lf 99517145063587) (lf 123709890978005) (lf 17047027838) (lf 99517145063587)) (node (lf 106114751783081) (lf 9076870067985174806694) (lf 15302557780) (lf 106114751783081))) (node (node (lf 14026940553) (lf 1630279) (lf 140754468831452) (lf 14026940553)) (node (lf 14832378013) (lf 47834326425623) (lf 14228185172) (lf 14832378013)) (node (lf 161631296610338) (lf 53332690034775) (lf 1474639) (lf 161631296610338)) (node (lf 101167217918116) (lf 139104127393965) (lf 101167217918116) (lf 101167217918116)))) (node (node (node (lf 1351813) (lf 33539064438813) (lf 67076786634802) (lf 1351813)) (node (lf 12147957893) (lf 1925315) (lf 141304224555201) (lf 12147957893)) (node (lf 1318945) (lf 123709622395033) (lf 11275567132) (lf 1318945)) (node (lf 1053944579064430763) (lf 53332622934048) (lf 14362869846) (lf 1053944579064430763))) (node (node (lf 95118293082253) (lf 140200686117023) (lf 8523849851) (lf 95118293082253)) (node (lf 963853893275631750) (lf 1712335) (lf 3178821) (lf 963853893275631750)) (node (lf 123708011454617) (lf 53332555817045) (lf 12483625018) (lf 123708011454617)) (node (lf 11879702699) (lf 129757741859012) (lf 1638479) (lf 11879702699))) (node (node (lf 1695919) (lf 1728707) (lf 16846119099) (lf 1695919)) (node (lf 120409073885339) (lf 14698602707) (lf 3219847) (lf 120409073885339)) (node (lf 125906229436579) (lf 121510733455517) (lf 13087637548) (lf 125906229436579)) (node (lf 106114751733905) (lf 15906726115) (lf 138552827412566) (lf 106114751733905))) (node (node (lf 7674638256168252833928) (lf 8486430125394151096454) (lf 69827176546366) (lf 7674638256168252833928)) (node (lf 6375612447) (lf 51682885550102) (lf 1884295) (lf 6375612447)) (node (lf 783718705347707014) (lf 69825498701855) (lf 15033860192) (lf 783718705347707014)) (node (lf 3355754518) (lf 1135037413527748780) (lf 3355754518) (lf 3355754518))))))
set_option maxRecDepth 524288 in
private def p2354729 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12ce259812c845f112c117840508fd1b3e2a486ce8da310041e746cf8012004c00884de8d9b0b5419f82e88d9709a41df46c981a60dd419d46c788a20fac23a459580121652324c59b0c9119ee169867a8b7b00242de46c584ee10041e646c387e20fac349c5790d251b060b786708d7f05b40fb46bd879a0f4c0e784108d7709ec1d9866f079a073c208817f07ba051c1e044af895e131413c45fb801217ea31dc0090c751a4e00980110012150a324c013002200242af46258b1a19243124661858e12b2324c47308ee114422983f7001118ee008801309b91896239847708a2114c1fb85fb802600442c545bd802600442714595802616520c7c4d7070500060c780008b770f0c1e082b104e9078602981e0822b045404480c08b7307641048250860b0654356801284ff086c182843b04fd16de1da84348b6b07c40f7829c8b57117c2d582188b67116c10b45b188b618922d6c1d503ba16b22d7c4270c7516b6317806101ba08521eac1ef04390f461e8842307a916ae070829c8b2b004427b44fb80ae192200ac4fb002915ce28085ae8a231384288455f89da16522a1c4e90ae513de27b85b08a5313e42d644f589fe16aa271c4e30a5113ce27e855e89cf140c2a144df89ca137a26ec4e709b9136e27884da854713d415144bd89e612f212ec02b04b9121e0e8848689df00a42fd427d858209f213fc2c104fd134e27a84d284f30ae413c42a389de0a8a009c0130545002600482a28023004415140158b6a00522d7c5bb0029144628880148b2b165400a45738ae600522d6c5b3002916ae2dc80148a5314a400a455f8b6e00522a1c5bd0029137e2a1801489bb157c00a44db8b560052269c5af002912f62d68014853b0a7400a425d84ba005212fc25f00290a5614a801484b7096c00a426184c2005225dc4bd097512de25e84b6895312f425444c589b61312265c4df099512e626f84b8809f137402744ab89ba134a027c4ab009d12be257804e890f121c1ee84108cb30b14330464980ba192230cc2610c31184e0f28658870f00cc30942bb85760e1a1c1c2bb07050e1615d8384838b0b140e241138586044a321c1eb0c8509d612d8274806b009401a42cf857e0b3a060c027018102f601380bc8bf7071c2fd440f858a103a0bfc02902fd06060148180872f0b0c1cb42e584be0b92208c2c508210e56161839484fb097413e427f84ba09fa05fc027017d0cce0e58692806f009401b40f581ea0cca32fc2c30cbd181601386048d73132423346b7887609ec1e646b585a61ace05b82fa8d0b09ec34246b18692118a0e1c07903851abe16986828d5b117410b40e78106039a198c331065a1242275c58d09d51aae21f84628d53039410c46a78476124a352c2d505d11a8e1db83c4896712cc02746a189f20dd410d412b809e04ac259c4ab09ba12ca184c409091d0c0e16182bf075d086e18184250611085610d842d04291a7e114868d0a0618bc2c9469d8476095a34dc1630d330ecc1e14697865e0cb418046038802180a314c42b091912560ef86288927125421084928d2b10fc23344eb89d60182349c3e703391a460b483c08d1f05540ca81b086ef06540a842d785ae0ddc17c468d887e1202260c4db09811a2e1a486628d130c1c18482df072d033e0ec8252806f01d400e80cf006d1a1e22284d186a2119a148c4d105211a1601982888d070d241744681816e07f233fc1dd03aa01821d1c125074519f609280b7018919ce22785a9089e19cc2ab86770bd119ee1a582e88cf30b4c1744677885a19d60b38636899b1334148439b87360312339c44f0b0d133e21483c0894f0a4425384ce8343071c0a681a08ce309bc1e1466587661992337c3b3087609ec1e9433381060ccc072466d83d207da089c11300f20182335c27105e519a61d986328ccf05a413983c28ccb05641e041c580f20714030466388c6132620c82e88947128c26482908cc30f7420881d10396085a32fc119066a0e5a32ec44b041d196e20d84808cb308b40fe4639827e18e232bc1d704a207340c44635840618d232ac26b077d183624d860c8ca709ec18544cb89960a42121c24104860182328c38f08721242327c1950439185e30b857c8c5f08dc317464d86f61202324c10d04320874088864883a7074c030464b847a08fc030464983920182323c3b3077d19161f983c08c87056c0fb464184f610ec183463f887e119231ec44508cd18ee21082188c73127c12c4637840607da31ac1d902c2062a319c26b078518c600a825b04ba0a22317c23900c1070e0e1811100c118b61a8862b844a11a2314c1d700c1189e0ab81f68c4b08ec10c462383d607da30cc3b70c3112c626f84b0830707640b08203030518861f984708c3f0d2c176461d840e08242b845b18b62005230dc4f70b92018230cc0910029185e16982ea8b17162c2758014893312642d04615840a081c2a04613840e059c0c3461182320392307c22d090112b60278291095a137c265460d889e11c2305c2d9060d182622a84348c0f0ecc1e74605822a022405e460386ea11f2300c2d9060917fe08b833a8bfb0d5423345fb829a06022fcc20304a5129617184348003000402784a509be12b22fbc2df061517d60298055048917ce2228464853f0a7c00a45f1816e0bf22f7c2fb083a07f22f6c26b05e5) (ReplayFast.packedGroup 6 0xe7c1a586dc85830b04161821b062e17020dac1b5033906060c082bf87f217420f1c57903c615220c0c17503020c6c2c641e38082023c04f84d2830306042bc830305260d1c395418182ea0c0c2a4829b0526145418d858d068e06042e580b703fe078c10b85790dea080c385418185820b0c1628181060a181415f830b085e1ada18dc3030ba6079439381fa860b0c0c160805d05860a4c1a38219086607c405e830a857f0c0c2e982c10532017415f82c30c0a086c18582e105b203941828322830305d4160805f00ba0b0c162818109de003c0a780bd061610ac24b82170be21752181c31b0606173434185c907aa17542cd85490a5a1a1c2c683ff084e15e4101866d012e16b42d9431b8d061724054857886071a0c2e483d50baa166c24e83bd0a2a0c6c18143bd87aa17542cd83bd0b1a079416182c5092608a434081fd0b9602c4314468387aa17542cd873d07aa17542cd84390b960b4c39d858d077a127434185cc8e7b0ffc39dc59b0bfa14b42bc854904061cea1eac5790b361524101843f07aa118c2e483550a5a1cee04980a50c4e134a39cc1e90d7d1cde11485ae8c6f07a431b45ab86aa1aaa1ffc29b05320a4c2d582c3058a0ffc11d84968cc70d5433145ad80be0a6c0a485ad0339093e127866c8e5707a414c805d05360814047809b0cda03942d6872981c20862393c2c3058a08a411681d10ba91b7604885c88d4f0cf433c468f867a19e42e483650b9a0dec092839e8c9f0b7412f414d829a05fa1eac203012e189c1ea45f186ee16322d6c15b02d6134a181c13f0605091e23c824687ab02ac26943bd85860b14353437783ca1b72182c49f02760dac1d641d38476074624d8492836b166c020857882ab126c39440418406189a003c00706ee076c0f783d50779001e00681950082001c2d681b102b6160a003c007001a065402081d10c9e070c2f8815503a606d406e83048c9f1a3c2a041d1832a010410a80dd03a117c60f7857107ab056c2f881f683a3074c2a040078082065400680070c9e004c1ea80dd03a607442a845f18136082a1dec5710b060dde0ca8041001a076c2d681b102b614f2182c2b301f1090e16985f0835f117422d841080830034003864f008206bc18241db82f60dda0e9c00d0d1e076c0e941d182ba06d40e6c3ed0e4d06be0ca800d000e193c0f78041007e004c3178243077a0f5422e8117048e07340e881af07d11c9e1fa80128dcf11c415984728c9f037c22f85b50c9d16ce11d85b28da30b4417446cb844211921eac45d07a91ab622f80df043119861f186ac8c070cf4355437783de0eec0aa8376889b05d43684005801600121ffc45b08ae11642d543f985820b141e8429787f20a5c1ff44058876180a15ec2bd08090ade15b866081b3113406c430583de0c12343c2230d0d001622f80048c770ecc36544fb80a613ea2fdc0a90dcd158e2b1863a8b5716342fd434788ba0d1a256c1e9095901de2ea80090b5500d603b803487df0fbc23845ab8baa004c00884e681c308dc10e81490339001607081f1001e001415085ab0e56087220bc06f00da105a053c1df0e4d025605380950a851cd61f5847084fb00ac13e402d83be00b40c541c1800e0074389802103160f0c0e083b303011cce1dd817b079d09d601082748e6310fc23e472f8a6a0294397460384f61adc30183008c4f07ac313472f89e6024c29a472d85e6025c12d472b83920672394c2c505861232393c03103151c961aa86788b7b14b42de434585a210641a2833a868f115422f8346839b07240e681508c530b0416182c5087218a4185462382be188a2fbc29d0a52097401384390bed1c8e009801100120a8c0f982608e4310dc39046398412076431c4721881a08f4247471f8a7e16242b782030e3e07dc21884ad00420f0c2c7471f82ce163a38ec41905f51c6e035806907411c6620d86808e2f100c20b4715823602f2256c1eb03da162a17ec41d05f911062208464880b101420184ac8e27007400f81868e230cf4233470f860e0c0408d808101791c3604f858a8e1705840fb47018e020efa384c08101811c1e16982f88e0b0b64179466185921982381c0b70d02107417d4701804609d2312c6250ab504de09b86ff83be096237ec0970156162a37dc3b307a51be6058837504fd1bde0e681cf091d1bd60e3814d03391bce0b0866c821f043c05e46f1883611fa377c40b091d1bb61bd847c8d8b0be4362847c8dd7073c0bf4595893a1652171c2e303da10d235cc3550d711ba612a825903ba192a373c0a5012613da2fec445044617f236dc6db0a4d1b961a486aa842708b41094407880e11fa371c40308fd14ce2998093014a0052370c35308c51b7e22286b08dbb08b40fd46db812602942af81eb041607da36cc3b30781173e2e784ac8d7714fc2aa86bb0aa211cc23b86c708a60fc436746bb8aaa150424d849f0a9e15142a885530aae112c35d854d045a1932329c22d08fd178e21d86528b2b0e3c1d6422b816a079411581fc893310041f443478ba6004c00480110ae50d161ba8480865717242ca4327820a031216ac2d50936127c2f142d5893216a2130c25f04c210d2163c2c7068e0e72155c2e905560baa06cc2d501b20d14193832a8daf0c9c1c146bb88761aea36ac3f308e90c9e16a832705d11b4e07e80ff0901)) (q (ReplayFast.packedGroup 6 0x19f425f40c9825203220e8c1d1001a0dbc28880030016005402b802b004e13a426484f904360dd41cf81250736138c21c85fb0a06197c1cb82e9065a0d121cdc02b001a000c013800b0c160e6c38744c9801a000c005867d0cf217ec271439b8da213da0e8c00d06de1444001800b002a07441cd84f883a30cf400680030016005426484f7069213b428081d108760b0a264c02b004e10ec305434580ae014402c82a709d6108439b834487370034001800b0cfa0e6c25fc4e30bf613a20e8c0570056009c212842b088607421cdc6b5016e0e6a1b7c4e9001a002c00184bf09ee0054012802706de0814068811f026a138c1a5802b004e19e4350839e897f028c27444af893e12ba21dc43b01eb03d42c140d58412035412a81df03690cce22d848f092212fc1998217042a07c401e44bf801e07bc01e82188957113c22144a3806608240c54443893611ca203c25904aa07740da4309836a018406e8308858b082406a40f58b4a03d410185528577110c1a08462854f112c307423986a21aaa07fc1e90b6503f605a80c501fa03fc2f741238476116c24e865081eb154c2f286230cea07b40e084f481e307a4336823901ea1aa439440cb824603c2035c22508c9013e1a580cb018a187c36684c9073e0b1403580b500320a9c13284bf0956013c25182bb0462101a2e0c1e90ce90e8e112863e863710e424742c586960e8a0d5c1ab037e0672136c49f058904f622285c0821f073435140d78066061a05dc2e101760c1a06ac25904a604f40da40018896084432e80d501ae000205fc081017d03360668081021d099e136826706351bbe22b86ee85470a8c00980090022096c12f82f28b7308b42dc46538896194a378c08304311a2622e86888dd3117421a46dd88760b6421a81eb0b35193e1d986690bda199c0ac864e8c730dec17f4611815214122bcc1b50cc1103e20785408903117408b440f812e15e205cc2fb05f202e415c43318cd2057c0b7825c864f08842f9424587da12020f3c0a50126139a0c4c1c300ea06220e5c111048906ee247847306621b9c23883dd034906a61f381cb081d069615180110c71006e0dd801a81fb03f4193403d866a184200dc1a9034a006c01e419183ce064432e417982f20542354c45d0d511b5638083c08d7b11441ff45d18a4a174433645118016000c288434786f61c0a0c0c18105e6099c1a34609885e0eec2cd44a5894a1822354c3e304391a7e0f286808c1318240f8825c8b6f11742db468f8156025c00a468988be09ca17ec0b705f916e622585b90c251a1604b80ab0ae50bf617e86808b37060439642e58156138a100c0b705ca166c10045cb8b9618ca011c02304b51a0e215845d08be09cc179467f88be004a325c0ab012e1442322c08f09c50b9637886808117022c17246398012004c130410389de16ea080c1030202196c0fe41c182d20702317c3170d090c2622a8218811b026c046414786ca051a0e3c437061105360e3814c89a70ecc26945ad8b5a0dc42b446298a6a1b54290462587ea0fb4349461987e2158a257c36b0b99023604684ae8c0b0a8422e86a88ba3147c0b284e28b1b059c2c6416b82d605840ab816509b905ae29d816b02b6137a226c377089a11fa1b8c3710ba117c628f853b000e024c05284de8bab07b426e45d388e6115431245d187e211d22e6c45508e5032638d80c889030ed41e0437988920de42404207840e189c047809f09cd172e05086188b93023c00a4549840e15222e0c22308c9152631385488b731be42404117842e045c10e45ad8ac61b1c2b444a5877607bc30443c784de0f1a08bc11701c90db60f884a4828f0d741b6407187a60f340a386ea80db01b4038459b880205d41e8458d82de057c26f4105820a0bea172c33705c901c603883a08af3055c0b2855e8a93023c04f855e895f02642a142b9857212ba296c45508e1145604b80ab04c113be01083c2892b002400984948613115c1844131827a04c403044d382c6191224bc26907851256008851087ff0024008801309e50dbe0058003001a157a1b6c36d06dd0fe613983c287ab0b8421a43bd80120044009852886df00440048013002909ce1398271068f0a8c18dc0110026096a182c3b708690c0e13883f5078d0b161b284728587009c015830685830cb424642bf828e05fa070c7150601017616c80e0800f017400342a980ba12520e6c05d03990a6e02e872285330174374400980ba0022008c05d00210a4e02e867e8027017400941c380ba070a0f1c05d0c95074e02e869e83a3017434441b580ba18ba030c05d00c1060601082f282ab0ecc36386bc81c30c3c2f64089873e0aa41d0405f86de0d741b685bc80bb166c044805d0baa08a418185d3058a0b0c0e9858d03ca113c0aa84390b961a040c0405d811211e42bc83030a92017c02e829b0526080c0208249068e07a433686f302ca038404184d28303078c28a40898302109c21081b50baa022428a82990b9615e418185d30a92080c02081f703a2059423a84d30d1e024c2964299830210ec2e841d18a920a6c14982030cea1c2c1fd4089836a02242ea41b58606174c16182c503a102260c080890b1a0c6c0ba82be81131524210842700be0a6c10b8219036a152418185d3053201742dc8639023e04d42e6852d01ca022416085cb06f6) (q (ReplayFast.packedGroup 6 0x1ee16681410159003e22c82db06ae0eac1e5807b0676003c0f580a301520434071814300c2065c2d940358632067413581a905120a140b3816f014600d2146c0190ca90a2e09483a480f70eac03d83a6828f0da423b40498b7e01242cc404d828e012e1b28472809315dc147828d0516013402580490a8e173c33a8167008200640f6867109790e6610f8406809f0494027431d863a106a05dc3170175051e18c814686470e64191437387320dca1d7c39909410e5e1cc8396872b0e641ca40ad875e02b21d4c3a901590eb61d680ac87570eac05643a7874e02b21d8c3b1015905060a080ac825f04bc0564133826602b21c4c38901590d6e1ad80ac86b30d64056435786ae02b209fc13f01590c3618680ac862b0c540564313862602b218fc31f01590b3616680ac87230e44056438d871a02b21c5c38b01590e3e1c780ac86c70d8c056436986d202b2165c2cb01590d9e1b380ac827304e4056436b86d602b21b2c3650159127624e80ac827704ec056449f893e02b218cc3190159074e1f881d2894b0b64202414788561144229814688fb10ec094802a889b058c0e84329845a0ca221bc1d90bf10236200808c885b088431f441b80660f340ac816901220ee2206c33d08d1102600c8434833b025c19840ad815a153a05dc129017502b605685a083030c3c0ce40ad8afe0104056857f013e1722056c57f04060104347853301d6178433a81ed038202b20a3c1470301101e0c88000880b10ec094870e868f0c7407a42ff836a08620bcc0b70c25045e0f7819702f1001e0078195000e045a064c37b068e02dc118823305fe032415c40d585b210ec21a4003800603521ebc003080d0c260018308858b000c16240f5800603d21e9c0030af10e16001838484cf000c13343d1800616e2011c0030045062600181888643000c19043cd8006172a1e5c0030b3504c600181308793000c28a42a980060aa214cc0030531098600182608777000c2da429380060a4a12dc00304b50a76001829c8773000c318429f80060a7a12fc00304bd0a56001829484ff000c13f41c38006070a0f1c00303c5071600181c48227000c08941b5800606d2030c00300c1000610f8000876705ec02843a5861e0c021cdc42d0abe07dc10184de81c3038418340f58c9e03d21c2c6dd01e90cc619880f4868b129407a4329889a03d2190c60901e9080610080f486171ccc07a42eb89a603d2174c69901e901c603880f48587181c07a41c7838e03d2156c69b01e90aae31780f482ab055407a41db83b603d2143c40501e909ee37d80f484db1c8407a42658d6e03d2124c64701e9086e36280f483a718ec07a41d18db203d20dec66501e906a633480f4833b190407a417d82fa03d20bdc17b01e904a613d80f48247103407a4109881203d207ec3bb01e901661e580f480af10dc07a405187a203d2015c3d301e900a61e680f4804f0f2407a4025877203d200cc3b301e900560f485b0801b0d0c3524003800613a2005c45308e5000e01384f900a2016402b80190c3600540068003001613b40518511016e0094280849f06ca09b42e681290ce5009600680190bf613b4015802709f2003400a805100b2015c00c861b0146144405b83990246009420d843f06521a040ff8109037a0e1411a84bb09b10096001800b001a138c012802908ca08941a2402b80a2016402b80190c3602a401580fd024711140148025001a000c00586cb068903f6001800b002a127402c805700a213ac256845b047603fc2d8803d092203a62498437035100ae028805900ae006430d8029004a0034001800b0a060a9c21f84eb095a074c23e8401005603a410b80a90c0a0c840ce40e980ae003400583390bf60392015c02b005216bc10c8429011b0f5c07a402780a2016402b80190c3600540158027001602a416c830d0586086c210843906ea00f428184ed04da140415384eb03a616ba00cc4ed0006002c00680fd09c6005409d801909f2015c028802b004e0744273838f0246086c18585f706260ba4074833d01f202342ca41d189da000c005800d01fa138c00a801900b2015c028826509d6074425782290a021a3400a84f90056009c1244265802a13e40158027054e09261ba824883a3005400c84f90056009c0e8824984360c4c27841d181fa0054001800b001a138c09d801909f213c40e88255040613920e8c3130056009401383a5050e098c27f82eb05a2190207ec015003213e407e800305ce002c096c0eb015903f60128027062a04fc10280d080330034001800b0032157a046c2ad059d0066006800300160744271808d0a220b4c05b8015073203f417582ab018a031c0348019025a12d4260826483a307442708015027e0814169805900ae0ba4392833d0a020e6c24f84790b9a092412a41d185a600540068003001602dc39282e90a020cf424f839b0b9a04a6309858a802b0034001800b002a12fc27b84c9069604a40e8867909f20c5c278430b8056009c16882d3061613e2264c003001600342718129011b003404644bf89d2028c09443cf879e03d2221c5e301e90e6e00680030016139c3398442825304a40e8839b06450c2e21c830a825304a427c81d1061e13c21cdc12909f200a427e836f8cde03d21a2c4dd0643060c2724129801a14440e880030016005417a832105ce) (ReplayFast.packedGroup 6 0xf9c021836705420c640558291086a122403d80610146025c05f811d0902039a02ac55d0ab207ec074800f00860cf42b381a70ad6124c1ba82790a1202dc38e846680870c6406486ef0816108c21283e903320f2a007c31900860e2c0074043863215742b1826706c60b2c06482b500aa02a4055804281d315640d3856b0aba07fc343855b03d20054074833502320e520fdc559034e15ac14b80350ab211a41a881fa834f1574255860d089e1b9c1ae856307be0a2c0d381c6851710e416c843501560a420d3c55d04521834255835d089e1b9c2b183e301fe156c0f285670146069a064c2af07560ec41c880c8809b127c026410b86320a2a080c03906b20e9205ac0b502020dfc08542c78a420ae609b82950ac903b607680c4856f0edc0f78434852b02a42ac429183d6175213cc0a30ab109be1b183570ac5072631e855a826f1a2c331853b0aba09e42ac81370ada148413785090392156c0f486750ad107260f283a70d5504de101849d039204cc2ad81e3044604dc29042798ab21ae429d855d0406148404980a509ba188c2b4426f81361562113c3750751086e01184088097127c02541ff8ab207ee054852083c3009437441a78d0214220cec0970156137201dc02308e211cc1b0803987d61862000c03b007207940004153861a07820a2c3f107d60042098c359075904ae25b81428003064400040fd80660c7c06840e385ba097a064c2cd00c102e607e817b08f901b60368522811308c4034406d80da141405b86130a4a14d4293806f83d219d428f406d8a4e148c1028523013e023c27186230a69019e311809f0c8901961bd80670d6a032405c80890e0e019429b809b0a35019e05c80c9011204ac0368067016e019431c406d80da028c297406d81520cda033c6110a2d01961bd873100ce067421f80b9046208b4098806f00ca01b41a68341028a0bdc20f83d904f21314071414583fe09e426184c70972055425b83db08ca089c0d3814502ed04ae29b80a90bb102e60648089017204ac1a885d9014619f428d412b819202e4044837b073e049409587310a36028c2ec412b80ce08cc1bd823100de0e7c092812b026308c411982b881730dec0338231069602e2093c51f0152152a06bc1d702610326044858501ae03242bd40d780ce08c4119837b06921c1c03782b8819302242c286ab06a2148c04e80c90a1502e603782d3017102260648067045a02240a981270ade019c04480c9045a054c093858100ce08a4044822d0192054c09382f50a1607ec23c861d08aa006417583c303a20fc413183eb0436035c1e6866704e609f400283bb053a19641d940d78032170c19580d703fa00140bd829c8437019c118837b05a61c1c16382ed017209e419f806d0592130c38b815483f7054c2a285510032074c1e181d1079a09bc1f5854b0d9e19ec1dd86ad0a3d063e04286f0824f049c33686150a1e080c28341278a7e14342c48041011e1c32044c067046208cc1bd81270dda1064224844705f20ae413c84c302aa105c044412786f6019c06482310466049c15c812b85ae04aa093c067045a1c7c1bd8067019211ec20983a1024e0194031839d067a1054114845503f606340c7821683fb05a433841fb88aa0dec03380c9045a08a423c81a70c52174c1d781fb031f10c421381e904360b4c0c741fb88aa085c3568309032616b2037c06f073d04ae20182bd056e02241ce834f025507e60518290833b10740fc82fa831f16042bd850b0a7a0d1c2ba406786f61934241865b083210040fd82f902ea09dc028406580ca019c1d0406f80de0e72036c37b00d9031e04b80ab052901a60628069018d041e21f868d08fe07f42018107033a063a1d3c353068608b4340822b0d1a194c36b840305cb067426b4207812e0b920f3c1ed07a9038621981ed01c101de03b85db0b52080c04b86270156139a03bc2070a3a16a410185e902ce079c33685390b2601dc2d485fd0bd6127c142c67d009d01de103851d0b52079c29c82030bd201dc14285ea80ef17a4011847108e61b9c1f5833d00ee19e4027835883cf080c31381e6827304e403043a5804611ca19bc3370a950ce60118734866f175c0b385c3066e0ce40fb439b836a085a1ccc02308e10e161ac8369065506ae1b4846e821b080c0f4825304aa0aa427d810d08ba085433686270355072611d81338406094c12a8133055106de0b681d0836704cc0a0829303c6094a088c1b7036601cc08881c88673080c2ce4337886207b40f5867109ed0c8621d81290d2d03a622d849101d2085a157c13302820182148c205011e027c31184f6851f04ec12b41c983920182145c2db06ae17b2142c3550bfa18ac2c987390ad9093e0f484550d521ca4127821884d310ec16c828a83c30c841c2406980d20782024c0490731013e024804e80030124000412b809204aa0f0c0490965067602484a682ab0124265414380920a42071c0490999008e0a1815501c6114c22884290022004c01183be828706740aa842902860efa0a3c49f028d0676071815f02ce0554229845108aa10a423083bf0046004415786ba82ab113c235842108a611441f880110012004c12e815481c7038c22984510d2610a436183c5028709a42ba405b80b60782071c0e307e20742071c45308a200440098009073502b619b83390869)))) (q (q (ReplayFast.packedGroup 6 0x14ba00dc01b00df14e400c800f0a5e01bc291808701aa020a043c1eb01cd01be29185270cee147a00dc0870036003c297852700de149429181070442047c22c845704e60384073411f8a4e006c043806f0a46003c2978525020e088408f8115026e16f416d806d01cd047e007852f012e033c00c808701560f1427182ef00d9041e00d8527010e01bc2f9852480df12740b8845b04da05aa00dc52b0036003c297806f00f606a2037c0e70a45006e293801b04421494037852280db07ac182401b801e14bc00d853108d20cf402e852a80370c9c036800f0a5e148c051850508ca006c38c40e7801e081c29740bf85b606c2033c2d90301007609280be801f0074007818d0a4a039c29b843f0dc201b40f2822d020e0d0c355400f8a72149c29a8523001e14141028066801f148c0c781b90a4a039c24e800f036e05b2007c0c3093a047c15781a3049a048c00780c481cf007407341b9831e015c291801d0a6e03fc077868b02d708ec22d849d055e12440b5869c831f007429b83270a4a0636293852300de14d20b8c23b093a063205dc033017202ec1dc416b8722058201ec03d0d19021e02b843b0a72020e0368530803b007429385230a3e115410681e90c6e080c020816b0ba2063c0438083047605c429c81e100da10ec298401d8a4a149c00e853900da14c421d844b0a6a0064194401d8a3e148c101801c836f080c28f40e180f603820d9c0cf020215420d8c42b0156001c07141ad8146192a0cac451032905ce217808709de097a068c1730781003e068800e817f02fc00741a78c4a003a0d1c1b3001d0446088800e80b7068c02d4007800e003a0cfc437001d0676226800e83330ab4007419783b6003a078c1a301e106561f7800e83270f5c007418d83460cca0c5c245001d0626175800e83071ce400741758606003a0b9c1cd001d05c60d18728800b068c002416d8532003a0b5c6f3001d058e35f800e82c30a4c007415d8306003a01fc03f001d056e0d6800e8287075400740458346011209cc1a307f904de1f6800e825f0654007412583b2003a090c1a302e504760d181708233068c0cf411587ea003a089c3f7001d043e1f9800e820b056c007410182c2003a07bc1dd001d03d618a83aa808f011c00740ef8326003a074c1b1001d030622386e280a70454060805305fd039e36f8536813b0274051852281a31274249838f07220a4c1478505016e14c2040c08101a10386087800e811b0ddc23f81750119034e07080d30a31038624f850e81a70e9419c80d281af059c24b40d386b20da424a40cf82da003a064c643001d02fe0b184a2810b02140f940b5861e129204ac1b7001d01ee0ae800e8023004c004801104b9011e011862080370aec220846508d210641a68143095212ec03d8235008e06e400d407b86fa041201bc0f50a7900b61a68462801b003417286d6804f0254291401d80ae00740fb8165093601ec25580f7089e1834159804103760f2413081e3010e05040c4843506e6009c160401d893601ec22780b5006e109c0fa80bf005a1c4c00e81e30dee062c0898490817f07b4255860d0566010414f83fa816b01040b38675086207b40e0825b078500de24d807b019e18d401b803103c501ee12a8259047e0aa2028c2d9061a0f42026c12f0271010e1ee8050807b0dd41d6403980ca15f200ac44b0651003e2b08559002a159c007803d0aca028c284867d03fd003e01c856b009a010c2b6803d0aca00542b3800f0ab20ae429080a30a1202dc07686aa808715642ae803d0aca0c6424e80c9007215ac021855b047603fc15c8197066610941e5404d807215ac021855b007a15942ae826f009a15b424e823b038d013601c86030ad500f601e80398ab200542b3855d0a7601040ce8565009a01942b686a7095500562ae8559002a15a429d8675014a0a4200ac015061e159418b85090a4204dc2b582f50071010e0078223058d005629d80150aba1564094843b040603840fb816b05c2101201cc569009e010a00ac0150ab1000e16280d70005003e2ac800f0aca00e401ec1370ad500ee0908233016900e60078565007a013401d855d093615b40328569009e008c2908371007211d41b08563076a01ec2ad81e5045a112c1078653031a126203dc55d03d219d429d4039801e00f4026855d0076126c2b680650aca013c29085690046159c236803905be01542ad80df049d01560f2822d0896084436482a68077003c01e804d0aca00ec1428520807700ec2b4404d8ad2010e2ae849f02020e6201ec509002b023c0b5855d040a07dc04f8290801f1584007856d002a0c6418780650acd005613c800f002a15b403284a50acd00562ae8015009a15aa00ac00f0c7e15b2007c559001e028c284400f801e00f42ad400f8aba003c24d856b093a156414a80150a42034c1a8812501dd00f62ae800f093615ac24e868703fd003e2ac855d034e15ac007823b0ab6111401e8559034e15ac2ae800f0476156c222823d06321c44064400f8ab2069c2b5800f0856116422b856304ce010c18c836305e5010e21e803d89a207fa007c559034e15ac0078439061e0c6c145849107ca0e4c133840d0e09003e2ac81a70ad615740fd80e9001e010c19e836700aa109416e8491007a00540e440558aba03a42ac81fb001e015420582af07ca) (q (ReplayFast.packedGroup 6 0x39e09280d880c3078403040e5827a14fa06cc01b04ad035e0518584819b17cc29f40cb864e15ba064c057038604240f9407d83c204fc102807c818f07840dd81e903ea10d410c81e303420b740724069861a032c0dc80cd0755013e0f081d7009e0abc12b806900c103160d083ac81831c2407e40bb84461622000c0010b0101f612c825503b6058203bc1f504ae01a60f1816080c70f7c1ee82648093037c01f800f036a056c10a401786b204fc07a400d846607d2000c5a3001a179c031800b093e000423881470d79000603e855100d2168c00685e700c6127c101813300ee163c10f81490466012428c82290082002c05d83ff08a20f7c239833d02aa000421d81e7002e13ca05dc07d0aa201a42d1800d0bce018c24f8203026601dc2c7821f029208cc1148041054a031c2eb8377032208bc06080d9025605da03ec00d0bce168c031849f0016065405d83fe80f3083c239407788aa1734078852c80c7018c2a880698b460104397406380f2018c2eb806900ee1462034c5a300921542031c06900c6168a03cc5a300c60d2c2eb8069812e05940ab8550801b01a400685190146175c1aa809f011e13cc2d182050c560322034c00d01361462006c5a3001a018e101855080c306ec02b81f4809f07a406b403d887e0884232402d80d21b4c062400d801a013c01681050c5a017c01e405b83ae085a016c02d0cda163a027c00d009e059439782850bad013e006872f003e19f4279804f012e175a006c00d0e5e189c2a8403b85fe0374030400d8b4600340f0843f0b56175c035809701560324279402d827a111436585a30aa206cc092872f02f60612006c5a3001a01e421f807d0452016c2c781b500c600ec1bc81b7005a0af202dc32700b501f602d807d0b4604342a8407980b6168c07b825304aa01e4193858f03d206ec27d80e7073503de0c385a280b700340d98165007b1a2c2eb400d8b4600f402d8229028609640c980f702c2163c11980fb088a07943408121054e030400681050e5d00360b285d70dc200320a1c5a3055e076411b858f0b46006c090c2230c7d016e129825502860aba01ec5a3024200f4099825304aa016c00d81c5044a119431f843d03e500f62d1803d030f075c03ec3270b1d00f611485a3030e06d40a086ab04b20cf403e803c830f10fc365858e82cb025c0fb80ab03d613ca0a4c1410dfd04862d1842703ee04842a8862702ae1cbc04b82250bae0d5434a81bf02ca1772090c42703ee007c21085a30266094c12a812100f20c9c0a4839b0b1d059611481d70d3e163a0abc16502ae13ca06bc1bb03ba035a0b9c1e30551058e06581f481df07c40f7854280df006402b81d1027204240e1802900de09f206bc0ef042d01662c285550087061c021817b0a36171c2f3801902ce035c0d181d10b4e15cc10185c103da16440b1813902e60f841ee843504ca015c02c85df045a08020c3c5c70aaa179c2c2838702f6090a021c5e70b8e15542c2801902ce035c1e181d10b4e080c0c28187024a0a0402181388487023c0d185728483189c342423f8642019a11ec2f104e901be06581bf00dd08ee02b81f2846b0f0c14185ba8467076c0ec80608237004413e832f04fd019e033811b04d10886112805e83730b6418681bf019606e413f403f807e003a058c3750162110a0ffc3070237046c0ff408b886a022c10c421d80620b3401f807e82d7083419d816b048e0682109c2cd00fd084605280930abd03e613b81290486167a075c0eb06e502be07580ae808b03ac02240e581d60392007c0f9001d083e1b5800e841b0d6c007403f807e003a04cc099001d0296052800e826b04d400740938126003a06fc0df001d03ce079800e81bb0374007420788f20eba0ffc479072d07ee23c841080df123403741f5892201ba0f9c48f00dd078e1c8806e83c312740374109821201ba0eec24100dd076e11f806e83b308f40374123824601ba0ebc23b00dd0756245806e839b121403741c9893601ba02bc05700dd071e22c806e8387115c03741bf887201ba0ddc45b00dd06e6187860081a301ec06841b7887e11fa0d8c45f06d903a608080e8800f07bc00341a380321b02088c1c30221002e1ac800a817f07a405f416982d20f1a08fc365023d0136026800e83430e2c037400b893e002a097c0ad025d032e1c7806e8137026c00740498412027c047862709e500060f2800101960122074c12501d104be097821c831f0edc0af8632831b0d84007418186be003a0aec15d024a0684074408d884a10bc225808c82e30d8c335416d812e02ac29440f5871203d20b5c38d0bfd05562c781790bb904ee0bd8150826f0c2c1d9843b04f9047e19e83850cf20d641b483bc81ff08240eb825081b707941c184d50962055406d83db042502a62aa80a900de08e408f40a98a0e155407f84390a9a02a433e800e8153153405486af0a9503fe2aa8541026e03fc29f844502761ac42a5413b8a8203fc29f868700bd03fe0f480ff08b604bc34583c90a9504de2aa862d023f003c054868b0a95044e1aa862a820f01942a640e7837e0182037c06f0b0d02ee0898146810f0c5c21d80ba81070d9c00740778cf2013a037c0770aad017e054800e803704ec007c535001e14bc041801b0a6e017c29383a5093601ba041c52b003614dc1f5800f051a) (ReplayFast.packedGroup 6 0x1ae01c806b00f60146028854480f70454090801900f6096c01c801908760b8400a814303e215ba042c01f0af501ae035805880e300b4024406b887e1ac400f8337003e15ec372858480c70064031405d8b0a10b42b740518876006409480710091009e0118050803f007c05180270ae1012e01d80670c91009e00f80270146021401380230096007c02e80a30071017600f831100ba01ac00f831105b2028c1e8856e80d7009c011804b00d6007c1738135007101ae00f801908760b6403580a1003e0064188843b068a027203bc17d024d01ae16d81b1028e028414e402b83c206ec0eb80768053006401586eb0051014601d80670349003e0a880ad02b6003a00fc051004e015c00f80850a8a008c00c806b005a0124076806701860b6c1718158810b015c2ba801f8032040c00f814902ae00b40718071028607b4070401f820604f404182db0286007c0a580ef0109025e0e4804680a3009c02880b50216103c0138051016a042c06a80d3012e082c33681048217008c025409781aa0064076806b012e165a06ac365027a042c18c812b00ce0a8a05ac023009615c2028c02702be043c05a8051009e008c032801909b617140f680d4821f009c0ae815f021e01940118019023a03542be411d8296007c08e40b5816a0584027806502d9058605a803882bf0574081854482bb009c0ae806500be00b400c806b0046150c2be843b01aa07c400a856e82bb009c081857501da006401a806701860d740358023012e081c23940978082025c12d410f821e06cc0aa853c821f0064087803480bb08fc02e414788be051a0acc06d04b5000611a800080df01bc0004157831e0002036c06d0001007600e8000821f043c000415583120002023c0470001054e0c1800081a303440004149834600020a2c1450001051e15b80008287086c000413d851a000209bc339000104d60fc80008047008c000410b8216000204ac095000104ce0fe80008257074c00041278586000200cc019000104861248000822b06f4000411184f60002081c1a9000104061b7800081db0ba400040e582d20002070c3310001035e0c58000819f1b5400040cd82060002063c58d0001030e139800080bb017400040bf877e0002058c623000102ae0e0800081231b1c00040838d86000203dc691000101d633a800080d7199c0004069899e0002033c3eb000101861e1800080bf0564000405182de0002027c15f000100f608a800080770fc4000403587820002016c1670001009e013802d01ae146a016c035005a009c051850e806b00b4013803b0146000402b8019006a0c9c286805f0c5a020a01ac00100ae006401a850d027a017a01dc02d004e00f40518001019e06a42894035800207a405f8435035a1a2422f80e0805b009c2858571005a013c01d853d0002078418e803502b201d201dc53d0c5a082401d404f80d600b2024c1d1000100b62ba8001035201ec03a4027804e00b42d3403580020064030402d8b0a02c42aa4027804e15c4016805f009e08940288541000200d400c866702ce01241e1827d04e2025c11e825b02a601a40e6813680a30d44234404f8002030c027820b030602ec2f98588809f000406780570032199c0cc8175031619240e382db05c601b412d40498002015c00c816703a20f0c0148271021204e2016c0270ae200f400080cf0352165a013c0010032009c0248057005a0784028804f044a019c066808383ae031a033c001006a00640b38061878609c4037404f83c201cc02780e480a300040f08057003214f4333813d0ade06ec0eb80ef01e207d421a857d06ea0b44359402d81860144048862d00590146000853d0aea09ac3168198809308e402483a300c2025c028854d016e1aac076863e80a3000401a8019061a0b64028843b02e214fc05581e909be03542db867e80c3040431f40498002006429e86ab0cce0cf431f813d0ade03b407780b7009215f2016c0010306188c34386fc804f009c016403783ae0182016c00100ae0064173802d064e0444333805f0ade06ec0eb80ef043210d410b80df01c6066c0ac83f8805b000402f853d0aea09ac0cc4027887e019c013832700be00040418037003214f42b7866701de012413e857d016e0804118802c8093000400c830d0d06035201bc001006a0c6401b40278036020c013805f000214f42be819d02f2069c024856e804f0484028805f004e14f40cb856e82430004085828d006a069a033c06500be15f403385748223049c29e40678002019c0c0805c805f14f42be80870ae90086189812908761c3c217843308560b84017802104c1043611481b50d1a0b3411340db859e0eb2059c1790456184c15386530166036a080c1010406017c336862704461bf2082c1050b1102760ff830080d710fc035809c820b05e4028859e81d30bf413b8200805f0c4c09480b9050e0a24170802f04bd021e1558021010d018e132806308fa073c0fd40b184060902054c129045a0a9c309808d0161024610180a880eb0244050854280e704040928203033e09640eb8233022201cc03a80e907c60572012c057004a04241e740ff88e60634349403b826a0c9c2b781bb03ae03fc12881df0076026407740fb8126029414f40f78d16169a07ac1230475036615481e303e901860f0806102e60362078c1bf02c5))) (q (ReplayFast.packedGroup 5 0x342ce820b00220d54315801f0b3a0d540a980bb08d10046009801d0002003c006820b01620842006c00d003e198c19b400d8a8a05240068327095a00bc29f400d8036078402b8019002207ac06880ad038e0684106803f0019004604a803d003206cc03080d70292015c014825b0022071c171400f803e004c00e80010042167400c802d00c2098c007835505d9003e0108071003200b403082b100ae003c09c8109061603ea007c051009a01c400c802d00c20ac402b80d70c92071c10682e3001e029414e400f80e200b400c81eb02f6003a010c071003200b403082b103c2080c039806f014e008409c40018056155401580010b5601aa000c02b003a004c0008035009e084201ac013003a00ac000809b0db5000603580010126031a000c037003e006c00c803500c20ac409c842d0d5614fc19e81e90cda0f4c33086a9019a0b34086824b01e60524000807e806f00640d980d7006a0184158809b087e17c436785070a7e0c943558353016500ae00e8043003a00ac00f802d003201842d580650b3900ae00e802d003201840098065005a007c00c80cd003e16742a4850f042200e405c859e803b00740098585006e15c40f08057003e15ec1aa85fd0ade06ec0eb862b01ea0abc0154037803a161400f85ab0af5008611980c8803b14f42ba857100260074028804d00b200dc06581e1024a039c10e8232803b15c400980210ade016c02e801c80b7007c2bd850b0072014e054857c8043008400980850b0a018c2be801b0d560cf401c850b04120c7c01980c101fa0264040810d0cae037407780530a8616bc0d7830a807302dc35a80e907020222010c08500b2004c00d802101ca03bc104831f0066021c07e808100a6150c02f8068804310fc00c8115017e098c0108616805f015c00f80190376075c02d808b029a0402009c03900ae004c017806d0a8201c4033803b004600642a486490b2e143c171801f0b3a052407c855f02f60442036c01f002603dc2ce402f8ae2004e01c8057003e0064017807500460724020833708e604dc373801301d60b8c197832d00da07d414e81db0292027c05e832302360c1c33d85c48027004c2a2407580ea01ac345855480eb01040174065840601d405881ed0156096a009c12b004604dc239818d0022004c014402f8072019400f857b0392008c373807706960a14285801f0af619e40174077804604dc07f4065803e15ec345858480a3015c09180768073014401c854100e201942cf80630b2d014601c8041020e010402880630a890146020805080d7007c2a54041840601d4020802d03da02ac12d80ec807300e403580630ae9) (q (ReplayFast.packedGroup 4 0x152406980050b1200540bc843b0b3d0016038804b005a055400f8019000a03340a4812d000d002e24f80410016004409b86ce800715c400980010006003c00685448023008c01d81aa801f004c0008003001a0b5402b812b001e004411981d902820b3400b817f057e053c024802706b2031200bc01105aa015c0118019004a0f3c14d81d50261003e16a802303ae173409b80f1023d0036006809705aa015c011801f0032014437382af001e00440ed82330552005c067806705360d64239401782660114018821280230b5402b802303ea03240d0829a801f0b5401181d701b2095a001c0030ae1001e00c81330256008c10780910b9a11d4324800501be0eec14e821900be045c243816b084a0c2a001c53d00260004006849f000e007c01180190dce004409f80030412006c067800d0ade087c007822d093e008c041801704fa023402a401b803e0064099831f006602040574011802600042ba80d3002215bc0bc80528023127c29685cd001f0d64041400d893e008c03c40078ae2127c023400180b2007c00e801300020034007859d00220d543158013003a0004006800f0022007c2ce80570032001c2fe8588800f06ec0f48435013e023c12f812f000d004600e809b0019003e00f807d066e044c04d400d801e007c00e80130002) (ReplayFast.packedGroup 2 0x130002000c005854100260004001800b004600640aa802d00e203b401d8067000a015c16a8051000e0464006800f04b605240048359034207d42fa81cb01b5003e01182e302890036016801903d604ea003c1e90b9a0d64013400580260004001800b0032)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2354729 : (runProg 5 (evenMask 217) (s2354729,get4 s2354729 0) p2354729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h27 h28 h32 h33 h44 h52 h54 h56 h58 h60 h64 h74 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2354729 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2806,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u74 (R u65 Z415 65) 74),Z1848,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u7 Z716 7),Z2217,Z3936,(R u7 Z716 7)⟩,⟨(R Z969 u91 91),Z2401,(R (R Z4028 u26 26) u50 50),(R Z969 u91 91)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1509,(R u121 Z2935 121),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u74 Z481 74),(R u101 Z1901 101),(R (R Z3315 u120 120) u124 124),(R u74 Z481 74)⟩,⟨Z765,(R Z2272 u124 124),Z3961,Z765⟩,⟨(R Z1075 u69 69),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4072 u32 32),(R Z1075 u69 69)⟩⟩,⟨⟨Z293,Z1594,(R u57 Z3110 57),Z293⟩,⟨(R Z545 u91 91),(R u101 (R u71 Z1997 71) 101),Z3635,(R Z545 u91 91)⟩,⟨Z804,Z2332,(R (R Z3984 u20 20) u32 32),Z804⟩,⟨(R u71 Z1161 71),(R (R Z2589 u116 116) u122 122),(R Z4104 u36 36),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 (R u65 Z1704 65) 101),Z3158,(R u71 (R Z333 u69 69) 71)⟩,⟨Z644,(R u121 Z2106 121),Z3896,Z644⟩,⟨Z901,Z2365,(R Z4005 u36 36),Z901⟩,⟨(R Z1231 u120 120),(R u101 Z2734 101),(R Z4147 u50 50),(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1437,Z2843,(R u65 Z23 65)⟩,⟨(R u65 Z424 65),(R Z1868 u116 116),Z3254,(R u65 Z424 65)⟩,⟨(R u7 Z725 7),Z2221,Z3941,(R u7 Z725 7)⟩,⟨(R Z1021 u116 116),Z2409,(R Z4050 u32 32),(R Z1021 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1553,(R u121 Z2939 121),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u74 Z485 74),(R u37 Z1907 37),Z3380,(R u74 Z485 74)⟩,⟨Z776,(R u37 Z2290 37),Z3967,Z776⟩,⟨(R (R Z1100 u54 54) u150 150),Z2483,(R Z4078 u32 32),(R (R Z1100 u54 54) u150 150)⟩⟩,⟨⟨(R u7 Z306 7),(R Z1605 u91 91),(R u57 Z3117 57),(R u7 Z306 7)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u56 Z2031 56),Z3661,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u65 Z843 65),Z2341,(R Z3989 u20 20),(R u65 Z843 65)⟩,⟨(R u71 Z1169 71),Z2633,Z4115,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1750,(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190),(R u7 Z339 7)⟩,⟨(R Z651 u69 69),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R Z3904 u26 26),(R Z651 u69 69)⟩,⟨Z906,Z2369,(R Z4011 u50 50),Z906⟩,⟨(R u121 Z1268 121),Z2748,(R Z4157 u50 50),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1470 u157 157),(R Z2856 u120 120),(R u65 Z32 65)⟩,⟨(R u74 Z470 74),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3260,(R u74 Z470 74)⟩,⟨(R u71 Z739 71),Z2253,Z3947,(R u71 Z739 71)⟩,⟨Z1028,Z2418,Z4063,Z1028⟩⟩,⟨⟨Z186,(R u27 Z1571 27),(R u121 Z2943 121),Z186⟩,⟨Z493,(R u101 Z1937 101),Z3443,Z493⟩,⟨Z790,(R u101 Z2310 101),Z3972,Z790⟩,⟨(R Z1123 u94 94),Z2487,Z4086,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z319 71),(R Z1653 u94 94),(R u121 Z3136 121),(R u71 Z319 71)⟩,⟨Z597,Z2064,Z3670,Z597⟩,⟨Z859,Z2345,(R (R Z3993 u20 20) u50 50),Z859⟩,⟨(R u71 Z1175 71),(R Z2643 u116 116),(R Z4123 u51 51),(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z344 7),Z1755,(R (R Z3206 u94 94) u122 122),(R u7 Z344 7)⟩,⟨(R (R Z678 u10 10) u142 142),(R u74 Z2161 74),(R Z3916 u36 36),(R (R Z678 u10 10) u142 142)⟩,⟨Z911,Z2375,(R (R Z4019 u26 26) u32 32),Z911⟩,⟨(R u121 Z1280 121),Z2796,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1496 u94 94),(R u57 Z2924 57),(R u1 Z39 1)⟩,⟨(R u74 Z477 74),(R u101 Z1895 101),Z3293,(R u74 Z477 74)⟩,⟨(R u71 Z746 71),Z2260,(R Z3954 u50 50),(R u71 Z746 71)⟩,⟨Z1062,Z2435,(R Z4068 u32 32),Z1062⟩⟩,⟨⟨Z261,Z1582,(R u121 Z3037 121),Z261⟩,⟨(R u27 Z512 27),(R u37 (R u7 Z1971 7) 37),Z3599,(R u27 Z512 27)⟩,⟨Z799,(R u101 Z2322 101),Z3979,Z799⟩,⟨(R u7 Z1137 7),(R u121 Z2525 121),(R Z4094 u51 51),(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z328 71),(R Z1658 u94 94),(R u121 Z3143 121),(R u71 Z328 71)⟩,⟨Z609,(R u121 Z2093 121),Z3757,Z609⟩,⟨Z894,Z2358,(R Z3999 u26 26),Z894⟩,⟨Z1219,(R u37 Z2712 37),Z4138,Z1219⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51),Z3211,(R u71 Z368 71)⟩,⟨(R Z702 u94 94),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3924,(R Z702 u94 94)⟩,⟨Z944,Z2385,(R Z4024 u26 26),Z944⟩,⟨(R u27 Z1353 27),(R Z2801 u120 120),(R u27 Z1353 27),(R u27 Z1353 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1431,(R u56 Z2808 56),(R u65 Z19 65)⟩,⟨(R u74 (R u65 Z418 65) 74),Z1859,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u7 Z720 7),Z2218,Z3938,(R u7 Z720 7)⟩,⟨Z1017,Z2404,(R (R Z4029 u26 26) u51 51),Z1017⟩⟩,⟨⟨(R u65 Z71 65),Z1510,(R u121 Z2936 121),(R u65 Z71 65)⟩,⟨(R u74 Z482 74),(R u101 (R Z1904 u69 69) 101),Z3318,(R u74 Z482 74)⟩,⟨Z769,(R Z2275 u124 124),(R Z3962 u26 26),Z769⟩,⟨Z1076,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4073 u32 32) u50 50),Z1076⟩⟩,⟨⟨(R Z294 u69 69),Z1595,(R u57 Z3111 57),(R Z294 u69 69)⟩,⟨Z546,(R u101 (R u71 Z1999 71) 101),Z3644,Z546⟩,⟨Z805,Z2335,(R Z3986 u20 20),Z805⟩,⟨(R u71 Z1163 71),(R (R Z2591 u116 116) u122 122),(R Z4105 u36 36),(R u71 Z1163 71)⟩⟩,⟨⟨Z334,Z1712,(R (R (R (R Z3179 u54 54) u58 58) u64 64) u190 190),Z334⟩,⟨(R Z646 u69 69),(R u121 Z2109 121),Z3898,(R Z646 u69 69)⟩,⟨Z903,Z2366,Z4007,Z903⟩,⟨Z1235,(R u101 Z2736 101),Z4152,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1445 u91 91) u124 124),Z2847,(R u65 Z25 65)⟩,⟨(R u65 Z431 65),(R u37 Z1873 37),Z3257,(R u65 Z431 65)⟩,⟨(R Z728 u143 143),Z2222,(R Z3942 u26 26),(R Z728 u143 143)⟩,⟨(R Z1022 u116 116),Z2411,Z4052,(R Z1022 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u27 Z1565 27),(R u121 Z2940 121),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u74 Z486 74),(R u37 Z1910 37),Z3382,(R u74 Z486 74)⟩,⟨(R Z779 u32 32),(R Z2299 u173 173),(R Z3968 u36 36),(R Z779 u32 32)⟩,⟨Z1103,Z2484,(R Z4080 u36 36),Z1103⟩⟩,⟨⟨(R u7 Z315 7),Z1637,(R u57 Z3118 57),(R u7 Z315 7)⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z2048,Z3663,(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u65 Z845 65),Z2342,(R Z3990 u20 20),(R u65 Z845 65)⟩,⟨(R u71 Z1171 71),Z2640,Z4117,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1752,Z3192,(R u7 Z341 7)⟩,⟨Z652,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3908,Z652⟩,⟨Z907,Z2371,Z4015,Z907⟩,⟨(R u121 Z1270 121),Z2784,Z4167,(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1473 u157 157),(R u56 (R u52 Z2865 52) 56),(R u65 Z33 65)⟩,⟨(R u74 Z472 74),(R u101 Z1889 101),Z3261,(R u74 Z472 74)⟩,⟨(R u71 Z740 71),Z2254,(R Z3948 u36 36),(R u71 Z740 71)⟩,⟨Z1051,Z2420,Z4064,Z1051⟩⟩,⟨⟨Z187,(R u27 Z1572 27),(R u121 Z2944 121),Z187⟩,⟨(R u27 Z496 27),(R u101 Z1939 101),Z3469,(R u27 Z496 27)⟩,⟨Z794,(R u101 Z2311 101),Z3973,Z794⟩,⟨(R Z1124 u94 94),(R u121 Z2516 121),Z4088,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1654 u94 94),(R u121 Z3137 121),(R u71 Z320 71)⟩,⟨Z599,(R u57 Z2067 57),Z3750,Z599⟩,⟨Z864,Z2346,(R (R Z3994 u20 20) u51 51),Z864⟩,⟨Z1209,(R Z2644 u116 116),Z4129,Z1209⟩⟩,⟨⟨(R u71 Z362 71),Z1758,(R (R Z3207 u94 94) u122 122),(R u71 Z362 71)⟩,⟨(R u74 Z683 74),(R Z2164 u122 122),Z3919,(R u74 Z683 74)⟩,⟨Z913,Z2377,(R Z4021 u26 26),Z913⟩,⟨(R Z1282 u91 91),Z2797,(R Z1282 u91 91),(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1497 u94 94),(R u57 Z2925 57),(R u1 Z41 1)⟩,⟨(R u74 Z478 74),(R u101 Z1896 101),Z3294,(R u74 Z478 74)⟩,⟨(R u71 Z749 71),Z2262,Z3958,(R u71 Z749 71)⟩,⟨Z1067,Z2439,(R Z4069 u32 32),Z1067⟩⟩,⟨⟨Z264,Z1583,(R u121 Z3039 121),Z264⟩,⟨Z523,(R u37 (R u7 Z1973 7) 37),Z3612,Z523⟩,⟨Z800,Z2325,(R Z3980 u20 20),Z800⟩,⟨(R u7 Z1143 7),(R u121 Z2529 121),Z4100,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z330 71),(R u101 (R u65 Z1692 65) 101),(R u121 Z3144 121),(R u71 Z330 71)⟩,⟨(R Z621 u5 5),(R u121 Z2096 121),Z3854,(R Z621 u5 5)⟩,⟨Z895,Z2359,Z4001,Z895⟩,⟨Z1220,(R u37 Z2716 37),Z4139,Z1220⟩⟩,⟨⟨(R u71 Z369 71),Z1799,Z3226,(R u71 Z369 71)⟩,⟨Z705,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3926,Z705⟩,⟨Z947,Z2388,(R Z4025 u26 26),Z947⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2802 u120 120),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1432,(R u56 Z2815 56),(R u65 Z21 65)⟩,⟨(R u74 (R u65 Z421 65) 74),(R Z1865 u116 116),Z3239,(R u74 (R u65 Z421 65) 74)⟩,⟨(R u7 Z722 7),Z2219,Z3939,(R u7 Z722 7)⟩,⟨(R Z1018 u116 116),Z2406,(R Z4032 u26 26),(R Z1018 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1520,(R u121 Z2937 121),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u74 Z483 74),Z1905,Z3319,(R u74 Z483 74)⟩,⟨Z771,Z2276,Z3964,Z771⟩,⟨(R (R Z1098 u54 54) u150 150),Z2469,(R (R Z4074 u32 32) u51 51),(R (R Z1098 u54 54) u150 150)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1600 u91 91),(R u57 Z3112 57),(R Z298 u69 69)⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R u101 (R u71 Z2000 71) 101),Z3645,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u1 Z814 1),Z2336,(R (R Z3987 u20 20) u36 36),(R u1 Z814 1)⟩,⟨(R u71 Z1165 71),(R Z2592 u122 122),(R Z4106 u36 36),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R (R (R Z3180 u54 54) u58 58) u64 64) u190 190),(R u7 Z336 7)⟩,⟨(R Z647 u69 69),Z2112,(R Z3900 u20 20),(R Z647 u69 69)⟩,⟨Z904,Z2367,Z4008,Z904⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u101 Z2738 101),(R (R Z4153 u50 50) u51 51),(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1447,Z2850,(R u65 Z26 65)⟩,⟨(R u74 Z467 74),(R u37 Z1879 37),Z3258,(R u74 Z467 74)⟩,⟨(R u71 Z733 71),Z2250,Z3944,(R u71 Z733 71)⟩,⟨Z1023,Z2412,Z4055,Z1023⟩⟩,⟨⟨Z179,(R u27 Z1566 27),(R u121 Z2941 121),Z179⟩,⟨(R u74 Z488 74),(R u101 Z1935 101),Z3384,(R u74 Z488 74)⟩,⟨(R Z782 u32 32),(R u101 Z2304 101),Z3970,(R Z782 u32 32)⟩,⟨Z1112,Z2485,Z4083,Z1112⟩⟩,⟨⟨(R u7 Z316 7),Z1638,(R u57 Z3124 57),(R u7 Z316 7)⟩,⟨(R u74 Z573 74),Z2055,Z3665,(R u74 Z573 74)⟩,⟨(R u65 Z849 65),Z2343,(R Z3991 u20 20),(R u65 Z849 65)⟩,⟨(R u71 Z1172 71),(R Z2641 u116 116),Z4119,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1753,Z3198,(R u7 Z342 7)⟩,⟨Z668,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R Z3910 u32 32),Z668⟩,⟨Z908,Z2372,Z4016,Z908⟩,⟨(R u121 Z1271 121),Z2786,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1494 u94 94),(R u56 (R u52 Z2866 52) 56),(R (R u65 Z34 65) u69 69)⟩,⟨(R u74 Z473 74),(R u101 Z1890 101),Z3262,(R u74 Z473 74)⟩,⟨(R u71 Z742 71),Z2256,Z3950,(R u71 Z742 71)⟩,⟨Z1054,Z2430,(R Z4066 u32 32),Z1054⟩⟩,⟨⟨Z188,(R Z1577 u32 32),(R (R u121 Z2945 121) u122 122),Z188⟩,⟨(R u27 Z499 27),Z1957,Z3471,(R u27 Z499 27)⟩,⟨Z796,(R u101 Z2317 101),(R Z3974 u50 50),Z796⟩,⟨(R Z1127 u94 94),(R u121 Z2519 121),Z4090,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1655 u94 94),(R u121 Z3138 121),(R u71 Z321 71)⟩,⟨Z602,(R u57 Z2070 57),Z3752,Z602⟩,⟨Z891,Z2348,(R Z3997 u20 20),Z891⟩,⟨Z1210,(R Z2645 u116 116),Z4131,Z1210⟩⟩,⟨⟨(R u71 Z365 71),Z1760,(R (R Z3209 u94 94) u122 122),(R u71 Z365 71)⟩,⟨(R u74 Z685 74),Z2170,Z3920,(R u74 Z685 74)⟩,⟨Z917,Z2382,(R (R Z4022 u26 26) u36 36),Z917⟩,⟨(R u74 Z1322 74),Z2798,(R u74 Z1322 74),(R u74 Z1322 74)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z1498 u94 94),(R u57 Z2928 57),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u74 Z479 74),(R u101 Z1898 101),Z3300,(R u74 Z479 74)⟩,⟨Z754,Z2264,Z3959,Z754⟩,⟨(R Z1072 u69 69),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4070 u32 32),(R Z1072 u69 69)⟩⟩,⟨⟨(R Z269 u5 5),Z1588,Z3105,(R Z269 u5 5)⟩,⟨(R Z540 u91 91),(R u37 (R u7 Z1974 7) 37),Z3613,(R Z540 u91 91)⟩,⟨Z801,Z2329,(R (R Z3981 u20 20) u26 26),Z801⟩,⟨(R u7 Z1146 7),(R u121 Z2532 121),Z4102,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z331 71),(R u101 (R u65 Z1698 65) 101),(R u121 Z3149 121),(R u71 Z331 71)⟩,⟨Z628,(R u121 Z2100 121),Z3866,Z628⟩,⟨Z897,Z2361,(R Z4002 u32 32),Z897⟩,⟨Z1222,(R u101 Z2729 101),(R Z4141 u50 50),Z1222⟩⟩,⟨⟨(R u71 Z370 71),Z1813,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u71 Z370 71)⟩,⟨(R u7 Z713 7),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3928 u50 50),(R u7 Z713 7)⟩,⟨Z950,Z2389,(R Z4026 u26 26),Z950⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z2803 u120 120),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1434,Z2821,(R u65 Z22 65)⟩,⟨(R u74 (R u65 Z422 65) 74),Z1866,Z3246,(R u74 (R u65 Z422 65) 74)⟩,⟨(R u7 Z723 7),Z2220,(R Z3940 u20 20),(R u7 Z723 7)⟩,⟨(R Z1020 u116 116),Z2408,(R Z4033 u26 26),(R Z1020 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1521 u26 26) u32 32),(R u121 Z2938 121),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u74 Z484 74),(R u37 Z1906 37),Z3324,(R u74 Z484 74)⟩,⟨Z773,(R u37 Z2278 37),(R Z3965 u32 32),Z773⟩,⟨(R (R Z1099 u54 54) u150 150),Z2482,(R Z4077 u32 32),(R (R Z1099 u54 54) u150 150)⟩⟩,⟨⟨(R u7 Z305 7),(R Z1604 u91 91),(R u57 Z3116 57),(R u7 Z305 7)⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R u56 Z2025 56),Z3651,(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u65 Z840 65),Z2340,(R Z3988 u20 20),(R u65 Z840 65)⟩,⟨(R u71 Z1167 71),(R (R Z2593 u116 116) u122 122),(R Z4112 u36 36),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z338 7),Z1749,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u7 Z338 7)⟩,⟨(R Z650 u69 69),Z2117,Z3902,(R Z650 u69 69)⟩,⟨Z905,Z2368,Z4009,Z905⟩,⟨(R u57 Z1253 57),(R u101 Z2742 101),(R Z4156 u50 50),(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1469 u157 157),(R Z2855 u120 120),(R u65 Z31 65)⟩,⟨(R u74 Z469 74),(R u37 Z1880 37),Z3259,(R u74 Z469 74)⟩,⟨(R u71 Z736 71),Z2251,(R Z3945 u32 32),(R u71 Z736 71)⟩,⟨Z1025,Z2414,(R Z4059 u50 50),Z1025⟩⟩,⟨⟨Z183,Z1568,(R u121 Z2942 121),Z183⟩,⟨(R u74 Z491 74),(R u101 Z1936 101),Z3385,(R u74 Z491 74)⟩,⟨Z788,(R u101 Z2307 101),Z3971,Z788⟩,⟨Z1121,Z2486,Z4084,Z1121⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1639,(R u121 Z3132 121),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u74 Z583 74),(R Z2060 u120 120),Z3666,(R u74 Z583 74)⟩,⟨(R u65 Z851 65),Z2344,(R Z3992 u20 20),(R u65 Z851 65)⟩,⟨(R u71 Z1174 71),(R Z2642 u116 116),(R Z4120 u50 50),(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z343 7),Z1754,(R Z3205 u122 122),(R u7 Z343 7)⟩,⟨(R (R Z675 u10 10) u142 142),(R u74 Z2152 74),Z3914,(R (R Z675 u10 10) u142 142)⟩,⟨Z910,Z2374,(R Z4018 u26 26),Z910⟩,⟨(R u121 Z1279 121),Z2788,(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨Z35,(R Z1495 u94 94),(R (R (R u56 (R Z2883 u54 54) 56) u64 64) u184 184),Z35⟩,⟨(R u74 Z476 74),(R u101 Z1892 101),Z3263,(R u74 Z476 74)⟩,⟨(R u71 Z745 71),Z2258,Z3951,(R u71 Z745 71)⟩,⟨Z1060,Z2432,(R (R Z4067 u32 32) u36 36),Z1060⟩⟩,⟨⟨Z189,Z1581,(R u121 Z3036 121),Z189⟩,⟨(R u27 Z503 27),(R u37 (R u7 Z1962 7) 37),Z3506,(R u27 Z503 27)⟩,⟨Z798,(R u101 Z2320 101),Z3978,Z798⟩,⟨(R Z1128 u94 94),(R u121 Z2523 121),(R Z4092 u50 50),(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 Z327 71),(R Z1656 u94 94),(R u121 Z3142 121),(R u71 Z327 71)⟩,⟨Z605,(R u57 Z2076 57),Z3754,Z605⟩,⟨Z892,Z2356,(R Z3998 u20 20),Z892⟩,⟨Z1213,Z2646,(R Z4134 u50 50),Z1213⟩⟩,⟨⟨(R u71 Z367 71),Z1765,(R (R Z3210 u94 94) u122 122),(R u71 Z367 71)⟩,⟨(R u74 Z691 74),Z2185,Z3922,(R u74 Z691 74)⟩,⟨(R (R (R Z940 u3 3) u20 20) u51 51),Z2383,(R Z4023 u26 26),(R (R (R Z940 u3 3) u20 20) u51 51)⟩,⟨(R (R Z1336 u94 94) u122 122),Z2799,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z1508,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u74 Z480 74),(R u101 Z1899 101),Z3306,(R u74 Z480 74)⟩,⟨Z758,Z2267,(R Z3960 u20 20),Z758⟩,⟨(R Z1073 u69 69),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4071 u32 32),(R Z1073 u69 69)⟩⟩,⟨⟨Z287,Z1589,(R u57 Z3106 57),Z287⟩,⟨(R Z543 u91 91),(R u101 (R u71 Z1988 71) 101),Z3632,(R Z543 u91 91)⟩,⟨Z803,Z2330,(R Z3983 u20 20),Z803⟩,⟨(R u71 Z1158 71),(R (R Z2588 u116 116) u122 122),(R Z4103 u36 36),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z332 71),(R u101 (R u65 Z1703 65) 101),(R u121 Z3150 121),(R u71 Z332 71)⟩,⟨Z635,(R u121 Z2102 121),Z3868,Z635⟩,⟨Z899,Z2362,Z4004,Z899⟩,⟨Z1225,(R u101 Z2732 101),Z4145,Z1225⟩⟩,⟨⟨Z386,Z1814,(R (R (R Z3233 u59 59) u64 64) u191 191),Z386⟩,⟨(R u7 Z714 7),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3930 u51 51),(R u7 Z714 7)⟩,⟨(R Z964 u91 91),Z2392,(R Z4027 u26 26),(R Z964 u91 91)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2805 u120 120),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2354729 ok2354729)
