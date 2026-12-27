import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105563317338136) (lf 155653) (lf 155653)) (lf 2886000675) (lf 96114251522628260181950494) (lf 7047274537)) (node (node (lf 112711552868493) (lf 117659824472116) (lf 112711552868493) (lf 112711552868493)) (lf 100617059377319) (lf 647245) (lf 17248919785)) (node (node (lf 99516339626131) (lf 17046683727) (lf 99516339626131) (lf 99516339626131)) (lf 1062946280693907620) (lf 414379549934518292) (lf 17248821441)) (node (lf 120409073901723) (lf 12416622741) (lf 122610245099679) (lf 3309887))) (node (node (node (lf 2483101701) (lf 12886179904) (lf 2483101701) (lf 2483101701)) (lf 55528894275619) (lf 1613893) (lf 1049465172316979368)) (node (node (lf 1433735) (lf 139650191573046) (lf 1433735) (lf 1433735)) (lf 57727649128457) (lf 5436448837) (lf 1007667)) (node (node (lf 10256777031044749778962) (lf 139653412798566) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 16040468655) (lf 5973401685) (lf 3162383)) (node (lf 990879889489084564) (lf 101167352037526) (lf 141302345441441) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 13087604776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517145063587) (lf 918844288368394372) (lf 7315693645)) (node (node (lf 14026940557) (lf 12885590080) (lf 14026940557) (lf 14026940557)) (lf 58827831877675) (lf 663631) (lf 7986667575)) (node (lf 13745439023113) (lf 106114751783085) (lf 1794139) (lf 3277083)) (node (lf 14966595743) (lf 864792845361676440) (lf 59930162520101) (lf 3211631))) (node (node (node (lf 110510650499205) (lf 11543371820) (lf 110510650499205) (lf 110510650499205)) (lf 8412526040113556504708) (lf 3246987285079943315464) (lf 13503584176538449985582)) (node (node (lf 10403094675) (lf 13422461000) (lf 10403094675) (lf 10403094675)) (lf 59926672416811) (lf 15101206673) (lf 69827243532351)) (node (lf 119309428007049) (lf 3691421747) (lf 123160135155916) (lf 3326247)) (node (lf 88521223381137) (lf 69823350956091) (lf 4353900032388126785574) (lf 1597575)))) (node (node (node (node (lf 1106053) (lf 13892780056) (lf 1106053) (lf 1106053)) (lf 6644129827) (lf 4362584096) (lf 57731139051561)) (node (node (lf 918828892453707908) (lf 139650057355316) (lf 918828892453707908) (lf 918828892453707908)) (lf 127005338427555) (lf 1486246157188972620) (lf 1153052362330144976)) (node (node (lf 99516339626117) (lf 15301640276) (lf 99516339626117) (lf 99516339626117)) (lf 1062946280693858444) (lf 4353854988144777773126) (lf 3195139)) (node (lf 88521223397525) (lf 34638307680279) (lf 9371954918371161129118) (lf 3293509))) (node (node (node (lf 4630683653) (lf 1695900) (lf 4630683653) (lf 4630683653)) (lf 29139809902597) (lf 46734143692805) (lf 7315742763)) (node (node (lf 927837191354318982) (lf 12482895930) (lf 927837191354318982) (lf 927837191354318982)) (lf 468400752277372936) (lf 7315628109) (lf 549504032302579762)) (node (lf 118207768879251) (lf 1071953480082866342) (lf 5973401625) (lf 3293455)) (node (lf 1302559) (lf 101717107974297) (lf 9445746397716005126304) (lf 3277149))) (node (node (node (lf 1630343) (lf 11274977320) (lf 1630343) (lf 1630343)) (lf 125906229436579) (lf 56630687899719) (lf 15906726117)) (node (node (lf 14027202705) (lf 126456722931776) (lf 14027202705) (lf 14027202705)) (lf 10994736881380318609451) (lf 1712335) (lf 1007675)) (node (lf 48930482233365) (lf 12953460911) (lf 6376087579) (lf 3244321)) (node (lf 999887088878043286) (lf 549473243359428634) (lf 486445941139456036) (lf 3342703))) (node (node (node (lf 92919001391241) (lf 15033794604) (lf 92919001391241) (lf 92919001391241)) (lf 56627600613411) (lf 3837319128084159954952) (lf 17114718439)) (node (node (lf 29138736029715) (lf 126457259802696) (lf 29138736029715) (lf 29138736029715)) (lf 486415151055323172) (lf 5704933395) (lf 572024230804963390)) (node (lf 7969822186296669536392) (lf 3959873587) (lf 1826911) (lf 3326251)) (node (lf 123705863938193) (lf 69823350956079) (lf 131407143297191) (lf 1106004)))) (node (node (node (node (lf 1204359) (lf 125354526933016) (lf 1204359) (lf 1204359)) (lf 11476983971) (lf 106115221553312) (lf 128108608659625)) (node (node (lf 647199) (lf 109963377180726) (lf 647199) (lf 647199)) (lf 8486285992611741450374) (lf 1925325) (lf 1153052362061512880)) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 4228259887) (lf 122609976533143) (lf 3285391)) (node (lf 121506572230805) (lf 531458844581576742) (lf 123710025212113) (lf 3260743))) (node (node (node (lf 11074084997) (lf 15302099044) (lf 11074084997) (lf 11074084997)) (lf 55528894341157) (lf 11953868503918762827780) (lf 4501501009324950700074)) (node (node (lf 3288473609) (lf 15033909306) (lf 3288473609) (lf 3288473609)) (lf 6789194545579406164104) (lf 15906513101) (lf 974951)) (node (lf 100615985488019) (lf 35737416622121) (lf 5973286937) (lf 3227925)) (node (lf 6375612447) (lf 106115288703145) (lf 7181475939) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 126455112319016) (lf 22541666230281) (lf 22541666230281)) (lf 99517145063557) (lf 127008023060679) (lf 15906676909)) (node (node (lf 1812111379) (lf 1597524) (lf 1812111379) (lf 1812111379)) (lf 129204361732267) (lf 1712209) (lf 8255283293)) (node (lf 396334361072533512) (lf 106114751766673) (lf 14967070875) (lf 3227941)) (node (lf 1297054836638023696) (lf 1532074) (lf 130307497435301) (lf 10201653272))) (node (node (node (lf 6198790635083801870468) (lf 100067638165556) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 56628540137507) (lf 128107668906181) (lf 140203773485231)) (node (node (lf 46730922074117) (lf 14362001487) (lf 46730922074117) (lf 46730922074117)) (lf 97318390292645) (lf 51132995625029) (lf 17181958382)) (node (lf 50031738707987) (lf 3959840787) (lf 12913288357382577569822) (lf 3260721)) (node (lf 123708011454617) (lf 69823216705591) (lf 127558852591782) (lf 15436144742)))) (node (node (node (node (lf 1597603) (lf 11544002604) (lf 1597603) (lf 1597603)) (lf 29139809902627) (lf 1153027619828400288) (lf 15638241481)) (node (node (lf 1302673) (lf 117659958689846) (lf 1302673) (lf 1302673)) (lf 22542605918217) (lf 1925315) (lf 974931)) (node (node (lf 47832447000599) (lf 15436873830) (lf 47832447000599) (lf 47832447000599)) (lf 4228243495) (lf 118761685827734) (lf 3178761)) (node (lf 121506840682637) (lf 101167352037526) (lf 123710025179297) (lf 3195211))) (node (node (node (lf 13221601413) (lf 98967321215016) (lf 13221601413) (lf 13221601413)) (lf 88255274378863047984037892) (lf 112713432342661) (lf 130857723322538)) (node (node (lf 5436219409) (lf 13087801408) (lf 5436219409) (lf 5436219409)) (lf 8560118009301034123400) (lf 15906611405) (lf 8523800663)) (node (lf 7895918115861830975622) (lf 35737416572945) (lf 123709622395033) (lf 3277079)) (node (lf 6375596055) (lf 864792845495992488) (lf 7181459491) (lf 3178861))) (node (node (node (lf 9740061028098951421956) (lf 102266124582956) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 125905692565637) (lf 1646665) (lf 69826438324327)) (node (node (lf 3422740499) (lf 15436636262) (lf 3422740499) (lf 3422740499)) (lf 102816082649251) (lf 14027432081) (lf 8188166236)) (node (lf 119307280507017) (lf 12953460905) (lf 6241820749) (lf 3211559)) (node (lf 123705863954589) (lf 12550750362) (lf 56631493189671) (lf 12080701492))) (node (node (node (lf 86321394720901) (lf 109963242962996) (lf 86321394720901) (lf 86321394720901)) (lf 10847144912193109418018) (lf 8560226109437932765320) (lf 17248936169)) (node (node (lf 10182981044251920580612) (lf 15301640271) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 130303739125901) (lf 51132995510293) (lf 17114710238)) (node (lf 120407194837147) (lf 3557179428) (lf 140202833862871) (lf 3162431)) (node (lf 2617548835) (lf 69823216672799) (lf 7047274597) (lf 94568200896536))))) (node (node (node (node (node (lf 286725) (lf 13087473688) (lf 286725) (lf 286725)) (lf 3422871587) (lf 1581121) (lf 57731273269289)) (node (node (lf 95118293049477) (lf 15033860148) (lf 95118293049477) (lf 95118293049477)) (lf 127005338443943) (lf 745551) (lf 15906709713)) (node (node (lf 86321931657349) (lf 17047347326) (lf 86321931657349) (lf 86321931657349)) (lf 8707655931444491223180) (lf 1761367) (lf 141304291655872)) (node (lf 120409073868947) (lf 101167217803412) (lf 140202699612319) (lf 3350935))) (node (node (node (lf 4630585349) (lf 1597596) (lf 4630585349) (lf 4630585349)) (lf 29140078370853) (lf 46734412161093) (lf 1925227)) (node (node (lf 1433759) (lf 105565599039546) (lf 1433759) (lf 1433759)) (lf 216195324652584968) (lf 6241787981) (lf 811091)) (node (lf 10256777044239291965458) (lf 11745452199) (lf 48934106603545) (lf 3211535)) (node (lf 990879889489084556) (lf 12282282134) (lf 9445746397716005191888) (lf 3178833))) (node (node (node (lf 1122439) (lf 109962437656616) (lf 1122439) (lf 1122439)) (lf 125905424130211) (lf 1026930679425286276) (lf 7315693613)) (node (node (lf 10805715081) (lf 117660629778496) (lf 10805715081) (lf 10805715081)) (lf 32438747488291) (lf 647239) (lf 1040507)) (node (lf 18143619768329) (lf 11879702701) (lf 6376104027) (lf 3326235)) (node (lf 10671579287) (lf 1531963) (lf 59930430971941) (lf 3244399))) (node (node (node (lf 92919001325701) (lf 13892943916) (lf 92919001325701) (lf 92919001325701)) (lf 1368103) (lf 3837283095438648967176) (lf 16040943847)) (node (node (lf 10403111059) (lf 117661166649416) (lf 10403111059) (lf 10403111059)) (lf 59926403964965) (lf 8265082710607389065360) (lf 69826438225983)) (node (lf 6789122479188201341064) (lf 3959857203) (lf 123160135155868) (lf 3162411)) (node (lf 106113677893785) (lf 35738356211759) (lf 4353927054535982366758) (lf 13422878792)))) (node (node (node (node (lf 1204357) (lf 10201235480) (lf 1204357) (lf 1204357)) (lf 3615787041520735256611) (lf 35738289045536) (lf 7047028777)) (node (node (lf 253969) (lf 102266795671606) (lf 253969) (lf 253969)) (lf 127005875298467) (lf 1695949) (lf 1153052362330144944)) (node (node (lf 810733705035423890) (lf 15435874388) (lf 810733705035423890) (lf 810733705035423890)) (lf 1433647) (lf 4353854988144777773078) (lf 3227907)) (node (lf 88521223397517) (lf 30239992635415) (lf 9371954918370892693662) (lf 3342661))) (node (node (node (lf 4630814725) (lf 1278036) (lf 4630814725) (lf 4630814725)) (lf 55528894308389) (lf 55530236715013) (lf 7449960547)) (node (node (lf 1187857) (lf 13893058618) (lf 1187857) (lf 1187857)) (lf 468400752277356552) (lf 7315496973) (lf 1876149)) (node (lf 100615985504407) (lf 1450033) (lf 5973385289) (lf 3326223)) (node (lf 2214846491) (lf 106115288719529) (lf 9445746397715736690848) (lf 3211615))) (node (node (node (lf 1122313) (lf 117659019165736) (lf 1122313) (lf 1122313)) (lf 99517413531813) (lf 1468220762757857351) (lf 15906726061)) (node (node (lf 7674638256168252833928) (lf 139650862661696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10994736881380318601250) (lf 1695943) (lf 8523833451)) (node (lf 396334361072549908) (lf 106114751766697) (lf 6107586587) (lf 3277089)) (node (lf 1318945) (lf 549471593488007194) (lf 468429893160960036) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 125355869110316) (lf 110511187435657) (lf 110511187435657)) (lf 30239724216359) (lf 110514274869385) (lf 16040911023)) (node (node (lf 46730922074131) (lf 139651399532616) (lf 46730922074131) (lf 46730922074131)) (lf 486415151055323148) (lf 6107619411) (lf 572024230268092478)) (node (lf 7969822190145161576584) (lf 3691405347) (lf 69825364451415) (lf 3178801)) (node (lf 123708011454621) (lf 69823350956063) (lf 130857454854342) (lf 14362402902)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 93469629776035) (lf 140750441873584) (lf 15638257865)) (node (node (lf 647215) (lf 12214460470) (lf 647215) (lf 647215)) (lf 8486322024707295297670) (lf 1794255) (lf 1153051262549885104)) (node (node (lf 30238247673875) (lf 126458199326806) (lf 30238247673875) (lf 30238247673875)) (lf 7449485359) (lf 122060287959238) (lf 3293443)) (node (lf 121506572230797) (lf 531458844581576726) (lf 141302345490653) (lf 3293511))) (node (node (node (lf 13221568645) (lf 15436316774) (lf 13221568645) (lf 13221568645)) (lf 55528357404677) (lf 11953940561512800755716) (lf 16040960235)) (node (node (lf 5435957257) (lf 125356808634426) (lf 5435957257) (lf 5435957257)) (lf 8560118009301034123428) (lf 14832738501) (lf 974935)) (node (lf 118209782145171) (lf 35737416605737) (lf 123709622509769) (lf 3277077)) (node (lf 2080595991) (lf 106115288703129) (lf 6778806307) (lf 3342687))) (node (node (node (lf 40133852274697) (lf 139649252048936) (lf 40133852274697) (lf 40133852274697)) (lf 125906229469349) (lf 7896134315035445444742) (lf 15906480301)) (node (node (lf 3422724115) (lf 14362894422) (lf 3422724115) (lf 3422724115)) (lf 102815948431523) (lf 1513254010252525584) (lf 8188166236)) (node (lf 88520954929301) (lf 12953460909) (lf 122060556427418) (lf 3309861)) (node (lf 1297071879269629968) (lf 1532058) (lf 1062977070777794724) (lf 1278087))) (node (node (node (lf 7379382255801213173892) (lf 102266661453876) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10846928735012546469922) (lf 128107668971721) (lf 140203773452463)) (node (node (lf 46732801155093) (lf 14362992726) (lf 46732801155093) (lf 46732801155093)) (lf 97318390292621) (lf 51132995624981) (lf 17181958366)) (node (lf 1270064574955216914) (lf 92484965266054652776169490) (lf 123710025195735) (lf 3309873)) (node (lf 123708011454609) (lf 69823216705583) (lf 1071984270166769830) (lf 17046757502)))) (node (node (node (node (lf 873787397950718084) (lf 12080873524) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528088969251) (lf 1153027619828400288) (lf 15638241449)) (node (node (lf 1433745) (lf 15033876534) (lf 1433745) (lf 1433745)) (lf 26940786663433) (lf 1925339) (lf 974899)) (node (node (lf 47832446984211) (lf 17047486590) (lf 47832446984211) (lf 47832446984211)) (lf 7449468967) (lf 122060220711062) (lf 3211529)) (node (lf 121506572181645) (lf 12349530278) (lf 123710025113761) (lf 3244363))) (node (node (node (lf 11074183301) (lf 100066832859176) (lf 11074183301) (lf 11074183301)) (lf 88255274414894044026257412) (lf 125907571875973) (lf 1941613)) (node (node (lf 9731940489) (lf 109964048269376) (lf 9731940489) (lf 9731940489)) (lf 8560118009301034107016) (lf 14832738445) (lf 8523800631)) (node (lf 7896026205551422750854) (lf 11215841098488869093392) (lf 123159866687688) (lf 3326231)) (node (lf 6375858207) (lf 864792845495992472) (lf 13060772241828668530722) (lf 3195245))) (node (node (node (lf 9740205152083120300036) (lf 105564659515436) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 125906229436549) (lf 40136939708425) (lf 61030076833839)) (node (node (lf 5570224147) (lf 17047249022) (lf 5570224147) (lf 5570224147)) (lf 1053937981860438178) (lf 15101206729) (lf 884828)) (node (lf 101715094446217) (lf 11879653521) (lf 1567303803656110156) (lf 3227943)) (node (lf 106113677910169) (lf 35738356244535) (lf 61029808136231) (lf 12214919222))) (node (node (node (lf 95117487743109) (lf 12080242740) (lf 95117487743109) (lf 95117487743109)) (lf 96218610196643) (lf 8560262138234951729288) (lf 17248936145)) (node (node (lf 10182981059645083369476) (lf 15302516836) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 97318390243469) (lf 414379549934633028) (lf 17249067233)) (node (lf 102814874558611) (lf 3557179412) (lf 123710025162911) (lf 3211583)) (node (lf 2885984291) (lf 96111964126363120197550110) (lf 57731273498697) (lf 98966247473176))))) (node (node (node (node (node (lf 286739) (lf 109961363914776) (lf 286739) (lf 286739)) (lf 6644097059) (lf 35738356162593) (lf 7047258185)) (node (node (lf 112711552966797) (lf 125356405981236) (lf 112711552966797) (lf 112711552966797)) (lf 127005875314855) (lf 876623) (lf 17248886961)) (node (node (lf 99516339658901) (lf 14362001492) (lf 99516339658901) (lf 99516339658901)) (lf 1062946280693907596) (lf 52232775721031) (lf 3162371)) (node (lf 981871590655615122) (lf 1499191) (lf 140202699579551) (lf 3178821))) (node (node (node (lf 2483134469) (lf 13423050824) (lf 2483134469) (lf 2483134469)) (lf 24741763391493) (lf 55530505183301) (lf 7449976939)) (node (node (lf 1695903) (lf 13087752250) (lf 1695903) (lf 1695903)) (lf 468400752277372964) (lf 6241755205) (lf 811059)) (node (lf 87421443301523) (lf 16040452267) (lf 5973401673) (lf 3244303)) (node (lf 990878240020267148) (lf 106115288719541) (lf 8302034753247350751392) (lf 3211601))) (node (node (node (lf 1237127) (lf 11274936360) (lf 1237127) (lf 1237127)) (lf 99517413499043) (lf 1026932878448541828) (lf 7315497005)) (node (node (lf 11879456905) (lf 15033958464) (lf 11879456905) (lf 11879456905)) (lf 58827831861283) (lf 778319) (lf 1007723)) (node (lf 48930482233367) (lf 106114751783081) (lf 6241869907) (lf 3178785)) (node (lf 14966579355) (lf 549473243359494186) (lf 59930162274341) (lf 3285391))) (node (node (node (lf 110511187370117) (lf 11543412780) (lf 110511187370117) (lf 110511187370117)) (lf 25841275035683) (lf 3837319124235667931144) (lf 17114718443)) (node (node (lf 84672462880915) (lf 15034024008) (lf 84672462880915) (lf 84672462880915)) (lf 59926672416805) (lf 5839167571) (lf 572024230805094494)) (node (lf 7969714099905612644488) (lf 3557187619) (lf 121510666272924) (lf 3195179)) (node (lf 123705863938201) (lf 35738356211743) (lf 4353927053985891008550) (lf 1105999)))) (node (node (node (node (lf 1335429) (lf 117657945423896) (lf 1335429) (lf 1335429)) (lf 11208532131) (lf 4362469408) (lf 15638257893)) (node (node (lf 385041) (lf 105565330604086) (lf 385041) (lf 385041)) (lf 127005875364007) (lf 1679555) (lf 1071986469257216176)) (node (node (lf 810731505810817156) (lf 17046683732) (lf 810731505810817156) (lf 810731505810817156)) (lf 3288719403) (lf 4353827965996922093590) (lf 3252619)) (node (lf 121506840682651) (lf 34638307581975) (lf 9371950412022486253726) (lf 3211591))) (node (node (node (lf 9463472261) (lf 14362574934) (lf 9463472261) (lf 9463472261)) (lf 55528088969221) (lf 55531042086981) (lf 7449960491)) (node (node (lf 2214731789) (lf 12482936890) (lf 2214731789) (lf 2214731789)) (lf 128104447402149) (lf 14027432133) (lf 1867956)) (node (lf 118208171548823) (lf 26941189365801) (lf 48933972287513) (lf 3178773)) (node (lf 2214846487) (lf 106115288719513) (lf 9445746396616225063072) (lf 3244383))) (node (node (node (lf 22541666164741) (lf 15033761832) (lf 22541666164741) (lf 22541666164741)) (lf 95119098552453) (lf 1468229558850879559) (lf 130307900350637)) (node (node (lf 1204243) (lf 13423370312) (lf 1204243) (lf 1204243)) (lf 96218878664867) (lf 1827023) (lf 8523833403)) (node (lf 396330512580509704) (lf 97318390276241) (lf 14967087323) (lf 3326241)) (node (lf 35736342749209) (lf 4501284809600976371738) (lf 486444291670442020) (lf 3187075))) (node (node (node (lf 110512261177481) (lf 126455380754476) (lf 110512261177481) (lf 110512261177481)) (lf 56628003282983) (lf 119311039013063) (lf 17114718383)) (node (node (lf 46732801122323) (lf 688207) (lf 46732801122323) (lf 46732801122323)) (lf 486413501586505740) (lf 5839151123) (lf 572022031244836926)) (node (lf 7969822190145161560200) (lf 3691405331) (lf 69825364418591) (lf 3211569)) (node (lf 106113677861009) (lf 34638576148527) (lf 130857454854310) (lf 1835143)))) (node (node (node (node (lf 1335443) (lf 139648178307096) (lf 1335443) (lf 1335443)) (lf 1351717) (lf 140750441873568) (lf 15638257833)) (node (node (lf 1216014783430770704) (lf 13893025846) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1384489) (lf 1925327) (lf 1007735)) (node (node (lf 47830433718291) (lf 139652339056726) (lf 47830433718291) (lf 47830433718291)) (lf 4228243499) (lf 999917878962077846) (lf 3326211)) (node (lf 88521223348365) (lf 531454995955236886) (lf 123710025212065) (lf 3342663))) (node (node (node (lf 10000375941) (lf 17046929534) (lf 10000375941) (lf 10000375941)) (lf 55528894275589) (lf 11953940565911115702276) (lf 15906726059)) (node (node (lf 3288604689) (lf 126456320278586) (lf 3288604689) (lf 3288604689)) (lf 8560081976655523119240) (lf 15906480325) (lf 974903)) (node (lf 118209782210711) (lf 26941055115281) (lf 123709622509721) (lf 3211543)) (node (lf 4228112411) (lf 101716973658265) (lf 7181492323) (lf 3309923))) (node (node (node (lf 40134926016521) (lf 98967589650476) (lf 40134926016521) (lf 40134926016521)) (lf 125905424130181) (lf 8486430125394151096454) (lf 1067481769849749676)) (node (node (lf 5570207763) (lf 1835203) (lf 5570207763) (lf 5570207763)) (lf 129204227498147) (lf 14027432137) (lf 999532)) (node (lf 119307280507029) (lf 11879686289) (lf 1810525) (lf 3326245)) (node (lf 88521357631641) (lf 12550750362) (lf 1892455) (lf 11275395112))) (node (node (node (lf 7379454313395251101828) (lf 105565196386356) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10847144907794660253730) (lf 8560262142083443769540) (lf 9372022478413690945710)) (node (node (lf 46732801122309) (lf 1835087) (lf 46732801122309) (lf 46732801122309)) (lf 95119232770189) (lf 46734814781461) (lf 140754603065566)) (node (lf 87421711769747) (lf 1482805) (lf 140202833862875) (lf 3195187)) (node (lf 8265006124671624741008) (lf 69823216705567) (lf 130857387475110) (lf 10470227992)))) (node (node (node (node (lf 1089541) (lf 12215091254) (lf 1089541) (lf 1089541)) (lf 29140078338083) (lf 1614019) (lf 128108474212521)) (node (node (lf 1695889) (lf 125356540198966) (lf 1695889) (lf 1695889)) (lf 26940786647049) (lf 1053962173398220994) (lf 1007715)) (node (node (lf 47832447049751) (lf 126459138850916) (lf 47832447049751) (lf 47832447049751)) (lf 7449600047) (lf 1777753) (lf 3178765)) (node (lf 720662262378037388) (lf 12349530262) (lf 123709890896033) (lf 3260747))) (node (node (node (lf 13221666949) (lf 102265856147496) (lf 13221666949) (lf 13221666949)) (lf 88255274414894044227608580) (lf 125907840311429) (lf 7315742821)) (node (node (lf 10805715085) (lf 12885549120) (lf 10805715085) (lf 10805715085)) (lf 1400875) (lf 8707854109071898083468) (lf 7986798679)) (node (lf 1253401) (lf 11215908654132681342992) (lf 119311374549144) (lf 3195163)) (node (lf 10805829787) (lf 833265998702641304) (lf 1876069) (lf 3244397))) (node (node (node (lf 84122371432581) (lf 13087637548) (lf 84122371432581) (lf 84122371432581)) (lf 8412490009117514285188) (lf 57729259970569) (lf 69826438291503)) (node (node (lf 3025491222364862709779) (lf 13422420040) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1053944579064422562) (lf 123709085524113) (lf 2089087)) (node (lf 119309428007061) (lf 12953460881) (lf 123709890977949) (lf 3260711)) (node (lf 123705863954585) (lf 35738356244527) (lf 4353927054535982596166) (lf 12483354682))) (node (node (node (lf 95118293082253) (lf 13893009460) (lf 95118293082253) (lf 95118293082253)) (lf 100616656707747) (lf 8560262142083443769480) (lf 17248936113)) (node (node (lf 86321931657363) (lf 15435874383) (lf 86321931657363) (lf 86321931657363)) (lf 130304007577741) (lf 414379549934632980) (lf 17249067201)) (node (lf 120409073885339) (lf 29140413874196) (lf 140202833862815) (lf 3244351)) (node (lf 3422855203) (lf 96114251527134608856825886) (lf 57731273498665) (lf 100065759117336))))) (node (node (node (node (node (lf 141839281831940) (lf 10201194520) (lf 141839281831940) (lf 141839281831940)) (lf 3422904355) (lf 4362584112) (lf 7047258153)) (node (node (lf 918820095555379332) (lf 126455917625396) (lf 918820095555379332) (lf 918820095555379332)) (lf 100617059360931) (lf 876635) (lf 15638077617)) (node (node (lf 99516071190661) (lf 1835092) (lf 99516071190661) (lf 99516071190661)) (lf 1062944631225090188) (lf 47834326425623) (lf 3187075)) (node (lf 981886983952621714) (lf 34638307680295) (lf 8265145767599913156766) (lf 3227973))) (node (node (node (lf 2483200005) (lf 1278031) (lf 2483200005) (lf 2483200005)) (lf 55528357437477) (lf 55531042054213) (lf 7315742819)) (node (node (lf 1695919) (lf 109963645616186) (lf 1695919) (lf 1695919)) (lf 468396903785332744) (lf 7315497029) (lf 679987)) (node (lf 100615582834835) (lf 16040452263) (lf 48934106505241) (lf 3260687)) (node (lf 990879889489035404) (lf 101717107974313) (lf 9445746397716005191840) (lf 3244369))) (node (node (node (lf 1368199) (lf 13892911144) (lf 1368199) (lf 1368199)) (lf 125905692565667) (lf 1630279) (lf 13429720636300764741676)) (node (node (lf 11879587985) (lf 125357211287616) (lf 11879587985) (lf 11879587985)) (lf 10994736874783114616866) (lf 909391) (lf 1007707)) (node (lf 18143619751945) (lf 11879702697) (lf 6241869851) (lf 3211553)) (node (lf 14966579351) (lf 549473243359494170) (lf 486445941139456068) (lf 3309935))) (node (node (node (lf 110512261111941) (lf 117659287601196) (lf 110512261111941) (lf 110512261111941)) (lf 30239321546787) (lf 3837319128084159971336) (lf 16040943791)) (node (node (lf 1220629) (lf 125357748158536) (lf 1220629) (lf 1220629)) (lf 216197523944275980) (lf 6107603027) (lf 572024230805094462)) (node (lf 7969822190145161576596) (lf 3557187603) (lf 123160135041180) (lf 3309867)) (node (lf 106113677893777) (lf 69823350956087) (lf 128108608413863) (lf 1695879)))) (node (node (node (node (lf 1597573) (lf 15033630744) (lf 1597573) (lf 1597573)) (lf 11476967587) (lf 141300197695665) (lf 128108608659657)) (node (node (lf 647185) (lf 13087719478) (lf 647185) (lf 647185)) (lf 6715398561535624495238) (lf 1794253) (lf 1153052362329948336)) (node (node (lf 810733705035423876) (lf 15034138710) (lf 810733705035423876) (lf 810733705035423876)) (lf 3288719399) (lf 4353854988144777674774) (lf 3260675)) (node (lf 86322065875085) (lf 279253416822489110) (lf 123710025212121) (lf 3227975))) (node (node (node (lf 10000343173) (lf 1835164) (lf 10000343173) (lf 10000343173)) (lf 29140078338053) (lf 55531042021381) (lf 7181459499)) (node (node (lf 2214731785) (lf 117660227125306) (lf 2214731785) (lf 2214731785)) (lf 101716168335497) (lf 14832771277) (lf 1040503)) (node (lf 118209782161559) (lf 35737416622125) (lf 5973385241) (lf 3195157)) (node (lf 4228128799) (lf 101717107875993) (lf 6913040483) (lf 3277151))) (node (node (node (lf 40134925950981) (lf 125355600674856) (lf 40134925950981) (lf 40134925950981)) (lf 125905692598437) (lf 1468229559387799623) (lf 15906676941)) (node (node (lf 1543675923) (lf 1695939) (lf 1543675923) (lf 1543675923)) (lf 102816082665643) (lf 1958095) (lf 8255266875)) (node (lf 396334361072549896) (lf 11879686313) (lf 14832853147) (lf 3178789)) (node (lf 35736342700049) (lf 12550750362) (lf 486445941139210276) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 139649520484396) (lf 110512261243017) (lf 110512261243017)) (lf 56628540153895) (lf 128107668906183) (lf 140203773485287)) (node (node (lf 29138736029701) (lf 1695828) (lf 29138736029701) (lf 29138736029701)) (lf 486415151055273996) (lf 48933972369429) (lf 140754603065566)) (node (lf 1269787) (lf 3959840803) (lf 12913148743045081579550) (lf 3244337)) (node (lf 123705863905425) (lf 34638576148511) (lf 1071984270166769830) (lf 15301927012)))) (node (node (node (node (lf 1597587) (lf 11275567144) (lf 1597587) (lf 1597587)) (lf 24741763391523) (lf 140750441808032) (lf 128108608430249)) (node (node (lf 1187975) (lf 12214501430) (lf 1187975) (lf 1187975)) (lf 26940786663461) (lf 1794243) (lf 974947)) (node (node (lf 30238650343447) (lf 15302656100) (lf 30238650343447) (lf 30238650343447)) (lf 7449468971) (lf 122060287959190) (lf 3350935)) (node (lf 121506840682645) (lf 531458844581478422) (lf 141302345490649) (lf 3162443))) (node (node (node (lf 11074117765) (lf 94569274638376) (lf 11074117765) (lf 11074117765)) (lf 88253503491431971867082756) (lf 125907840344261) (lf 16040943787)) (node (node (lf 5436088337) (lf 139650460008506) (lf 5436088337) (lf 5436088337)) (lf 8560118005452542083208) (lf 13758931085) (lf 8523800679)) (node (lf 6715326495144419672198) (lf 35737416605713) (lf 119311441666201) (lf 3227927)) (node (lf 4228112407) (lf 106115288604825) (lf 6913024035) (lf 3342691))) (node (node (node (lf 40134926082057) (lf 100067101294636) (lf 40134926082057) (lf 40134926082057)) (lf 99517413499013) (lf 8486466157489704943750) (lf 1957999)) (node (node (lf 1812127763) (lf 15302418532) (lf 1812127763) (lf 1812127763)) (lf 129205167038635) (lf 15101206733) (lf 999516)) (node (lf 101715094462601) (lf 106114751733905) (lf 6241869909) (lf 3162407)) (node (lf 106113677910173) (lf 12550750362) (lf 61029808365639) (lf 11543830572))) (node (node (node (lf 1207006482650996740) (lf 13087703092) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 10847144912193109426215) (lf 7969930299079227113608) (lf 16040960177)) (node (node (lf 10182836929063844724740) (lf 1835215) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 130303739125925) (lf 51133264076821) (lf 140754603065566)) (node (lf 102815008792731) (lf 29140480991253) (lf 123710025195679) (lf 3309875)) (node (lf 1335331) (lf 69823216672815) (lf 1908841) (lf 92369177608216)))) (node (node (node (node (lf 1409359877) (lf 12483526714) (lf 1409359877) (lf 1409359877)) (lf 55528357404707) (lf 1630403) (lf 15638012073)) (node (node (lf 1302663) (lf 126456051843126) (lf 1302663) (lf 1302663)) (lf 57727649128485) (lf 1679437) (lf 1007699)) (node (node (lf 10256632915856673923090) (lf 139653278580836) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11879702695) (lf 48934106603593) (lf 3326221)) (node (lf 8117288054694580748428) (lf 101167352037526) (lf 123709622460577) (lf 3293515))) (node (node (node (lf 13221798021) (lf 105564391079976) (lf 13221798021) (lf 13221798021)) (lf 95119098552483) (lf 1026932878649893058) (lf 7315742765)) (node (node (lf 11879456909) (lf 13893107776) (lf 11879456909) (lf 11879456909)) (lf 32438613270563) (lf 1695823) (lf 7986798647)) (node (lf 18143619768341) (lf 97318524526761) (lf 123159866572952) (lf 3244315)) (node (lf 10805829783) (lf 864792845495894168) (lf 59930162520133) (lf 3309933))) (node (node (node (lf 92918464454789) (lf 109962706092076) (lf 92918464454789) (lf 92918464454789)) (lf 8412526037914533249156) (lf 3837319128084159971396) (lf 13503516619794991923246)) (node (node (lf 10134659219) (lf 13893173320) (lf 10134659219) (lf 10134659219)) (lf 1417261) (lf 14027399313) (lf 69827243663423)) (node (lf 119309428072601) (lf 7084346957107568115856) (lf 123709890863261) (lf 3309863)) (node (lf 123708011454623) (lf 35738356244511) (lf 4353927054535982596134) (lf 12886007872))) (node (node (node (lf 112710479126669) (lf 12080283700) (lf 112710479126669) (lf 112710479126669)) (lf 127004935774371) (lf 8560262142083443753096) (lf 16040730801)) (node (node (lf 99516071190675) (lf 15436734566) (lf 99516071190675) (lf 99516071190675)) (lf 792728653582860428) (lf 396363501956268052) (lf 141304358772929)) (node (lf 120407194820755) (lf 3557064724) (lf 140202699612375) (lf 3277119)) (node (lf 6644080675) (lf 96114251527134608588390430) (lf 7047274569) (lf 102264782405656))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248e487852511c9 0x249628586a70725 0x9bc2ef86a50721 0x126624c801a924f) (w 0x22b4494c42709f5 0xae2495c8a71166 0x210a496c615050a 0x17e430388e9050a)) (q (w 0x24c633686f0925f 0x2a2499c1eb082d 0x1bca49ac1e903b2 0x1f343b549378df6) (w 0x1dae04a833b0e42 0x1b2436a4939816a 0x24f61db841a9277 0x24fe00387170e29))) (q (q (w 0x122438587cb0f35 0xd841bd4941800e 0x25161b183789287 0x1c386c70d0e15) (w 0x1c243e78722928f 0x9724a4c007012a 0x17224a5c00b002a 0x253e2d7894d844e)) (q (w 0xc224a8c3b10825 0x83c16e495380fa 0xdea4aac309060a 0x8ac1bc495786c6) (w 0x249e35f892692b3 0xde24adc42109fd 0x9bc1c8495d842a 0x77c0f980a892bf)))) (q (q (q (w 0x258e1a9841692c3 0x3924b2c2110525 0x8c41bc4967824a 0x25ae03e80ca92d3) (w 0x1caa4b6c22306f1 0x1e5438bc0950e2e 0x25be2aa86da8e57 0x186c47349718c76)) (q (w 0x177c352839492e7 0x5dc1e949758d7e 0x1c843e6871892ef 0x23a202dc09500b6) (w 0x7bc05447198c02 0xde410a82ba92f3 0x25f629488e292f7 0x25fe2af855d0939))) (q (q (w 0xd5418480c10d25 0x9bc2ef49818ca2 0x26162b486e49307 0x101a4c3c6110bd9) (w 0x1f3c3cc498987ce 0x25424487231317 0x263e1f886e8931b 0xada3aec7c50eb9)) (q (w 0x264630e83b504a6 0x264e1d983b5107d 0x265641f81f11099 0x22124b9c9731085) (w 0x7c40b549978c32 0x1f7400d49998a72 0x136c2d6499b914a 0x1fa447780a8933b))))) (q (q (q (q (w 0x268626d847c933f 0x21d2468c8d10035 0x1d924d1c3b5076e 0x187415a47658f9e) (w 0xd6442d49a5849e 0x1f3c39e49a7869e 0x136c38086928e7b 0x26ae32883531353)) (q (w 0x14844d6c4e509fd 0x11ec2568444935f 0x83413049b188fa 0x2a24d9c2bb0572) (w 0xa0415c49b5868a 0x9f41cc49b7868a 0x26ee14083989373 0x11ea4dec36106f9))) (q (q (w 0x6c4dfc41d083e 0x16bc2fc85ca9383 0x271613d82b49387 0x1b5a4e3c9c3118d) (w 0x9f400d49c98d92 0x273632186d49397 0x114428c49cf8d86 0x1e463e2879093a3)) (q (w 0x20324e9c66d0151 0x1ac4359881308a2 0x92c1a782ba93ab 0x276612182b693af) (w 0x276e29c81e502d5 0x27761a7824f0575 0xc024efc3470571 0xa0405449e185a6)))) (q (q (q (w 0xae410682ba93c7 0x136c29c85ac93cb 0xbbc31482ca93cf 0x190c36d42ef85ce) (w 0x27ae16783d093d3 0xf5a4f6c1e502c9 0x5dc05449ef85a6 0x27ce1f888ca93e3)) (q (w 0x16924fac5790de5 0xb6c1ea49f789b6 0x27ee1ac841093f3 0x106a4fec62f0799) (w 0xbe40d149ff86b2 0x280e3cc84889403 0x1062502c17b01c9 0xb3c4f84a078e02))) (q (q (w 0x27ac4bb80a89413 0x283635086d69417 0xe4a4f6c53913d9 0xae2507c6bb07e2) (w 0x2312508c3270642 0x1a42509c1e303ca 0x282a50ac66d068e 0x1a843744a1780fa)) (q (w 0x1b341e24a198d36 0x1bb434a86ea9437 0xb405d80728dd7 0xb615982b5075e) (w 0xdec376c6a709fd 0x287e079852d143b 0x2ce23280b308bd 0x1622510c4e50a15)))))) (q (q (q (q (q (w 0x171a2c4c1c50aa2 0x1b52315c6250c56 0x185c2294a238d86 0x1f3c3844a2588ae) (w 0x28a62d785c8944f 0x12224e8c12f13a1 0x2a2383c7070f2e 0x2a2190c0c70642)) (q (w 0x17b2515c35d0692 0xd1c0544a2d850a 0x28c60e58408945f 0x28ce38081f10b59) (w 0x17aa51ac5730a25 0x15f437b4a378cc6 0x1a4451dca2b1473 0x15e42294a3d8cd2))) (q (q (w 0x28fe33485eb0dde 0x290612c82470035 0x3e438287cd0e59 0x31c05440f9800e) (w 0x1f143bf41c18382 0x1dfe04a84010e4e 0x290e0f683571279 0x2916070854f0309)) (q (w 0x291e25c86350939 0xa9a524c0f306fd 0xa92525c26f0c06 0x1b52526c5fd04de) (w 0x257a527c5c90d3a 0x183c2f8495f8d7e 0x4bc1cf4a5188a2 0x25e60ee897894a7)))) (q (q (q (w 0x172252ac36312d9 0x53252bc6d90d3a 0xb7252cc0570a62 0xe4252dc3230422) (w 0xc2252ec26b07da 0x1c443ce4a5f810a 0x1e763d487118912 0xe6a3d4c2250555)) (q (w 0x187c3494a6184fa 0x299607984fe94c7 0xe72533c085034d 0x29ae0978a69875e) (w 0x542536c6b11241 0x29c62968a6f80ae 0x26b2539c12f0739 0x1a8c27f4a75884e))) (q (q (w 0x4bc28c4a778b96 0x29ee2d785c694f3 0x122253ec4e509f5 0x1ad4450479b8f36) (w 0xda41ed895e94ff 0x2a0e27284fc9503 0x1a4a542c2850735 0x7140c34a8789aa)) (q (w 0x2a2e11589449513 0x1772546c3330819 0x1c8c04a4a8f8b5e 0x2a4632b868e8e47) (w 0x2a4e1a883410151 0xf3a54ac4490bc1 0x1b041c94a9782ee 0x98c1544a998232))))) (q (q (q (q (w 0x2a7635384fc9537 0x109c53d4a9f86fa 0x2a86131839e94f7 0x2a8e08b81131291) (w 0x13f2552c36106f1 0x11442f54aa78d3e 0x16d42db89409553 0x2ab6037847a9557)) (q (w 0x6a557c6a10db1 0x542558c10301fa 0xd841ca4ab381e6 0x2ade13183a2956b) (w 0x247a55cc63b0db5 0x1e842444abb8d56 0x2afe1d88382957b 0x17aa560c3ab1375))) (q (q (w 0x44c0a64ac38cd2 0x2b1e088850c958b 0x1e1a564c06f0571 0x1c1400347878f96) (w 0x7840d34acb8f9a 0x2b3e5058a17159b 0x1ba2566c07d1599 0x28341bd4ad18d86)) (q (w 0xa0c33585ec95a7 0x2b5e0bd81a095ab 0xbfa56cc2d30425 0xb6a56dc23f05a6) (w 0x15a428b4add8c6e 0x2b8637988ca95bf 0x14bc0798a9d06f5 0x27fa571c555153b)))) (q (q (q (w 0x19a43774ae58756 0x2ba636186d695cf 0x158e2b3848f0ac5 0xedc2b181e313fd) (w 0x18342f645678dfa 0x257c13189190cd2 0x1bf420a4aeb8722 0x158c577c1e315db)) (q (w 0x186425784e295e3 0x2a4336868b0d1e 0x2bd6552889a95e7 0x21341118af1075a) (w 0x2b8c462880f0ace 0x2bc6506896c8acf 0x158257bc49b0ac1 0x143257cc48d092e))) (q (q (w 0x1a7c27d4afb89ca 0xedc4ff4afd8dae 0x2c061ac841695ff 0x2c0e26784c90d21) (w 0x1a24582c5910ddd 0x186c584c649160f 0xd8437d8969118e 0x157c2ae849d0cca)) (q (w 0x20842b388bf1172 0x15743fa4b0b911a 0x1bd4586c665093a 0x135c2c8893d1006) (w 0xd6437d84c90b3a 0xde411888108b3b 0x199424e46f58c36 0x12e45864b0f8972))))))) (q (q (q (q (q (q (w 0xd8437a86930d22 0x1bec40188090ffa 0x32a2cec59d06b2 0x7c449e46f580d2) (w 0x1bec58583590b3a 0x2a22cec56715c6 0x13342bc857d0fd6 0x2c2e28e85210b56)) (q (w 0x2c362bc812f0a2d 0x2c4628e85211186 0x39c0978a831185 0x272a589c16d02d6) (w 0x18c1ce839b024e 0x163c37949cb875e 0x272c1d785551626 0x1bca2c7c8b90fbe))) (q (q (w 0x163e588858f0b2a 0xebc2c781f113fd 0x26d61ab89b48b1f 0x1bcc2ca857d0832) (w 0x20043e888090756 0x2b8c2ce86fb0b1e 0x28ac20b458f8ace 0x16544e5c57d0b3b)) (q (w 0x1bcc37f88090fa2 0x159c57188010dfe 0x2c461d6841493ff 0x2082589c6ff03e2) (w 0x22e4332849d0abe 0x1bcc378854d117e 0x27fe2b389ff1626 0x180434486691191)))) (q (q (q (w 0x1bec4ff4b138bee 0x88c55249ff8ace 0x163c41f888d162b 0x12423e4b1793fe) (w 0x16ac2be8a2b0086 0x2c660f886ff0a72 0x2c6e3ea860b0fc5 0x11d238cc7191085)) (q (w 0x28f258ec41d083e 0x1804402881309b6 0x1fdc3e888090c16 0x214258fc5f70dfe) (w 0x1c6638c860b0bfe 0x2c86420897f102d 0xf4c0be855f0939 0x2a94445888f103a))) (q (q (w 0x1994590822314aa 0x2c244274b23899e 0x25b44b488471642 0x18ec5834b098dfe) (w 0x155458486a10db2 0x5dc5154b078dfe 0x222c584c3d3082e 0x1f6c41d881d14aa)) (q (w 0x1a3a592c6ff112a 0x1bfc2c8857d1456 0x2c8432485918dee 0x1bfc4b688470faa) (w 0x1ff40f88b24964f 0x2c1c3108b2706c2 0x132c51f4b079646 0x17b45618047083e))))) (q (q (q (q (w 0x28fe33486ff0c1a 0x19a437f8b051479 0x11c02485f2960b 0x8c4111884e8be7) (w 0x190c55783789647 0x28fc5918aa5113a 0x2b0a583c555160e 0x184c2f98b050996)) (q (w 0x15345874b058cd2 0x2c642d586910d26 0x21044ca86190a72 0x88c59188470fee) (w 0x16aa4cac4db0dfe 0x1f6c0f885391396 0xde41b087fd112a 0x2b8c58384db132a))) (q (q (w 0x2c5c37f89ff0b1e 0x1bfc4fa45678ace 0x265632b89848b1f 0x272e25984af08e9) (w 0x144a4ffc6af14d9 0x7c42b14a6d8a9a 0x18cc24e4b0783c6 0x18ce34886930972)) (q (w 0x58a587c2810735 0xd644bd4b17824e 0x25b442983b700de 0x190c40a891f0c32) (w 0x283436b86db0d86 0x186c2e9497b8aaa 0xde431d8853042a 0x109c48f86db12da)))) (q (q (q (w 0x14ac1b08afd0842 0xe6c09589e29633 0x2c1c4fd49e3873a 0x228457883ad10a6) (w 0x155440a88eb1632 0x1554574497b92f6 0x1554574897a93f7 0x25ec57488ca92f7)) (q (w 0x159e2aa8ae30ace 0x172a4bdc24f0ba5 0x1b4a571c6a309ea 0xb5c1e84af18d3e) (w 0x20842ae849d1633 0xf5a592c8bf1172 0x157c5924b278326 0x159c42d88c51042))) (q (q (w 0x2c962aa89c91146 0x13ea594c54f07a5 0x144a595c4e50a42 0x136c5894b2d88a2) (w 0x2bcc0eb84169627 0x137c2b187ed1236 0x18643498b031356 0x2562579c3530ca2)) (q (w 0x19b437b4b2f86c2 0x16562ca89611663 0x2cce332864b0d1d 0x106c2d585390779) (w 0x2c0c414861f03d6 0x2cd626d8353099a 0x2ccc4bf858f1059 0x2c2a2c7c35309b6)))))) (q (q (q (q (q (w 0x25c05087d1160e 0x15e44694b0b8a5e 0x136c2ca858f0b56 0x163e28e85211616) (w 0x20dc435822b1451 0x17dc30f86190c76 0x218c42e86330d1e 0x15744bf86651476)) (q (w 0x136c43187d710ba 0x28ee582886d1032 0x2c1630986690d21 0x10c3e989ed0fa1) (w 0x25fc40f4b0b808a 0x165420b48a5914a 0xd4c07380f31616 0x24cc4184b378e02))) (q (q (w 0x140434f86d30b8a 0x155459b8a9f09fa 0x1c041a986dd15e6 0x1c041ba8b350b1e) (w 0x163e3808a3b09b6 0x191c21987870f79 0x13f425385bf01ea 0x28ee2728b2b0d52)) (q (w 0x14cc2d5857b0b39 0x1b4c3118a3b10ce 0x155440c81eb12fe 0x217426d870108b2) (w 0x1abc36188630fae 0x26f427786a88b3b 0x21b4435822b0b5e 0x187c3098619106e)))) (q (q (q (w 0x15342bd8a2b0c66 0x219c3fc8b070b56 0x167428e85210a5e 0x215c36186af06c2) (w 0x21bc42e87d710c6 0x13be2c784db0e02 0x1fd2222c41d0889 0x26ac356458f81e6)) (q (w 0x15922cec3750c3e 0x2bce06584bb00fa 0x105a319cb1d0c65 0x2c761a98701160e) (w 0x281a59ac6530d1d 0x163c5694b3786a6 0xdd41de8b3703d6 0x13bc2ce8b1d0aaa))) (q (q (w 0x163e03e819c89df 0x10422cec3610721 0x2c1c1ac8b37876e 0x25ae26f896a9673) (w 0x2cee35986b51131 0x2cf624584930ac1 0x1a340ce866b13e1 0x11e24f8c6530976)) (q (w 0x12cc4b589f108ae 0x158c5948561095e 0x27c64588b3d15f2 0x67459fca090609) (w 0x158c59485610976 0x1a044588b41967a 0x27242b1896b13e2 0x189c51d49f18aaa))))) (q (q (q (q (w 0xd8427286d30d52 0x1fcc3ed87eb0d86 0x104437e815d13e2 0x147429b8b3b082e) (w 0x2c1c1a984590aaa 0x148448749f189de 0x2d0e1b0895e9477 0x2d045a2c4b90ac1)) (q (w 0x27bc00d4b419652 0x2d0407e81910206 0x22c24f7caf90ac6 0x27bc5a3c5551392) (w 0x2c1c1a9856312d6 0xc2432887ee9693 0x66c4de82150456 0x1f6c3ea816501ce))) (q (q (w 0xd4c4f88b49008a 0x13bc59c8b070ac6 0x22da4f8c4ef10d2 0x1bf459cc9c915d2) (w 0x15541a9841713de 0x27c4021806b160e 0x8ac43549f189de 0x2d2e4bb8a2a9693)) (q (w 0x27c627789f110d1 0x29fa5a6c52f101d 0x79c4b54a7f8d5e 0x18ec3694b4f86a6) (w 0x13f410a869f0612 0x1554073819b153e 0x2d4e16783d496a3 0x2d040c681d70152)))) (q (q (q (w 0x22ca5a0c563167a 0x1b4c31d85c50ba6 0x140410a869f0842 0x222c07989bd09fa) (w 0x27245a88b410ffe 0x2d562b18b4d0aaa 0xad40798215153d 0x187c5aa80470fa2)) (q (w 0x2d3c1a98b4d0aaa 0x3cc3ff4b578ac6 0xc2410a89c9153e 0x2d342aa8b550d02) (w 0x1a061a98b4106a6 0x1b4c10a863b0611 0x1fcc07986c3137a 0x65c34087db0fa2))) (q (q (w 0x104c20886fd0332 0xd4c5a78b57077a 0x27c42b1855506ea 0x18642e9468189de) (w 0x1b4c31d85c510d6 0x13f4280869f0842 0x1fe407989bd042a 0x10425a7cb4d10ae)) (q (w 0x2d5e0f3806d077a 0x2ce45acc6fd0825 0x2d4430f8b41077a 0x2d342aa837516aa) (w 0x10c5ab856306a6 0x27c45a783530d02 0x15541ba84ef0ac6 0x1a063e2872689df)))))))) (q (q (q (q (q (q (q (w 0xb4c1798ab10339 0x59a393c17707aa 0x124c2b249f18222 0x10845954ab18916) (w 0x2d3e4e4881e9673 0x266602280431331 0x2d56096857b0a29 0x2c925abc52f0fe9)) (q (w 0x25ea277c56709de 0x5ec5204b258ca2 0x1d125adc19d0612 0xc123a2c7210f9a) (w 0x17425c801b05a6 0x674257817b15e6 0x27bc594807d0ac2 0x158c5a88b0715f2))) (q (q (w 0x2d76133820a93df 0x23924f7c7ed13dd 0x13bc4f78b5f8a56 0x93400d49ef918a) (w 0x5ec56d84b914be 0x2ca40ce83bd0ac2 0x2d040f3807d0822 0x158c5a88af906ea)) (q (w 0x2d7c46289ef0fda 0x27be462835309de 0x2d1a3a2c7450129 0x19a434549ef93de) (w 0x19442e94adb8dfa 0x79c0cb8b4096a3 0x2d8637e8416832f 0x27be2b389ef10d1)))) (q (q (q (w 0x18142138ae309f5 0x6740bd8a41118e 0x22e410a8a9f01ce 0xc1a520c52b0fbe) (w 0xb5c5938a410c96 0x25fc0f289c91146 0x22e445f88bb1042 0xc1e4f784ef0aaa)) (q (w 0xd4c520c701082d 0x15b42b5898c964f 0x24ce380893296c7 0xc1e1838b1d13dd) (w 0xc1c2aa8a9d1001 0x2d960f58b26963b 0x106a5b3c61b108d 0x2da6380861b077a))) (q (q (w 0x2da418082cf12c1 0x20c431d85d306a6 0x1a7c21084270da6 0x2a7c27e8501042a) (w 0x1fd441287d301e6 0x2d94558837516ae 0xc1c27789ef163a 0x15545b28b4f0aaa)) (q (w 0x250a183cb1d13de 0x1b244954ab181e6 0x2902495c6d90d3e 0x218c0f587d71696) (w 0x159c183885b13de 0x18ec324892a963b 0x2ba443786650b22 0x216c2aa8701163a))))) (q (q (q (q (w 0x13bc42f852b0fae 0xc1c431885d12fe 0xc1c40c89ef0ace 0xc457943078ace) (w 0xc2400d84af09df 0x291c0c6817b0ac2 0x2ca41aa807d05a6 0x2be450583d107a6)) (q (w 0x27244514591967a 0x16463ef85550b22 0x6a277c4ef0611 0x13bc12f492b85a6) (w 0x12bc57c8b4116b6 0x12e41828a5f041e 0x83e0cb85610976 0x2d3410780e7153d))) (q (q (w 0x65c20883ab075a 0x15541ba8a5f042a 0xd4c59485610972 0x83e0798a9e832f) (w 0x1a3a0cbc7ed032d 0x24c2277c4af0972 0xeb420849ef8dfa 0x2d1a54fcb07148f)) (q (w 0x65e1838591032e 0x16463fb822b1021 0x1bc2579c2150605 0x1bec3784af98cca) (w 0x1bc09789da963b 0x2cf6037816c93b7 0x2c6445185551391 0x65c45f88b912fe)))) (q (q (q (w 0x114023839892ff 0x2d1e09785149683 0x65e0cb8b6512fd 0xeb4503497f9042) (w 0x255a2b1c563160e 0x11c1d14a0781e6 0x14bc1074b57808a 0x12ec18482150fea)) (q (w 0x155459485650972 0x83e2aa8b4f0ac6 0x158e25c84bb0609 0x20322b2c1350739) (w 0x83a5a7c5210a5e 0xc1c0cb897f06a6 0x83e5838b10832f 0x83c4bfca9d0ff1))) (q (q (w 0x2a7c4bf420f8aaa 0x4ac1ce4a9f8aaa 0x218c2078a2b160f 0x25fc54f820f0fae) (w 0xd4044420f8aaa 0x1a437a816d0976 0x65c107885a8113 0x1d2a0cbc567060e)) (q (w 0x27da107c7710f8a 0x1f3c3e043078a72 0x12ee244865f0f32 0x5cc003870d0e7d) (w 0x35c0d980f50acf 0xf1c4ab837903f6 0x1b241b08393078a 0x1ad44e485570e1b)))))) (q (q (q (q (q (w 0x1dc6035896a8e97 0x6c0bb80fd12cd 0x20c16782d30152 0xc2403e83090602) (w 0x5f450083d48f33 0x25ae329864b093a 0x25fe0d18a0905fd 0x24aa17cc2f907a1)) (q (w 0x2b3418280fd0206 0x2cfc0d1492b80fa 0x27dc17a83d093ef 0xf423ccc7991256) (w 0x25ac3cc492b85a6 0x22fc45c81970f33 0x27ac054496b8fbe 0x25ac4fbc1e103aa))) (q (q (w 0x2bca4b5c7df117e 0x1b541bc82bd0c76 0x39c0cf816f0796 0x67e364836106f6) (w 0x231c464860d0ba5 0x2aac31d82150882 0x1b541bc89e70b82 0x20c46586fb0d52)) (q (w 0x3d407684f3010a 0x67c2ab855907e2 0x65c4e4874b06f6 0xd8435a88bd1172) (w 0x67e50988c50d92 0x1eda3a5c63705b9 0x1c2dd87150f06 0x25ac0cf88a29403)))) (q (q (q (w 0x25ae0b983ca833f 0x1c3424483ef0c5e 0x1e8436485570ab2 0x1f2c39f87150f06) (w 0xde40ff80070e16 0x255c07680f506c2 0xd541a180a88c5f 0x67c45c87270e17)) (q (w 0xf42386c8bf0fbe 0x754385471585e6 0x22fc3ef819f0e1a 0x13cc31786a8833f) (w 0xd8435a837b1392 0x1c3645e862f8d92 0x15f42d4867f0ded 0x67c38688a28e4f))) (q (q (w 0x196413a419f911a 0x1c360bd83d284eb 0xc2416980830036 0x12c4065473f8602) (w 0x18d4086849d005e 0x68c17f817d02f6 0x23123d0c97f034e 0x1e84167897f926a)) (q (w 0x85439f82f905fe 0x22e40cb8375137a 0x200407987df117e 0x68c0bb870a9413) (w 0x2a7e3ef88bf1427 0x1f7c45f834312fd 0x282438a8a9f12ff 0x14cc2d14a09832e))))) (q (q (q (q (w 0x228a54fc57909b6 0x3cc5048af392ae 0x2084446819f1002 0x65c3cc8820833f) (w 0x28263ef88bf1172 0x2cfe2e486a506f9 0x20843ef88bf13ed 0x189c4a049f79412)) (q (w 0x1aa436a837903fe 0x145a504c6c906c6 0x2d6e09785350af2 0x1abc35988cb1186) (w 0x3b42798a0896d3 0x155c1b1837b01ea 0x1ee43234a098ab2 0x1e5e24487970f9a))) (q (q (w 0x2da44e488bd1411 0x228c462819f16d3 0x1f343a749f793ee 0x1c1600382390e0a) (w 0x68c01d817b0219 0xbe43d04b6b834e 0x5f41e742f98e7e 0x2dac04282f5093a)) (q (w 0xe7217ccb1905f2 0xbe457943cf8266 0x22e40cb83751042 0x200407987df117e) (w 0x1b0c369473f93ee 0x2dae35285c88f43 0x282a5b6c6530609 0x1f7c45f88c503d2)))) (q (q (q (w 0x3cc57988210e7e 0x2ba239fc9f71002 0x284a4fbc6af1412 0x65c3ef873f0e2a) (w 0x1bec4f34715917e 0x2bce079837a9427 0x67c4628b691002 0x208438a88a306c6)) (q (w 0x67c4bf873e833f 0x18bc458419f9042 0x173a317c8f51136 0x109c22f4715884e) (w 0x65c46a87988e7f 0x25fe2b486f88f33 0x18ba5b4c2d50601 0x9bc153462f8f32))) (q (q (w 0x105c380862e8f33 0x18be0cf8a47033e 0x16a2523c42708c9 0x132426688f70e02) (w 0x18be0cf81970c5e 0x1eaa384c709000d 0x15bc4c5c4891316 0x2dc608c839496df)) (q (w 0x3c0868a17034d 0x65c1ba82f9002e 0x3cc40742f98c5e 0x246a5b9c8b112ae) (w 0x18bc5b94b7596c2 0x8a44a342f985f2 0xbe2317c36706ca 0x23da17cc19f1482))))))) (q (q (q (q (q (q (w 0x67c20b8a418e02 0x1c044f342f985f2 0x1c513873496e7 0x1a063408094944f) (w 0x105c5bbc701105d 0x2ab62288aac96f3 0x67e17c8b79033d 0x139417cc1190a15)) (q (w 0x2dee2bc85a696f3 0x2a9c36b4b7d8dfe 0x2e062d785de96ff 0x29122c4c4cd0b11) (w 0xc9456e41918322 0x115620f8454948b 0x114a33ac4cf0ce9 0x107c22b4453883e))) (q (q (w 0x162e266858a88af 0x16322c3c4cd0b0d 0x1074221458d899a 0x10fe20e843e8887) (w 0xa4a51dca3b120d 0x11c1474293808e 0xa460238290851f 0x4da4b2c32312c9)) (q (w 0x11409d4137808a 0x4e602281388277 0x1ca271c4c909c5 0x10c03840738086) (w 0x1d6021807480e3 0x702220c41d0881 0x133c19041c1899a 0x2b5630a8ad48643)))) (q (q (q (w 0x15c2269c4c109a5 0x13142b74571898a 0x197e263865e8adf 0x24ba330c4c70cc1) (w 0x1bc4c8492f8c0a 0x26ae30c89aa9323 0x27724dbc3ab136d 0xda450749dd8c36)) (q (w 0x289620f8a24941f 0x2292514c5f91451 0x7c45b948a59156 0x1846308897a95bb) (w 0x2aca4bdc8471641 0x148c5bc4ab38a5e 0x253e2fe894e9643 0x2a0a4d8c9bf1361))) (q (q (w 0x131c25d49bf8a42 0x165638085948977 0x18ca51ec6ff1479 0xebc4f146339606) (w 0x1c3e387800693c7 0x252003c713000d 0x1c8404a47138e4a 0x25639480948e43)) (q (w 0xdca392c77506e5 0x1e7c24443738eee 0x1ca63db85ba8913 0x1d5a2ddc7b50b75) (w 0x1f343b147578f9a 0x1dd63e687788ec7 0x1cba390c7cd0e41 0x1f3c3dd472f8f9e))))) (q (q (q (q (w 0x1c263e787088eef 0x1c923bcc7cf1405 0x1f2c3c747258f9e 0x1cc63e587308f1f) (w 0x1d4239bc7cb0e6d 0x1f2c3ad47518f96 0x1c3e3e2870e8eb7 0x1e223c9c7b10f25)) (q (w 0x1ec400347898f62 0x2563d88094800f 0x1c7a244c7b10911 0x1e0c39d471f8f06) (w 0x1d0e3c187428e77 0x1d523a6c7830e99 0x1e0c3b047558f06 0x1da63c187688ec3))) (q (q (w 0x6a20ec41d0035 0x107c00d448d891a 0x125e24b801a883f 0x6a3c1c8cf0035) (w 0x217400d479f919a 0x1ed6420801a8f63 0x6a3dbc8db0035 0x208c00d47bb91ae)) (q (w 0x1f2e46c801a8f8b 0x6a3e6c8d30035 0x22e400d47cf90ee 0x2106447801a9047) (w 0x6a401c8030035 0x5c24e401b91aa 0x3e007849c802f 0x127200cc0190939)))) (q (q (q (w 0x130c225449d8fc2 0x1136261844c8897 0x1e0a227c4c3089d 0x132c22a47838fce) (w 0x114e265845288ab 0x259222bc4cb08ad 0x12420f47e1808e 0x12763f3849c883f)) (q (w 0x1e7a42ec4cb1449 0x1f5c3d8479f8fc6 0x1ed63ea87b48f63 0x1eea3dbc7f30f6d) (w 0x1f4c3e247bb8fde 0x1f2e3f887ca8f8b 0x23423e6c7eb0f99 0x1f643e747d38fd2))) (q (q (w 0x208e3ef88228f9f 0x200a420c7db1081 0x1fb400d48038fa2 0x21de3608b208037) (w 0x208a447c6fd1611 0x22fc16982d7002e 0x22e645f82d7001e 0x194400c800f04bd)) (q (w 0x97e18282ff0c96 0x1d3c3cd86410471 0x21a466cacb128e 0x1e0c05448cf8072) (w 0x1f4a468c2cf05a6 0x60c24b48d3802e 0x23561b083928307 0x235e40b822b1061)))))) (q (q (q (q (q (w 0x2a246cc54f07ad 0x16cc35448db952e 0xd041a888da92cb 0xd4602f80ca8683) (w 0x251a46dc18307a5 0xf4a501c36506ce 0x137c0654a2582fa 0x2032584c06b1607)) (q (w 0x2012590c5250a62 0xf4a4becb2112fa 0x2c6400b4b2181c2 0x2cde1a58b3696e7) (w 0xeb42088b071525 0x8fc13e821296f3 0x19bc31c42d385a6 0x2e1638b87b29707))) (q (q (w 0x6c42a1856f016a 0x2b4420484070dae 0xabc0b34b878d86 0x98c1ca811102ca) (w 0x138437d86929713 0x138437d85ac9717 0x2e3e47a8948971b 0x56e15a815b0565)) (q (w 0x4ee0e180e30275 0x2e4648b86071099 0xe425c9c66f0bd5 0x89c1554b958d76) (w 0x130c395844e972f 0x99c10b82a68e57 0x2e6e1338aa29733 0x2e7643b85690de5)))) (q (q (q (w 0x2e6a5cfc7af0add 0x644694b9b84d6 0x6400b87c491a7 0x6400b899a9743) (w 0x283c5cd83909747 0x2e961f886bb06d2 0x1ec25d3c333080d 0x61a5d4c0170032)) (q (w 0x61e0d381a30202 0x2eae0038767058d 0x18245234bad8c5a 0x2ebe08481a6948f) (w 0x6400b800f1045 0x5c00787ce9763 0x13a427e4bb38032 0x2ea60078ba8976b))) (q (q (w 0x2ede274811301b9 0x2a8a5dcc04d054d 0x2eee0a8814b00a2 0x29da5d1c00f1745) (w 0x17825dec609084e 0x9bc2fe8bbf8b5e 0x1e3c2264bc18d7e 0x172a5e2c7131787)) (q (w 0x3d44a04bc7884e 0x3c00b88409793 0x2eca5e5c8950032 0xfac3894bb390fa) (w 0x195c2f54bcd87d2 0x88c5a44bcf888e 0x2e860078ba09693 0x2ec25dec52d1779))))) (q (q (q (q (w 0x4441d14bb1917e 0x15a42854bd184c6 0x234e00788d297a7 0x4321fac3f50dd1) (w 0x5c3da410d81c2 0x1ba25eac00f0032 0x95c1c14bd787c2 0x2f564238bd497b3)) (q (w 0x86c2d98ae30d51 0x13143724bdb86de 0x35c2b34bdd898e 0x2f863a281d297bf) (w 0x2f8e0d781b10dd1 0x13f427f84a50865 0x1c8c3c2870909d2 0x6e41fa4be58e42))) (q (q (w 0x15245ef43f58d9a 0x2f9e513812297bf 0x13f25f4c4e509d2 0x52a5f5c4e70a86) (w 0x2fb63668be307ea 0x101a5f7c7ab0add 0x5325f8c33107ba 0x10cc000804d0246)) (q (w 0x1c8434087850e72 0x7341ef840897e7 0x2fde19582a497eb 0x1ba45fccbeb0add) (w 0x9e436683f11532 0x1d625fdc7590f56 0x2ffe0158bfd8e12 0x300627e84a509fd)))) (q (q (q (w 0x300e026802b0555 0x251a602c4a70a01 0x25942194c0786de 0x1c1c49f878506de) (w 0x27f43544c09957a 0x302e2e282a493fb 0x1782606c04d02a1 0xf845d34c0f8b6e)) (q (w 0x40408488029823 0xa9401082a89827 0x91452f8018982b 0x1440e78150982f) (w 0x306e0db814a9833 0x1e6a60ec21b0b91 0x8ac59f4c1f9406 0xfe41fb8722967f))) (q (q (w 0x308e35a88709843 0x16a2612c1110739 0x1acc5104c2789b6 0x2df62998b7c9853) (w 0x2d3a615c3350555 0x2dee28e8b4d16f6 0x241a469c8ef11a5 0x18e24cec8e1133a)) (q (w 0x2adc1544c2d8cae 0x30be1d2839a956f 0xe4a618c0d70795 0x2f6c4a34c3387de) (w 0x30de07580f1186b 0xaa261cc0850979 0x1abc5f64c3b84f2 0xaac0fc82a8987b))))))))) (q (q (q (q (q (q (q (q (w 0x102620c947187f 0x8b41554c438106 0x15e437b4c45809a 0x2a403e8186988f) (w 0x1da0c3c57d0aea 0xafc17482e70956 0x112c2f044ab842e 0x312e0e787129893)) (q (w 0xe4a626c3a50829 0xa925cdc3911736 0x28aa627c21704ce 0x1ea2393c4170e4e) (w 0x313c4a387a9809a 0x314e600894098a3 0x263262ac5330b4d 0x39c4ad4c5791f2))) (q (q (w 0x3166430898c92b7 0x10ca60ec5b31839 0x2df44484c5b9806 0x1ad459d8a7f1136) (w 0x31760a082a696fb 0xbee1c182fb0821 0x30fa62fc05708cd 0x42400d4c61828e)) (q (w 0x2632631c82f0202 0x1345cd83ef07da 0x6cc1e34c6580a2 0x319409181b718cf) (w 0x26bc353869909d2 0x1cec3c2843309fe 0x1342978abd0e0e 0x31a61c683c698cb)))) (q (q (q (w 0x2a4a2adc79d0ab5 0x23822b2c4110aca 0x15c232479d8a62 0xbee1d282fa98d7) (w 0x31b635783e10dcd 0x31be48b86fb123d 0x1e8c02b84d308cd 0xf7c3908bf30e56)) (q (w 0x1ad435883c509fe 0x306434d86990d66 0x1aac6374bf38a5e 0x1b24312863d18da) (w 0x31b437d890098e3 0x1032639c4c711ea 0x31de19c8c75839e 0x31c45fa8c73131a))) (q (q (w 0x1b5436b84a90aae 0x231a638c6c917e2 0x4546044c738d56 0x1342b784e5135e) (w 0x29c40a581510dd2 0x1abc4c681d307e6 0x2af43a6852f187a 0x2fea63cc7790f56)) (q (w 0xdc427486a90b5e 0x13ea5fdcc45128e 0x2d40a84c7b89ce 0x31fe31e8c7298fb) (w 0x24fc618c3711861 0x2fec32382e3044a 0x2d461f82a90556 0x2340288151029a))))) (q (q (q (q (w 0x1abc2978c3d18f2 0x1efc3cd8779157a 0x6d40b947bf8912 0x1aa410483cb078a) (w 0x3c4279893f06de 0x2af43a187bf01d6 0x1bec46586af18fe 0x1b5c2548557118a)) (q (w 0x1b2463888bd0daa 0x320635589168413 0x2d461f82a917f6 0x31e4046805102a2) (w 0x1bf448d86af187a 0x100c47a87790f36 0x22725fdc7010a5e 0x10441d28c3d8d56))) (q (q (w 0x1aac4354c7986a6 0x1b9c1f88c791907 0x31e637e8abb0d5e 0x69a642c7011901) (w 0x29fc41a886f05f6 0x1dcc19e42fb8d5e 0x32261f883cc990f 0x3212645c3f10dcd)) (q (w 0x2f6c49f4c858c7a 0x1bf447a82fb157a 0x1e5a17dc0e70e02 0x3c417d8c79098e) (w 0xf2a17dcbfb01d6 0x24fc0b7836f057e 0x39c07580f10342 0x20bc48d8abd0f7e)))) (q (q (q (w 0xbec38086fd11ea 0x12a42ab8c850806 0x1b24104893b0dae 0xbee35589088413) (w 0x2fee36486d50c7a 0x243435783e115a1 0x2af42a189070df6 0x1b5c38b84a917f6)) (q (w 0x2fc45fa8c770daa 0x2fee47686c91182 0x241a63cc3a50821 0x8245fd8c858e02) (w 0x2fee312898c8413 0x2fc45fa8c7718da 0x1c0437d88751112 0x21ec25485571106))) (q (q (w 0x1b2450386d50dae 0x323e10c8708991b 0x243463686251445 0x324636489070df6) (w 0x32166488c851181 0x1c8c07480ef191d 0x2fd463b895706f2 0xb1a648c36317e2)) (q (w 0x151c1e583c7062a 0x1c4a387670f36 0x3a407782190952 0x255c1bc89c90daa) (w 0x324e1b186c914aa 0x3234476887f190a 0xce44c642098412 0x1024203862517c6)))))) (q (q (q (q (q (w 0x205435783e118da 0x12a42ab880f0df6 0x1b245f886d50dae 0x3222642c801100e) (w 0x1aac4084c8d86d2 0x203a64bc63d192b 0x8b453b4c998e02 0x32646424c9b885e)) (q (w 0x2fa2104c2091016 0x296453884ff035a 0x173a642c52f084e 0x17b264cc383042a) (w 0x327e3098c9d8516 0x22c2650c083034d 0x288c651c8b70df6 0xfa42034ca58412))) (q (q (w 0xfac2044ca78662 0x32a6653898d039a 0x155c45886fb116e 0x328a655cc771152) (w 0x18f43208cab15d2 0x32ae35588b29947 0x228c3ff88ad1946 0x52a651cca50412)) (q (w 0xaa2652cbe3022e 0x1c044584cad871a 0x328e1048ca3195f 0x119c45a84490245) (w 0x29c4269860d035a 0x10cc2e9805714b2 0x1cd43c2863b0842 0x22cc36a8a650f4e)))) (q (q (q (w 0x280c2ac87091596 0x1a84353836706c2 0x85411482190456 0xdfc60c8af315a6) (w 0x67a3d3c0f30a5e 0x32ce42c8cb186a6 0x21cc3d38caf1145 0x82445687ff1946)) (q (w 0x31562bc8c548413 0x25ae35384e912d5 0x23d44c6863d1901 0x542651c5590aae) (w 0x300c1e48caf880a 0xdc44a38173009a 0x25ac27f86a906de 0x2fcc38986810e82))) (q (q (w 0xdbc1e54bf38a5e 0x1c4c4a3816f196b 0x3c435588310342 0x18f45f980e701d6) (w 0x1b2424286270c52 0x2b9a65bc5590aae 0x1aac62b4ae78af2 0x1bc4336818698af)) (q (w 0x1f9441381878de6 0x155c65b898d097e 0x2fc45fa8ca30ab2 0x5cc65a482798ee) (w 0x2fcc07580f1128e 0x189c314863d0e82 0x218462c87130d02 0x209c2ac85570d92))))) (q (q (q (q (w 0x209e63b8bf117ea 0x328e3cd85b3128d 0x2084462818710b5 0x82441388bf0fbe) (w 0x155c4c648279276 0x2fc463b85591973 0x31b44804cbb97ea 0x32dc65d4cbd898e)) (q (w 0x32f463b8bf117ea 0x18946364cb78d92 0x1e6c61b87be9977 0x232c3578c7f0f2e) (w 0x1b244138cb7117a 0x1efe2ac85571276 0x31dc5f88bf518ad 0x52c5388c64904f))) (q (q (w 0x251a61bc52f02a2 0x30dc07580f10956 0x1e6c38b81d3065a 0x12ae55e874d0e3e) (w 0x13415f8371127d 0x6ac0a683c9078e 0x14bc61b81ad035e 0x6d41e2474d957a)) (q (w 0x251c1b782bf0796 0x1e6c3a680eb01e2 0xf2c06b814c857f 0x89449f837101d6) (w 0xcd461f82ab05c6 0x2af415f84ab00a2 0x190c31f8827117a 0x1b242ab85590f7e)))) (q (q (q (w 0x82a3a6c93b0a5e 0x251c132c2650586 0x1a9c35184e90b8a 0xb0e27e85011936) (w 0xdbc10d85b304c9 0xb0c07580f1128e 0x171405a82aa84cb 0xb0e028850102a2)) (q (w 0x1b5a3dfc6650ddd 0xffa3a6c6c90e9a 0x1aa41e686af0d6a 0x5cc1b785b9058a) (w 0x25439e87090f02 0x1aac41842c58e46 0x209e593889a8f03 0xda4632cc4d10ae))) (q (q (w 0x31fe6268b7d0d52 0x226c44f8459147d 0x1ac45be8a7f113a 0x6b45384cb78d6a) (w 0x45c6194cbf94b2 0x33066328c3386d2 0xda41f6c3ed1735 0xda452e4b9b890a)) (q (w 0x32de6268cb69987 0x44c06b83ff13f9 0x1dd4565837109d2 0x24421ffc23b0e9e) (w 0x23a23bac91713ea 0x1dd457589ab147e 0x246c4d588ea8eeb 0x21ba3bac775123e))))))) (q (q (q (q (q (q (w 0x1f5c43188690e4e 0x31941c6826f0eea 0x13fc4d784690d4e 0x14bc1ba83ff1806) (w 0xaa41558c3f0806 0x1e2421943ff996e 0x8ec5f4875309fe 0x9e432c85dc8eeb)) (q (w 0x1ce43c8875d0896 0x13fc4d786a30246 0x14bc3ba80011806 0xdc42da86a88003) (w 0x1d3c3ab8acb04f2 0x11a42788c030476 0xaac61f852f0002 0x16c42e340018552))) (q (q (w 0x1d765cd8c648eaf 0x1a6435a8c8518fd 0x136c58247758d2e 0x240446e88fd06a6) (w 0x1e264c68c5911ea 0xfb61b4809307d9 0x263462c8b2711e9 0x1dd46608c6507da)) (q (w 0x315a1f6c52f1936 0x3304632836914ba 0x26ac46e4775996e 0x130c43088f908be) (w 0xc4c25d47918982 0x74c65f843293fb 0x1c1c61b87470f0a 0x6b40a64a5d8ef2)))) (q (q (q (w 0x30dc52e804d03a6 0x297629787790e8e 0x6bc575c1ab078d 0x1d1c27f81d30d4e) (w 0x14bc3bc8c3714ba 0x2e6e35588f894bb 0x113c6268c6b16f9 0x30225f4c6b30d62)) (q (w 0x29dc5de84f116fa 0x1629780050436 0x31944a380511589 0x1e6c626800507da) (w 0x2182002c52f1936 0x141f6c8f5164e 0x190431e86c90aae 0x2632002c93b0c86))) (q (q (w 0xb0c3cd82651982 0x14bc27e84e70d32 0x2f742ee878884cb 0x130c26380910126) (w 0x1a8c273842704ca 0x13f428082c30d32 0x190c29786c9000a 0x1649d86410c7a)) (q (w 0x1e6c3c68be91869 0x3c4075852f0ef2 0x1b242ab84f907da 0x99632186410c7a) (w 0xb0e18d83130549 0x1b2449d82650dad 0x13a43544005800a 0x25aa1f6c37104cb))))) (q (q (q (q (w 0x1d7416287230e7a 0xda41e542c58806 0x1d1c39e8c6502e6 0xb14026815103a6) (w 0x2162c52f0806 0x2dc05a83ff1916 0x234028814d02a2 0x189c31483ed058a)) (q (w 0x33041ba87970c4a 0x1dd2000c52f196e 0x6000808f090a 0xb8c1128c31128d) (w 0x14461f82ab029a 0x1e6c61b8a5d016a 0x18fc5cd808d8a5e 0x1b242ab85590002))) (q (q (w 0x6002893b0806 0x1b5a162c78b0865 0x30f2000c6c90002 0x189c62686a906d2) (w 0x1e5c3c888f487ff 0x12aa1ffccb707fe 0xcd462042bf857e 0xafe3cd82bf00a2)) (q (w 0x13cc1ff863f1736 0x1b242ab855909f2 0x3c4075852f0806 0x24ec00280010dae) (w 0x636482090e9a 0x24344828ae71215 0x1635786b30d62 0x251c0268caf1889)))) (q (q (q (w 0xb1c1e483cb06e2 0x12ae1b7896487ff 0x3ec01480270b95 0xffc1e586a506e2) (w 0x241c00284ab058e 0x190c4c685450a8e 0x1cc425486c90c7a 0x23b404a87670e26)) (q (w 0x42408087d281f7 0xdd407d82fa87ff 0x2fc436486d50dae 0x3ee4608bf518ee) (w 0x1cc628e85311339 0x3ee000820901f6 0x2e9448289f51219 0x5440a5804d0232))) (q (q (w 0x258c432474d91da 0x2f843a6475d8c7e 0x330c619890711da 0x151c63482a88e9b) (w 0x5340a8855b016a 0x12a43ae874d00a2 0xda420188ed0d92 0x1b2462688970dae)) (q (w 0x1649d8907000a 0x23bc1f887271219 0x684415474d8fd2 0x241c3a683c702de) (w 0xda400280e70d92 0x197a002cc4d112e 0x123a6c7650f82 0x82400080fb0e62)))))) (q (q (q (q (q (w 0xf7c57584088003 0x311c09a89d2800b 0xe8c0888c29101a 0x1ff207dc8090fa2) (w 0x15c413180fb07b6 0x2bc1f082a9102a 0x2ac19c840d080e 0x1eac4078bf1131a)) (q (w 0xf2207dc8070ef2 0x10241b782c70356 0x3ec1ef8005174e 0x2fc44038abd0ed2) (w 0x15642ab86d5192e 0x202c40086c90dae 0x15a43578bd681f7 0x14745bd85a7102a))) (q (q (w 0x1b24400880f01f6 0x2c9c3fc40fb9016 0x1c9c40a41ab8c7e 0xf2640487d107e2) (w 0xe4c06b81b302e5 0x2af43a183c9078e 0x1ff435a83690356 0x155c2ac880f189a)) (q (w 0x202c36486d70daa 0x82400080fb100e 0x5cc65a87088003 0x18f45f980eb01e2) (w 0x263439e86270c52 0x31dc5f88bf50e46 0x21ec43a85570ab2 0x1b2450386d70daa)))) (q (q (q (w 0x6ae64888c081f7 0x3ee07d88ed10fe 0x23407580f1057d 0x155c36a86430c7e) (w 0x23636486d70ab2 0x220c0468b2710a9 0x3ec2018a0710f6 0x1d7436a408d8002)) (q (w 0x234476887f1926 0x4364820901f6 0x20345738812811b 0x27dc35986b1102a) (w 0x1fec4e48a09101e 0x4046880b100e 0x1f740c340018412 0x440f82091156))) (q (q (w 0x3ee31e8caa811b 0x1c9a0c3c07d034d 0x316a15fc8ab0fba 0x13a408984ff14b2) (w 0xf26297878718a2 0xf2419a832d1319 0x1e6c35a852f194a 0x1cc63218caa8793)) (q (w 0x24fc21980571731 0x1d763838abd0f0a 0x22da3bacc771951 0x22a407d8775011a) (w 0x15642ab86d51146 0x22b43ff86d71162 0x13a427f40fb8002 0x3ec39888588f13))))) (q (q (q (q (w 0xbaa07dc0010daa 0x73403b898d062a 0xccc20684070f52 0x1c1c38e808d10b2) (w 0x22a436d85591162 0x1ffc45688a318ee 0x1b0c45b86c70d8a 0x22c2398c00101f6)) (q (w 0x3ec36188b7011a 0x3184206408d8002 0x24fc04688590666 0x129c01480eb157a) (w 0x1cc43688afd09fa 0x1ffc456852f1152 0x1b1434f80011146 0x22c2046c0fb0d8e))) (q (q (w 0x3ee51188b7057e 0xe52398cb271161 0xdac5cc82670282 0xf2407580f1127e) (w 0x22c455e82bf116e 0x18fc45486d70aae 0x222c35a86450c86 0x1d7215fc0fb189a)) (q (w 0x2bf427e802901d6 0xafc34f86c70da2 0x190c3228c4d1116 0x3ec39888590c7e) (w 0x234456852f1152 0x23600087ff0412 0x1f7452482231965 0x21cc3d380fb9146)))) (q (q (q (w 0x445687ff011a 0x2366388c728003 0x136c104c6690d11 0x17dc473891d1722) (w 0x20cc08087ca857f 0x1e5c65d891e8793 0x23435588f9057e 0x155c2ac863b18e6)) (q (w 0x1b2416f86d70daa 0xafe303860b0c02 0x2464398c4511585 0x1bec3aec90f11ca) (w 0x4303808c8f23 0x2394228890e811b 0x1f7662a89128f4f 0x245426d85330b59))) (q (q (w 0x26323f4c91b11d6 0xc7c1af496591ea 0x17b4344868b09c2 0x2c4c462499d8cd2) (w 0x25924e9c60b1176 0x2632504c8690c7e 0x21b447e8a5d8c7e 0x2fc45fa8a09133a)) (q (w 0x18042fb89d318ee 0x32ec43749d38c76 0x2fd465e8a5d18b2 0x28263648c7717e2) (w 0x265635789950d11 0x232c46284db184e 0x17dc4e98a091176 0x274e31d86c90c16)))))))) (q (q (q (q (q (q (q (w 0x24ea3eec7dd0e31 0x1b5c2ab855913a6 0x436482bf011a 0xafe37d880e811b) (w 0xafc4e9cc111029 0x15a437b4a099002 0x2034272850914bb 0x2b0c22389d508a2)) (q (w 0x28244e98b7b0cd2 0x181c0468c9493a7 0x1aac5c8408d8002 0x1cc444849d58e02) (w 0x282635a8b3b113e 0x15a429988771221 0x136c613889d0b5a 0x1aac4738b91189a))) (q (q (w 0x3254305860713aa 0xbec0008607011a 0x2af2046c0010c0e 0x1c5c322863f0aae) (w 0x5c007841e93ab 0x311c4718c270aea 0x327432786490996 0x1f74334899d1586)) (q (w 0x17dc3598a090eba 0x107421b8016933b 0x28d423a86630066 0x114414585eb08fa) (w 0x245426d853314a2 0x29fc3f9890311d6 0x282635786b313fe 0x22124e9c9d31001)))) (q (q (q (w 0x311c4714a35940e 0x1f74334868909b6 0x1e443ae899d0ca2 0x246a3eec6b30bee) (w 0x1abc3ee899d9412 0x315444047dd8bee 0x15c444485090f22 0x1cf4636896b089a)) (q (w 0x189431487950f66 0x2fd44c687170e46 0x12a42ab8c7717e2 0x21ec43c88751106) (w 0x1f7450386d50dae 0x182c30385f7146a 0x1e4629786c90c02 0x315426687eb0e4d))) (q (q (w 0x1c623eec6fd184e 0x17dc3ae87dd147e 0x17dc35786b3133a 0x15a437288888ebb) (w 0x1a242d48a3d0cae 0x220c31d84db0e02 0x1f6443e8879110e 0x28d43ae8a070daa)) (q (w 0x182c30385f70f22 0x8223aec6c90c02 0x27dc40a4209857e 0x1fe43288209057f) (w 0x203c26d880713a6 0x180440986071022 0x82630588050bee 0x203c1048b1f057d))))) (q (q (q (q (w 0x8263ae88070ff6 0x21920d5c8ed0355 0x241c0d589ab14aa 0x202c43f890911c2) (w 0x182c303808d0412 0x19245d1408d8002 0x309c34485750c9e 0x136c45586fb0cd2)) (q (w 0x2f3420341ab9162 0xdec114829f1406 0x22dc07d8c7706fe 0x1aac43980f30356) (w 0x1ffc45988a7116a 0x180404688a9115a 0x42fb86070c16 0x2362918a828003))) (q (q (w 0x210207dc5231359 0xf220d5c81d0212 0x1b5a104c8330212 0x1d0c55e429f8aae) (w 0xf141e3862902e6 0xf261e380d7057f 0x1d0e2e386a309f5 0x25323aec327051d)) (q (w 0xd4c20d47918c86 0x14245e786e48fbb 0x1aec374494d8d72 0x19c4378496b87ce) (w 0x267637d8af88ce3 0x2cd24d6c5790a25 0x29324e9c35509b2 0xdb438449f7844e)))) (q (q (q (w 0x1a843734a3586d6 0x28fe26d847e947b 0xe6a541c1bf026d 0xf9c1c94ae784c6) (w 0xd6c5174aeb86c2 0x2c4e10882da945f 0x2c4a58fc23506f9 0x135425e4b138646)) (q (w 0x1c243c6844a89ab 0x139427485e1166b 0x72c0b646998d32 0x1ce40904b7b81ce) (w 0xe541c8870f036e 0x2df6364888a8e1f 0x2982129c253157d 0xccc4fb4b9b874e))) (q (q (w 0x42c005810e93ef 0x10cc49f878a8217 0x2ef622485dc821f 0x17725e7c5af1165) (w 0x44428a4bd78d46 0x2fce272850897d3 0x4da608c4b30889 0x146428981c701be)) (q (w 0x30d654984129863 0xe8a61bc6690be9 0x10842e34c418516 0x311e01480f8988b) (w 0x1b5a62ac69d0da5 0x33c08f4c5b8aaa 0x319613185e298c3 0x31a61bf862f06f5)))))) (q (q (q (q (q (w 0x31ae1f483eb1319 0x1792636c22b0b9d 0x75c61a4c7184c6 0x31fe5b58378986b) (w 0x1c2450180e906f5 0x280a642c7230e26 0x32461bf837901de 0x53a649c69d0b8d)) (q (w 0x3c43844c97995a 0x32a60a68ca581d6 0x2bea656c0e702a1 0x32be35f81190892) (w 0x32ce31e821b1281 0x1c8a65ac6a70a19 0x12b42204cb7946a 0x32f614c814c9977))) (q (q (w 0x330613582671291 0xde2662c7ab0ae1 0x18fc36a4cc78442 0x7e41bc4cc98d8a) (w 0x33361a7868a9997 0x13ea667c427143d 0x11242844af195e2 0x5e60bc855299a3)) (q (w 0x1bba669c6690de1 0x335e2bc8cd58df6 0x2b0a649cc930da9 0x78c49e4cd98c1a) (w 0xe425b844099b7 0x93c308830919bb 0x1d745544cdf8ca2 0x1bf4378475d94a2)))) (q (q (q (w 0x338e0eb80a899c3 0x17b2672c34f14bd 0xec41594ce78cc6 0x198c5544ce986b2) (w 0x338e0f38ce29553 0x251a675c2310675 0x8ac6754ced8442 0xde435285ca99d7)) (q (w 0x33c6352895899df 0x11a42318525089d 0x33ce1d7839a88c7 0xc3c2ef4cf5850a) (w 0x6fc0b44cf78626 0x4ac0b54cf982da 0xf9c5684cfb875e 0x26b622889ac99fb))) (q (q (w 0x10c2339c6730de1 0x1b52218cacb0f0a 0x8c432183790d42 0x33863348ce099ff) (w 0x328a1d0c12b0741 0x8441584ca38b62 0x13fc35185c69a03 0x190c1188c7e9a07)) (q (w 0x1b1431e86d49a0b 0x342655386d29a0f 0x2da265eccbd0729 0x88c41d4d0b8c96) (w 0x144c29a81369a1b 0x107c3e685790a36 0x2e8209bc0170032 0x31415b48299052))))) (q (q (q (q (w 0xcc2224ba18566 0x179e2f384548067 0x343e0b3802f02d5 0x1bca688c07502d5) (w 0x70c09c4d138aea 0x345603682ba8273 0x1bba68bc06f0575 0x104268cc4cf099a)) (q (w 0x12d42224d1b99c6 0x20c268fc4791a3b 0x1eda690c7bb0202 0x1a4a691c24104a2) (w 0x95415d4d25896a 0x1b9a694c0671a4f 0x34ae35b83e90cba 0x1d6c2f2820104e5))) (q (q (w 0x1c4c31e86590c62 0x16bc35b86c3131a 0x2a40e183d28403 0xe6c1408d1b06ae) (w 0x38c09c41c3873a 0x18c6142839e8273 0x17c696c24d0575 0x4e41ec4d2f869a)) (q (w 0x20c40848d209a63 0x34ce31d868a9a43 0x1096212842b1281 0x2a562fd85af1529) (w 0x146a69ac17b0349 0x17ec5df4d378266 0x26c03989b6977f 0x114e02484529a73)))) (q (q (q (w 0xd1469c80310565 0x31121a2c9b70502 0x109c27f4c458c76 0x2f5e5eb850c9a73) (w 0x236e00a800b11b5 0x32c25e818d0309 0xc417882f707a6 0xbde03d800b007e)) (q (w 0x34ee2d785fb0b91 0x240c00c80170f6d 0x1c5c3d985709a7b 0x10ac11a85ca9a7f) (w 0x15402789489a83 0x351616b83d69a87 0x2f1e2d785fb178d 0x32da6a3c1e51069))) (q (q (w 0xa4265bc051009a 0x14e451f4d498422 0x240c0078d3c9a97 0x20c0bd87b69a7b) (w 0x2da26a6c1a70342 0x12422a4b69848e 0x115e024845688ab 0x233a42ec04910b9)) (q (w 0x11c2f348cf896e 0x22ae4558ba28bcf 0x304a5d1c8631751 0x184c5544ba9820a) (w 0x304e2908c289553 0x29ea614c61d1a51 0x19345b445fb8bf6 0x2da61b68bb694f7))))))) (q (q (q (q (q (q (w 0x1d725dbc6c7053d 0x194c672475d8c1e 0x32be28f8cae99cb 0x27421a2c3ab0689) (w 0x24044c649d18a6e 0x70e1d581c29a53 0x1b925ebc6bd17ad 0x13145b146b98d72)) (q (w 0x2496360892496c7 0x1a62393c7010e4d 0x133c2f746998d46 0x4446d4d4f8996) (w 0x2da60758b6891b7 0x154a66fc34f19bd 0x198c31c4d5182fa 0x1a2a6a9c2d70c96))) (q (q (w 0x1aec5754d558cda 0x1afc137839495d7 0x18245cb4d5786c2 0x356611f8ad8972f) (w 0xe723a2c74503a1 0x8644a34d5b875a 0x17f43c84d5d8452 0x247c1f3889c9abf)) (q (w 0x1a0439c81229ac3 0x3fc0f28ad68247 0x359603c81a69ac7 0xbfa31ac63507a1) (w 0x157c5e54d67859e 0x187c2714d698aba 0x2282271c68f0d16 0xd8c4b44d6b93f6)))) (q (q (q (w 0x35be04a87c69adb 0x1b9261ec6431879 0xc226b8c6e9063a 0x24cc44d4d738106) (w 0x35ac3328a389267 0x1c046b489331456 0x24ce3ed88951136 0x23dfc6fd0f7d)) (q (w 0x29544384a398766 0xd6441d888b1472 0x28e642b8417082a 0x28e46b4c7011135) (w 0x28e649981a102ee 0x28ac6b5cd69082d 0x28e63ed88951472 0xdfa6b4cd690829))) (q (q (w 0x2d2c6b54d758462 0x255a5a5c7db112a 0x222c51c8d6b81ce 0x441d4d779696) (w 0x35dc43881050762 0x2d2c6b48a391266 0x109c2958d029267 0x288a5a5c6051473)) (q (w 0xd7420b4d698c76 0xde417186d49aef 0x24ca6bcc3630796 0x7ac44d4827904e) (w 0x12c43454827904e 0xb3417f49338d22 0x35f610a83829af7 0x315468485c901ce))))) (q (q (q (q (w 0x2ed60758bb498ab 0x13f26bfc0f11935 0x2c40a84d8181e6 0x2bde2488af69b07) (w 0x14225cac3f11729 0x17842f186a30dc6 0x1124360852512be 0x97a6c2c60304de)) (q (w 0x2a6212fc3050ca6 0x8542e44d8786c2 0x362618282ff0c76 0x31826acc27f1ab1) (w 0x289e07a80ed144e 0x362e35286970721 0x363642486071211 0xe3a6c7c1971181))) (q (q (w 0x221a1c7c3970d36 0xe0a1cbc91d0456 0x1c2c5b64d91820a 0x364e07a8a0296db) (w 0x365644286071071 0x20a25cac3691729 0x124c24a848b03c6 0x366668c89029b2f)) (q (w 0x133437c8d691205 0x44c1ca4d9b899e 0x1aac43e4d9d86da 0x20a40f585a89b3f) (w 0x133424586d30aaa 0x1b0c24984950992 0x368e37c89029b43 0x8c45144da58d86)))) (q (q (q (w 0x353e30a8d4e9b4f 0xe526d4c3371319 0x144c4794dab819e 0x13342678da49b5b) (w 0x36be1378b949b4b 0x10426ccc6af1b31 0x36c61d686851b2e 0x36c41d68d970829)) (q (w 0xaac1118d9e9b2f 0x23ec30c88df00ae 0x240c1958da10c86 0x1c041a988631a32) (w 0x1a3c6cb88090bee 0x13246cd84cf0e02 0x367e35588fa9b2f 0x365c47b4db18c86))) (q (q (w 0x367c43e4d97917e 0x17dc15282270446 0x367e1a988630656 0x28a2283c5070bc1) (w 0x9bc6cf4db38c86 0x367e44a860d11fe 0x190c68c8da11205 0x218c3808d9f11f6)) (q (w 0x23dc380868f06a6 0x366c26484cf1b2e 0x92c55f4d19917e 0x93401a8308957f) (w 0x35ce1268d729b2f 0x211c1ac8a410d1d 0x132426788bf1a32 0x9bc1c74a419b36)))))) (q (q (q (q (q (w 0x367e2138afc9a33 0x335626684cf19a9 0x1a1420681cb0b51 0x1a1626484cd0656) (w 0x23fa6d0c62516c5 0x186430688df177a 0x189c312863d11f6 0x7942d24db58bee)) (q (w 0x18f43ba88090a6a 0x133447986ab11f6 0x155447b84bf0992 0x36de6d286d70952) (w 0x91403a8b170f05 0xc1c0d38383006e 0x20240f281050752 0x13346db8db50eea))) (q (q (w 0x12a414a84bf013a 0x1b5c2aa8cd51206 0x218a3bac8f71b4a 0x155c41487751b62) (w 0x122c36a86d711de 0x1dd66d28493092a 0x1abc6cc86fb1205 0xd3c4e688629b33)) (q (w 0xc026d8c61b11f6 0x42403987831a02 0x92c04e81050202 0x218c12583831052) (w 0xe9c47d8db1139a 0x1dd4423861b0c3e 0x366c24984950916 0x29046d288f71b32)))) (q (q (q (w 0x2f8c05a898c8eeb 0x189418984a90a86 0x1b9c5118ae90812 0x1b0c1f389890dd2) (w 0x1e0e25f8cd51206 0x23dc6cc8775112a 0x2ba46d147759482 0x15ba4e6c4cd099e)) (q (w 0x36d437386e507d6 0x251a680c79b0c4a 0x1e6c3cb8a03198e 0x169429a88f31b6a) (w 0x155c414880903ca 0x122c47780ed01e6 0x124c24a84c9099a 0x12a42aa82df097e))) (q (q (w 0x331e66a89031446 0x1eb436184bf1a01 0x234469b88f29a03 0x178404188df0892) (w 0x9cc18083090c3e 0x1b94115865f108e 0x150c32388291ae2 0x1f0c3af8d01090e)) (q (w 0x280c10a80070f7a 0x22ac352836506ce 0x331c4ab837b06fe 0x27424a84cd0916) (w 0x1f9c2658493014a 0x1a1416f85f71b36 0x1b0c3c188950aaa 0x33544818a230952))))) (q (q (q (q (w 0x122e2ab88ee814b 0x8d41148b6711f5 0xdfc07a88ee8927 0x23dc6cc80a50926) (w 0x29043ba887d139a 0xaac1f58d42814b 0xccc1b28367080e 0x237c653822312da)) (q (w 0x23ec30d8619108e 0x12fc66a8cff1206 0x29443188f70bee 0x296520877510fa) (w 0xdfa249c69d0bbd 0x49c1cf44958446 0x23bc2908dac8d0b 0x1dd626584cd0a3a))) (q (q (w 0x10342aa81cb0b49 0xcac26484cd15d2 0x353a266c903117e 0x17fc2334783850a) (w 0x2dc3c188ff0892 0xfa444a898d015e 0x2f8c20389891992 0x2ba420685590aae)) (q (w 0xd3c43186c3097e 0x13246cd868d0656 0x1e0e46f88ef099e 0x177431385af0f2d) (w 0x1b5420385590dc6 0x142436184bf15d2 0x2ba42ab84e50892 0x1ef42f588fe8f7b)))) (q (q (w 0x240c6cc832b0996 0xd7c16f860b0df6 0x1dd404e868d014e 0x1a2438088bf108e) (w 0x1e0c26784c91b36 0x14e447788f311be 0x240c3ba84cd0a6a 0x1c046cc86fb117e)) (w 0x294344868d11ee 0x27626784c91b36 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8117405154332609019945),(2,549474892626935839),(3,222653386473476),(7,1053962173398220933),(11,1053962173398220947),(12,1053962173398220963),(13,123156175143044),(22,4706014259377751952948559950749830),(25,125358017388681),(45,193140408490553001469529890820),(56,756688309946753156),(57,900803498022609028),(58,900812294115631236),(68,300845505733192607123278528083850012336273),(70,414379000178352148),(74,1824000733125787664),(78,1695897),(82,1908943),(89,3837319124235667931153),(124,3099206139966084235268),(125,391859901389021204),(133,98966516727957),(134,810733155279609988),(135,30225949719762041823182852),(145,212949262803023434589264822288),(155,42373889006630359676255567456345555030),(156,117658147291287),(157,117659959255191),(173,70124191552762045392953493),(188,999920078253449373),(193,8080516166485946712196),(195,8117346603139205333137),(200,121506639339669),(203,121501739647029),(207,53199119357142800555049013),(213,6715430083433273114678),(224,1004400035360940166),(225,62266800995639601359200390),(256,1416237533225195052924974868279543062038036496),(260,1035927430970384486),(263,2498849),(297,1031430429688012948),(303,539804123449756548447537004684),(306,4501537032622934736915),(314,727947130590235460932083179554),(327,819750800968704162),(328,1035923583082487970),(329,1035927981531652258),(335,8188026965),(351,20272937941219549022894557490112086034),(353,499956736397221924),(354,15052993565896005427204),(361,842273747243442339),(375,737829794609565677363315097612),(379,36225682133948456856493475803564220549),(380,35666780062882019517325337),(381,12147523668),(387,8302034753246343725209),(400,1076457628526428294),(416,510089633756252594936701231238),(418,70125077104573321095487640),(424,62870636635070970534658181),(441,122103647846613067556470802),(455,34088551759894),(459,8486529193584326156325),(464,828762947891486873),(484,20272937941219549022894557490112086039),(487,118209849516179),(502,4501537032622934810643),(506,572022027821768727),(511,815240603533221972),(526,887298196832829572),(527,109412279795844),(530,262473817026211141840735059986),(536,25390246441303525124358148),(543,125358017413317),(544,112163609419908),(545,125357748953220),(546,125358017388676),(549,179226167279687),(550,179227241021511),(551,179227241136199),(553,14362935495),(554,15436677319),(555,15436792007),(561,98531291680770756681695240),(580,1824016129241759820),(581,13892296795),(582,923326993851793540),(585,4538430527368699109414),(586,29140078370836),(587,986377388634980484),(588,1058434982672908420),(590,128657491853447),(597,4501537034272000925731),(605,4095654622005155168302),(617,184723389906960),(618,8707854107422362206348),(625,633897239908253892453684551824),(631,1153052361323290800),(643,292185285143130405016711774231),(685,3911128627875431432268),(689,995408229403304106),(690,532376483693695647009368965254),(691,3320567072149536391172),(695,1576312102422495262),(696,1576329145188302878),(707,1008928926708973726),(708,139653010940059),(709,1144037465621446814),(710,1144036915530088606),(711,6383294111765882896529),(712,8412471985915394564120),(714,77077323030674559485616262),(718,531458844581601318),(733,14905446649199623692322),(755,128106528039079),(761,130857454854279),(765,486445391383535689),(776,8707903660212067082409),(789,499958389490360388),(791,1787958192547110949),(792,1040432681274646678),(793,633895425966095133300089233584),(794,15906726075),(815,1648378493627318318),(816,1648386740300103726),(824,140754603040943),(825,140754603008175),(826,1144045712696983726),(832,1805986334616305680),(834,828762947891437715),(844,257522661147534504764931063812),(860,572024230268092503),(885,69826371108926),(886,396363501016604692),(890,62870636635070971071570060),(898,30224768984008544149979140),(899,1751958535203831884),(900,216056316706820),(901,927838841628508294),(902,12550643859),(903,2393537275542229060697059556999172),(904,1806001730732277836),(905,1783468336479453200),(906,3984965149813551734820),(907,1842015131635269648),(908,126457260343401),(911,3350797),(912,1751943139087859728),(913,1765453937969971216),(914,118779101842672837326028818),(915,77077323026170959858237574),(916,15053020601789300105250),(917,3763523139640452431888),(919,3219733),(920,1148545463832207561),(923,3252503),(925,3350807),(926,3219739),(927,31435797948646749693878342),(929,32644834507276465109377092),(930,2877899259225504415760),(933,1076462577201275042),(934,1346637318593495086),(936,3252517),(938,3350821),(939,486447590608248900),(941,3252519),(942,69823915659915026832359586),(944,3350823),(945,3186987),(946,3219755),(948,3350827),(949,23575861470594267242283024),(952,60755016468759768793817233),(955,3219821),(956,1769972933713313868),(959,311984466277949306299178270736),(960,12147982436),(963,3252549),(964,396363501016350739),(967,3252551),(968,468429893160771625),(969,3318087),(971,32947139744651717431099436),(972,3837386668332527419400),(973,1783483732595425356),(974,109957136154649),(975,900808995714924616),(976,8523710556),(979,1040454672580264008),(980,3837138964855463813125),(984,774708206148550700),(986,756693807639068712),(987,1144003375592931454),(989,1026909785281298532),(991,140203504943297),(994,89070912028804),(997,1035916984536039526),(998,963859390498111574),(999,810737003167514676),(1001,89070240825428),(1006,1153027619828375712),(1008,126456052408487),(1012,77380624392205599041568840),(1025,729666712316706840),(1041,864780198695960640),(1043,106115087179830),(1044,128657491853468),(1056,819744202422255670),(1070,128107467563177),(1083,423386199433338905),(1095,77076621928288521381191814),(1106,1053966022695403578),(1109,1053962173263855674),(1116,65893984305373307922112576),(1126,18112881600840248593723887170487468036),(1127,108312365498509),(1129,128657491853396),(1130,531458844581601302),(1131,1026913084486623269),(1132,121510733242538),(1133,14698373267),(1169,123159665246297),(1170,3468384250457521315862),(1171,4058752127206357917737),(1172,3726656682439264059465),(1173,12550774947),(1174,8523224525002375504008),(1175,900820541996081253),(1176,17181958319),(1177,1153052362061488304),(1178,8301962670360853979270),(1179,17114603742),(1180,23575861470594267242307614),(1181,884795),(1182,9445602257235738886297),(1183,224852409729028),(1184,32039854985043495507607556),(1185,3691421716),(1186,3959857188),(1187,218255339962372),(1188,23575750736078931398623236),(1189,1026915284316102803),(1190,574473998380521677947751030866),(1191,486445391383207977),(1192,1153027619627073705),(1193,8707655931444088512657),(1194,71335257271255916770336908),(1195,3959857172),(1196,55528894382121),(1197,887291046114533458),(1198,11073396786),(1199,463904850171019305),(1200,8301962680807086891142),(1201,140750441783456),(1202,67703757013528611200942096),(1203,716157013416116371),(1204,55528894382125),(1205,572024229194113079),(1206,29140413947945),(1207,1810540),(1208,1941725),(1209,1049448671051579432),(1210,4058752127205888016406),(1211,12550660253),(1212,8301962670360853946502),(1213,1053966022695256104),(1214,117661167190105),(1215,17114710111),(1216,9445777926758532939921),(1217,35667370430758769427669033),(1218,1004372544080232558),(1219,1071983720276500646),(1220,69823350890544),(1221,1580821749363753036),(1222,32039854985043496313012240),(1223,4686022498754260066359),(1224,8449514108801221181593),(1225,833265447134036008),(1226,77379960363496781145694330),(1227,1049449226176331828),(1228,8301940162809621061767),(1229,837758600931737658),(1230,17114685665),(1231,95668115996756),(1232,8560302678878136615048),(1233,833258850064269364),(1234,69218419556783805007446152),(1235,97318120980524),(1236,8707908161613006905520),(1237,1031448023216431277),(1238,9408879932815349309641),(1239,47834460618772),(1240,70126110225834137407783044),(1241,4706083584322330994628697533776004),(1242,7600927850414539522182),(1243,8560158545546373832840),(1244,828762948092846230),(1245,828762948495548566),(1246,30240126828564),(1247,50583374045204),(1248,574469467638996418572978274436),(1249,56631627382820),(1250,70124191579785292424700040),(1251,8412580045369423429668),(1252,753723),(1253,8560284664479895593158),(1255,8523653165),(1256,1040449724912951449),(1257,1153052360249286801),(1258,269899039225816738649667256336),(1259,8560118012050081652872),(1260,70126146975189502417723528),(1261,557138004857645290602078904473),(1262,1031425481348817032),(1263,8560118008751278309512),(1264,8707705472689861066915),(1265,7600882810019145449606),(1266,8560118009301034098824),(1267,9445746396615218036889),(1268,6778748973),(1269,12550791341),(1270,68009493651589786521206920),(1271,17114341551),(1272,7969822190145161560087),(1273,9371810715761507786807),(1274,140754602959063),(1275,3800484178484351311913),(1276,8633918495295444107418),(1277,1810559),(1278,4095654622005155168305),(1279,17047535735),(1280,32040297805993100722716676),(1281,218256615301124),(1282,842259452048605331),(1283,46733204037657),(1284,9371990950467184025672),(1285,7600900826616946622598),(1286,753715),(1287,69822948237334),(1288,8818588603513530818696),(1289,9408852908467798933657),(1290,9445881511201578803369),(1291,7600900826616946598022),(1292,69825297104947),(1293,571991241496346666),(1294,396363501016621076),(1295,382846105064742937),(1296,4353854988144777797654),(1297,1040492),(1298,14698373277),(1299,210466129132587454921537937429),(1300,59380540940324),(1301,927847637989965958),(1302,1071984270166646953),(1303,927838841360072838),(1304,10805059646),(1305,8302025743848535761049),(1306,216057726263300),(1307,129208187412678),(1308,3984965149813551734804),(1309,15034138713),(1310,572022031244574771),(1311,8560302678878136598664),(1313,1153027618821578897),(1314,131403183644834),(1315,30528623955072464741277704),(1316,46732801245209),(1317,3800358072196287201288),(1318,3800484172986323378212),(1319,59380608049188),(1320,1040457422434017446),(1321,968375087236694169),(1322,32439150157865),(1323,486445941139406884),(1324,328785314464317460),(1325,128655344099495),(1326,140754603065439),(1327,8707786537483153735837),(1328,101167352062115),(1329,9445795929614049476777),(1330,3247009808025748152345),(1331,8117490725474308169876),(1332,100616656593046),(1333,118209782292633),(1334,995415928669397190),(1335,3246955742287815188500),(1336,3136275277845557878804),(1337,118209849516185),(1338,3726638667490998689812),(1339,31435797948646748888268820),(1340,972895730301067417),(1341,1058471818326024355),(1342,414379550068875332),(1343,17047142519),(1344,463906499706937385),(1345,819743653069250706),(1346,127005942538409),(1347,9445795942808457650352),(1348,1004422576154566802),(1349,55529297059881),(1350,35737148137504),(1351,4353927054535982620742),(1352,1153051260939010159),(1353,7600927850414807957638),(1354,4353895527688249614374),(1355,102815747006621),(1356,391847256133091353),(1357,752158315597078536),(1358,50583239565337),(1359,9445881507354093740233),(1360,101167351906343),(1361,193135270555792614949463916548),(1362,3691421732),(1363,553993337607725076),(1364,129208120172745),(1365,31133492715770148257153028),(1366,574474001664461016664517189785),(1367,7248511027),(1368,46732935602201),(1369,382835107532316680),(1370,531454996156563478),(1371,6752183928099627671560),(1372,1941596),(1373,139650124464228),(1374,1837526928123871308),(1375,869294245496037524),(1376,869295345141883030),(1377,140203303690438),(1378,3246874668697624141832),(1379,5571448183400665071686),(1380,70125113957525223174881433),(1381,213857293451268),(1382,8117346601489669456017),(1383,544755883865138966982951075974),(1384,69826907979838),(1385,6174449684),(1386,15503581353),(1387,8117409653533988520083),(1388,842268249215500451),(1389,9408902454662783312048),(1390,1013430875927879833),(1391,118761685434463),(1392,1153043563283464256),(1393,3837377677628765667349),(1394,1153027619761234080),(1395,12349530151),(1396,1040476),(1397,571992890495377430),(1398,140200686059680),(1399,1148524020200874137),(1400,486439343197167684),(1401,46732801359897),(1402,123157516558372),(1403,15772418269),(1404,17181958379),(1405,4353827965997123420182),(1406,50583441154116),(1407,1153027618821636249),(1408,140750441750688),(1409,7416383839136319111304),(1410,9445881510651823202480),(1411,101167351980185),(1412,7416383839136856023180),(1413,1013420427010170904),(1414,9408852906269715390617),(1415,101167352111273),(1416,1153027619761160345),(1417,128654404575399),(1418,30240126902313),(1419,55617339931263982684496008),(1420,15772115117),(1421,109962438172777),(1422,17114710241),(1423,454892702778163205),(1424,12550578323),(1425,1026913077574344741),(1426,1044961020786090153),(1427,123708011552928),(1428,14832853179),(1429,50583374045252),(1430,1040453574210543817),(1431,55529028624425),(1432,140754602934447),(1433,9445881512850846253229),(1434,3173164278886158188548),(1435,869289847181017241),(1436,108308070064213),(1437,14362787959),(1438,65289410679062857581273236),(1439,3984965149811403989012),(1440,12349530247),(1441,463904850171043881),(1442,130307162087642),(1443,8191327264457341984921),(1444,1026915276597567525),(1445,486444290798067732),(1446,123155503587413),(1447,117657945448533),(1448,1044961020786090148),(1449,102816082665626),(1450,8302007728899599098009),(1451,1499271),(1452,140200686059696),(1453,1148541614467506329),(1454,29620711947609596695445539),(1455,123158724812885),(1456,140200685994144),(1457,38387305910397901178519568),(1458,123708011552925),(1460,382836206641291283),(1461,486445941139071012),(1462,62267243654439828041334918),(1463,32040039506532928642973726),(1464,4353823444802960932889),(1465,8043708269823339634835),(1466,1008912431215542398),(1467,17248559260),(1468,62266800977619704687566982),(1469,7969822186295729070101),(1470,102266796204086),(1471,50583441154068),(1472,4353927054535982620710),(1473,1148547663124029610),(1474,1580806353247780880),(1475,38387748591718325021032494),(1476,4381418948600595886251992049705010),(1477,9408902454662380519569),(1478,9408852908468805566609),(1479,67701543152012896275398660),(1480,125359359328361),(1481,1148547113166889158),(1482,69822948237350),(1483,3726571092053426774024),(1484,3837170490052855488520),(1485,100617462030499),(1486,9445881431478730416153),(1487,1801492083791020062),(1488,8560118005452542083217),(1489,1053962173263740972),(1490,314460346208932596312183013380),(1491,35738289020969),(1492,815240603533221912),(1493,32038231518424479794610180),(1494,33549388792942766262992900),(1495,8117382631936224231557),(1496,1053962173263904832),(1497,1053962173263806516),(1498,414379549934166035),(1499,745557),(1500,3837107435809445978117),(1501,14623090117770467913338498048474644484),(1502,35667370430758769427931209),(1503,4353895527687310065702),(1504,463926291654434857),(1505,218259903807559),(1506,30830486416546751565774864),(1507,463926292661215268),(1508,2150158272886700134576970151403538),(1509,1053962173263822902),(1510,14610393306415957008400),(1511,1026922976534880314),(1512,12281241623),(1513,8227779330014840504342),(1514,1053962173263708200),(1515,33249297426088779860983830),(1516,828761848849531013),(1517,2474746156930573076588095393259541),(1518,69827176611919),(1519,3505034512886631948292),(1520,2877980331165824040976),(1521,572024230804463647),(1522,136127570000526976178834296865758761844740),(1523,25993897523213369436422148),(1524,999917878962077719),(1525,427891998285537300),(1526,38387748600715076633305108),(1527,1765463286772056094),(1528,35738087710761),(1529,4353854988144777797702),(1530,35738087579673),(1531,797194311400996900),(1532,105784514494018109514694676),(1533,274855635270704175495799619600),(1534,162180246945796),(1535,1328599825708761106),(1536,396363501956341780),(1537,3837233542096906035205),(1538,4021804587618616844308),(1539,1787961491081805828),(1540,1360506088001651258648640794274103314287312900),(1541,32947065962167475334619174),(1542,3246811622151467204613),(1543,4353900032386247475235),(1544,125359158239364),(1545,51682885672982),(1546,468400752277372933),(1547,4787228088294237820824163638861981),(1548,3246919713490326421521),(1549,3246910701343672049684),(1550,486445941138989091),(1551,32039854985043496782946308),(1552,14462819353826146312208),(1553,100067638698036),(1554,12349530135),(1555,9445746397716005068960),(1556,8449514110450958409861),(1557,3837125451857222836232),(1558,129758144053359),(1559,106115154485414),(1560,7969961822626277163157),(1561,531457195313979417),(1562,633887566915096824052733681798),(1563,140203236311206),(1564,71334740861516989100040349),(1565,5963285945831363328468749115473928),(1566,819754645299052589),(1567,468400752277348360),(1568,127005875265686),(1569,59243748473242993550229637),(1570,1067461420562292834),(1571,3099363771450801692690),(1572,807172572763133262769930436646),(1573,119686534126683053747322905),(1574,1153027619761332384),(1575,3837170491702391414819),(1576,982955825293259964260374749202),(1577,17614096578917603579824665605880037380),(1578,455616642335322652947054788693),(1579,448166334445281627679515459600),(1580,425883413369146834369548369936),(1581,1810554),(1582,31433584114150981452881941),(1583,31435318297265438485454873),(1584,10256632915856673923093),(1585,123157450342549),(1586,6161744005855139651654),(1587,4501284809600976281623),(1588,218256615219220),(1589,314468809833471633321965903888),(1590,3984965149812410720297),(1591,141302546022500),(1592,6161744005855072501830),(1593,105565263790144),(1594,35737349333009),(1595,35736879570961),(1596,869295345544593568),(1597,414381199403425860),(1598,3246847647099859902472),(1599,486445941139087396),(1600,15033868388),(1601,99517345857580),(1602,193134666092882810383789850628),(1603,14905257468874591666192),(1604,38387896044061079367925786),(1605,4686022498755333808183),(1606,4686022466316049661978),(1607,14499379555258429751300),(1608,218256615178265),(1609,59380608049220),(1610,99516003680280),(1611,2109588495269298967992738181750792),(1612,55617266090219750353051716),(1613,31435797948646747076198405),(1614,1071984270166646947),(1615,1071983718397567139),(1616,8117346603139205333125),(1617,30529029805962833669799940),(1618,1769961385082691605),(1619,69823350825001),(1620,118780208786918950998032392),(1621,102266728906810),(1622,671084725137514504),(1623,3800421139085892444185),(1624,58337054090504974547550261),(1625,2211032737889676698726549285912580),(1626,4353827965996116631574),(1627,193135270740314107678650736649),(1628,262471398990104473493014036496),(1629,114912388489348),(1630,2393542227302386215730607370190868),(1631,3136275277845490769940),(1632,193135270371347694958948777988),(1633,531457195314110505),(1634,1765480329537863710),(1636,876589),(1637,29140413898787),(1638,9445804952208547356841),(1639,454910296507981849),(1640,35667112131297494145056841),(1641,17181958375),(1643,140203706294487),(1644,140203236565190),(1645,9445602257235738861721),(1646,13423386765),(1647,1040457421427155113),(1648,17114652865),(1649,7600927848764735201414),(1650,923333042709495965),(1651,129208187412646),(1652,8560158544446459527332),(1653,91882088771732427979923472),(1654,14647169687227289714692),(1655,468429891147571236),(1656,55531981414441),(1657,100616656699545),(1658,127005875314841),(1659,4353900032388126613551),(1660,7969822189595405746312),(1661,65288746528717261757423752),(1662,572022030170857527),(1663,6778429485),(1665,32644834507274265884655636),(1666,57181383073837),(1667,876645),(1668,486439343197167636),(1669,1058442681066487971),(1670,6715371477258046119973),(1671,7969822190145161576581),(1672,4381495706021261492624337459609732),(1673,140754602959067),(1674,70125113957525223174865041),(1675,70125113957525223174865049),(1676,463904850170945558),(1677,62266800982124954521936006),(1678,130307430326404),(1679,586853704731460055642573701252),(1680,1026920231715643492),(1681,9371761233896812986494),(1682,9445777915215808602288),(1683,70126146975193350909526149),(1684,628911625031406149845175746576),(1685,572024229798092847),(1686,70124486732196270763475077),(1687,8560118007651766509701),(1688,963873136004235415),(1689,1153052362061250669),(1690,8117409651884117090444),(1691,999917328065290387),(1692,3726638666391285735444),(1693,486445391383437348),(1694,1144042962843959422),(1695,38084668604601674322133008),(1696,3837377684774920298501),(1698,129205167038618),(1699,1144038011216011390),(1700,1035923583283822759),(1701,8560302670631463493768),(1702,5152276789468475225108085965226110),(1704,999920078253678749),(1705,129208119943341),(1706,9445881513402212679855),(1707,463901001746030614),(1708,1040434329870999715),(1709,106115154256022),(1710,1787958191875989522),(1711,463926293533401129),(1712,9371972910221762240575),(1713,68010194762987969937875091),(1714,8117288054694178070661),(1715,6899875013320668119180),(1716,1941631),(1717,9999704117),(1718,55529297059885),(1719,1652863947285708816),(1720,572024230804963375),(1721,8707655931444424056965),(1722,55528894341140),(1723,140750441676945),(1724,549471593689358362),(1725,6494042138999314997388),(1726,101167217672229),(1727,31435797948646747076239365),(1728,3394597273064513642521),(1729,3246847650948486168593),(1730,38387195193896963911598121),(1731,391847256133115929),(1732,53199119402182096639008866),(1733,54429986775078),(1734,125355600715860),(1735,121508920295477),(1736,828761848245624985),(1737,1787975784867454997),(1738,1026919682362122292),(1739,8707655931444423991429),(1740,15101190263),(1741,1941711),(1742,531454995149824019),(1743,454914145805574217),(1744,314470321691798993651114557456),(1747,486445391383273517),(1748,2150158270771006113733280138633246),(1749,4353679326865300561939),(1751,572013781484757033),(1753,56631627194404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aac43e862f1491 0x23ec2b784e50d52 0x189c312863d0dca 0x1ecc47785570ef2) (w 0x2f8c5e687170e46 0x101c5118c770952 0x12fc574840d194e 0x366404e88090656)) (q (w 0x240c3618701117e 0xd3c42386890df6 0x132426780a50d1a 0x122c4c640a79b36) (w 0x288c66483e90c8a 0x10340e781cd080e 0x240c053886315d2 0x12fc38086fb117e))) (q (q (w 0x294344868d0656 0x202426784c91b36 0x143a04ec8f7013a 0x84414740a58222) (w 0xa3e2d9820a814f 0x122e0418103034d 0x12fe1d681e30821 0xf2a264c11b0e11)) (q (w 0x20c0d244cb858e 0x7e44a444cd8212 0x1ce03982b0899f 0x18be0038753046d) (w 0x17723bac34b033d 0x78c59b478388b6 0x1ef649f87948f67 0x101a3f3c78f0895)))) (q (q (q (w 0xf84204480987b6 0x218e2238464908f 0x1c243ec1e9034d 0x15746a848958186) (w 0x158c01d81a6917f 0x145a2b1c08505fe 0x27449a48d18b12 0x2a604e80a891bf)) (q (w 0x2582477c09d1415 0x2744bc48f3813a 0x23ee04e8a1691ef 0x2b3a47fc09d1455) (w 0x2743854903813a 0x24d604e89e28e17 0x1652447c09d111d 0x2745bc4595813a))) (q (q (w 0x6604e80189293 0x2a4a1a0c09d0681 0x2745b94961813a 0x5e04e801692f3) (w 0x1c9a007c09d001d 0x2742b24727813a 0x273604e8c168acb 0x338a4f1c09d145d)) (q (w 0x27461a4a0b813a 0x70e04e81c2942f 0x346a09bc09d026d 0x27412f4a2b813a) (w 0x26d604e89b484bf 0x20da04ec09d16d9 0x2262517cb231692 0x1b044894a418d7a))))) (q (q (q (q (w 0x1afc5204a93913e 0x19a42f64a419526 0x2b3e31d89529527 0x2462591c1b7029d) (w 0x2a259bc9170bf6 0x12428c4b498cda 0x2bcc4864b67808a 0x1e7a5b6c6af0d36)) (q (w 0x184c3984b738032 0x2b0e3098ac28e63 0x2de634d8af3120d 0x244a60bc28b0735) (w 0x335a61ac45319b2 0x25644884cc78cd2 0x338e359890499ab 0x15e42998c5b0b45))) (q (q (w 0x1a5437d84db19c6 0x1a6c61a8cd499c7 0x346e35986b11a03 0x350e3588cc71215) (w 0x346a6a7c9591211 0x2de45b68ce31a86 0x2cb62998b2c99c7 0x338e34d8af319c5)) (q (w 0x212c3588cc710a1 0x2de45b686b319c6 0x6400787ca99c7 0x181c4734d1b802e) (w 0x1abc48d4d438c16 0x3c00c801a9b33 0x643e64d9b802e 0x16aa6d1c00f002e)))) (q (q (q (w 0x2f40fa4da58a66 0x36b60d081a5037e 0x117a6d8c2810151 0x5f46cd4db5894a) (w 0x36e628886f89b6f 0xa146ddc6151525 0x338c30a8a2c9b7b 0x209c40e4a2d8cd2)) (q (w 0x1ac4359891299c7 0xeac5a081c29b7f 0x37061ac84128387 0x37161d58dc38dfa) (w 0x17ba6e3c66f0be9 0x2db26e4c6150cd2 0x21742f64a2d945a 0x14bc3ce485d8bea))) (q (q (w 0x2db66638b3a8f3b 0x28b65168a7f16f2 0x28b43588af31215 0x15cc69e4a2d8d36) (w 0x372e31289fc96f3 0x1be26e6c3af0c61 0x1ac0544dcf8b0e 0xa3409580a89ba3)) (q (w 0x374e5a0839b073a 0x323a6eac6970b95 0xdec1bc802701da 0x195c52e4c8f8d36) (w 0x276613e89d894bb 0x1a2a6ebcb411269 0x1dc2064c6890192 0x375a3b8c35503c2)))))) (q (q (q (q (q (w 0x278c4964dd7875e 0x376e00387c69bb3 0x354209bc00f026d 0x643dd4b299652) (w 0x2a26eec00f002e 0x5c4014ddf83c2 0x310e0818c429bc3 0x33326f1c57f0ddd)) (q (w 0x76c0544ccd8c2a 0x155465041ed83da 0x379e25985609bcb 0x2c122bfc57f0df1) (w 0x13e44314de989be 0x59436b8a790096 0x1a6c295837b01ce 0x245453f812f0d2a))) (q (q (w 0x1abc51688150d66 0x246c504860b121a 0x4bc3068dcd10a6 0x2054359891514fe) (w 0x23ba504c6af145a 0x1a6c4ac4deb8ee2 0x214a6f6c6af123e 0x29fc0978ded1b9a)) (q (w 0x28b440a86b3122a 0x246a504ca090d5e 0x28b440a8a090a6a 0x282635786b3122a) (w 0x20545048d471b31 0xe72504c6af145a 0x28243348cd91b72 0x1ad43fe86b3101a)))) (q (q (q (w 0xa541ba83c1145a 0x366634d83789a8f 0xa545168d470b22 0x351e268845e8b23) (w 0x1acc4874db98d1a 0x16143858db89bdb 0x145c43484f90c76 0x111c4b686d70daa)) (q (w 0x19a43068cd90be6 0x2d7c472860b06f6 0x1a5434d812f13a2 0x241c6f685911412) (w 0x353a2c2c6b51136 0x2b0a2f9c5850d36 0x109c6a7c8e50f4e 0x2e4448b822b1baa))) (q (q (w 0x37560bb80a89b73 0xa5450486b31b71 0x27b22c2c5f30b0a 0x11ac20f812701fa) (w 0x193464e85d30876 0x11ae307866f1726 0x368a2f9c1e51425 0x11ac2f9855d0abe)) (q (w 0x219c61a8b3b0d66 0x1ac46cc82150446 0x3354359882d1412 0x2c34235c6b30d36) (w 0x113c23245f39412 0x1b5c025879509f2 0x39c076816d127e 0x14ac40e837b03ca))))) (q (q (q (q (w 0x26b4448860b112e 0xee46cc82290432 0xdd434a869b0be6 0x11ac14a86b30d62) (w 0x1ad450485910b0a 0x37b429c8d0088d7 0x1acc3588a2d101a 0x14fa2c2c46b1412)) (q (w 0x16142358a090e62 0x117c05984d28b23 0x1e9425484f9089e 0x323c36a86d70f1a) (w 0x241c472860b06f6 0x1a5434d85910a6e 0x11ac28e86b30d62 0x28242c28cc70b0a))) (q (q (w 0x3782235ca0919c2 0x212a2c2c00f0032 0x1acc406846b19ea 0x11ac4264591945a) (w 0xa146dd8a0888d7 0x11ae35a889b08d6 0x28242358cc70b21 0x11ae504846b16da)) (q (w 0x36fc35a8b5b113d 0x24644ff8a2d1026 0x11e2235c46b0d62 0x2a122c8c031007e) (w 0x234407245f3874e 0x319c1e4460f8266 0x91412b87b68793 0x854155833310de)))) (q (q (q (w 0x3942c48d368c9b 0x57c1ce45898266 0x1a6e0938a0482bf 0x234607e81030fa5) (w 0x26b607e81030f99 0x1b924ffcb4111dd 0x17c2504cd710976 0x1cb2509c2850c2a)) (q (w 0x1cb607b8bdb1596 0x8a4516c0f506fd 0x2d6e04187d2961b 0xdea5b6c4c31789) (w 0x366630811f01b2 0x197c0768d5d0f85 0x2864365837b06f2 0xfac0d88be30dd6))) (q (q (w 0x1e4c3af46cb994e 0xaa42338279089e 0xce402a80b7187e 0x182c65386cb0e8a) (w 0x2ba46f2801a9433 0x57c1ce815d0d36 0x211c43488b11256 0x14dc4728a19151a)) (q (w 0xe1409e8503025e 0x1474441884d11ea 0xaf411182e682bb 0x1fb447783d110d2) (w 0x2e4e07a89469433 0xdfc1b283671791 0x2f16111896d1992 0x101c1f08a191161))))))) (q (q (q (q (q (q (w 0x1d140558339015a 0x23d42ea813d0d96 0x36457d46cb994e 0xfac5e68b6d0e6e) (w 0x1b2c20684090672 0x57429d890f08b2 0x23d42ea8385027a 0x1474441884d194e)) (q (w 0x2314483891b105e 0x1b2e08187ce82bb 0x1b9a0aeccf502b9 0xea41cd4a198d86) (w 0xea45394bc982ba 0x21a2633c15d186b 0x245c12b8c8f939e 0xe0c34d86ab0036))) (q (q (w 0x368234dc1050752 0x2b4437385590672 0x2fc457484071446 0x241c34d88b107c2) (w 0x213463386c3121e 0x5745e4828b1236 0xea41ce469b918a 0x2a1434d882e9793)) (q (w 0xa420aec15d0752 0x1a6e1d183d10646 0xf42633c70b0611 0x2a264ec3a30422) (w 0x163e008817b0b1e 0x103266ac0431ba1 0x11244124d01866e 0x366664e869a9a6f)))) (q (q (q (w 0x1d141f080b5080d 0xd8c4238bf1000a 0x2bc3a24da18d9a 0xfac6e8c2ab1b73) (w 0x2e9c1118a8d194e 0x7540ce4de18666 0x37b62eb86a89bcb 0x37be3bc873501b1)) (q (w 0x4bc34d4df18cb2 0x28841f58df08d37 0x155c3618ad10dca 0xce43a24df195d2) (w 0x28b26f9c4070812 0x1aa42ef8a03052e 0x26343a285b5081a 0x34ac6f98601179a))) (q (q (w 0x37de05588ee9beb 0x15b46f986e31bea 0xe1427285571be2 0x1b5457484a90fda) (w 0x368445886c31a56 0x180428e8de110d2 0x1a6c483890f11ea 0x378445888691256)) (q (w 0x180447a813d1b42 0x20bc48d884d1232 0x1a6e462815d1106 0xe6c6a4c3231a91) (w 0x1b143cb4de187a2 0x37d63288c669be3 0x37e634d8c35121d 0x240c45883ed1811))))) (q (q (q (q (w 0x16bc2e5842f10d2 0x85448b89cf1a0e 0x23d41d483830d56 0x155c2aa86c30fda) (w 0x2ba441781050ab2 0x140c272853b08b2 0x37e448389190c02 0x246c426815d0d36)) (q (w 0x2d046d883988d37 0x36c60ea8dde9813 0x58a0afc15f02c5 0x11926efc06903c2) (w 0x29ac29d4df98892 0x37f60ea80a89bf7 0x18c0818ddf02c6 0x1a8c55085e09bff))) (q (q (w 0x4140af4e018a12 0x90412887cc82bf 0x90412887d29c07 0xebc037815e9c0b) (w 0x381e07e801a82bf 0x3826384875904e5 0x31963718c650731 0x26ec4178ddf1bf9)) (q (w 0xebc29d806f02c6 0xebc4dc4dfd8fda 0x381e0818e069c17 0x37f47058e0d905e) (w 0x25741584dfd94d6 0x1a8c2f0826313c6 0x17fc224850d0d4e 0x220c28e87ed11ca)))) (q (q (q (w 0x16bc67b4e0f921e 0x2d46148745122e 0x23d420484070656 0x30a64f18c289c23) (w 0x177c1b283671c11 0x30a448b85af0d52 0x38441f486e30dc2 0x1b863f68295003a)) (q (w 0x1b84708ca610035 0x23141d78385027a 0x2764614801a8dc3 0x1fb42fb85f9122e) (w 0x304c2b683af0dc2 0x243c707890709ca 0x4bc093812b02b2 0xebc4418dfd0222))) (q (q (w 0x37f60ae89190d36 0x6a707c1070035 0x20ba709c24104a2 0x1a6c6fe8dfb02be) (w 0x187c4f182ba82bf 0x4ac0ac8e130a76 0x37f40af812f024e 0x56634d83af0fda)) (q (w 0x30220afc2810561 0xebc6ef816303aa 0x164426f89349bf7 0x1bc1d789e30576) (w 0x16463f9861f0256 0xebc2c88a610f6d 0x16460378dfb024e 0xac419f834d0151)))))) (q (q (q (q (q (w 0x26e43db4dfb847e 0x16440aa810301fa 0x115c1d7853b106a 0x5640ae869b14d6) (w 0x5763e0866082b3 0x23ba29dc5d51b31 0x129c21845918012 0x1a6e0978d988863)) (q (w 0x240a6afc5af1abd 0x36663f68ae90aaa 0x20ba6f0c5d51bc1 0x5dc6f24dfd820a) (w 0x385667885ca9bcb 0x22c44958e071b31 0x20bc5e28da110d2 0x4f457485570ab2))) (q (q (w 0x2134441890711ea 0x273c6404d99918a 0x385e093839c9b43 0xe0c12b82450036) (w 0xea40828da110d2 0x38026cccd99105e 0x2962ff8449014a 0x380609380fd02d1)) (q (w 0x27040818cf91851 0x1bc700861d13b2 0x385c4e04c29875e 0x18744ec847b0876) (w 0x1eea4e0c06f075e 0x4ac6ec4e1981fa 0x5a47058e069c37 0x2394088806f1c17)))) (q (q (q (w 0x38761d780a51442 0x1b82705c3af1c15 0x382c09583af1c02 0x245a370c5f900de) (w 0x5aa370c6e11852 0x1022614cc651462 0x1a9c371837b16f6 0x30a4088850d17ae)) (q (w 0x2dee05284490bfe 0x1ce420480b70d01 0x44406c846718ca 0x11245bd8afb0096) (w 0x15b41c2813d0bfe 0x36437088e481b3 0x243c2728e1d0ada 0xebc0ac882f14d6))) (q (q (w 0x34ac3f688f51b32 0x241c3618919118a 0x3645358a3a81b3 0x384206cc8831b32) (w 0xebc031839f024e 0x386c70546e1850a 0x1b8441787ed075e 0x3666cc815901b2)) (q (w 0x1b861d78b0713c5 0x1ce607f812702d1 0x4440b489b91c1d 0x243c51d844915f6) (w 0x29e448c890711ca 0x36641d780d90e72 0xaea53cc45502b2 0x187c37089b104a2))))) (q (q (q (q (w 0x29ac22b89c1075e 0x36641d780d91682 0x107206cca7902b2 0x26444ec843b008e) (w 0x1ce423d89b1075e 0x2a1406c4159875e 0x24d206ccd99075e 0x36423dc0690086)) (q (w 0x96462140d99b32 0x3b41bd46e18876 0x36448d473986ce 0x3dc397873481b3) (w 0x6e4067802918c2 0x143428484fd09f6 0x311a397c4e50892 0xde41bf836506ce))) (q (q (w 0xd941b380f89323 0xde41bf8d411363 0x222a53cc22b19e2 0x177a5bdc3e707c2) (w 0x217a36fc6a90dbe 0x379a614c86b084e 0x69c0ce80410a9e 0x10bc2e5454f8106)) (q (w 0x311e05b87449887 0x97a502c1291409 0x95c3e9425f859e 0x31961378a9498c3) (w 0x1b82502c0fd1409 0x1cd409046e180ca 0x92412d87ca9b33 0x96e12b87ba8493)))) (q (q (q (w 0x2782621c22d1885 0x328c2e549e1848a 0x2e02705c4f91bcf 0x111c5f44e0f84de) (w 0x9bc30085e312ea 0x5ec6a2801697d3 0x4b609685149c23 0x1025ecc10717b1)) (q (w 0x1aac4414e1b80ca 0xbd446c85609c3b 0x23660ce81a1010a 0x387e501821d06f1) (w 0x218a6b3c33f1acd 0x218e15b85f10096 0x1bae26384c50dd5 0x2a3a3c4c0ed0f11))) (q (q (w 0x92c6c84a8f8bf2 0xe0a711c3b51c43 0x8c45524e258496 0xc4c5f187449c4f) (w 0x1b9c4c48409016a 0x1b0c1f388f5027a 0x36646280d91136 0x133a714c78d0899)) (q (w 0x10242ce80b5061e 0x15466044cf880e 0x38a67148afa9c57 0x38b607f81070f6d) (w 0x246a694c3311a51 0x189c36a40d981b2 0x235406784ce9c5f 0xce469444cf804e)))))))) (q (q (q (q (q (q (q (w 0x15c10c8be49a53 0x84079822b00a2 0x38c627286a88043 0x8e43738c771799) (w 0x1e6c3a78cc90c4a 0xac2e28a031596 0x15641bf8a651446 0x1a9c1b283670aae)) (q (w 0x2d341bd86c3153a 0x36440788f501e6 0x13a40b94e33920e 0x155c60f4e3589ce) (w 0x254a60fcad306f6 0x259271bc8ef06aa 0x12a431289658aae 0x307e6648c1e9c73))) (q (q (w 0x38ee11582230f2d 0x23126d4ccc91b51 0xccc5cb4e339c66 0x11a42ff844e972f) (w 0xaf41e6446188c2 0x30961d38c249c7b 0x14fc237846d0d19 0x2e3a236c5890c1e)) (q (w 0x1a841b586e70636 0x3ac09f8393071e 0x1904369446f81e2 0x38fe31e86d28c1f) (w 0x390602b860b0555 0x390e1c1892b1751 0x37d2722c6510d25 0x3c46064e4784b2)))) (q (q (q (w 0x15642ab8e0a981b 0x35fc47a80eb15d2 0x203c48b82951722 0x100c36e80d9169a) (w 0x16c431e85c89c17 0x10b436b8557131a 0x245c7058c1914ee 0xfa414a88f51722)) (q (w 0x2d3440786c307d6 0x382e20186dd01b2 0x31dc664855912c9 0xfac1f4886915d2) (w 0x220c3558e0a92cb 0x382e36e84031c66 0x10840d380c30081 0x13a45da84ff0aaa))) (q (q (w 0x2ac3918b8f194a 0x86c38688ef0036 0x2e4448b88fb1afe 0x20bc4958c630d56) (w 0xa5440787ed11ea 0xfac1f48b4d042a 0x220c1f088b11c16 0x100c36e80d91c66)) (q (w 0x100c06c880f12ca 0x36b407240c38dba 0x2d8c487496582f6 0x102c195833908da) (w 0x6c0bd88d90396 0x38dc10a82570586 0x1b7431d86410c4a 0x2e4449586570fda))))) (q (q (q (q (w 0x11b63558917052a 0xc244e9864b1b35 0x5dc0be81f5018e 0x95c04184cd034e) (w 0x24ac20189650036 0x274e386801a91b3 0x11b41df838304ae 0x318c46c85550f42)) (q (w 0x100c38182951256 0x1b52236c6570dba 0x2fd46538c771c72 0x1b9c23688b115d2) (w 0x220c361882f15a2 0x36440780c31c66 0x2e9c43484030dba 0x73c39140c38186))) (q (q (w 0xe0c5308c6288db 0x92c1f3889b074e 0x19043128b6e91b3 0x2365f587a1011a) (w 0x69c4b280830035 0x73c237808d0aaa 0x2b4447a81cb039a 0x1aac48b86c30dce)) (q (w 0x318c1c183a71136 0x203c46c882f1256 0x21a412580d9169a 0x1b742018e331106) (w 0x138a046c0c3109a 0x11be31d895314be 0x366c02f84b50081 0xc240bb863503ea)))) (q (q (q (w 0x6c04184cd034e 0x1e842aa8d5112ca 0x234205832b08de 0x20bc125892b18c6) (w 0x195c56885690e06 0x36446c86c30dce 0x220c061884d10d2 0x23636e84031c66)) (q (w 0x102405a83130ed5 0x2344588bf5080e 0x236447a86c30dce 0x213443480d9101e) (w 0x100c71988830186 0x3684441408d8dba 0x23436e84031c66 0xcbc0e68da8811b))) (q (q (w 0x612061c4070812 0xf440958211092e 0x41c1ce839b07a6 0x385c5a08383020a) (w 0x95c12287b483eb 0x9443d8440b906e 0x102e205824b0482 0x11be017803d147d)) (q (w 0x17fc22486e30bc5 0x1b8c5eb44e3814a 0x18d605285ff0892 0x1c0e272851f19a1) (w 0x15b432080b30401 0x109c2fd84490ad6 0x3642100c831105a 0x244421389c3042a)))))) (q (q (q (q (q (w 0x11545a388e291b3 0x268630f89a092cb 0x388442f4b6f88ae 0x2fae4738825139e) (w 0x21b26d0c63b1451 0x247441989cf1c42 0x17d4223850c9b5b 0x14e403789a09c17)) (q (w 0x23453988e908ae 0x1b2e07e86ca9c43 0x2efa4ffcacd13fd 0x4140b64aa19542) (w 0x4bc22b4bbf83ca 0x14e403789a102d2 0x278c68a80a89c67 0x5d40724d158c3e))) (q (q (w 0xa0415940e58262 0x4c630f89e31a2a 0x26b271cc4f906fd 0x69a724c82d1256) (w 0x6c46f94e4b8abe 0x133a6f9cca70812 0x157c7084e4d835a 0xac5014e4f8aba)) (q (w 0x394e02b82a89ca3 0x68272ac2630545 0x1f3a72bc17b1c9e 0x69c0d0808302f6) (w 0x237c0d14e599256 0x12ea72dc3d5059e 0x30fc61d4e5d8a92 0x312e0e68c4a9877)))) (q (q (q (w 0x384272fc1b10e89 0x12ea69acd35010a 0x80c15344bb8636 0x329c391872503fa) (w 0x131435c472598ee 0x2dca35cc8f1098e 0x29d25b9c017001e 0x7342364a758a3e)) (q (w 0x35440428bb288db 0x11245638aa09cc3 0x398e31d86889543 0x2eca307c5590c1d) (w 0x32e45744e658abe 0x399472c4cb998ee 0x37ce6f986e89ccb 0x244a533c55f14cd))) (q (q (w 0x92c7214e67850a 0x1fec3fa87f9074e 0x7d470b840a9c87 0x2c643658e649cd3) (w 0x21540f28a2505a6 0x390c1d78e691036 0x1bc5df42d3852a 0x39ae35588709ccb)) (q (w 0xe0c3558a611a41 0x392a736c24b074e 0x31aa737cbcb0106 0x2bea738c40d039e) (w 0x2ffc27f4e738222 0x17742ef850504e6 0xdfc352836506ce 0x219a282c4e506f6))))) (q (q (q (q (w 0x24e25ffc7f914d6 0x10242b683131b52 0x1b0c56886e7080e 0x24e657485570ab2) (w 0x24e42038313170d 0x288249cc6c30dce 0x148437186251bde 0x37be29c8e64970f)) (q (w 0x10244a18e4d1549 0x28d41c94aeb95d6 0x11409a80a89c9b 0x39d61b3837a9ccb) (w 0x24ac245c48b1081 0x1a41584e778e1a 0x29e19180a69cf3 0x1c62191c3b31b21))) (q (q (w 0x4143654e7b852a 0x2d5629a8b548d97 0x23522cec46b0b39 0x1af454a48d588d6) (w 0x1c0e35e8702952b 0x2ad273ec3a91c2d 0x14dc5564ab588d6 0x37ee0098dfa955b)) (q (w 0x383a632c6c118c9 0x246ff45fd8bfa 0x383e0048e469bff 0x20fac3a903e9) (w 0x24ac6a64001852a 0x311e2608c469a9b 0xbda2b2cb410ac9 0x1acc70542f78132)))) (q (q (q (w 0x2ab630b8aac9c17 0x35e22fec6bf0bf9 0x181438a4d798d92 0x56603781588e2b) (w 0xbda5f4c6bf17d1 0xcbc6d442f7891e 0x101c05a8e5e9b53 0x40c3e54e478812)) (q (w 0x2f8c35083929cbf 0x102c1c14e7f835a 0xe6c733884a9d03 0x1c343e54e6794e6) (w 0x15c0288b6c9d07 0x3a162918afb029e 0x28f635d8a3d1531 0x18c2743c3a70739))) (q (q (w 0x20c4204631874e 0xa141d14e89834e 0x3a3632085c69d17 0x341c3fc8df718d5) (w 0x1ffc5a088071abe 0x15642ab8c9507c2 0x1fd440386d71be6 0x1ffa6fbc6af0d86)) (q (w 0x24e432183e105a6 0x201c357808d0daa 0x1aac40887f70d86 0xa546f042d39bee) (w 0x3a3e73e899a9bef 0x21646c88257048a 0x37cc1f0881f0f22 0x37ca748cbdd0b5e))))))) (q (q (q (q (q (q (w 0x3a564598e9387c2 0x18045ee8df71d22 0x37de35586c30d5e 0x96e4958e5704b5) (w 0x212c471806f16dd 0x1474290852b14e6 0x187c23781589d23 0x102a0acce330a72)) (q (w 0x273c1c188371cae 0x205c427810503ca 0x20b4100870288df 0x15546b187ba8403) (w 0x1cbc12882411542 0x41446c838309ca 0x5645f585ff0402 0x2f742378c3508ae))) (q (q (w 0x2342ea8e911a56 0x37dc36186ab0d5e 0xf8449c472f85a6 0x2a863578845107a) (w 0x1b8c1f08bcf0bb9 0x236438184491c8e 0x34ac5f5852b0402 0x80655086af17ba)) (q (w 0x8042ff85f911cd 0x2a8461a845702b2 0x1abc04686c30baa 0xb4c39786ab1bee) (w 0x200c0f4858e82b3 0x95c4bb88ef13d6 0x8064958ba90706 0x1fe41008e930ffd)))) (q (q (q (w 0x1b0c40386af139e 0x1abc0468c950fea 0x2a143fb42019682 0x1f2a100c8130402) (w 0x4140f282571cae 0x21b44198d911256 0xa2c1228ad885a7 0x3fc08388190f8a)) (q (w 0x39f43e2458f820a 0x20641c18257048a 0x30a427d472f939e 0x2efc0d385390aaa) (w 0xe0c0f28031006e 0xdc60b825c806f 0xe0c43384e50a42 0x1f342138b2a806f))) (q (q (w 0x37ac12b85550f3e 0xdc49589ff1cae 0x23439781e50706 0x273c2c78b41052a) (w 0x273c1698a730d5e 0xe6a01bc6af011a 0x329c1f58db91caa 0x21ac1998ba7151a)) (q (w 0x7941c1821504b6 0xdc47c8831020a 0x216201bc6af011a 0x207a12dcbdd1d26) (w 0xb4e3618bdd1d26 0x37ca2c7c3e11d1d 0x95c2c786c317ba 0x96c1698d91048a))))) (q (q (q (q (w 0x96e36186af139e 0xdc12d88f91d29 0x1aac35782010d86 0x1abc71088508403) (w 0x21443558dac84b7 0x2a14355846e85a7 0xafe25482be88df 0x16122c7cd5d06f1)) (q (w 0x38aa397cb19144a 0x157c00748d9809e 0x2a8637185dc93ff 0xe6256cc4490e06) (w 0x1c0c08886e318e2 0x352a5e7c44915f6 0x2fae30c80650876 0x1bc5358a8516dd))) (q (q (w 0x10325b7c539075e 0x31c61f483eb1ba2 0x33ea653c03f0839 0x194c61c4d4b83ba) (w 0x13ac2844dad89ae 0x32d454c4dd18a86 0x37de3298692996b 0x32446ae80e918d1)) (q (w 0x32d608c8cb49c43 0x38ae31285b50bb9 0x1192719c7250d51 0x142427584ed084a) (w 0x177413486e30cb2 0x11242d78609152a 0x191431f8abc89d7 0x3324254855a9cab)))) (q (q (q (w 0x307a747ca2315d2 0x287e0798a1f0852 0x2ba425485431b95 0x2642c64dcb9446) (w 0x3a4e0738c688b1b 0x1f2a5cbc057172d 0x3a56436892b1c22 0x1e5a74bc5590f2d)) (q (w 0x30d44574e998c4a 0xdc7334e9b8ffe 0xf8474d880d0752 0x103405b8460806f) (w 0x1fdc3c6833900aa 0x18f4721877918d6 0x109c36a8bb70c82 0x201c40286c30a56))) (q (q (w 0x30d40ac80369ccf 0xf8474d8e670752 0x30ea01bc37507ce 0xce402a875909d6) (w 0x155c63587790fee 0x341c302860f1c86 0x1ffc40286c315d2 0xfa41f383e1100e)) (q (w 0x39a202ac6af0a42 0x17cc41e44eb8752 0x80427588b51c87 0xdc02a83a902b2) (w 0xde1ba83e707c2 0x39f40fa824518c1 0x202c456805590ca 0xde4e783e1006e)))))) (q (q (q (q (q (w 0x4146b1892b1d11 0x318642b881d03ca 0xdc3fe8d6396f6 0x210a01bc3e7139e) (w 0x181c30288e919ea 0x16442214cf58bf2 0x1cbc6358dad0156 0x2edc3fa86410c7a)) (q (w 0x1ffc3fc86c30daa 0x16464e783e1100e 0x79449586cb1cb1 0x2332635c8551036) (w 0x2f1c6a0822b0442 0x29ac34d4d418b5e 0x33d42ea8d4111c6 0x38561158e149a83))) (q (q (w 0x2f743bc8bef1411 0x1b0c5ee8d4117df 0x310c2824d418d5e 0x2e1c49f86e501ea) (w 0x16bc3548365157a 0x1abc272873917ba 0x1aa41bb85ca8a0b 0x109c53a80f51946)) (q (w 0x47c2864e6789ca 0x1de43c68735089a 0x139429085051cce 0x155c63587391a82) (w 0x288c5748bdd0c1e 0xfac1f386c31a0e 0x14163578cf507d2 0x4bc1d78b551811)))) (q (q (q (w 0x2cc457883d088e 0x26347338e150156 0x2edc36a85590c7a 0x109c3618ae90f12) (w 0x229c43986050a56 0x1abc2c885051152 0x273c1f483eb07c2 0x2a840524505806e)) (q (w 0x242c29285af0892 0xebc5358a85120a 0x21fc67a8a791092 0x1abc282880b11c2) (w 0x79473b4037806e 0x2dec282c857103a 0xf9c4e780370ffa 0x804237891c806f))) (q (q (w 0x20441ba83a902b2 0x18d448e4591913a 0xebc5358a851222 0x2f1439d884f023e) (w 0x227447c88111caa 0x2ba42ac85571446 0x47e357852b0e72 0x36b40d381030885)) (q (w 0x2c645128ddd010a 0x47c435444383ca 0x20c42c888850886 0x204447389091166) (w 0xfac1f383e1006e 0x47e0bd8e5a806f 0x36b421c88030022 0x1fd4397892b010a))))) (q (q (q (q (w 0xf843ff89cf0ff2 0x96c2758e428887 0x273c1d481590402 0x13ae1ba83e707c2) (w 0x31822c8c06f13ad 0xf9c2758b7b139e 0x190c02a44eb88b2 0x13ac45688970daa)) (q (w 0xdc22183e707c2 0xf9c6b140558d86 0x28bc19c8c7089d7 0xfa41f58c59106e) (w 0x8ac71c8e148c6b 0x10e407e848c8e6b 0x2f540428dad034e 0x205c0f2892b144a))) (q (q (w 0x18d458c87350faa 0x18f45ee8ae90aae 0x1b0c35786d50c82 0x37ac40b463596de) (w 0x18d430387d5106e 0x276a31acb6f18d6 0x2e1c41e88af075e 0x1b9457485570e6a)) (q (w 0x1b0c35786d50c82 0x2b224ebc81f1152 0x20f414283af069e 0x17dc2fc8607116a) (w 0x794183856913ae 0x18d442c8873103e 0x273c1f583e707c2 0x2dec4e785048c6b)))) (q (q (q (w 0x3632282c3e70c6a 0x264470a463596de 0x18d45b788490456 0xf9c282889710fe) (w 0x15602a80370886 0xdd41d481590401 0x155c2ac8bc48403 0x213c47c844395d2)) (q (w 0x69c21c8e188a0b 0x28946ee80851b5a 0x1414435892b1632 0x804442883103ca) (w 0x22744598b6f109e 0xdc02a88111212 0x202a01bc3e707c2 0x1b7420180d9011a))) (q (q (w 0x27ec01b40558d5e 0x11bc169403780aa 0x390c169443982b2 0xdd41d4820102b2) (w 0x2872169c3e107ce 0x2b32282c52b084e 0x27ac495899f11a2 0x24401463592ee)) (q (w 0x37cc49c49d78022 0x74249cc6c30d5e 0x2d45f1833b041e 0x1b9c20384090626) (w 0x276e1898e46841f 0x31ea517c61f0d21 0x276c2034a798aae 0x1abc3758ad10dce))))))))) (q (q (q (q (q (q (q (q (w 0x37ba01bc0370d86 0x187c2c846eb876a 0x273c4844591876a 0x83e357820e93b7) (w 0x307a550c6ab006d 0x191427b837f045e 0x12325aaca2315d2 0x36b4042843d023e)) (q (w 0x1f44495872f0abe 0x1cbe70f8946823f 0x1cbc001822f05dd 0x26343cd8769015a) (w 0x288c664840d1caa 0x155c2ac8da90e72 0x1aac3fd82ef95d2 0x1fd43ff811f0ff2))) (q (q (w 0xf841f583e9006e 0xdfa08fc055100e 0x2f1639780f5045e 0x47e403811f1271) (w 0xfa41f583e105dd 0x224c53586b89273 0x1d8410282729813 0x221c72a8bcf09c6)) (q (w 0x10e4357888110f2 0xf9c57485571446 0x2dbc5428e9107d2 0x302414a83af14d6) (w 0x24e473583e70d86 0x47c01b80551812 0x21ca102c6c307ce 0x222c16988a91272)))) (q (q (q (w 0xf9c1f0811f040a 0x1e5c3138bce840b 0x24d2271c85f10da 0xebc5a089dd00d2) (w 0x24d42718bfe926b 0x2ba42ab85591446 0xebc54285bd0d5e 0x148429588e289c7)) (q (w 0x138e5358b6f09c6 0xc9c2f4892b0525 0x1bc34689a1134a 0x194430d853909b6) (w 0x20c2204327869e 0xc9c40e8ce50612 0x1944127834f16a2 0x186c60484e310ae))) (q (q (w 0xf9c10286c3006e 0x2162193c055023e 0x814193888b126a 0xdc08f83e107ce) (w 0x7443bc8746840b 0x1024664833717c6 0x2ba42ab8559080e 0x2f740e8c6c30d5e)) (q (w 0x814193c6c30d5e 0x83e361820e89c7 0x8162718205052a 0x1abc3618bdd1271) (w 0x176c30082a889c7 0x15a45f986e51412 0x2a340f28db9060e 0xfac41c881b0666))))) (q (q (q (q (w 0x176e3578bdd07d2 0xea4237815904b5 0x4bc55b41598402 0x2fbc4408db90c02) (w 0x20e42ed8333151a 0xfac1f3845902b2 0x15642ab855507d2 0x33243618bdd15d2)) (q (w 0x8142718e6b0d5e 0xf9c08f8055006e 0x96e4e8869a82b3 0x2d540ac446f9096) (w 0x176e3578bdc89c7 0x2202271c6c309c6 0x814237820104b6 0xdc73583e7023e))) (q (q (w 0x56429084e307ce 0x22a4177887282b3 0xfa40ac8b7b05a6 0xc9c08f83e107d6) (w 0x1b942b4830682b3 0x2f7440b8b8703ca 0x364c634425b8d5e 0x72c2068339179a)) (q (w 0x1b943548569060e 0x1543cb8b870c4e 0xf9c08f80370b7a 0x13943578bdd07d6) (w 0x81408f805504b6 0x1f3212dc3eb07ce 0x39240f2892b1cae 0x1b92237c867105a)))) (q (q (q (w 0x1e5c271c62515be 0x2f742de869b825e 0x281442047478d5e 0x1d1c42b881d1256) (w 0xf9c29c86c308de 0x138e09784e28e8f 0x1d1c5bd869b115d 0x15645ee8a2304b6)) (q (w 0x16f457485550aae 0x1abc5f585390d86 0x56408f8055006e 0x24ac3e5425b87c2) (w 0x1543558c6a8d37 0x21ca3a3c11f006e 0xb4e1f08b7b05a6 0xb4c0ac89fb0e8d))) (q (q (w 0xc1a0acc11f04b6 0x2b4420485690396 0x96e3578ae90aaa 0x16f43738e991445) (w 0x155c36186af006e 0x24ac42b43078ab2 0x176c1838ae88e8f 0x56412d43078d86)) (q (w 0x22020acc055023e 0x10e212dc8990402 0x20ec17788390752 0xf9c1f583e9107a) (w 0x74642281d107c2 0x1b0c28186b90885 0xaac3008bee85df 0x15645ee8cc91b72)))))) (q (q (q (q (q (w 0x1abc574840d0aae 0xfa41f583330d86 0x9e2177c2ef0446 0xaa461f87610892) (w 0x21e43058e5508ce 0x36e45118c470d56 0x1ae4574840d0aae 0x1b0c01b85030a42)) (q (w 0xfa41f583e70666 0x56410281d105de 0x2a6a21cc11f00aa 0x4bc43c83a30c16) (w 0x21ec5468db90402 0x10e412d8e6b0402 0xf9c1f583e905de 0x5640e88333006e))) (q (q (w 0xc9c02a811f040a 0x107407e81a683a3 0x2f546d684b7087a 0x20f44958b19144a) (w 0x2ba4107855507c2 0x1f5440b883703ca 0x81408f803700aa 0x3a4c5e6420583a2)) (q (w 0x209447780ab159a 0x2f7408f885f0fc6 0x2ff461d420f8d5e 0x10346388db90452) (w 0x1ce41f483eb07ce 0x2f345c98c6884b7 0x2b641b2825b0672 0x16f43cb86270d52)))) (q (q (q (w 0x139439c8bdd006e 0x229a12dc60b0d5e 0x83e12d83e1041e 0x11bc72481e51941) (w 0x1b9212dc867105a 0x145c5ee85691d32 0x96c09785350b7a 0x138a12dc6af0d86)) (q (w 0x96c45787970a6a 0x1b0c5ee83e10b7a 0x2814245425b8d5e 0x207444c892b03ca) (w 0x83c12d8b7b10ae 0x15542ab85591446 0x47c01b805515d2 0x8140e881590d86))) (q (q (w 0x804275415987ce 0x5642aa82d318d6 0x47c02a83e715d2 0x744183820503a2) (w 0x393c73081a282b3 0x5f4385825e83a3 0x39640d281d911be 0x237c0e842018fb2)) (q (w 0xc143e782cf02f6 0x36b46728085007e 0x2c645128bb30abe 0xd3c35786e50ad2) (w 0x319a0e8c92b0fb2 0x816004808304ae 0x171a107c0b10ed5 0x29e465185cb1966))))) (q (q (q (q (w 0x97e1d3813084b7 0x32a169c27b0425 0x312c68042ef80da 0x1bb41054307979a) (w 0x189c3148be50866 0x1e1c14f898d1a0e 0x3034538829d0536 0xfac361876b179a)) (q (w 0x10340a880b107d2 0x14bc57485591446 0xc9e3618bdc853f 0xbda21cc6af053e) (w 0xf444778e3709ae 0x28943868ddd0f76 0x10f658c88310fde 0x1abc3038ca31c65))) (q (q (w 0x10f2221c3eb07ce 0x110c64189e10d56 0x10f61ba83c30282 0x1b942ef8e850add) (w 0x379c32386270c4a 0x53c14e829b0542 0x1c843d787b9087a 0xfa41f5876b0d02)) (q (w 0x155c36180f101d6 0x2ba427984f90ab2 0xcac21c8a230c76 0x1abc297808d081a) (w 0x205c4778836887b 0x2ac63b846f8faa 0x1b0c5ee843c8917 0x10ca21ec6af0916)))) (q (q (q (w 0x1c941b9860b0006 0xfac1f38143022a 0xe1f48c4b0f0e 0x29640a680230865) (w 0xfa462587870006 0xc355884e8007 0x2fe427280fb0d52 0x189c31287af0dca)) (q (w 0x263434080951a0e 0x122c1f483eb06ea 0x15642ab8a230d86 0xf0c21e852f15d2) (w 0x7f415140238d5e 0x189c4a386a90406 0x50e35784430c8e 0x2c640d3808517a9))) (q (q (w 0x80e40b8837144a 0x312c23687770285 0x13cc101840507d2 0x39c07580f1028e) (w 0x288c36183750046 0x2ba42ac85570aaa 0x2f741e1843d0396 0x288a011c6af0d86)) (q (w 0xcdc4228ae913aa 0xfa41f5840d151a 0x155c2ac8c568287 0xfac5748cc9139e) (w 0x8c0a181cf07d2 0x20743ed8dd48047 0xe9c1e982a3859e 0xdce12583830602))))))) (q (q (q (q (q (q (w 0x215c38683a71d01 0x288c31d83731032 0xcac3b580e70156 0xfac1f3840d0872) (w 0xc9c011829507d2 0xe9c40e44398d5e 0xd3c1b9838312a6 0x341c435443d8496)) (q (w 0x3482221cc590d56 0x10f44c68d070d56 0x18ec221834f13c2 0x2ba451185570ab2) (w 0xfac1f38439039e 0x1abc193802307d2 0x103419b8c568047 0x73c62b44399992))) (q (q (w 0x273c2ab85590872 0xfa41f58ae91992 0x1c343e740238046 0x206c42a892b1ae6) (w 0x103414f832b01e6 0x288c31d8023064e 0x396442a44398d5e 0x39c079843d9036)) (q (w 0x122e7288a488887 0x122c42a81d11035 0x2fe427280fb0d52 0x189c31287af0dca) (w 0x110c4c68c4b0d02 0x23421c81cb039e 0x8c1f483eb064e 0x15642ab85550d86)))) (q (q (q (w 0x14bc511863b15d2 0x36a420641d18d5e 0x15642ab86af064e 0x73c4c6443995d2) (w 0x15640e88cc90872 0x1abc1938ae90aae 0x2eca0e8c3e907d6 0x289410080851632)) (q (w 0x39c079881b10aa 0xc9c0468143053e 0x74457485550d5e 0xc41c408d8046) (w 0x139407d86a90916 0x18943d786e517f2 0x1a0404a8d070c4e 0x1b0c193898d1896))) (q (q (w 0x15642ab86af1446 0xfac1f4852f15d2 0x1c5c72a4003839e 0x72c0e780030886) (w 0xf0c19381d1011a 0x155c2aa86af1446 0xfac1f4802315d2 0x15641898bfa8007)) (q (w 0x2ba451186e70aae 0x2d419380238d86 0xc20481cd080e 0x270c45a40038d5e) (w 0x20f449f81fd0be6 0x328c65c8abd0d52 0x13cc35588b31a0e 0xc9c07580f109f2))))) (q (q (q (q (w 0x1b0c1f483eb0d5e 0x2dec57485590aae 0x32aa046c00307c2 0xa7c0e7898d1a0e) (w 0xfac3578327011a 0x2ba42ac855707d2 0x39c2046c00307c2 0x50e1f58cc91b52)) (q (w 0x287414f848b1895 0x23443980f315e6 0x2ba42ab85590286 0x14bc19383e107d2) (w 0x8a001c0030d5e 0x101c20480b5039a 0xe35783270006 0x1e5c3688ca30d51))) (q (q (w 0x219c5228cd68047 0x20b2046c86f10d2 0x20d44178833198e 0x10c02382b48287) (w 0xb3c0a181770152 0x8f42e385f7011a 0xf4410585e5042a 0x8c36a869d07a6)) (q (w 0x13e427984610896 0x1de43c682950156 0x2af449f81f70eaa 0x1e5c2e2820a8047) (w 0x2bf436b86db0d3a 0xe3408c836b0046 0x24fc20086610592 0x2af43bd87c10ed2)))) (q (q (q (w 0x3c407583c30ef2 0xdcc64140238a5e 0x189c27986a90712 0x1b1436a86d70c76) (w 0x8a046c0e71a0e 0x2ac04683750ab2 0x1b6c25380228287 0x14bc1ba814315fa)) (q (w 0x53c5db80ab011a 0x103419580b10172 0x21b2011c52f0006 0xf42046c8570be6) (w 0xe0c1d383d30546 0x1ac435a808d0496 0x8e05580e70046 0x8c23783390819))) (q (q (w 0x16e410540238156 0x26346528a351982 0x23639180f101d6 0xf4415e82150ab2) (w 0x1b6c253808c8287 0xf4415e814315fa 0xa541df8383042a 0x1dfc1c28bb70ed6)) (q (w 0xc201813d081a 0x8c29780e70786 0x1aac736889c8047 0x50e37d89f4811b) (w 0x21bc0e8c86910ce 0x234683877883fb 0xa5419d876d03fa 0x2360468c828403)))))) (q (q (q (q (q (w 0x2bf2100cbb70401 0x80411ec559085a 0x7a4101408d811a 0x80640b846f109a) (w 0x247c63789f5122d 0x379c101c6ab1222 0x13e4100829d0542 0xa3a100c0e70aaa)) (q (w 0x80c19d85c50536 0xf443b98947057a 0x1b6c36284890f36 0x80457e86d7141a) (w 0x80a046c08d176e 0x2342ac8afd085a 0xc2068c13029e 0x6ec29780f101d6))) (q (q (w 0x8c04583e5036e 0x1b1425387108047 0x2edc36b86db15fa 0x283410589408117) (w 0x83c0a8408d976e 0x1032100c52f081a 0x8c100420b9b06 0x341c164828e8403)) (q (w 0xa7455187670406 0x2541c681190712 0xce40a58151181a 0x8c1e18003081a) (w 0x30643bf852f0402 0x8c1e180030402 0x8c2978c1b0a5e 0x8062b488768047)))) (q (q (q (w 0x26342ac86410db5 0x1032107cbb71a0e 0x8e011828f8622 0x36a214ec5591b51) (w 0xa7457e86db094e 0xa7629783e5176e 0xa7e20087790ef5 0x2274150c3a7109d)) (q (w 0x85410f83830d56 0x1dc1e882bd05da 0x1e6c38389470e3a 0x2c7464042a38da2) (w 0x1b543218abb0c86 0x251c0fb8a450546 0x332416f83d10f36 0x2edc07380eb01e2))) (q (q (w 0x6dc297814b0ab2 0x2edc1e18559053e 0x11743c142a39992 0x1e1c21982770cc2) (w 0x7c046875f0f8e 0x52c5da84890f36 0xa7c57e81b7029e 0x191432182e505c2)) (q (w 0x1b5c36d86950d3a 0xf0c5db8cc90546 0xcdc199829d0a5e 0xa3c20680230006) (w 0x23632286da8047 0xf9443b898b0ae1 0x18dc58942778006 0xba40128076851f))))) (q (q (q (q (w 0x2145d7402585d6 0x1c3469e87b70abe 0x20d449582d7144a 0x23203bc91b10de) (w 0x33244c6808d8ab2 0x73c0e683e3176e 0x2bdc6b2429d8046 0xa7e16d8c630036)) (q (w 0x94151c6431901 0x33240468abd0e3e 0xf4415e8143176e 0x1e42c981a685cb) (w 0x1be437880798212 0x29143e680a905d3 0x2d5c3bf8c9d0616 0xb9444c890f0272))) (q (q (w 0xf0c09e870d02ee 0xb961e883d305be 0xbb641781431059 0x7340e5800305ca) (w 0xa740118405039e 0x943218aba853b 0x234172cabd0e3e 0xaf414e8bb71992)) (q (w 0x10140e7800307a2 0x30f4012429d8046 0x33245db8abd0e3e 0x1e424c4025811a) (w 0x291416d86f90de2 0x945ab8c9d0152 0x4e41e882df0396 0x5dc386813d0a06)))) (q (q (q (w 0x327414f402587a6 0x943f6889b0152 0xb7c0e5870d02ee 0x140c1e9813907a2) (w 0x267416d4025827a 0x94417881d193a 0x4e41e882df039e 0xb9409e850307a6)) (q (w 0x33245db81cf0006 0x1dfc1858315011a 0x2edc664808d04ee 0x7341e18003053a) (w 0x960118405039e 0x80a03cc60b1ca5 0xc0e781cd041e 0x80c69f88768407))) (q (q (w 0x73400183e3176e 0x299a101c023039e 0x4de44d81370356 0x1f346d181091c95) (w 0x2d5c477807d0286 0x24ac1e882d7026e 0x289438683d302ee 0x153c062895284ef)) (q (w 0x6c0d38257168a 0x23bc03e827718c6 0x24ac16b813716ae 0x2894386817703fa) (w 0xc17683d107a6 0xba43d840c58396 0xe8c64e80a9051e 0xf44434885716ae)))))))) (q (q (q (q (q (q (w 0x4de1e981770e1a 0x226c0d58e6f1081 0x37743038c0a8357 0x21320fec55f12f6) (w 0x7f448b8b911816 0x69c2aa86db15fa 0x1f41d383810d56 0x6ac5ab88ef073a)) (q (w 0x1c3409b892b05ae 0x2c7209bc3d1144a 0xe9c6a481ab8cd2 0x20bc40e839d0746) (w 0x3142818139026e 0x80c3bf830b0632 0x73c0e683c3027a 0xf441e9852f080a))) (q (q (w 0xc01181cb004a 0x72c01283d100ee 0x1aa2011c0030046 0x168428a40258d8e) (w 0x1243e6857913ea 0x81203bc8df0012 0xe9c1c140c58ca6 0x2fca09bc40b0f6a)) (q (w 0x50c47841fd8d66 0x130c262852f03fa 0x8c47a80031202 0x80e4f182ee8047) (w 0x2f2c03e865312a9 0x19b4332870b0152 0x15a449b42778fb6 0x222c4578877053b)))) (q (q (q (w 0x263214fc1430046 0xb966648da918ea 0x1bc4689857d04ed 0xb9442b86fb0de6) (w 0x1b5c449881d0ab2 0xf741ef83db176e 0x9de011829f0d92 0xa7e13b80231161)) (q (w 0xa7c174c3db1135 0x15f45a4427784ee 0xa7e37d86f30de2 0x2d5c1c2877f0156) (w 0x8c45482770006 0x304c0a188ae85db 0xbbe01181b70376 0x229c00082031079))) (q (q (w 0x207c224807f0396 0x22d445288ab081a 0x15a4334866503fa 0x344c04c84e1115e) (w 0xa7c4fa86f30de2 0x2d5c297813d0df6 0x8c17782ed0622 0xbb601188b104ee)) (q (w 0x2ac0008da90ed5 0x20c421b882485df 0x20a41078703097a 0x7a405e882d1066) (w 0x13845db80ab05de 0x130c5f988f085df 0x212c03f82028677 0x2f521b9c0991b46))))) (q (q (q (q (w 0xe9c21088371b5a 0x4fc1ce80fb05ca 0x2d5c1b98c130222 0xdce0e58bb709c2) (w 0x20b440b8c251825 0x45c6853d06e6 0xcec177840d0396 0x1b542aa85590c76)) (q (w 0x19a43328dbf0dae 0x1bcc3788d130ad2 0x4f437d829f13ea 0xbbe3648b570a5e) (w 0x35cc6318133026d 0xa541d38a611d0e 0x320209bc869105e 0x4dc4268339041e))) (q (q (w 0x4da1b9c8f50656 0x72c000884d069e 0xb944348373081a 0x15542ac863b11ea) (w 0x4f45db86d70daa 0x318c1c141378d92 0xdce1d38a610496 0x1aa41f6836f171d)) (q (w 0xce4606898d0c4e 0x21321b7c52f11ea 0x21a41b7837386e6 0x1b545db840d05ca) (w 0x1b2436b88f50ab2 0x21a4000837286df 0x1acc1b782e50396 0x156447a890f09ca)))) (q (q (q (w 0x4dc5db86d70aaa 0xf7c17786c9027a 0x8c13b82ed07ba 0x35cc09987b6826f) (w 0x4ce1d38a611d0e 0xce413bc20f1575 0x2404195813310a6 0x20d436486d50c76)) (q (w 0xd3c09942ed916e 0x10340e5800110a6 0x1b5c2aa883505da 0x22dc36486d50c76) (w 0xe0c0588cac8267 0xa541d3824b0ed6 0x1aa41f68c0685db 0x303469487130c4e))) (q (q (w 0x103417688530672 0xbb6001886f1202 0x1acc17681cf04ed 0x21bc099891509ca) (w 0x1b5c36a855905ca 0x2404297813d176e 0x228400188b70d92 0x22dc1ee83df07b6)) (q (w 0x8e0118003026e 0x4ce43d820f1109 0x220209bc8f11319 0x2ac437d89f5173a) (w 0x344c5e542778046 0x215c31186fb1b5a 0xac2108c1f1282 0x156440e8a49143a)))))) (q (q (q (q (q (w 0xd941b385550aae 0x224c079837b15a6 0x14bc011827710e2 0x226c558888284ef) (w 0x9de011827705cb 0x2e2a176cbb71281 0x4cc42a86510c32 0x21ec19583111b52)) (q (w 0xe72177cbb70156 0x1fc101836f8782 0xbbc20681cb1036 0x6dc224849f10f2) (w 0x304c4438bb30222 0x15a4334866503fa 0x1bc404c84e11102 0xa7c68989f50de6))) (q (q (w 0x9dc201813d0df6 0x1fe29780230fb2 0xcea177c1af1835 0x1e411c4373898a) (w 0x24c18c8311143e 0x1d4c3c284010866 0x1c240038acb0ef6 0x287436a802b0b8a)) (q (w 0xd9c2ac8a4905de 0x2b4c350836306ca 0xe14001852f06f6 0x1e603f80f304ee) (w 0x21a203fc0231106 0xac31d8c1f1c6e 0x292450e86d5042a 0xd8c2ac88b1105e)))) (q (q (q (w 0x14bc1bd8ad30d42 0x9de3f688f501e6 0xe2626c83551bed 0x1e603c827700fd) (w 0x1fe0e285510b0d 0x36b41dfca251a79 0x307c4a0886f0c46 0x292450e802b0842)) (q (w 0x15641b28367106a 0x2b4c57985550aae 0x246c07989010a5e 0x8c44483c38006) (w 0x281c0018079116e 0xc01180791112 0x1e627384fc8047 0x25fa200c70310f1))) (q (q (w 0xba445844338cae 0x2c4199805a85d3 0x2345db8da88873 0x21a222ec4070887) (w 0x1022237c86713ea 0xc3c5c2448b8046 0x21dc1c784c30ae2 0x127e2918119196a)) (q (w 0x1366613853d0b4d 0x2262271cc5b0001 0x227a275c8811562 0x36022c3c8871b0e) (w 0x32d42d388710aaa 0x139422481fd0ad2 0x361c44845938a46 0x72c2c3859310f2))))) (q (w 0x14f452084eb0916 0x20722c3c023027a 0x168640d85939562 0x21c44488ccf1139) (w 0x2edc0e681cf093e 0x336459d8409080e 0x50c22984eb0b0e 0x13ae01180030df6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,990894183341555753),(1,69824693149721),(2,549474892626935839),(3,222653386473476),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,123156175143044),(16,14623232151585051086842252609250861065),(17,46733606772761),(18,531478638207057970),(22,4706014259377751952948559950749830),(25,125358017388681),(27,125352848924696),(42,123153825669144),(45,193140408490553001469529890820),(56,756688309946753156),(57,4056937535863762914958918949142660),(58,900812294115631236),(59,5172571574543105002712366415233110),(60,414381199403425812),(63,123160269340827),(68,300845505733192607123278528083850012336273),(69,1805994034016723022),(70,5704884269),(74,1824000733125787664),(78,7563944286425543966854),(82,455617247167162834287646662729),(83,100067035119783),(84,95668115996806),(89,3837319124235667931153),(97,27203708975713965090119705),(98,7563980316871830511749),(100,1153052362330144913),(108,1144037463540572278),(114,824246153520513171),(124,3099206139966084235268),(125,391859901389021204),(133,98966516727957),(134,810733155279609988),(135,30225949719762041823182852),(143,684616968053465112),(145,212949262803023434589264822288),(150,8191327264457341788313),(152,60755311661705892692476038),(153,68915412928734957112901648),(155,529870376669163829950157144080),(156,117658147291287),(157,117659959255191),(161,17114603735),(172,69824693149720),(173,70124191552762045392953493),(174,1765480330611736622),(175,55617340003333672759754888),(188,999920078253449373),(193,8080516166485946712196),(195,8117346603139205333137),(200,121506639339669),(203,121501739647029),(207,53199119357142800555049013),(213,17114652897),(224,1004400035360940166),(225,869297544702009501),(232,140199275970604),(246,869290396399902854),(250,842273747780272281),(254,423386749323616326),(256,1004350551364132889),(257,515043811100873989199422914694),(258,8707678449441822711941),(260,1035927430970384486),(261,3246919708542524096529),(263,3726625151741696655376),(286,55531243479117),(292,8486533697737938059366),(297,1031430429688012948),(301,17282012686477014632390436164749901828),(303,60755274759210546018631814),(306,4501537032622934736915),(314,727947130590235460932083179554),(315,123151006998553),(327,131403183644839),(328,1035923583082487970),(329,1035927981531652258),(334,17114603615),(335,140202833215622),(336,8412548564160080543784),(337,123157449908269),(351,20272937948650816109852659321869156370),(353,499956736397221924),(354,15052993565896005427204),(361,788223404620939427),(370,1008906384169410585),(372,1008908583326720063),(374,32039670517602758412091396),(375,396351403905458196),(379,515045020690834944425465094277),(380,35666780062882019517325337),(381,12147523668),(387,980486897386778786308576092185),(400,1076457628526428294),(401,869294244891959449),(403,8523792463),(413,7895737939986670592079),(416,58337570675921678262050950),(418,70125077104573321095487640),(424,62870636635070970534658181),(439,7084373982003598655638),(441,963835197349601359),(452,1153049061714403473),(455,34088551759894),(459,8486529193584326156325),(464,828762947891486873),(479,9371999943919993593982),(481,9371788209308377194521),(484,2474723869777776980333808287367191),(487,118209849516179),(502,4501537032622934810643),(506,572022027821768727),(511,815240603533221972),(512,60452932272520438678724660),(517,815242252061605928),(526,887298196832829572),(527,109412279795844),(530,262473817026211141840735059986),(536,32946327961800136819097604),(537,17113669727),(540,1582206232097339944674742583238660),(542,66497819971824075770593324),(543,125358017413317),(544,112163609419908),(545,3136297809038975279134),(546,125358017388676),(549,179226167279687),(550,179227241021511),(551,179227241136199),(553,14362935495),(554,15436677319),(555,15436792007),(558,3136297809039847694366),(560,98530701312902803938115592),(561,98531291680770756681695240),(565,974901),(566,14462598670296438546457),(567,1153061703882817580),(573,100616656593033),(580,1824016129241759820),(581,46733606518809),(582,923326993851793540),(585,4538430527368699109414),(586,29140078370836),(587,986377388634980484),(588,1058434982672908420),(590,128657491853447),(591,171521920866723104682113438423764877647888),(597,4501537034272000925731),(605,4095654622005155168295),(607,869295345208893593),(612,14499532685342140456964),(613,6044460151296494579917000215379994),(614,8117382639083049926789),(615,2393517471524357842078643035291669),(617,184723389906960),(618,8707854107422362206348),(620,77379554490089514397335704),(625,837757501822681129),(629,631417429492414646667383939097),(631,1153052361323290800),(642,454910296507981844),(643,292185285143130405016711774231),(669,842273746907742311),(679,554649429692801414305321910405),(685,3911128627875431432268),(689,61963942288379895728021637),(690,7932969247590541795488),(691,3320567072149536391172),(695,1576312102422495262),(696,1576329145188302878),(703,140203706245335),(706,1053962173263577112),(708,76775054655256758290907283),(709,1144037465621446814),(710,1144036915530088593),(711,1787958192480002066),(712,905323042515001497),(713,819740899793084441),(714,9408852909017017884806),(718,34088551882790),(720,819754098697609241),(733,14905446649199623692322),(755,128106528039079),(761,127005875413161),(765,486445391383535689),(766,495452590638030889),(775,67076987985997),(776,8707903660212067082409),(789,499958389490360388),(791,15717659148632994053505028),(792,1040432131384615062),(793,633895425966095133300089233584),(794,8117409660680814141524),(806,5152180223495322671225823971057672),(815,1648378493627318318),(816,1648386740300103726),(824,140754603040943),(825,140754603008175),(826,1144045712696983726),(834,828762947891437715),(844,257522661147534504764931063812),(845,8486344542154266804326),(860,117656267997263),(869,729669461565677620),(879,2576158204948905274243567503949862),(880,8449514104402369257605),(885,8301940156211544694937),(890,62870636635070971071570060),(897,463922444504834121),(898,30224768984008544149979140),(899,1751958535203831884),(900,216056316706820),(901,97318390186118),(902,12550643859),(903,2393537275542229060697059556999172),(904,1806001730732277836),(905,1783468336479453200),(906,486444290798067748),(907,1842015131635269648),(908,126457260343401),(913,1765453937969971216),(915,9408852908467262062726),(916,15053020601789300105250),(917,3763523139640452431888),(918,1360506087669567373629948946908575261727539204),(919,1787958192144269316),(920,140203236450505),(922,3837377682026946535465),(923,3252503),(924,5704687635),(925,3350807),(926,3219739),(927,31435797948646749693878342),(929,32644834507276465109377092),(930,2877899259225504415760),(931,842273196815597612),(933,1076462577201275042),(934,1346637318593495086),(936,3252517),(939,486447590608248900),(941,3252519),(942,69823915659915026832359586),(944,3350823),(945,3186987),(946,3219755),(949,23575861470594267242283024),(952,905318643394617489),(954,477897147441575265350059556917),(956,1769972933713313868),(960,12147982436),(963,3252549),(964,396363501016621075),(967,3252551),(968,468429893160771625),(969,3318087),(971,32947139744651717431099436),(972,3837386668332527419400),(973,1783483732595425356),(974,13422501913),(975,900808995714924616),(976,8523710556),(979,1040454672580264008),(980,3837138964855463813125),(984,774708206148550700),(985,869289847180992665),(986,756693807639068712),(987,1144003375592931454),(989,1026909785281298532),(990,179772432990212),(991,140203504943297),(994,89070912028804),(997,1035916984536039526),(998,963859390498111574),(999,810737003167514676),(1001,89070240825428),(1006,1153027619828375712),(1008,126456052408487),(1011,218258830065735),(1012,77380624392205599041568840),(1025,729666712316706840),(1028,35738087776304),(1041,864780198695960640),(1043,106115087179830),(1044,128657491853468),(1056,819744202422255670),(1059,69823350923296),(1070,1071983719269867686),(1073,38552297569994021548034675799656833092),(1083,423386199433338905),(1086,8302025711408915816588),(1095,9408708775135029731462),(1098,756693258285949060),(1116,65893984305373307922112576),(1119,1013431976647418013),(1126,18112881600840248593723887170487468036),(1127,108312365498509),(1128,729669461565677652),(1129,128657491853396),(1130,34088551882774),(1131,1026913084486623269),(1132,193140711054053807001964789769),(1133,14698373267),(1143,842268248611356806),(1145,1013416030708703366),(1147,1013405584475758726),(1149,842268248611332230),(1151,106114751643782),(1153,66497819940297229447889030),(1169,123159665246297),(1170,3468384250457521315862),(1171,4058752127206357917737),(1172,3726656682439264059465),(1173,12550774947),(1174,8523224525002375504008),(1175,900820541996081253),(1176,17181958319),(1177,1153052362061488304),(1181,884795),(1182,9445602257235738886297),(1183,224852409729028),(1184,32039854985043495507607556),(1185,3691421716),(1186,3959857188),(1187,218255339962372),(1188,7121267466302190198918),(1189,1026915284316102803),(1190,574473998380521677947751030866),(1191,486445391383207977),(1192,1153027619627073705),(1193,8707655931444088512657),(1194,71335257271255916770336908),(1195,3959857172),(1196,55528894382121),(1197,887291046114533458),(1198,11073396786),(1199,463904850171019305),(1200,869292046472691846),(1201,140750441783456),(1202,569519521424157798756376035400),(1203,716157013416116371),(1204,55528894382125),(1205,572024229194113079),(1206,29140413947945),(1207,1810540),(1208,1941725),(1209,1049448671051579432),(1210,4058752127205888016406),(1211,12550660253),(1212,981896881503576211),(1214,117661167190105),(1215,17114710111),(1216,9445777926758532939921),(1217,35667370430758769427669033),(1218,1004372544080232558),(1219,1071983720276500646),(1220,69823350890544),(1222,32039854985043496313012240),(1223,4686022498754260066359),(1224,378340305407344664),(1225,833265447134036008),(1226,77379960363496781145694330),(1227,1049449226176331828),(1228,8301940162809621061767),(1229,837758600931737658),(1230,17114685665),(1231,95668115996756),(1233,833258850064269364),(1234,69218419556783805007446152),(1235,97318120980524),(1236,8707908161613006905520),(1237,1031448023216431277),(1238,7895936133009253769302),(1239,47834460618772),(1240,3099291723202612600836),(1241,4706083584322330994628697533776004),(1242,869292046204256390),(1243,8560158545546373832840),(1244,828762948092846230),(1245,828762948495548566),(1246,30240126828564),(1247,50583374045204),(1248,567041827403446286853348728966),(1249,56631627382820),(1250,70124191579785292424700040),(1251,8412580045369423429668),(1252,753723),(1253,8560284664479895593158),(1254,584378428746742609997659922589),(1255,8523653165),(1256,1040449724912951449),(1257,1008909131741110404),(1259,89070643503128),(1260,70126146975197199200444552),(1261,125352849080365),(1262,1031425481348817032),(1263,8560118008751278309512),(1264,8707705475438841536675),(1265,97318121750662),(1266,8560118009301034098824),(1267,9445746396615218036889),(1268,6778748973),(1269,12550791341),(1270,68009493651589786521206920),(1271,17114341551),(1272,7969822190145161560087),(1273,9371810715761507786807),(1274,140754602959063),(1275,3800484178484351311913),(1276,8633918495295444107418),(1277,1810559),(1278,4095654622005155168305),(1279,8634089657922894405765),(1280,32040297805993100722716676),(1281,218256615301124),(1282,968376734759198867),(1283,46733204037657),(1284,314473646569893875051563532364),(1285,869290396399935622),(1286,753715),(1287,69822948237334),(1288,8818588603513530818696),(1289,127006882062505),(1290,9445881511201578803369),(1291,77378373727306169065906310),(1292,69826908110910),(1293,571991241496346666),(1294,396363501016621076),(1296,4353854988144777797654),(1297,1040492),(1298,14698373277),(1299,210466129132587454921537937429),(1300,59380540940324),(1301,7121271971552024567942),(1302,46732801245189),(1303,9445804936813304217769),(1304,10805059646),(1305,8302025743848535761049),(1306,216057726263300),(1307,129208187412678),(1308,3984965149813551734804),(1309,15034138713),(1310,4685968438514153873433),(1311,8560302678878136598664),(1313,1153027618821578897),(1315,30528623955072464741277704),(1316,46732801245209),(1317,3800358072196287201288),(1318,3800484172986323378212),(1319,59380608049188),(1320,1040457422434017446),(1321,968375087236694169),(1322,32439150157865),(1323,486445941139406884),(1324,328785314464317460),(1325,128655344099495),(1326,140754602025055),(1327,8707786537483153735837),(1328,101167352062115),(1329,9445795929614049476777),(1330,3247009808025748152345),(1332,100616656593046),(1333,118209782292633),(1334,995415928669397190),(1335,3246955742287815188500),(1336,3136275277845557878804),(1337,118209849516185),(1338,454911396825079828),(1339,31435797948646748888268820),(1340,50033685340228),(1341,1058471818326024355),(1342,414379550068875332),(1343,17047142519),(1344,463906499706937385),(1345,819743653069250706),(1346,127005942538409),(1347,9445795942808457650352),(1348,1004422576154566802),(1349,55529297059881),(1350,35737148137504),(1351,531485236082286662),(1352,1153051260939010159),(1353,140203303690406),(1354,463926292795432998),(1355,102815747006621),(1356,391847256133091353),(1357,752158315597078536),(1358,50583239565337),(1359,9445881507354093740233),(1360,99514325671960),(1361,193135270555792614949463916548),(1362,3691421732),(1363,553993337607725076),(1364,129208120172745),(1365,31133492715770148257153028),(1366,8523364146487770816665),(1367,7248511027),(1368,46732935602201),(1369,382835107532316680),(1370,30240126844950),(1372,1941596),(1373,139650124464228),(1374,1837526928123871308),(1375,869294245496037524),(1376,869295345141883030),(1377,140203236335814),(1378,3246874668697624141832),(1379,5571448183400665071686),(1380,70125113957525223174881433),(1381,213857293451268),(1382,8117346601489669456017),(1383,6494033126851788021869),(1384,69826907979838),(1385,6174449684),(1386,15503581353),(1387,8117409653533988520083),(1389,9408902454662783312048),(1390,1013430875927879833),(1392,1153043563283464256),(1393,3837377677628765667349),(1394,1153027619761234080),(1395,12349530151),(1396,1040476),(1397,38387748555682380975104053),(1398,140200686059680),(1399,1148524020200874137),(1400,486439343197167684),(1401,46732801359897),(1402,123157516558372),(1403,15772418269),(1404,17181958379),(1405,4353827965997123420182),(1406,50583441154116),(1407,1153027618821636249),(1408,140750441750688),(1409,7416383839136319111304),(1410,9445881510651823202480),(1411,101167351980185),(1412,7416383839136856023180),(1413,1013420427010170904),(1414,46732801286149),(1415,101167352111273),(1416,1153027619761160345),(1417,128654404575399),(1418,30240126902313),(1419,55617339931263982684496008),(1420,15772115117),(1421,109962438172777),(1423,454892702778163205),(1424,12550578323),(1425,3246910701343672049672),(1426,1044961020786090153),(1427,123708011552928),(1428,122060489056413),(1429,50583374045252),(1430,1040455223880638665),(1431,55529028624425),(1432,140754602934447),(1433,9445881512850846253229),(1434,3173164278886158188548),(1435,8486529217773984981065),(1436,108308070064213),(1437,14362787959),(1438,65289410679062857581273236),(1439,3984965149811403989012),(1441,463904850171043881),(1443,8191327264457341984921),(1444,1148549307223376006),(1445,486444290798067732),(1446,123155503587413),(1447,117657945448533),(1448,1044961020786090148),(1449,102816082665626),(1451,1499271),(1452,140200686059696),(1453,6383303118964600709204),(1454,29620711947609596695445539),(1455,123158724812885),(1456,140200685994144),(1457,38387305910397901178519568),(1458,123708011552925),(1459,14497276039),(1460,382836206641291283),(1461,486445941139071012),(1462,3763460089245669244944),(1464,4353823444802960932889),(1465,1053962173263970376),(1466,1008912431215542398),(1467,17248559260),(1468,76775423635187974798934142),(1470,102266796204086),(1471,50583441154068),(1472,4353927054535982620710),(1473,1148547663124029610),(1476,4381418948600595886251992049705010),(1477,9408902454662380519569),(1478,9408852908468805566609),(1480,125359359328361),(1482,69822948237350),(1483,3726571101399275610137),(1484,3837170490052855488520),(1485,100617462030499),(1487,1801492083791020062),(1488,8560118005452542083217),(1489,1053962173263740972),(1490,314460346208932596312183013380),(1491,35738289020969),(1492,815240603533221912),(1493,32038231518424479794610180),(1494,33549388792942766262992900),(1496,1053962173263904832),(1497,1053962173263806516),(1498,414379549934166035),(1499,745557),(1500,3837107435809445978117),(1501,14623090117770467913338498048474644484),(1502,35667370430758769427931209),(1503,68010047175524581379350664),(1504,463926291654434857),(1505,218259903807559),(1506,1787975784867405842),(1507,463926292661215268),(1508,100617461899414),(1509,1053962173263822902),(1510,14610393306415957008400),(1512,12281241623),(1513,8227779330014840504342),(1514,1053962173263708200),(1515,33249297426088779860983830),(1516,828761848849571973),(1517,2474746156930573076588095393259541),(1519,3505034512886631948292),(1520,2877980331165824040976),(1521,572024230804463647),(1523,25993897523213369436422148),(1524,67103352950386161659338793),(1526,38387748600715076633305108),(1527,2576168112700570624420209165434910),(1528,35738087710761),(1529,4353854988144777797702),(1530,35738087579673),(1531,797194311400996900),(1532,105784514494018109514694676),(1536,396363501956341780),(1537,3837233542096906035205),(1538,4021804587618616844308),(1542,3247009785483343634437),(1543,4353900032386247475235),(1544,125359158239364),(1545,51682885672982),(1546,468400752277372933),(1547,127005942538403),(1550,486445941138989091),(1552,14462819353826146312208),(1553,100067638698036),(1555,9445746397716005068960),(1556,8412616112100734443564),(1557,3837125451857222836232),(1558,129758144053359),(1559,106115154485414),(1560,7969961822626277163157),(1561,531457195313979417),(1562,118209782390937),(1563,140203236311206),(1564,71334740861516989100040349),(1568,127005875265686),(1569,3837377684775725506565),(1570,1067461420562292834),(1572,807172572763133262769930436646),(1573,14610172622886114959385),(1574,1153027619761332384),(1575,3837170491702391414819),(1576,982955825293259964260374749202),(1577,17614096578917603579824665605880037380),(1578,455616642335322652947054788693),(1579,448166334445281627679515459600),(1581,1810554),(1582,31433584114150981452881941),(1583,31435318297265438485454873),(1585,123157450342549),(1586,3800484190580187258921),(1588,218256615219220),(1590,3984965149812410720297),(1591,141302546022500),(1593,105565263790144),(1595,35736879570961),(1596,869295345544593568),(1598,3246847647099859902472),(1599,486445941139087396),(1600,15033868388),(1601,99517345857580),(1602,193134666092882810383789850628),(1603,14905257468874591666192),(1604,38387896044061079367925786),(1605,4686022498755333808183),(1606,4686022466316049661978),(1607,123156846076005),(1608,218256615178265),(1609,59380608049220),(1610,99516003680280),(1611,2109588495269298967992738181750792),(1612,55617266090219750353051716),(1613,31435797948646747076198405),(1615,1071983718397567139),(1617,30529029805962833669799940),(1618,1769961385082691605),(1619,887299847174111366),(1620,118780208786918950998032392),(1623,3800421139085892444185),(1624,58337054090504974547550261),(1626,35666558697440188184322073),(1627,193135270740314107678650736649),(1629,114912388489348),(1630,2393542227302386215730607370190868),(1631,3136275277845490769940),(1632,193135270371347694958948777988),(1633,531457195314110505),(1634,1765480329537863710),(1635,140203236532439),(1636,876589),(1637,29140413898787),(1638,9445804952208480247977),(1639,454910296507981849),(1640,35667112131297494145056841),(1641,17181958375),(1642,905319193217540233),(1644,140203236565190),(1645,9445602257235738861721),(1646,13423386765),(1647,1040457421427155113),(1648,17114652865),(1649,12953501750),(1650,923333042709495965),(1651,129208187412646),(1652,8560158544446459527332),(1653,91882088771732427979923472),(1654,14647169687227289714692),(1655,468429891147571236),(1656,55531981414441),(1657,100616656699545),(1659,4353900032388126613551),(1660,7969822189595405746312),(1661,65288746528717261757423752),(1662,572022030170857527),(1663,6778429485),(1664,35737148063761),(1665,32644834507274265884655636),(1666,57181383073837),(1667,876645),(1668,486439343197167636),(1669,1058442681066487971),(1670,6715371477258046119973),(1671,7969822190145161576581),(1672,4381495706021261492624337459609732),(1673,140754602959067),(1674,60755311621173496046141574),(1675,70125113957525223174865049),(1676,463904850170945558),(1677,1053968771273293926),(1678,130307430326404),(1679,586853704731460055642573701252),(1681,9371761233896812986494),(1682,9445777915215808602288),(1683,70126146975193350909526149),(1685,572024229798092847),(1686,70124486732196270763475077),(1687,8560118007651766509701),(1688,963873136004235415),(1689,1153052362061250669),(1690,66498963701488990584733843),(1691,900805694293991495),(1692,3726638666391285735444),(1693,486445391383437348),(1694,1144042962843959422),(1697,125357748199465),(1698,129205167038618),(1699,7711207445555250249796),(1700,126455314186407),(1701,68010047171014384816431240),(1702,628940037776913478527738871934),(1703,1148544913605574728),(1704,999920078253678749),(1705,129208119943341),(1706,9445881513402212679855),(1707,463901001746030614),(1708,1040434329870999715),(1709,106115154256022),(1710,1787958191875989522),(1711,56631627194409),(1712,9371972910221762240575),(1715,6899870508621260685452),(1716,1941631),(1717,9999704117),(1718,55529297059885),(1719,1652863947285708816),(1720,572024230804963375),(1721,8707655931444424056965),(1722,55528894341140),(1723,140750441676945),(1724,32439150157850),(1725,6494042138999314997388),(1726,101167217672229),(1727,31435797948646747076239365),(1728,3394597273064513642521),(1730,38387195193896963911598121),(1731,391847256133115929),(1732,53199119402182096639008866),(1733,54429986775078),(1734,125355600715860),(1735,121508920295477),(1736,828761848245624985),(1738,1026919682362122292),(1739,8707655931444423991429),(1740,14462634679850527547410),(1741,128657894621388),(1742,531454995149824019),(1743,454914145805574217),(1744,130299040931876),(1745,1053962173935091798),(1746,77379554490086765215948960),(1747,486445391383273517),(1748,27203708975713964217704478),(1749,4353679326865300561939),(1750,8302025737800416338077),(1751,572013781484757033),(1752,783714856385847430),(1753,56631627194404),(1754,31435502800738821360656454),(1755,8634085144975337824411),(1756,2877899259225504415753),(1757,140203236073638),(1758,140203236188329),(1760,140750441873577),(1761,140200686059689),(1762,140200686051497),(1763,1148547113099509926),(1764,1148544911861424294),(1765,572018182417276977),(1766,1040432130579177622),(1767,9408911457463119298718),(1768,4353850486194484994118),(1769,1040432681274515600),(1771,100616656593040),(1772,69822255308815611099938950),(1773,201762665545732),(1774,1053967671761666148),(1775,55616823408919120069165201),(1776,842274297670336615),(1777,1153061708313092311),(1778,6899798442230055862412),(1779,2109620689871418346621656369348612),(1780,9445881510651353235601),(1781,7416433385879851180166),(1782,36876591429803774273183794),(1784,37178490793767361799880748),(1786,8449387998665067561094),(1788,31435871735624143573909512),(1789,55616971036922052972101768),(1790,123157450268821),(1791,55617007930405251917725829),(1792,65288783485254154289569928),(1793,7896021708000048857174),(1794,815244452360765524),(1795,1008895387510186133),(1796,16322195845417702990692356),(1797,71939609410478412202131478),(1798,123156175200405),(1799,1031419433027993733),(1800,8043699253277296402579),(1801,1008905833676054674),(1803,101167351931027),(1805,60755754297986471634763909),(1806,15369764916),(1808,218256615219225),(1809,815246651652546713),(1810,828761848849703060),(1811,55529028624429),(1812,970580657874948922719985008662),(1813,4353922552585689817158),(1814,9371761230047717007486),(1815,8188158051),(1816,4501537032623069241394),(1818,1270061829732941851),(1821,269902968419197943424791945253),(1822,6309335946452026146842),(1823,67077390770268),(1824,328789163828871193),(1826,9445777926760881848493),(1827,3505232690514038734872),(1830,14499672300780288917508),(1833,3837251556495415623705),(1834,1837528577391312941),(1838,33551602663468979917799451),(1839,69519212080070323577438310),(1841,1153052362061512813),(1842,968374536876777616),(1849,5571448183400665096262),(1850,3556933651),(1852,55617081717386495296479377),(1853,126457259827241),(1854,100617461899411),(1855,4686004453566807547935),(1857,8486344536107691049062),(1858,19608181959034339802322495421376831510),(1861,127005875314838),(1862,468429893161033796),(1863,572006636337086509),(1866,569518312055557765267955957804),(1867,269902968788200386592122716204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac424f81431101 0x2edc20380030d6a 0x8c20481cf039a 0x2ccc2ba8bca8b0f) (w 0x108442b8c271b5a 0x2a7450e84430aaa 0x161c438889301e6 0x101c0e581cd0656)) (q (w 0x136c37d852f0812 0xb9427585a10046 0x1b5c74b86d485cb 0x2edc34e85af0b6a) (w 0x161e2b4870289d7 0x1bec26d85791b49 0x1f403080ca8b43 0x24ac477870d0f9e))) (q (q (w 0x1f6440d86c910e6 0x33dc099406190aa 0x18ec34985f70c32 0x110c27580610daa) (w 0x72c0e681cf0656 0x221c3588409080e 0x2b3a030c02310f6 0x292436a829f042a)) (q (w 0x155c2ac80c310ce 0x1fac5798ad30d42 0xcac07988f1105a 0x43a061c023080e) (w 0x287436a802b0b8a 0x1a841b283671492 0x148c54e855915e6 0x168407984590186)))) (q (q (q (w 0x43e01184090396 0x220a099c6fb153d 0x160c379427784ee 0x176e03684788b73) (w 0x222a2f2c6c11969 0x243a31bc36106c6 0x137c53146819b0e 0x226c34088828ddb)) (q (w 0x83c19884068d03 0x1c7624581cd039e 0x73c2038cf7041d 0x16bc2fc848b039a) (w 0x117a38fc0230d62 0x1e3c3d1844f09a6 0x341c0e7879b0e0e 0x2edc57e85590812))) (q (q (w 0x1c8601184270c0a 0x245c38f89191a9e 0x140c0a1852f11ea 0x50c13b47258d56) (w 0x24c405441438e4a 0x142c5e885de8e4b 0x1d4e2268afa8a17 0x1bc42b486570a15)) (q (w 0x6ac489450b8de6 0x1d560a189110e3e 0x227438f81ab113d 0x101c5db8755093e) (w 0x7340e786ab06e6 0x8c001848b05ca 0xb960a18b3b0a5e 0x83c1c7830f080d))))) (q (q (q (q (w 0x245c24581cd039e 0x23d444d86ab0232 0xb940118681121e 0x6ac48742e58286) (w 0x50c478871f1226 0x50c44086ab1222 0x18435582a08357 0x16b4285853d0c02)) (q (w 0x26fc221855509d6 0x304c088813f073a 0x1bcc14f856909c2 0x1394172813d16ae) (w 0xdcc24581cd0396 0x6ac35984070286 0x175437d80230a5e 0x1ebc2aa808a80c3))) (q (q (w 0x2edc2b4857109b2 0x247435588868117 0x14f45c6829e8543 0xa8466c8ac30fde) (w 0x111c4df855500c2 0x22c60981fd027e 0x72c001813d0df6 0x1acc1b9848b039a)) (q (w 0x1860a1852f0356 0x1860308c8104ed 0x29d438f8bc30f35 0x304c0fe813f1802) (w 0xdcc5db8d070116 0x4f424581cb039a 0x1acc272852f0006 0x1840d581430df6)))) (q (q (q (w 0x2134142885c8117 0x83c33484070662 0x1c7c0e681cf1232 0x18404588f50916) (w 0x18617281430046 0x1eac226857103f9 0x29d43cd87790f1e 0x243a045c4e51802)) (q (w 0x30e03081430186 0x7f43f884490fc5 0x33645c68569053e 0x14f422981cb0b4e) (w 0x1ab424586fb0aaa 0x4f413b8ad3021e 0x3cc1ba852f0286 0x1172030c0c300c2))) (q (q (w 0x2404011848b039a 0x1c72061c00300c2 0xc03089010046 0x2cb45548b78821f) (w 0x22c48a872111d6 0x92c6728bb71a0e 0x30c245886f039a 0x248441a891b0a5e)) (q (w 0x43c42989010e3e 0xc03086ab123e 0xe9c1c788a08117 0x83c1c18407061e) (w 0x73c073813f0496 0x122c045886f039a 0x247c08788530186 0xc48080230d56)))))) (q (q (q (q (q (w 0xf0c45b402380c2 0x8c4448af306c6 0x102001c0610006 0x1272011c05f049a) (w 0x1faa02fc55f0aba 0x22fa030c0490a36 0x160c0bc408b8aea 0x255403e80a88187)) (q (w 0x42408087b6821f 0x5e61d38e248287 0x2e2a0d5c23519d9 0x267c469835b0c9e) (w 0x1cba13bc66d0cca 0xb96501837b01d2 0xaca187c6431211 0xa146e443c38486))) (q (q (w 0x1176325800e8887 0x242c22485ff17ad 0x19842298263186e 0x28d43e48459072a) (w 0x7c39187170872 0x53c19b832f07ca 0x1b7420684090296 0x2414294811911da)) (q (w 0x136221cc6b50006 0x1b542aa869f17a6 0x72c355830f0db6 0x4642948cc90872) (w 0x219409e89f5120a 0xc48388970d6a 0x4e44ce89f88917 0x1aac187449f873a)))) (q (q (q (w 0x127c45686c90daa 0x219409e89f51736 0xc3e1d38b0f0006 0x1bc41cd828f07a1) (w 0xf8c6258438893f 0x3bc1728d871992 0xd844fa890506f6 0x225c245887f120e)) (q (w 0x10e6001886511da 0x241a245c64f0d25 0xc3e0018439061e 0x1bc4689857d04ed) (w 0x33fc484861b0de6 0x21fc483800310ca 0x241a13bc003061e 0x9de00182770df6))) (q (q (w 0xf8c187c32f080d 0xb941178c90865f 0x10e606a86a885cb 0x516204814511a9) (w 0x1982285c1cf1a01 0x2c8a2c1c4c71ade 0x17fc2f04681835e 0x36238ec6b30892)) (q (w 0xe6a38fc1ef03da 0x186c15d4721841a 0xc34170876a8eab 0x1b541e28005080e) (w 0x190c49d42e18d92 0x21644f488b28ed3 0x21aa3b9c6d70d92 0x293a3bbcd071992))))) (q (q (q (q (w 0x181c3bfc2270c86 0x216c113883e8f07 0x34c3544785918e 0x1ebe30d8e448f47) (w 0x58a3e4c27d1bf5 0x54092826101fe 0xc5c37341258016 0x69a130c3f3078a)) (q (w 0x81404184cd037a 0x224e5a98a0a90bb 0x229616b83410609 0x1efa454ca2512f1) (w 0x38ac3cb47bf8afa 0x22ae36a86d70952 0x202a45fc3e715d5 0x372c203411f823e))) (q (q (w 0x1b0c3578ad10dce 0x38fa49ac3e111bf 0xa5c1ca49378d8a 0xe5418e8cb6852f) (w 0x24e61378d190bfa 0x1c9437981c507a5 0x25e63018e528e4b 0x11340288ca90f19)) (q (w 0x9bc13581bb16da 0x21dc1ca8a9904ce 0x25ee08c84e50a1a 0x98c6a48c2d0bbd) (w 0x267636486a89317 0x322a4d0c55909f5 0x9c64249d58d9a 0x54c06f8a8293d3)))) (q (q (q (w 0x7ec0688baa81bf 0x286c1e386e70c5a 0x4820a9c261004e 0x4861ca8391036e) (w 0x14624facd0f1a21 0x12dc22241298252 0x154454444458072 0x27e602b8ab2896f)) (q (w 0x33240468bb70f35 0x3d450fc72f1437 0x15143544a418e72 0x12a42ad85c1148b) (w 0x11ac4e48d070daa 0x2bcc531c6c906c6 0x21f44774a6786c6 0x185c15b487d91f6))) (q (q (w 0x190c63f461780de 0x2a0e29081fc91f7 0xbb2544c4f30d51 0x3a473a42ed8e72) (w 0x29943538af2953b 0x2ace31386a8953f 0x1cae395826f0245 0x2ade307842704b5)) (q (w 0x21f2567c1ab1921 0x283441980e70aaa 0x2a2c1bc837f116a 0xe5c527864310da) (w 0x247430387f1110e 0x6bc18c8db8872f 0x21f620382a50556 0x11ac17684f31565))))))) (q (q (q (q (q (q (w 0x255c1b186d70952 0x2b7e44981a295b3 0x99c3a6c74d058d 0x1b9c316874c95d7) (w 0x1b0c5ca8267079a 0x1d361f886bb06d2 0x2c7612b82450f95 0x2c8e48580031025)) (q (w 0x133c1bd4b2d820a 0x2cee1b48005154a 0x1b5c06b8547057d 0xe4c1e380050daa) (w 0x1b241ed83690d6a 0x375a15fc8fd000b 0x2d061d781271bbe 0xebc13e8e791bad))) (q (q (w 0x2d4e12887ca968b 0x21b43c182491239 0x2c761c18249963a 0x242a5aac0031541) (w 0x3fc58b4b6d82b2 0x1a45df8832962f 0x204c1d489191bae 0x2dbe48588c90006)) (q (w 0x39f441981051639 0xc40983a910a2 0x324a58ec8c91216 0x388c4368b798c86) (w 0x23a430284271066 0x246458e8b6f0a72 0xa8448580031026 0xe0a58ec8c906ea)))) (q (q (q (w 0x8261048b1d074a 0x2dbe58e83a514c2 0x79c2b2878310d9 0x8241438e651066) (w 0xdd41508b6f10a2 0x2c741d2839d185e 0x944124885083cf 0xf3c0f387210f96)) (q (w 0xa820f3cb1d074a 0x20ca1e7c3750f06 0xf3c436891916ca 0x190c43643cf963a) (w 0x1596355824b123a 0x15941e7c3cf10a1 0x10522b2c6c90daa 0x1fc4617828711e6))) (q (q (w 0x2c743808b1d074a 0x8262b289190412 0x1bc56081ed02c5 0x15961d2812701fe) (w 0x7d2479cc2f1639 0xe7409c812716a6 0xf4c1e788f304fa 0x82445a81e7074a)) (q (w 0x10bc4a341e7963a 0x1054380891883eb 0xf3e36486d88413 0x20ca479c3490825) (w 0x82448c8b1d83d6 0x1b9c49b84ba8413 0x16842ca81328977 0xbbc0d889248267))))) (q (q (q (q (w 0x23fa2cac1170296 0x1c0420b85ab0af6 0xa825a9c53309b6 0xcac4748e41044e) (w 0x2c9c20b8b5310da 0xecc40983750fe2 0x8241d8870110a2 0x1efc68d4b1d963a)) (q (w 0x1c9c47f855d0abe 0x1c043f881eb082e 0x23fa393c9211066 0x1fc40f5841712ee) (w 0x46450788b50e02 0xecc4098b1d1226 0x82439381e7113e 0x1b344c747279066))) (q (q (w 0x263e01880ca8f7f 0x22d2393c7271231 0x23240f3889f057e 0x2c8c46441e78e4e) (w 0x1c341244b1d8e4e 0x9260f3883310a2 0x21b4591c6430e29 0x1bac711891d11d2)) (q (w 0x246410a82490d56 0x9264858b1d1066 0xd5459989ff0f95 0x21b4495870d159a) (w 0x22c42884e10f06 0xe0c15083b50e4a 0x2db449086fb0492 0x2cb448c83750fe2)))) (q (q (q (w 0x79c41987271192 0x3a520f3cb1d027a 0x21b40418085144a 0xa861b0895c8493) (w 0xf2a375c4e51251 0x62c182472586c6 0x1c9e5058893059e 0xf0a3e5c0831d05)) (q (w 0x18c69343c384fa 0x1bf45218dd69253 0x190c3038a4e92bb 0x23cc50549ff8456) (w 0x40c34d48f3882a 0x624449469b81fa 0x5dc4b084168313 0x1e6a085c10b0312))) (q (q (w 0xedc15d4a438356 0xac1bf4a4f80de 0x1f2a50ec0f5143a 0x2bc23347cb9256) (w 0x2c764958e82959b 0x2b7a0a9c6cd02a5 0x2322085c1a70216 0x204c48580030412)) (q (w 0x1fc43e5810a8413 0x7ac4ab88b5032e 0x79c44380f31066 0x204c00188c91232) (w 0x88c1d588508217 0x221c5588a49113e 0xc464820903ce 0x103c0cf4b2d9026)))))) (q (q (q (q (q (w 0x7ac596886d0216 0x82448c87f11066 0xc46481e7110e 0xde2085c90b1026) (w 0x3552104c36314c6 0x21f4206440f8686 0x298e59c84749027 0x155422b89131216)) (q (w 0x14e426d89e70b42 0x23f440985f71cf6 0x42c41981e5027a 0x88c19989190df6) (w 0x2c72489c1e7110e 0x92434d8de51c1e 0x20cc085891310da 0x1a8439a86d69227))) (q (q (w 0xe5c48c473586f2 0x2144489839783ce 0x155455c8d729227 0x1a6c1a781a7163a) (w 0x79467f886d0492 0x244c0f388871066 0x1a2a124c10b1232 0x1bec4f18b8b1692)) (q (w 0x193c0458d1a9573 0xa7a045c9190c92 0x186c0458ab90132 0x1fc44898249123a) (w 0x2482045c9191066 0x42c09e808b16da 0x926520837a8117 0x22d41b188fd1216)))) (q (q (q (w 0xa7e0f388870116 0x3d41bc822115b1 0x1b241b185050daa 0x5b43e48e5e8a0b) (w 0xebc23d8e011a96 0x244e48c810b03ca 0x14e4489839710a1 0xafc44f850511d2)) (q (w 0x246447e890b1066 0x22d40f388870216 0x16f414f886d0116 0xa7c4ee886c872f) (w 0x247415f889f075e 0x42c04588b5072e 0x42c15f889f08f6 0x2b6214fc08b116a))) (q (q (w 0xde407a82bf8432 0x21441bd890b0daa 0x22d41b186c9053e 0x79c44388fd0116) (w 0x251415f86d48117 0x1f2c0d3429f8d92 0x22c46481f10d36 0x287a15fc9190216)) (q (w 0xa7c45a43978e72 0x21b43ba82bf10a2 0x1fc40cb8833072e 0x22c46481f111fa) (w 0x42c48c890b143a 0xafe0f388870a3a 0x221c1ac896d10a1 0x1a6e04588c903ce))))) (q (q (q (q (w 0xd844fa83ad113d 0xd6447f869b038e 0x279c0f388870fe2 0x1c042d38a3309c2) (w 0x42c04588c903e2 0x214215fc919057e 0xeb41db889f162a 0x32c443682bf0832)) (q (w 0x23240f887f10e02 0x221c0cb89190216 0x22e485808b03ce 0x267a085c01905b9) (w 0x443e241e7832e 0x56215fc0130012 0x2d5c3ed41598006 0x1f640f38adc85bb))) (q (q (w 0xf9c3ef89990766 0x15a42bc87f315a2 0x1fb43f187d10a2a 0x1484295852f0fd6) (w 0x2402280110fa6 0x27c04b80490026 0x147416e86b50142 0x1a6e073894283cf)) (q (w 0x2c7a3e5c60d0fdd 0x19ec37c47db81de 0x15c3cc467b8de6 0x24008801a8f33) (w 0x5f424e47ed8026 0x12760d381a1010a 0x20ce15280b1054d 0x1f6436583b302c5)))) (q (q (q (w 0x78c0218013008a 0x21b661b87f090a3 0x221e3f886630bdd 0x12402184db08f1) (w 0x1f8c6578886913f 0xb740248047113e 0x109c3e587f0910f 0x25ea3e5c2dd195e)) (q (w 0x1f523f8c2dd141a 0x1f2c3f187f10c3e 0x17c5958421110e 0x1f1442889d70aaa) (w 0xdd400980090022 0xb7435a81e70fda 0x140c26c87ec8f97 0x4c4eb88770ad2))) (q (q (w 0x1f2c0f5870105ba 0x4c3e2837510a2 0x13663f680090022 0x4c0228ba913d9) (w 0x443e287d10086 0x1f2e00180130012 0x1c0c1378a5d0bc5 0x1bec66c808b0892)) (q (w 0x1f2c3f182dd0092 0xed43ea82dd0d6a 0x1143f681e502c6 0x1f443e28ba90086) (w 0x443db88230006 0x21b23f8c0130012 0x11c3f887ef18ca 0x1f543e587e30092)))))))) (q (q (q (q (q (q (q (w 0x1fb40f28163076a 0x1f145d48043008a 0x208c00187d105ba 0x2400887b709b2) (w 0xed458d8b550026 0x1f145d481e502c6 0x1fb402180450f96 0x136441180030fa2)) (q (w 0x136600980110012 0x14d40f883b302d5 0x1ec23e5c043008a 0x2d2c321841706a6) (w 0x1fbc2cb85330fc6 0x114355806116ce 0x1fb40f584d90fd6 0x2400880130f8a))) (q (q (w 0x15e403047f18fbe 0x2402280110f6e 0x1f52428c7eb0026 0x105430283b1156e) (w 0x14cc2cb86c30fc6 0x1aac0308b670fde 0x1fc407580f110a2 0x1f2c4eb87c503d6)) (q (w 0x2402280110fbe 0x1fb40f387e50026 0x1fca030c4d90fd6 0x14542b4857919fa) (w 0x18400187d10a6a 0x12402284d90fd6 0x267c3f682dd0d6a 0x18604b80a1013e)))) (q (q (q (w 0x266c0308d6b0fb1 0x136600980090022 0x58c1db829f0fa9 0x1145588a1d0fa2) (w 0x1843ec80430fca 0x1f4c4cd82dd03ce 0x7ac00980110012 0x10220f3c4d90fda)) (q (w 0x133c46a84d9835a 0x1f941ed894512ae 0xb7435a80610fb2 0x4c00480111336) (w 0x1f7c0f387c48b2f 0x4c00480110b2e 0x25b459387b083cf 0x1f440b183b70faa))) (q (q (w 0x1f140f587d31562 0x114008837b01ce 0x1fb402180130012 0xb7403087d906c2) (w 0x155c03c45978fbe 0x1f8c14e870280f3 0x39c3e98ab11616 0x4c004801106f6)) (q (w 0x1843ec83610fda 0x11c6e3808b05ba 0x14d43e8429d8092 0x15e43e985151562) (w 0x114008829d0fd6 0x1fb402480130012 0x12616e80610fb2 0x1f9402488bf0fe5))))) (q (q (q (q (w 0xb7435a80610fb2 0xa5c3ea40498b2e 0xcac03b82b10232 0x79420689d70776) (w 0x11c02180450396 0x85420183850142 0x22fc3db836106f2 0x1f942cb87ed057e)) (q (w 0xb7403087d90d6a 0x2600980090022 0x25c3f28397133d 0x12743eb80a1013e) (w 0xde407380270012 0xafc024805f06f6 0x1843ec836103ce 0x1a22004c2dd0fda))) (q (q (w 0x183404540118c92 0x10e496808a8027 0x19d2022c5d508a9 0x175422b40478baa) (w 0x17e334808a8093 0x22a030c5eb0115 0x17b404540778be2 0x27e2f7808a812f)) (q (w 0xa4a050c5f50115 0x175414841e78baa 0xa4e2ea87e08523 0x188214bc6130115) (w 0x1854045429d8baa 0xa16142808a857f 0x22a16ec6630115 0x19ac04544558cde)))) (q (q (q (w 0x1146228808a88af 0x22a145c28b0115 0x17a4045427f84fe 0xa0e141808a893b) (w 0x22a146c28d0115 0x294404542898512 0x17a6582808a8b2f 0x1c622f5c6110115)) (q (w 0x2b5404545ed8baa 0x17c65c1808a8bdf 0x22a2facc9f0115 0x1e9c045460d95b6) (w 0x184e4a6808a8c23 0x22a30accd90115 0x339c045462199a6 0x19a6554808a8cc7))) (q (q (w 0x22a335c75d0115 0x337c045466f9882 0x1c66670808a8ceb 0x22a339c6730115) (w 0x3564045475d93a2 0x1f166a9808a8f4f 0x22a3e5c5d51a91 0x2ab404547d19b9a)) (q (w 0x1f5e663808a8fab 0x22a398c7310115 0x376404547d99586 0x1f86666808a8fbf) (w 0x2cda3f1cde90115 0x261c04547e58baa 0x1fb66e9808a8fd7 0x22a3f7cc170115)))))) (q (q (q (q (q (w 0x284c04545f38be6 0x1fce431808a8fe3 0x22a428c5d512c9 0x18c40454863950a) (w 0x21b6705808a8c63 0x22a443ce8b0115 0x110c045489f946e 0x22d6549808a8887)) (q (w 0x22a45fcdbb0115 0x185c04548c99b7a 0x17562ea898a8117 0x176e30f84df0bb5) (w 0x223230bc0030fa5 0x1d1c44548e999c6 0xb3c17b80a88e8f 0x6344b085630612))) (q (q (w 0x12bc25c808302ee 0x2ed44a0418d8012 0xc3a17bcd7f00f2 0xdec5fa89e907ba) (w 0x142c1b18379043a 0xf762258c0e861f 0x2a247ec2270e29 0x2447740a98012)) (q (w 0x23de00488f691df 0xb20e0c0090381 0x2447f402d8012 0xc86004832091ff) (w 0x223a385c0090e15 0x240cf488f8012 0x242e0048948833f 0xd02246c0090919)))) (q (q (q (w 0x2424c43418012 0x125e00484968933 0x258220ec0090839 0x240c149138012) (w 0x246600489e28307 0x285a48ec0091415 0x2451549218012 0x252600489b4925b)) (q (w 0x1f7a04ec0090139 0x240f647df8012 0x240e004890283db 0x37d24a6c0091bd5) (w 0x244e049618012 0x4c6004813092cb 0x97a4c3c0091a29 0x24101425f8012))) (q (q (w 0x43e004810e8407 0x329a3bac0090ee9 0x246d8498b8012 0x224e00488929333) (w 0x1c7a452c0091149 0x2456f471f8012 0x15960048564933f 0x1c9a099c0090265)) (q (w 0x2447947278012 0x626004818891e7 0xb4a004c0091961 0x31c05442d385b2) (w 0x31e20a831f037e 0x6fe3c480f51945 0x133a16cc119141d 0x4ac054431f89b2))))) (q (q (q (q (w 0xa1467944cf9bfe 0x1034111887c89b3 0x10ec13f801a90fb 0x18443ea85970252) (w 0x241c28e85211476 0xcac20c47d591ca 0x98c14382a503da 0x16e405449b5875a)) (q (w 0x27e15f809e8b73 0x23fa377c05f0ddd 0x267a0edc41303b6 0xd0448982f302ee) (w 0x27460cf89069383 0x2b2245ac0131169 0x24cc6cd49d7876e 0x241a499c6710cda))) (q (q (w 0x2a944f1c22f072e 0x241a4f3c86911ea 0x14ac3ea89e9969a 0xc7433047d5920e) (w 0x279c6e2889a93db 0x27d413b88c493eb 0x12c4db49f5901e 0xeac1ac8681125a)) (q (w 0x35e418388c507f6 0x151c4178ad11ae2 0x3324322879b0a86 0x246c3618ae91446) (w 0x186c172877d13ea 0x226c434846b11ea 0x218a183c80f13ce 0x33fc48b43fb8756)))) (q (q (q (w 0x241a183c869060e 0x213440782231492 0xc1e4f48869060e 0xde43528ae70bc1) (w 0x243c22489e308d6 0x29cc47285ff11ea 0x279c44d830710d2 0x2134199887c925b)) (q (w 0x23d41d683af118a 0x17fc49689b7827a 0x279c44d886911ca 0x26d4148492d860e) (w 0x88c300839b13de 0x21a437e895d109a 0x279c44d8307075a 0x1804199881292bb))) (q (q (w 0x23d44b2884d0446 0x226c183813d10d2 0x2314024892d13ce 0x28741cb495d92ba) (w 0xe5e47a851d120e 0x245a4dac6431b4d 0x21a41cb89b512ba 0x26de4db839c92bb)) (q (w 0x1bc4dc8e0d02d1 0x26dc300884d075e 0x24b44ae8537025e 0xc1c4f3889b10d2) (w 0x213430589b682d3 0x4bc3ae87d111ca 0x1be403f83d28ebb 0x1d7402f8a551162))))))) (q (q (q (q (q (q (w 0x226c18387d1109a 0x1f460b4886913ce 0x110c3ef806f08a5 0x1f7e3ae8443875e) (w 0x2a426f839708fd 0xa5c45a843b051a 0x17c2fa801b00ca 0x23ea1cbc1270256)) (q (w 0x88c1cb89171722 0xe5e09587df109a 0x182c30a88fb122d 0x88c1cb88e508a6) (w 0x1f4409587df109a 0x226c43481690eba 0x20ba0b4c30713ce 0xe5e09588ff097e))) (q (q (w 0x356a25fc2e30795 0x226c23580d9072e 0x5a64f3830702d2 0xc1e0b48bc91105) (w 0x21345c8877f122d 0x21a41918e130d56 0x5a44418307024e 0x126c6e74307905e)) (q (w 0x3202147cb13051e 0x220c43483979abe 0x1a415d45f582d2 0x2a42fa884d1c26) (w 0x19e433e866d00be 0xf6403f86f30df2 0x30d4093812b051e 0x364458839d0736)))) (q (q (q (w 0x220c1d486950d92 0xa8c36a830702d2 0x1fe43481691106 0x288c5db808d0791) (w 0x1b0c1b483f1141e 0x220c3c18c80851f 0xa8e426886902d2 0x94c48b8c8f1235)) (q (w 0x36441782a3020a 0x220c03f889b0d6a 0xecc577425382d2 0x94e0b4888304a6) (w 0x1fc44d88091161 0x3202151c8690666 0x2b415e82e7044e 0xcbc1f2874507a2))) (q (q (w 0xccc1518ba7151a 0x21a447a8253118a 0x1fc44d884d027a 0x1fe41781691106) (w 0xe0c709870d105d 0x1b5436488b1076a 0x1fe0b4888300fe 0x1fa129c1691c39)) (q (w 0x21a412989170c86 0x1fe0b488831bfa 0x144c37b804500bd 0xb9e13f88be8547) (w 0x90413f82bf19d1 0x2dac47e897a860f 0x14438943c98d6a 0x28a21eccc510552))))) (q (q (q (q (w 0x253c42683b11afa 0x21a435589170c86 0x246a2fac1691106 0x245c32187191446) (w 0x5a444188690d56 0xe5c42645f58bea 0xe5e0b4888310d2 0x2bb233cc26319d1)) (q (w 0x323c13d891b123a 0xec42fa882f18c6 0x9ee0b48883072e 0x33a430f87e511c9) (w 0x21a43218397120e 0x19f60b48883122e 0x9ec33e824118c5 0x17d40b48883122e))) (q (q (w 0x318a129c253072e 0x220c12985f5060e 0xa5c03b427b82d2 0x23f41e488e50c22) (w 0x245c5c88643044e 0x241c29788690d56 0x2134129807f101e 0xe6c44d81691106)) (q (w 0x29c1e8430784f6 0x9ee183827b072f 0x9ec1e4c28b18c5 0x17d40b48883060e) (w 0xf24441427b84a6 0xf2612985f502d2 0x246c37e82530c41 0x23d41e4889b051e)))) (q (q (q (w 0x9ec458890710d2 0x220c2fa8381060e 0xf9c46f416982d2 0x9ee001890684a7) (w 0x1fc4078169118a 0x5a6533894480ff 0x92c10a89451105 0xc0a183c8b100fe)) (q (w 0x187c68b43c994b6 0x82628282088beb 0x110424880850791 0x186c0318b510566) (w 0x2394104891713ba 0x20bc71188830bea 0xc1c03f88f5069e 0x9ec40786d50c76))) (q (q (w 0x18c2183c8b10d92 0x220c487889b025e 0x11ac35886b30d6a 0x226c1748b3a8793) (w 0xc1c1da83af1106 0x9ec40788f50792 0x2bd2174c8b10d92 0x8fc126801b1c2e)) (q (w 0x9ec407807f042a 0x37fc0418d66860f 0x1fc495870d0036 0xac4031801a8793) (w 0x4441ca82630e1a 0xd84417892b0792 0x9ec40782e900fe 0x243a1e4c46b060e)))))) (q (q (q (q (q (w 0x29cc26c8263152a 0x23941e4889b0736 0x1fc1a783070bea 0x1982183c27b101e) (w 0x341c1f180cf1bb6 0x8842ce83950bbe 0x16bc552837b004e 0xf261b0846b0bf2)) (q (w 0x2664386854f0035 0x1fc1bd80e7105e 0xb9c1418361101e 0x1b7413182af0792) (w 0xba4235840301b2 0x245c18383af1136 0xd42157c27b101e 0x359c34180a91332))) (q (q (w 0x20c6b982b51bca 0x24ac386801b00c6 0xabc1bd80e7105e 0xd8403f834f05d2) (w 0x245c18383af1136 0xe4a157c27b101e 0x11ac552837b063e 0xa84157431f86c2)) (q (w 0x245c18383af1136 0x37e2150c27b101e 0x23942ff890f1246 0x5840ab80450a32) (w 0x22d415a804b00de 0x203c06c834f0566 0x1084235840304f6 0xa84127861b16a2)))) (q (q (q (w 0x24ac00d416180fe 0x1fa157c07f00c6 0x1f546a343078602 0x17c30a868d088e) (w 0x27741d783070526 0x3641a782e9055e 0x1944201827b101e 0x58430d8b510842)) (q (w 0x11ac03f82a1049e 0x17c65d868c855f 0x186c1278b51069e 0xebc70b43078ca2) (w 0xd44149830086a3 0x2394157800b060e 0x9ec40780d9069e 0x1944127846b0806))) (q (q (w 0x5860b0807f0542 0x10ec417892b13a5 0x2d441748161055f 0x1fc150824f0c36) (w 0x23942ff867482c3 0x2d440b082af00fe 0xba4150824f0c36 0x388c417416180fe)) (q (w 0x203c03f81611106 0x1ecc462416184f6 0x241a13dc07f02c2 0x9ec407895701e6) (w 0x24740ca8d7a84f7 0x2afc1d88c630822 0xd2c13d88830496 0x9ee03f8161118a))))) (q (q (q (q (w 0x224c329864b1b6d 0x2744150c07f0e4e 0xabe03f88c50696 0xba603f8c63157d) (w 0x24ac17482af1105 0x584462827b1162 0xd2c4a8416180fe 0x1bb46d087e284f7)) (q (w 0x5860b0882e855f 0xba61a6833f0151 0x1b6c5db8df10dad 0x2d7c57e84270846) (w 0x1fc16f88f511ca 0xd4c1d98b58860f 0x9a43c68c48869b 0x109c17b87790793))) (q (q (w 0x1a8c03c8501126e 0x387448b42f789fa 0x1a8c2d78d810847 0x194c2778c3889fb) (w 0x366c29f847308e2 0x15fc28c86711266 0x21dc1ca890f0222 0x2cc4458856906d2)) (q (w 0x247415084470cae 0x9bc4b185e10bbe 0x1ac403f8353105e 0x1bf40b0884d0c02) (w 0x241c4078003118a 0x255c15088b088e3 0xe94441896301e6 0x231437e807f06a6)))) (q (q (q (w 0x44c55544738006 0xe542ac8557181a 0x258c35284fd0396 0x11cc44d826f08e2) (w 0x20bc47a86fd0826 0x1fc00188c506a6 0x58442686b1169a 0x6a238c907101e)) (q (w 0x297c0ce825702f6 0x1fc4958653010a 0x20c454801a88e7 0x1582277c07f1256) (w 0x13bc0ce81a702fa 0x244418c6308e6 0x20bc483892b0542 0xa8603f88c506a6))) (q (q (w 0xd4c0048c791105 0x203c001807f118a 0x296c1cd4473920e 0x66457b84ef9b12) (w 0x1fa0ccc3a500fe 0x14442c444ef89de 0xe742a9801b0b16 0x62c6cd8383048a)) (q (w 0x13bc0418085032a 0x245c1d2882f03ae 0xca20ebc07f0d56 0x192c16886670baa) (w 0x245c2d7819903ae 0x1ac403f83530d56 0x20bc239891d0c02 0x22c46d7889b118a))))))))) (q (q (q (q (q (q (q (q (w 0x241c40780030542 0x58442684711236 0x66450388828333 0x203c00182a11162) (w 0xc1504199920e 0x1d320ebc907101e 0x245c32084bb0a92 0x1e845688b951986)) (q (w 0x220c2aa83f10d56 0x11cc00480011136 0x213403f82df0d5e 0x203c00188c502c2) (w 0x75c45886c90332 0x23141a98b75120e 0x241c03f880f0006 0x231437e86728543))) (q (q (w 0x3ac55b43298006 0x2ba2238cc0d14e2 0x181c075825b09f2 0xe62239c6c90c1e) (w 0x2e9444d828d074a 0x52c44180510222 0x213447a895702a2 0x11cc211439982c2)) (q (w 0x246c606839901e6 0xa840e5891d0652 0x58442688f5169a 0x203c00188c5105e) (w 0x75c4588199120e 0x366c25780ca8333 0x7841aa807d02ae 0x14ec58c8de1144a)))) (q (q (q (w 0x381c0b0890311de 0x220abc07f1256 0x246c06c805503c6 0x4f4417890700fe) (w 0x3d41bd40d98332 0x213447a81d7853e 0x22c414fc36302c2 0x37944b0415782ae)) (q (w 0x24ac386801b0106 0x22c448b80e7042a 0xa7c597837b154a 0x1fc0ab889b06c2) (w 0x21340cc882f120e 0x3146cd415782c2 0x289458c801b02ee 0x1fc495870d07a6))) (q (q (w 0x12ac27889c28543 0x341c62189410436 0x15641f686ab122e 0x1b2436b84eb176e) (w 0xb7c47a82a11162 0x213430086b100fe 0xecc208432982c2 0x220a211c1e30733)) (q (w 0x20bc48381570652 0x1fc1a9839882af 0x362194c82f03c6 0xca4441846b16c2) (w 0x20bc03f835303c6 0xd8c0eb40d98332 0xca637089d283af 0x21345c8860b11ca))))) (q (q (q (q (w 0xe6603f892b02c2 0xca603f892b0651 0x6c0418de51c1d 0x18541948453140a) (w 0x6e03f892b1c0e 0x6c48b822b0e69 0x213414f88b10732 0xa84441401b82c2)) (q (w 0x4f402a891b0036 0x241c0ab80d9118a 0x120b0c199105e 0x1554183429f91ea) (w 0x1fb40f08771030e 0x22c414f889b0752 0x6c441810502c2 0x36446280551236))) (q (q (w 0x20bc0cc813d02ae 0x105200dc90700fe 0xbc41a040559242 0x292c22d8bc080ff) (w 0xfdc5b140d99386 0x1e5a0abc6e70dca 0x251449d81619486 0x130c26385dc8333)) (q (w 0x23dc2be85aa853f 0x1864349840f0e16 0x1bec32884db0a72 0xc1e2928cd08543) (w 0xa7a194c53118bd 0x16821a0c46b0c02 0x136c37d8a1511ee 0x103e0ac88ec8733)))) (q (q (q (w 0xd644d485d1149d 0xe64480840f117a 0x136c51f847d0092 0xe6630d853900de) (w 0x22f2207c35913ad 0xc29783730266 0x6c1cc880711da 0x2374193846b1202)) (q (w 0x2114235829f0bfe 0x17e414f41338682 0x4ce235813311f2 0x1314263846b0dc9) (w 0x1621a0c1330d3a 0x9c38482990e36 0xdec579873908ce 0x23b429583790bc6))) (q (q (w 0x130423588dd0bfe 0x1a9404784c70986 0x23b202cc1330b6e 0x26ac40388bd0006) (w 0x25b442242a18542 0x1a9457988070732 0x240402c82a110c2 0x4cc2d788f90682)) (q (w 0x143a02cc01b11da 0x182c19441338232 0x15e437d82a28543 0xc9c48042a391e2) (w 0x1474292801b0546 0x2402151c46b08b2 0x16423583270fae 0xa8c47683730036)))))) (q (q (q (q (q (w 0x181439f42a388d6 0x1de22880768653 0xd0644789ef1239 0x6a0f5c1eb0035) (w 0x1c0400d43738dfe 0x7a60f4801a8733 0x6a0f2c1e50035 0x157c00d44738df6)) (q (w 0x131e26b801a8977 0x6a26bc5790035 0x15dc00d44ef8aea 0x14162be801a89fb) (w 0x6a287c57b0035 0x137400d44db89b6 0x14462cd801a89bb 0x6a270c4e10035))) (q (q (w 0x14e400d45198b3e 0x14ce299801a8a73 0x6a29ac5350035 0x7c400d453f8b32) (w 0x153e2ae801a83e3 0x6a2aec5730035 0x77400d41df83be 0x7660ec801a83bb)) (q (w 0x6a0f9c1f30035 0x16b400d41ef83de 0x15862d1801a8abf 0x6a2b9c5a70035) (w 0x169400d45758b52 0x6e2d5801a8aef 0x1c7a2bcc61b1649 0x1bf4598457b8136)))) (q (q (q (w 0x15fe35d87be8afb 0x103a2c4c6bb13a9 0x264101440f8c3e 0x162e1d681da8407) (w 0xc1a2ccc6030f31 0x6bc73f459b8d7a 0x168620187748b3f 0x1caa130c6cd04c1)) (q (w 0x100c00445a38986 0x29635b80a48013 0x24e20abc6bb02ad 0x7c42af45a58d7e) (w 0x7f447845a78a72 0x1a422d5c5330b53 0x16b605488ff08ae 0x174626284c31505))) (q (q (w 0x175626184c10651 0x136c34946038a56 0x17462e888ec8c23 0x17e42d786b1053d) (w 0xc9e3578326853f 0x23fc31946319202 0xc9c23989008ccf 0x1abc3ec8900864f)) (q (w 0x120c359813708a2 0x23c04980910902 0x137423e4671890a 0x14dc28780a919aa) (w 0x19ce28288fe8a6f 0x120c2e88731026d 0x23c04980910902 0x21ea2e8c631090a))))) (q (q (q (q (w 0x174446e82a30d56 0x174630188ec8547 0x114429984db08e9 0x114429984748c63) (w 0x1a0e28286f68cfb 0x23b4262867d0675 0x4da19dc4db052e 0x24404785210c62)) (q (w 0x121424184810126 0x1582318c29711da 0x2374299855f0382 0x240436186b90c06) (w 0x1a24349805f08ae 0xc9c47684b3096a 0x144a0e0c2a311f2 0x16a2301c4510a66))) (q (q (w 0x1314261847d08a2 0x10fc01985ab11da 0x23b426284c30382 0x174446e41c18546) (w 0xa8c47c81c1052e 0xa5c39f88dc8383 0x23b426184c10bee 0x171a262c2a311f2)) (q (w 0x17c30284271cc6 0x1abc338890111ba 0x23e419388ed0d2e 0x23b2262c4c50546) (w 0x16a615188f90baa 0x13142d4833b11b9 0x23720e0c4db0382 0x130c26081c10652)))) (q (q (q (w 0x70615188f911da 0x1a24349850f0641 0x12cc25a85610abe 0x136c318847d0066) (w 0x4dc46e8451052e 0x70428e85210a56 0x12040498091011e 0xc9c47684850906)) (q (w 0x315c14f81378546 0x12040498091011e 0x16443d84850906 0x7cc00d4059826e) (w 0x19b4054408f89ba 0x24e0ef80a88123 0x144a09bc3b11b85 0x216a0e0c4d70a6a))) (q (q (w 0x43a14fc7f90006 0xb540cd810b0186 0xc041848a5f059a 0x24ac122811f102a) (w 0xc08481011006 0x72c27140c3820a 0x24ac3ff86c9081a 0xcac08481011006)) (q (w 0xc08287f70186 0x1ffa061c0c3069e 0x404401892b1276 0x18ec08280030212) (w 0x30e082829f0186 0x1eac3ad82750ef1 0x15fc18d8bf90f5a 0x30cc5ca8a990b12))))))) (q (q (q (q (q (q (w 0xda41f887a10ab2 0x42e02c86af0a5e 0x18ba087c5f918e5 0x28a468183ed0056) (w 0x43e08785af0d62 0xa540fb837505ce 0x24ac45186c90a5e 0x43a13ac6ab118e)) (q (w 0x2232087c1f706ea 0x232c08785f30216 0x150435588c704ea 0x269c6858ce51762) (w 0x14bc14a824503ee 0x42e49588a30d92 0x1aa428685d90729 0x1ad429784e50232))) (q (q (w 0x208c073810a821f 0x200414f81010212 0x2672085c1050186 0x139429784ff0b7e) (w 0x2e6c44683690d66 0x39c46186ab118e 0x208c49588a31002 0x41414f81010212)) (q (w 0x2a213ac10b0186 0x66c16685530b02 0xc24180818f00fa 0x9144d38d0b139a) (w 0x18ec08081091046 0x41414f810b04ea 0x1c2c184410b8186 0x9d638582fe831f)))) (q (q (q (w 0xa8e1228d0b1399 0xe342b38e3d0425 0x534154811304c6 0x2eec5f080b500a2) (w 0x35fc6198cc300f2 0x1b240fb83690d6a 0xb5602c86070a5e 0x2d4173ca9b073d)) (q (w 0x1440a681510222 0x2a403e8274864f 0xfb438487230352 0x84414582870b5e) (w 0x24ac45186c903ee 0x200429786071afe 0x2234193839b00b2 0x181c49588a305aa))) (q (q (w 0x6a607388010a5e 0x25e432d869918a5 0x16bc1f68cf70bbe 0x6a41cd82630516) (w 0xb5444686c903ee 0x181c6bf892b1146 0x39c400852f00f2 0x1ac43f741a980b2)) (q (w 0x228c16a888d0352 0x231c07388011256 0x42c41f83810d56 0xa7c0618823048a) (w 0x42e0808109020a 0x4642ca85a50299 0x12a412d41a980b2 0x181c27f8d0309d2))))) (q (q (q (q (w 0x13f42bb427580b2 0xb5633b86828517 0x2c42194c4dd08ed 0x2bcc3fa433b8b16) (w 0xa143f543819056 0x120e263855e8903 0x16a106c20d0521 0x164551405b80b2)) (q (w 0x12d602c8aaa890b 0x2eea260c0591199 0x16438944c380b2 0x144e02c879a898b) (w 0x1c8a04ac0590129 0x16438b455380b2 0x162e02c8abc8b03 0x1c422cac0590ef1))) (q (q (w 0x16438345a580b2 0x122602c84888b53 0x156a2d5c0591319 0x1643cb455b80b2) (w 0x175602c8c208ba3 0x2f822ecc0591799 0x16464245f380b2 0x18c602c8cc08c5f)) (q (w 0x32da212c0590849 0x1643a2465b80b2 0x19de02c8ca28ce3 0x48a010c0590041) (w 0x16471d412380b2 0x1a5e02c876a8d2b 0x391a34cc0591b51 0x16462546b780b2)))) (q (q (q (w 0x11b602c846c8d73 0x379a35dc05911b1 0x16474746bf80b2 0x83e02c820e8df3) (w 0x395237dc0591281 0x16412d46ff80b2 0x13ae02c84ea84b7 0x22aa170c05905c1)) (q (w 0x16450d470180b2 0xbb602c82ec8e0f 0xc3a388c0591025 0x16456c430f80b2) (w 0x1602c80048e27 0x21f20dfc059037d 0x164124471780b2 0xa3e02c828e8493))) (q (q (w 0x5a21ecc05907b1 0x164104416980b2 0xc7e02c831e8413 0x11c217bc05905ed) (w 0x1640eb447180b2 0x58602c816083af 0x17ca02cc0590331 0x27244564199815e)) (q (w 0x11cc341870a8e33 0x1c6e3c385128d07 0x4238fc1f31aed 0x77c2d6401185ba) (w 0xca16ec39903e6 0x19f42af847d1396 0xa5c299845105ba 0x7ac626403389b6)))))) (q (q (q (q (q (w 0x29b40ee828a8b5b 0x10dc144801919aa 0x19f42cb866b08fa 0x14e426d866908a2) (w 0xa3429b428b852e 0x4bc2cb84510a2a 0xd7a145c28b0a72 0x253414685410b1a)) (q (w 0x22b404b868d1412 0xf8432b8625112e 0x230437486e507ce 0x1a3228ac63b0ad2) (w 0x14542bb453788ae 0x1b7429c828b03ca 0x176228ac4db0d86 0x145408f8c771c42))) (q (q (w 0x288c57484a90aaa 0x230435788df1056 0x182c47086010bee 0xa546c686ab10fe) (w 0x1636355887e8a2b 0x20aa2cbc9cf10c9 0x1742335c8650c6a 0x2d6a391c4a90c4a)) (q (w 0x24ac0d081a702f6 0x31422e82048e57 0x34d43e984cd037a 0x24ac1ff8a250e56) (w 0x1bec2dd8438818b 0x234439542058912 0x1aa406a837a8873 0x11ac0d585c106ce)))) (q (q (q (w 0x117603682b481ab 0xf140da80d10acd 0x86434a86290e4a 0x11ec15d44cd804e) (w 0x135c37945bb875e 0x184630f86108d2b 0x202420480b505c1 0x1a3c32988d28e57)) (q (w 0x15f427785111666 0xe640ef80a90cda 0x192c469451186a6 0x146420c47358ca6) (w 0x1cfe0f584168a33 0x258c3a2c1e31055 0x1d341de84128e9b 0xdd41c2829506a6))) (q (q (w 0xcb419a84848e9b 0x16644bc8b99044a 0x21923adc26f00ae 0x1aac43f874d162a) (w 0x1d76270801a8e9b 0xdb435480db0729 0x24343618659084a 0x30742e385411bc6)) (q (w 0xd4c345863b0e6a 0x17f43c8865710ca 0x238413786010d62 0x24242d78295053a) (w 0x136c23e40db8e9a 0x1d3666d882a8cb3 0x2f8c31283130b55 0x102420380b50dce))))) (q (q (q (q (w 0x1b5c25486c30d5e 0x1dae36188c11446 0x1bca0a2c3e70289 0x1daa3bac90d09de) (w 0x1504201877507c2 0x1f4c12b83088ed7 0x1dd6062870d0972 0x2a40408735031d)) (q (w 0xf4416b88d3059e 0x63e1e98551038a 0x63c17887751055 0xb3c05480811256) (w 0xf4416b88d3038a 0x2a2040c3d30aa2 0x1a3a0c7c1df03e6 0x1abc56841c58e16))) (q (q (w 0x20604086f283e7 0x243441589fb0189 0x14cc2b040818102 0x1546711882a85e3) (w 0x1dd6040893b1159 0x2a1a02ac3a500a9 0x18146c688e1069e 0x21a17dc2fb0b7a)) (q (w 0x1f7401a80bd032a 0x92c1d88abf0612 0x1c7c288408786a6 0x1f8205ec353082e) (w 0x21c6c6419580be 0x18ec2fb86ab05f6 0x1b9c48640878eea 0xbee345860d0cae)))) (q (q (q (w 0x202c1d987450fb9 0xd4c17d82970f3a 0x22b436487750c76 0x2e423145118102) (w 0x1c116842b0556 0x1ef2003c793012a 0xa84234844f0856 0x1a3c40584d11532)) (q (w 0x1b9c486805f069a 0x1aec00387c70cbe 0x18f41c981b301ae 0xa5c47086ab1212) (w 0xafc42482671986 0x18ec364835305f6 0x230404385110722 0xda435a8775000a))) (q (q (w 0x2432003c081115a 0x197c46986e70be2 0x21424487c10a82 0xb1c18287670eca) (w 0x99c00383cd057a 0x18f415f88491986 0xd4c48482fb0c82 0x1b2431d82df0d56)) (q (w 0x1dd400288c10722 0x22b441583690d6a 0x2f448640078102 0x14460800707e2) (w 0x2432003c081115a 0x9ec42480bd1b5e 0x1e0038081115a 0x22b400380051181)))))))) (q (q (q (q (q (q (w 0x1bca003c8970102 0x8443a540878a0a 0xc0434582b30146 0xe9c1a7861f04be) (w 0x1dd431d80810496 0xea46c840bd800e 0x150419582a281af 0x31dc0e585ab081a)) (q (w 0x35c405800117ea 0x35e4568bf1048a 0x76448680910d1d 0x10341f0832b03d2) (w 0x22b400081cb0812 0x1f4c73e80918aaa 0x18f406b83ff10ba 0x155431d86ab1212))) (q (q (w 0x1b2436b84a909b6 0x1c05e88490eea 0x2f64158081115a 0x53c23384490245) (w 0x31dc02b81cb09a2 0x40488bf50f3a 0x1f4c0668e7d1016 0x18f406b83ff10ba)) (q (w 0x12a441586ab1212 0x18ec5f886d70aaa 0x1c1c286c90eea 0x23842ff8081115a) (w 0x9f40394091817a 0xe9c12583ff00fa 0x365c05e85511056 0x1c1a7830902f2)))) (q (q (q (w 0x18ec04888490496 0xd3c15940738eea 0x92c1d38285057e 0x2f649a890c8123) (w 0x2f206bc45300c1 0x20445680bd8c42 0x20aa039c8c100e6 0x1e003807300aa)) (q (w 0x242202ac3b11b81 0x46c2864073952a 0x341c34f86c7084a 0x1ac432185c70daa) (w 0x112429285f90b5e 0x1c432807304e2 0x165a039c909112e 0x202a040c909000e))) (q (q (w 0xea408dc849172e 0x2b9c54a4123874e 0x242400388650246 0x98c38e412380e6) (w 0x1cc09188c1185e 0x22b2039c9090b5e 0x1b5448686c9093e 0x1c4328643139e)) (q (w 0x46c46041239212 0x48c1d283a70752 0x46e484800710ca 0x21944e782771219) (w 0xdc0e0890c8247 0x1140398905027a 0x48c40541b388b2 0x21944fb88490366))))) (q (q (q (q (w 0x46c44b8909000e 0x37c29f851a8247 0x11420d83831862 0x36c42483b106b2) (w 0x230422c8073120a 0x190c69d82150246 0x2194484811b112e 0xd643a640df800e)) (q (w 0x230406d884901be 0x241408d88970246 0x2852039c45900e6 0x357c48440db8c3e) (w 0xaba06fc00710ca 0x36c15d80a9042a 0x187c1da806f1232 0x238448480df1092))) (q (q (w 0x75441540db80e6 0x1bc1da8e05024a 0x111c68f86888237 0x342ef85e10cae) (w 0xadc1318b0703ce 0x187c1da806f0236 0x17e42d786b1000e 0x28c03988e11212)) (q (w 0x37c42440db81b6 0x79a06dc0db0237 0x1a447028a110aca 0xd642078a4f13ca) (w 0x37c424861f00de 0x243401b88c10766 0x4f403988e101b6 0x28a43368d3281b7)))) (q (q (q (w 0x279415c821503ce 0x48e037861f0bea 0x2434091867f0de1 0x36c48483b50102) (w 0x46e08d807311c2 0x46c06f8dd71091 0x1cc47080db09be 0x206040890c80e7)) (q (w 0x1c1ac82771181 0x20442480731016 0x202c003827681b7 0x1ce040884900e6) (w 0x23041d880db0825 0x19e2039c84900e6 0x1ac451485df042a 0x1ca040c5f90b5e))) (q (q (w 0x24c00d407381be 0x136c26b808f0afa 0x77c287801a811f 0x36e3c188488127) (w 0x21944ed86211219 0x1e3558073000e 0x5b2039c4ef0ddd 0x14cc04740df83ca)) (q (w 0x46e36484e2811f 0x160c2a984c912e9 0x313c66483e5015e 0x2e9c19782a9182a) (w 0xccc300826f081a 0x49625d88d28247 0x202a0d9c1e90151 0x202444b8dd7061e)))))) (q (q (q (q (q (w 0xcac1a7835b10ca 0x24320eac00710fe 0x234c0a38665108e 0x108426884ad08d2) (w 0x19442bc87af0d16 0x1e7418788650ed6 0xd8c1bd88e10c36 0xc7a0a3c00710fe)) (q (w 0x16ec44b81e787b6 0x251410a81471016 0x1c43f88e10bfe 0x225a0a3c1d50c36) (w 0xad42dd82630b3a 0x186c003887f042a 0x21fc4a2880b00de 0x23445a04211800e))) (q (q (w 0xebc4ec82550fa6 0x8441ed88970b76 0x202c037861b1056 0x21fa108c14703aa) (w 0x184212fc007061e 0x84412f88650ca2 0x18420a3c1d5028e 0x21941a7876b0e6a)) (q (w 0x1c43f88ad1ada 0x82448441d59212 0x1c43f8849028e 0x21240a381d511c2) (w 0x1d8c1634147915a 0x151c32387250f72 0x24ec25484cd090e 0x2a2c10c86c91392)))) (q (q (q (w 0xdec5f8894512da 0x21fc4568363028e 0x17fc5de4147800e 0x1ae4013894683ab) (w 0x255c54e830d03f6 0xf142038409128a 0x51c05e41fb86c6 0x9240b040bd915a)) (q (w 0x283436284a706f2 0x2edc36b8afd0db6 0x3f43db41478e72 0x24ac6a682098206) (w 0x280c45b870710de 0xc40a837b12ae 0x2acc02c4211943a 0x22dc1b186c91276))) (q (q (w 0x166235886f1a9a 0x13cc02c872f0e0d 0x20d40f2821101ce 0x28740a385550ab2) (w 0xc40a8bb70e72 0x84650287b680b3 0xdfa12fc7391789 0x2a213dc02b0052)) (q (w 0x49c07e8ddf01ca 0x5762ca815c81cb 0x29fc1428a531229 0xa8e1da86b10d66) (w 0x20d47118b7910dd 0x1aac48f8605084e 0x190c43742af921a 0x20d4355891f1c46))))) (q (q (q (q (w 0x247c1da8c9885f7 0xbec41a81050d56 0xa0e14189de85f7 0x348c48c80ff19f1) (w 0x1bc1da808b0572 0x1aac48f85f90bee 0x5b42bd80a88117 0x22c13f8e2d19f2)) (q (w 0x247c2fc82830546 0xed403785f70d56 0xabc47582fb0a72 0xabc29c88ea8117) (w 0x187c26d847e8507 0x37e08280de8547 0x22c21082830545 0x22e15788eb00de))) (q (q (w 0x160a06fc0df1069 0x2cc0dc831b0c56 0x1c0c57d8a950bba 0x2ce22485af084e) (w 0x7ac141c3990fb9 0x181451c864310de 0x854591886e855f 0xabc0738383157e)) (q (w 0x205400188cb0762 0x1fa2157c8350116 0x26bc2aa81eb0732 0x268433b42b98a02) (w 0x21bc32185cd0d46 0x3ac1c18abf042a 0x29e415c80e701e2 0x205400188cb0762)))) (q (w 0xabe15788350116 0x33a40a1829304fd 0x92c1808abf0c3e 0x18ec321886f134e) (w 0x27f9196 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,990894183341555753),(1,5704785945),(2,4362559543),(3,17181352020),(4,869289846576422965),(7,128657491853445),(8,9445791439210440949862),(9,15638241382),(11,128657491853459),(12,128657491853475),(13,1153043564894748832),(16,1785062510947989906970636508667913),(17,59243748495756043683463301),(18,531478638207057970),(22,574464631271698236443916009613),(25,9445759904665321349222),(27,125352848924696),(33,6789226074625289551974),(34,13423403111),(35,1144045712696524903),(36,14362927207),(42,140750441849001),(44,9371513491381717311541),(45,21762362033678585266511876),(47,17114718310),(48,130857454583910),(56,756688309946753156),(57,140754602909798),(58,900812294115631236),(59,1044953324540182630),(60,50033685340180),(63,7121285482900595450013),(64,574462515577695376911144640613),(67,17181958303),(68,300845505733192607123278528083850012336273),(69,1144013822497071230),(70,5704884269),(71,1153061706769440961),(72,824258249222332518),(73,9445705861470262665375),(74,222654191878160),(75,130857454321766),(78,923333042776555660),(79,1071965574308085862),(80,130855172620390),(82,455617247499204227614418591817),(83,100067035119783),(84,11678236816),(89,2555875795345253617333719280558153),(94,140749971292225),(97,58035117770003944061804588),(98,8117409665079934427220),(99,9445602261634322325655),(100,1153052362330144913),(106,14647264293610085326885),(107,1071984269025935462),(108,3800484182882397790244),(109,92365755416621),(111,76774759367730642627395710),(114,55617339994323174164734099),(124,3099206139966084235268),(125,391859901389021204),(133,7084364962158684577836),(134,810733155279609988),(135,36876037919385274512982041),(141,837757501822165033),(143,83571407069208),(144,688330328327437770552456183826),(145,38084963738988908571369513),(146,1053963823470583892),(148,972895730300821651),(150,8191327264457341788313),(152,7416419880579332604062),(153,35666780062882018712018969),(155,140200686035113),(156,117658147291287),(157,117659959255191),(161,9371761230047985442942),(162,4685873850826881409049),(163,50583441154101),(169,314472435577827226393774432277),(171,314473646274745961624665251856),(172,8523522113),(173,70124191552762045392953493),(174,4649079464413601824814),(175,55617340003333672759754888),(176,269902968419188923580549472274),(180,55529297059865),(188,824258249222332564),(193,986391133604241540),(195,8117346603139205333137),(196,7121285480700766822549),(198,547231461933678811951114969221),(199,12953436321),(200,121506639339669),(202,9445881513398253199462),(203,121501739647029),(204,288255667133988873),(207,6494033124647932264501),(212,255046176716752406395664670740),(213,1787984580960362514),(217,95668317438109),(223,2048768509300675169246986050641941),(224,140202162569369),(225,869297544702009501),(226,9445804952206936744094),(232,140199275970604),(234,4353927053985891147849),(235,46733204037673),(236,10805829789),(237,1153027619828277401),(238,10805829785),(239,12953329823),(242,10805813401),(243,35738087776309),(244,10805813393),(245,12953329821),(246,106114550341785),(247,10805780625),(248,12953329817),(249,8523595838),(250,14647169704821623373842),(253,4501298322049729994777),(254,423386749323616326),(256,1004350551364132889),(257,7674750851107746095244),(258,166077403320543785660809668695388919603204),(260,9371675658906017898622),(261,3246919708542524096529),(262,783718705347731559),(263,454910294695854096),(264,628938526619589418995833405566),(286,55531243479117),(292,46732801359917),(297,69825834000439),(301,2109620689267213691231374051262468),(303,218258762801197),(304,572022027821924399),(306,4501537032622934736915),(314,250091998707962655985289560068),(315,1148512474321395737),(317,4630945797),(319,42207066081166297379373700926719959104),(321,106115221528736),(322,100616656707686),(324,96218475946086),(325,70126147114818683186389094),(326,100617059360870),(327,572003885880107053),(328,783718705347706983),(329,100067035111527),(331,15638012006),(334,1049464070926041191),(335,864785696656367660),(336,360328107062009881),(337,972888033585340552),(343,628928250085877747617031168068),(351,15637749862),(353,499956736397221924),(354,15052993565896005427204),(361,842269348928454819),(362,1153061708245639327),(364,572004985391734809),(366,1044949475712573542),(368,2398355985198087471120),(370,218256615251993),(371,55617339886201041664155656),(372,97318390276254),(374,3911092591379750338564),(375,396351403905458196),(376,9445732885817275842761),(379,1315885541293805072659735594036600371763421204),(380,35666780062882019517325337),(387,4353895523839958990921),(399,35738289102901),(400,131403519107230),(401,869294244891959449),(403,455617246650586417088082116625),(404,7969898772232433442952),(407,35737819275309),(413,140750441865369),(416,140200686084253),(418,70125077104573321095487640),(422,1148524019999678617),(424,100616656593043),(439,7084373982003598655638),(441,17249067201),(448,85772107948082),(452,1153049061714403473),(455,34088551759894),(459,102816552386727),(460,2105537),(464,828762947891486873),(479,9371999943919993593982),(481,70126146975197199670255779),(484,7950996749916597936591788721905699),(487,7248511035),(492,17281079596588255268336518619606491154),(494,807172572763133256171920867363),(502,4501537032622934810643),(506,572022027821768727),(509,106115154387046),(512,60452932272520438678724660),(517,815242252061605928),(526,108312768168068),(527,109412279795844),(529,869294245697265817),(536,32946327961800136819097604),(537,17113669727),(540,544750140950937425484138618964),(542,66497819971824075770593324),(543,125358017413317),(544,112163609419908),(545,77076917031147808721412198),(546,15302434957),(549,179226167279687),(550,179227241021511),(551,179227241136199),(552,118210990497894),(553,14362935495),(554,140203773485158),(555,16040452198),(558,70125113921492577663877265),(560,98530701312902803938115592),(565,974901),(566,1765446791144415257),(567,1153061703882817580),(568,2474711493702299105891206469779481),(569,2105599),(573,100616656593033),(576,1071982617677865062),(577,1153042465383096480),(578,16624427273292065200537604),(580,222658218901580),(581,9445777926760882086064),(582,112710814679172),(585,4538430527368699109414),(586,29140078370836),(587,120407396073604),(588,129203489095812),(590,131404995551334),(597,4501537034272000925731),(602,3800475185030400983044),(603,122608030015634),(605,14832738461),(607,36876259154194127336546330),(608,2211045117288815011800500217724932),(609,1784988232429828100859857903714308),(610,217706389553168),(611,1712333),(613,6044460151296494579917000215379994),(614,20272937941218943932754914324347396117),(615,455617249233495442757501714565),(617,184723389906960),(618,8707854107422362206348),(619,17114587351),(620,100616656592998),(621,1712329),(622,14027399313),(624,1712273),(625,837757501822681129),(629,56631493304364),(631,17114587355),(638,14967070879),(642,17114587295),(643,292185285143130405016711774231),(645,35737148006417),(647,14967038111),(649,217710416576588),(650,864760954490617897),(652,9445710361770348445872),(665,14564384969),(666,14564384921),(667,8707908152265480200294),(668,14564270233),(669,842273746907742311),(679,14832853149),(685,477432693832450124),(686,14967070935),(687,1153042465383121056),(688,1153043565163249872),(689,61963942288379895728021637),(691,3320567072149536391172),(695,1576312102422495262),(696,1576329145188302878),(697,1153043565163249824),(698,1153043565163184288),(699,999920078052524192),(700,125907236135081),(702,140202632290479),(703,69825297080375),(704,224853215133712),(705,4649079464410648657936),(706,1053962173263577112),(707,1004359347591618633),(708,69826370822199),(709,224307486343244),(710,15368618036),(711,1787958192480002066),(712,905323042515001497),(713,819740899793084441),(714,216061149134924),(716,3800358072196287201305),(717,463922444504809545),(718,34088551882790),(719,572022027553349663),(720,7121222428106892681269),(721,1744463027303781914697658664108048),(722,220459195646028),(723,9445723872020011688089),(724,213862125879372),(725,3911115109377417396240),(726,1153027619761332381),(732,1153061707037655184),(744,4021867644610805334060),(746,1765480877145907216),(748,1783495275789672464),(749,905332389907341457),(754,3247018808627530489881),(755,128106528039079),(756,9445881498006969516134),(757,8707894634869326946406),(758,109962437927015),(759,11745435750),(761,288255667133988880),(762,7416419876731041906841),(765,486445391383535689),(766,495452590638030889),(769,122060220735590),(774,9408902454660233035878),(775,67076987985997),(776,1153051260469248169),(777,574442566124654184859565744210),(778,140203102093414),(779,729663412841750553),(784,17181958246),(791,16019964363487499526471684),(792,16624242828372074685399044),(793,633895425966095133300089233584),(794,8117409660680814141524),(795,102266795630643),(806,5152180223495322671225823971057672),(812,1044953874296258696),(813,16624611794784794387357705),(815,1648378493627318318),(816,1648386740300103726),(817,129208186880102),(819,5192871329514251331994331001659550),(820,129207046316134),(821,990894732627050540),(823,100616253915238),(824,207183726814363664),(825,140202699399345),(826,1031434277441839206),(827,3726688208735562776580),(829,17114579153),(830,8560257638483816382566),(832,396351403905458184),(833,140203705901229),(834,828762947891437715),(842,17181958359),(843,1807988108998335512592),(844,3320756242576816054302),(845,9999671349),(859,427877702889226264),(860,1783461189653897241),(863,257522056869060610790890029060),(869,729669461565677620),(879,2576158204948905274243567503949862),(880,8449514104402369257605),(885,3726656682439398301769),(886,9445795925764081000593),(890,62870636635070971071570060),(892,69825028849709),(893,3911115109376611991556),(895,224307687669805),(896,302093036734698111710867800108),(897,463922444504834121),(898,30224768984008544149979140),(899,26575806509),(900,216056316706820),(901,11879686302),(902,12550643859),(903,2393537275542229060697059556999172),(904,3837215527698396643352),(905,36876259271292665987350532),(906,486444290798067748),(907,31434469625427112334008344),(908,12483002452),(909,178677753790540),(910,463924643527991334),(911,17181450385),(912,101167352029347),(913,4095668131704727093292),(914,549471593689333786),(915,71333744642745472147267741),(916,15053020601789300105250),(917,2398355985198423097384),(918,1360506087669567373629948946908575261727539204),(919,1787958192144269316),(920,140202162593894),(923,3252503),(924,5704687635),(925,3350807),(926,3219739),(927,140750441808029),(929,32644834507276465109377092),(931,819744746271850540),(936,3252517),(937,807172572689278726433300611094),(938,8449437544858776797320),(939,486447590608248900),(941,257522660704686531363129729047),(942,1153043564894355601),(944,3350823),(948,6778478637),(952,905318643394617489),(953,125356809224284),(955,15302230123),(959,57181383008297),(960,12147982436),(961,6778363945),(962,8412580083309285474341),(964,396363501016621075),(967,3252551),(974,13422501913),(975,900808995714924616),(976,8523710556),(977,4501537032622733172755),(979,842268249416818790),(980,3837138964855463813125),(983,9445764404414980137129),(984,774708206148550700),(986,756693807639068712),(987,1144003375592931454),(989,1026909785281298532),(994,129205167038566),(996,55617339989819574940057736),(997,94019519832167),(998,963859390498111574),(999,810737003167514676),(1001,89070240825428),(1005,454892702778204165),(1008,9445804952204587901030),(1011,218258830065735),(1012,77380624392205599041568840),(1014,828762947018948710),(1016,108863933456486),(1017,38551344259603541972541437687999569988),(1025,729666712316706840),(1028,35738087776304),(1041,864780198695960640),(1043,106115087179830),(1044,128657491853468),(1049,468396903785332753),(1056,819744202422255670),(1064,549710666816489904365827178568),(1073,101167352062054),(1078,71937211045518453808709654),(1083,423386199433338905),(1091,100616656568422),(1097,7121285480700766822554),(1098,756693258285949060),(1103,129208187142246),(1106,71335294196275308827746444),(1116,65893984305373307922112576),(1124,140200014848102),(1127,108312365498509),(1128,729669461565677652),(1129,128657491853396),(1130,34088551882774),(1131,1026913084486623269),(1133,14698373267),(1135,69825834000446),(1140,12214337590),(1143,102815948316816),(1145,140750441873565),(1151,12953460894),(1157,869295345007591577),(1161,106114751766686),(1164,11879653534),(1166,106114550341789),(1170,3468384250457521315862),(1171,4058752127206357917737),(1172,70126146975193350909665413),(1173,12550774947),(1175,900820541996081253),(1176,17181958319),(1179,7181475932),(1181,884795),(1182,9445602257235738886297),(1183,224852409729028),(1185,3691421716),(1186,3959857188),(1187,218255339962372),(1188,106114751733918),(1189,1026915284316102803),(1191,486445391383207977),(1193,8707655931444088512657),(1194,71335257271255916770336908),(1195,3959857172),(1196,55528894382121),(1197,887291046114533458),(1199,463904850171019305),(1201,140750441783456),(1202,69218973071709751813152921),(1203,716157013416116371),(1204,55528894382125),(1205,572024229194113079),(1206,29140413947945),(1207,1810540),(1208,1941725),(1209,1049448671051579432),(1210,4058752127205888016406),(1211,12550660253),(1212,3800358068347996520473),(1213,2393542236975084184354286167466009),(1214,117661167190105),(1215,17114710111),(1216,9445777926758532939921),(1217,35667370430758769427669033),(1218,1004372544080232558),(1219,7416419875631530279070),(1220,69823350890544),(1221,108312969625746),(1223,62870636617056572025176197),(1224,378340305407344664),(1225,833265447134036008),(1226,77379960363496781145694330),(1227,1049449226176331828),(1229,837758600931737658),(1230,531478637602889778),(1231,66498041364285305107202188),(1233,833258850064269364),(1234,69218419556783805007446152),(1235,97318120980524),(1238,7895936133009253769302),(1239,47834460618772),(1240,3099291723202612600836),(1241,4706083584322330994628697533776004),(1242,56631627259949),(1244,828762948092846230),(1245,828762948495548566),(1246,30240126828564),(1247,50583374045204),(1248,8117436689976502100125),(1249,56631627382820),(1250,70124191579785292424700040),(1251,8412580045369423429668),(1252,753723),(1255,8523653165),(1261,125352849080365),(1264,8707705475438841536675),(1266,8560118009301034098824),(1269,12550791341),(1270,1648386740300103743),(1272,7969822190145161560087),(1273,9371810715761507786807),(1276,3136275284443231682585),(1277,1810559),(1278,4095654622005155168305),(1279,55528894341161),(1280,32040297805993100722716676),(1281,218256615301124),(1283,46733204037657),(1284,314473646569893875051563532364),(1286,753715),(1287,69822948237334),(1292,69826908110910),(1294,48384216309765),(1296,4353854988144777797654),(1297,1040492),(1298,14698373277),(1299,210466129132587454921537937429),(1300,59380540940324),(1302,46732801245189),(1303,9445804936813304217769),(1304,10805059646),(1306,216057726263300),(1310,4685968438514153873433),(1314,4501537032623471943730),(1315,30528623955072464741277704),(1316,46732801245209),(1318,3800484172986323378212),(1322,32439150157865),(1323,486445941139406884),(1324,328785314464317460),(1327,8707786537483153735837),(1328,101167352062115),(1329,574469467897426504574728593493),(1330,3247009808025748152345),(1332,100616656593046),(1333,118209782292633),(1335,3246955742287815188500),(1336,3136275277845557878804),(1337,118209849516185),(1338,454911396825079828),(1339,31435797948646748888268820),(1340,50033685340228),(1341,1058471818326024355),(1342,414379550068875332),(1343,17047142519),(1344,463906499706937385),(1345,51682885673030),(1348,36876591371251481760382997),(1349,55529297059881),(1350,35737148137504),(1351,531485236082286662),(1352,1153051260939010159),(1354,463926292795432998),(1355,102815747006621),(1356,391847256133091353),(1358,3556974611),(1359,396363501016621081),(1360,99514325671960),(1362,3691421732),(1363,553993337607725076),(1367,7248511027),(1368,46732935602201),(1370,30240126844950),(1373,139650124464228),(1376,869295345141883030),(1378,3246874668697624141832),(1379,5571448183400665071686),(1381,213857293451268),(1382,31435318297265438485389329),(1383,1787984580960264210),(1385,6174449684),(1387,8117409653533988520083),(1392,1153043563283464256),(1393,3837377677628765667349),(1394,1153027619761234080),(1396,1040476),(1397,2251609940123301666887350513639463),(1398,140200686059680),(1400,486439343197167684),(1401,46732801359897),(1404,17181958379),(1405,4353827965997123420182),(1406,50583441154116),(1407,1153027618821636249),(1408,140750441750688),(1409,7416383839136319111304),(1411,101167351980185),(1412,7416383839136856023180),(1414,46732801286149),(1415,101167352111273),(1416,1153027619761160345),(1417,128654404575399),(1418,30240126902313),(1419,55617340025843423485517960),(1420,15772115117),(1424,12550578323),(1425,454910296507916324),(1428,122060489056413),(1429,50583374045252),(1431,55529028624425),(1434,3173164278886158188548),(1438,65289410679062857581273236),(1439,3984965149811403989012),(1441,463904850171043881),(1442,6752301057431852834969),(1443,8191327264457341984921),(1445,486444290798067732),(1447,117657945448533),(1448,1044961020786090148),(1454,29620711947609596695445539),(1457,38387305910397901178519568),(1460,382836206641291283),(1461,486445941139071012),(1464,4353823444802960932889),(1465,1053962173263970376),(1467,17248559260),(1468,57181383196717),(1470,102266796204086),(1471,50583441154068),(1472,4353927054535982620710),(1476,4381418948600595886251992049705010),(1482,69822948237350),(1484,3837170490052855488520),(1487,1801492083791020062),(1488,8560118005452542083217),(1489,1053962173263740972),(1491,35738289020969),(1494,33549388792942766262992900),(1496,1053962173263904832),(1497,1053962173263806516),(1499,745557),(1500,3837107435809445978117),(1504,463926291654434857),(1507,463926292661215268),(1508,100617461899414),(1514,1053962173263708200),(1515,33249297426088779860983830),(1516,828761848849571973),(1517,2474746156930573076588095393259541),(1519,3505034512886631948292),(1521,572024230804463647),(1523,25993897523213369436422148),(1524,67103352950386161659338793),(1526,38387748600715076633305108),(1527,2576168112700570624420209165434910),(1528,35738087710761),(1529,4353854988144777797702),(1531,797194311400996900),(1536,396363501956341780),(1537,3837233542096906035205),(1538,4021804587618616844308),(1542,3247009785483343634437),(1544,125359158239364),(1545,51682885672982),(1546,468400752277372933),(1550,486445941138989091),(1553,100067638698036),(1556,8412616112100734443564),(1557,3837125451857222836232),(1559,106115154485414),(1561,531457195313979417),(1562,118209782390937),(1569,3837377684775725506565),(1570,1067461420562292834),(1575,3837170491702391414819),(1576,982955825293259964260374749202),(1578,455616642335322652947054788693),(1581,1810554),(1582,31433584114150981452881941),(1588,218256615219220),(1590,3984965149812410720297),(1591,141302546022500),(1595,35736879570961),(1598,3246847647099859902472),(1599,486445941139087396),(1601,99517345857580),(1603,14905257468874591666192),(1604,38387896044061079367925786),(1606,4686022466316049661978),(1610,99516003680280),(1611,2109588495269298967992738181750792),(1613,31435797948646747076198405),(1618,1769961385082691605),(1623,3800421139085892444185),(1629,114912388489348),(1630,2393542227302386215730607370190868),(1631,3136275277845490769940),(1633,531457195314110505),(1634,1765480329537863710),(1636,876589),(1637,29140413898787),(1639,454910296507981849),(1642,905319193217540233),(1646,13423386765),(1653,91882088771732427979923472),(1655,468429891147571236),(1656,55531981414441),(1657,100616656699545),(1659,4353900032388126613551),(1661,65288746528717261757423752),(1663,6778429485),(1666,57181383073837),(1667,876645),(1668,486439343197167636),(1670,6715371477258046119973),(1676,463904850170945558),(1678,130307430326404),(1682,9445777915215808602288),(1685,572024229798092847),(1686,70124486732196270763475077),(1687,8560118007651766509701),(1688,963873136004235415),(1691,900805694293991495),(1692,3726638666391285735444),(1694,1144042962843959422),(1697,125357748199465),(1698,129205167038618),(1702,628940037776913478527738871934),(1704,999920078253678749),(1707,463901001746030614),(1709,106115154256022),(1710,1787958191875989522),(1711,56631627194409),(1712,9371972910221762240575),(1715,6899870508621260685452),(1716,1941631),(1721,8707655931444424056965),(1722,55528894341140),(1726,101167217672229),(1727,31435797948646747076239365),(1730,38387195193896963911598121),(1733,54429986775078),(1734,125355600715860),(1735,121508920295477),(1736,828761848245624985),(1738,1026919682362122292),(1740,14462634679850527547410),(1742,531454995149824019),(1743,454914145805574217),(1745,1053962173935091798),(1749,4353679326865300561939),(1751,572013781484757033),(1753,56631627194404),(1754,31435502800738821360656454),(1760,140750441873577),(1768,4353850486194484994118),(1771,100616656593040),(1774,1053967671761666148),(1775,55616823408919120069165201),(1776,842274297670336615),(1778,6899798442230055862412),(1782,36876591429803774273183794),(1791,55617007930405251917725829),(1793,7896021708000048857174),(1796,16322195845417702990692356),(1800,8043699253277296402579),(1803,101167351931027),(1805,60755754297986471634763909),(1808,218256615219225),(1809,815246651652546713),(1811,55529028624429),(1812,970580657874948922719985008662),(1815,8188158051),(1816,4501537032623069241394),(1818,1270061829732941851),(1824,328789163828871193),(1830,14499672300780288917508),(1838,33551602663468979917799451),(1842,968374536876777616),(1849,5571448183400665096262),(1854,100617461899411),(1858,19608181959034339802322495421376831510),(1862,468429893161033796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479550 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205400183991195 0x136c34842b98116 0x232c1ac80810cae 0x20604588150006) (w 0x187c040827f1069 0xae404588150006 0x206157842711d6 0xec420d85ef1239)) (q (w 0xc465883506b2 0xae4040808b102a 0x22c40a852f1576 0xe6428c4081921a) (w 0x92c3b4886e84ff 0x70c45b86ab123e 0x70e4658081106a 0x70c1c18a610285))) (q (q (w 0x20604083a7106a 0x2040e1c0031219 0x752040c08b102a 0x1b54045c6270c4a) (w 0x65c48642af8d8a 0x6744cf81431112 0x22920a1c92b1196 0x127434642b98c96)) (q (w 0x79429c855e85f7 0x8b45dc430d89b6 0x20c38687b6861f 0x1eda1ffc92b0612) (w 0x636495817b031a 0x1fc39384030285 0x5f40c68d3c80ff 0xf5417a807e8287)))) (q (q (q (w 0xd4c1ff407f8286 0x1534594407f80fe 0x1fe03f84b91a7a 0x5f4167809d1a79) (w 0x224c0de891d0316 0x2a204ec07f1a9a 0xc2416784b10196 0x1edc01d8563005e)) (q (w 0x2140d1817b02ee 0x2740c483bf1256 0xae201dc07f1382 0x126c70887b70106) (w 0xee495803b0922 0x171c621842d0df5 0x24dc60e86d30d3a 0x86c1b58b5c80ff))) (q (q (w 0xe4204ec9470cee 0x81c13382c9062a 0x144c37d8767013a 0x24dc03f86410912) (w 0x44c133870880ff 0x27651a8e4d0722 0x2ee06080bb08f1 0x1314242878f07b9)) (q (w 0x26f2060c119022e 0x2e7a0a1c22901de 0x6640a641898b4a 0xe64209418d8296) (w 0xc7a0ccc3ab06b2 0x7c420c41bd87ce 0x141c36f42078732 0x189432f42b9872a))))) (q (q (q (q (w 0xbd649584388593 0x35a18ac4db0d11 0x4c328868909b6 0xd8412488190a06) (w 0x6041ea43bf9056 0x195c1cc83be8303 0xefc1298820877f 0x94c597883084a7)) (q (w 0x1424290882a84a7 0x1b8c15c86a30bae 0x94c300826f12be 0x6a129c3610d6a) (w 0x7c400442b98732 0x9241f388191042 0xd8435a86c30dce 0x20aa129c82b04a6))) (q (q (w 0x9c10e8cc905da 0xefe1b0837b06f2 0xefc40c85a11055 0x7c45748a230952) (w 0xefc0de8820877f 0x19c2129c253102e 0x1b9c32e859f016a 0xf9c46f89890812)) (q (w 0x20821dfc6c30d6a 0xecc0f88399082a 0x206c09e83bf1042 0x14e459e425384a6) (w 0x1a3c32b8156877f 0x20c426d86410c7a 0x14402b86ab104a 0x105c40b81cb029e)))) (q (q (q (w 0x18ec1cc835300aa 0x15608c88210d86 0x3a140abc3350be5 0x43c4bd83f71c82) (w 0x14a408c86b51532 0x94c3fa88770ada 0xfdc1618a3c821f 0x53c0ab82aa87bb)) (q (w 0x46408783dd0cb6 0x21dc2b686c30a52 0x104a087c2530fea 0x20841d8834b16ee) (w 0x55c4e7881882af 0x20ac00186ab1062 0x43a0abc2530fea 0x1fd44158003044e))) (q (q (w 0x55c40b860704a6 0x1b52087c6ab1062 0xc087881900aa 0x1fd429486c31056) (w 0x2bc02d405584a6 0x52c0158cbd08b6 0x3cc57d89bd029a 0x46435a84e514ca)) (q (w 0x10d2015c3610a52 0x20aa02dc6d5094e 0x23541fc83f70056 0x206c12987f50232) (w 0xe64580402b80aa 0x43e26d855e80ab 0x14f20abc3b30829 0xaae2ba857309b6)))))) (q (q (q (q (q (w 0x1aa21eecb890569 0x97c38343f789d6 0x7bc0ee80a884bf 0x4ac4a4841087ff) (w 0xa040f683af14d2 0x104630d8884881f 0x81a044c0890abd 0x103c1d783a11292)) (q (w 0x10961d78a60881f 0x4ac215cdff1049 0x1e7c4948919068e 0x17e4473842506a2) (w 0x10e61d785f70bfe 0x217a231c0631a59 0x95412688e7136a 0xd6c15d89e50f3e))) (q (q (w 0x12761d78dd700d2 0xade13e8241056d 0xaec24fc35b1bad 0xebc15b879f04a2) (w 0x12b601b88ea856f 0x127443c847b056d 0xebc6ef8824856f 0x304c21985de893b)) (q (w 0x1274088812f11c6 0xdc13180811bae 0xebc09e839b11c2 0x103c45d84390d62) (w 0x41c530879e893b 0x25cc2d783af093a 0x41e15b861b052a 0x127615b82ad19e5)))) (q (q (q (w 0x2382258c4391a09 0x135c42844c98a42 0x132628e84c911c6 0x4be1d7812f0855) (w 0x2882215c3af0855 0xa04215811112fe 0x16bc2ef865711c2 0x132409788e304c6)) (q (w 0xac414086b10872 0x18c258885f069e 0x54c4ab412f875e 0x4f409784ac82a7) (w 0xa5415b89730c36 0x103c45d810710f2 0x54c4a2412f893a 0x217c1a78b4482a7))) (q (q (w 0x127c5a24281936a 0x4bc140879e8857 0x25cc0838879093a 0x57a083c295056e) (w 0xd44083412f867e 0x57e2958058820f 0x2412140c31b1c11 0x98435b42b782b2)) (q (w 0xf8436686af0dd2 0xadc48a426186c6 0x1d5215bc40f1186 0x95403183af06b6) (w 0x12761d784ce867f 0x1f3219fc33f1bad 0x298419f849f86a2 0x124142433f875e))))) (q (q (q (q (w 0xebc6eb839b0bb6 0x375c04c8442895b 0x2f1c4d842b7856e 0x238c09e8d7506f2) (w 0x2204258c33f1222 0x246415d82151c06 0x1a404c83af003a 0xebc1ad89e48577)) (q (w 0x58a264cdd700d2 0x49c07f84cf83de 0x1a41d787cd1366 0x3fe6eb80991232) (w 0x132407f800b0575 0xadc6eb833f10ce 0x1f24697849e81ff 0x375c04c806901fe))) (q (q (w 0x17ea07fc3af095a 0x8c425842b78c86 0x244415b89048577 0x187c47182bf067e) (w 0x8fc21542b781fe 0x20c011849c847f 0x1f34416812f135a 0x8fc1d7835108f6)) (q (w 0x93434287cc8047 0x219c11f8023055a 0x8e1d780ff056e 0xebc09789530939) (w 0x171c31d882d069e 0x10c2fa84390b5e 0xcfc48883af069e 0x219c23d80230842)))) (q (q (q (w 0x385c011898b083a 0xebc0984043875e 0x26401183511316 0x138406540ff9bae) (w 0xcfc15d8910825f 0x4c41c188808263 0xa1402183af01fe 0x107401e801d1316)) (q (w 0xebc1cd802306a2 0x377a011c3af14c2 0x8a021c81b0d96 0x7bc0b5402394d6) (w 0x56444440ff80d2 0xfc4c3413190fe 0x24a43e7403f8bb6 0xebc48c823f884a))) (q (q (w 0x8fe1d7823e855b 0xebc1218ba11bad 0x16f434287cf0822 0x10c6eb42b7875e) (w 0xadc13e87cf024e 0x14e432c4043875e 0x11cc16a427d80de 0x58c01e81310ba6)) (q (w 0x8fc156812b03ba 0x2c2de83af0822 0x10e021825500c6 0x162a11fc5951989) (w 0x11cc44442ad8ec2 0xade021813d006e 0x5b4044819b0abd 0x2260f780690196))))))) (q (q (q (q (q (q (w 0x26e43e782630d09 0xebc0aa8035152a 0x2b1c0b140358046 0x147c2248089006a) (w 0x32c22285db10f2 0x246427080490d7a 0x221428183af0886 0x2224011887f09ca)) (q (w 0xadc021813d006e 0x375c0f780690132 0x1f3c03d812e8113 0x1f2417481ef024e) (w 0x4be03483af0132 0x110c27080350195 0x14e443c812f02c6 0x8c4428503075e))) (q (q (w 0x10c09e80371112 0x22417481ef00d2 0x3fa01acdd70132 0x375c0448035025e) (w 0xea45834035875e 0x2a402584ce8087 0xe7c131828d054e 0x6c40dd840880d3)) (q (w 0x150c2ca87ab0ae2 0x16c403481111826 0x139427d85cb0952 0xea429a8715122a) (w 0x14ac53b80e7178e 0x1a621382150c0e 0x49c326804b01bd 0xea4034804b9792)))) (q (q (q (w 0xea402540698c0e 0x23ac29c88530c0e 0x10e429804300d2 0x12e1d48d911069) (w 0xca40b584471ce5 0x1a60548cd503de 0x243455d80430095 0x12e1a785f48087)) (q (w 0x582044c61f04f9 0x80a06fc63d0c82 0x63c20c40ff89be 0x34c41ce412f8732) (w 0x58e0d5851282ab 0xea42908a7310cd 0x42c40c416b853e 0x39c53a886a8337))) (q (q (w 0x1882101c3830d56 0x21ac5e382b788e6 0xc55086ab10de 0x219c101821510be) (w 0x216c42f83a9186a 0xe0a101c855053e 0x66e14f83a90336 0xa7c0cd8e7d0815)) (q (w 0xb56355894a8577 0x111c33d853908ed 0xc4609850d0ad2 0x262c08886b309ca) (w 0x1c841ce886704ba 0x1aac01b886f186a 0x66c15d829505aa 0xa7c1d4885b0006))))) (q (q (q (q (w 0xc642a820302d6 0x21920b5c4730d29 0xa5c03b40318062 0x2a5414081d48337) (w 0xd9c13d84308407 0xde46778c7f06ca 0xaee0ac88648503 0x2a7470483651995)) (q (w 0x178418d827285ab 0xc4c20343298bba 0x11cc2f44313863a 0xe7e1898660867f) (w 0x10461318b810509 0x177c67b8319080d 0x31dc317442b8b5e 0x216c00188648863))) (q (q (w 0x74629081d08887 0x21940ac814710de 0x11ba222c85b0062 0x188432b84eb03aa) (w 0x21bc186885f0de2 0xc423581591032 0x219422187f910b6 0x21ba018c4450aaa)) (q (w 0x219442d815908e6 0x23fc20b40318062 0x15f40c785748887 0x288c43744458dfa) (w 0x11de1cc861088df 0x54e1b1846b02a5 0x104a0efc1df11fd 0x256c0b640c7818e)))) (q (q (q (w 0x14e404d806b00d2 0x77c209406989ca 0x26e1cc806b882a 0x23fc39f41df8062) (w 0x255c42c897708f7 0xeb43fc80f31032 0x77c01883a510aa 0xc6018839910ca)) (q (w 0x20da0efc5591809 0x17dc30d80131306 0x1ad44de82150ba6 0x189c31d803110ae) (w 0x127631e886b0c4a 0x138426385b91745 0x111626b84450afa 0x127424fc6ab10a9))) (q (q (w 0x215224ec63d10d6 0x21ac256c6ab1286 0x132601888570963 0x140417b80331851) (w 0x16f401888570d6a 0xa7c1cc88670c0e 0x14cc2af42f7827a 0x7ac13a8c2909b6)) (q (w 0xe6417b85551032 0x326c2de813d053e 0x1d4a13ac8670c0e 0x9d453a81190352) (w 0x144c3c786b50ba2 0x6a6018885703be 0xec440c81eb0835 0x11dc42f8ccf10aa)))))) (q (q (q (q (q (w 0x20dc2e889a70732 0xa7c001863b0352 0x2e8a0d4c1df027a 0x7ac6a88575098e) (w 0x15a42aa83991032 0x1624372850110b2 0xa7c01888570d6a 0x15542224275827a)) (q (w 0x1bf407d850110ce 0x9d4437813d053e 0x1b14312849d0842 0x1e40d440fb8c46) (w 0x7d427f40fb81f6 0x6a6353836b06da 0x1a542b88c1310cd 0x215c35a839307ca))) (q (q (w 0x38c20fac86f0062 0x1a5431088670b5e 0x11cc01888570d6a 0x144c2e881a904eb) (w 0x215c437807903be 0x1b4455341a98062 0x269c10341a98352 0xdc42d87f9076e)) (q (w 0x1e40ef85d10b7a 0x2f0217bc1a901f6 0x155450489bf0896 0x14e400d855f0ad2) (w 0x1e3c35a845909b6 0x13a412d441b8a26 0x106c42f8c291a72 0x181c64d839903e2)))) (q (q (q (w 0xdc42d82f7106e 0x1e40ef85d10b7a 0xc442b81a90d86 0x99207dc0fb0ff2) (w 0x18044c141a986da 0x18f426441df8d6a 0xd0423740fb81f6 0x155414f81eb0002)) (q (w 0x3ec41b8d091032 0x7941cc815684cb 0xbde07d8a2282af 0x217c1a0cb4b0961) (w 0xbdc4378473061a 0x34242aa881904ca 0x996018885701f6 0x3ec018834110ad))) (q (q (w 0x23e239808f10be 0x15542b981e51031 0x23c14f85351a12 0x23e23980fb09ae) (w 0x206418684ad1851 0xa7c6848555135e 0x11cc07d803110ae 0x24f207dc08f10ce)) (q (w 0x99407d835908e6 0x155410082aa84cb 0x215c13287f9137e 0x23c43384730062) (w 0x1fe42b482f884cb 0x9940c781f10afa 0x23c43384e501f6 0x23e01888570d6a))))) (q (q (q (q (w 0x23e04782f710dd 0x23ca07dcae910dd 0x9961d888190732 0x216217bc4f307ed) (w 0x15540f2800515ae 0xbe6073803110ae 0x102c17c870d0ee5 0x39c40c86ab0706)) (q (w 0xa7c1da885b052a 0xada132c08f04ca 0x1fc067839504de 0x283457e86c90052) (w 0x181c0478bb70dae 0x21bc01888570d6a 0x216c00185bd006e 0x1fe6418265106e))) (q (q (w 0xdb4067847303e9 0xc442b886f011e 0x1a9434e827483eb 0x1eac0fa825b1886) (w 0x21bc3038d070b2a 0x155c2ac808f09f2 0x1b440d4825a83eb 0x9d62d785c71886)) (q (w 0x127c435803703e9 0xdd442d800300fe 0x9d203fc265106e 0x13e464181f58ab2) (w 0x99441b8601011e 0x9d601888570d6a 0xa9a14fc36d1b55 0xff200fc01f004e)))) (q (q (q (w 0x1aa40db831d0d92 0x1e84557895f072a 0x1fc20184f50b8a 0x1df42fe85af04ea) (w 0x7c641821b128e 0x20dc1378601053e 0x215c35a808f04ca 0x3a3412d41b78062)) (q (w 0x165451a802484eb 0xb0c31e833d0eda 0x6dc5268a291066 0x17f413a84f5085a) (w 0xa7c00f8c830b5e 0x23c35a826f0c02 0xc442b8265106e 0x3ea012c07f0806))) (q (q (w 0x1fc152832b0c1a 0x13e413288370c0e 0x30a414b863b011e 0x219a07dc0250b7a) (w 0x1b9c57d886f0e62 0x113435483870716 0x1f0c3ca86c70592 0x1ad44a3893f0df6)) (q (w 0x215c1358267004a 0x9613288370062 0xecc0f18aed10dd 0x6a43fc88190d86) (w 0x16fc07d802501d6 0x1ad4571807f0c7a 0x20dc303803110ae 0x10b4047802904ca)))))))) (q (q (q (q (q (q (q (w 0x295c2de8c29084e 0x20dc303808f09f2 0x3ac35f402584ca 0x20640ab87f901e2) (w 0x9453c84fb0ab2 0x181c03f808f15c6 0x9d2012c265106e 0x1fe2078c6a309d2)) (q (w 0x3ee40c80eb0646 0x3c427d855904b6 0x99441b860700fe 0x23c0128027042a) (w 0x1b143638512836f 0x3ec4a386d904d7 0x6dc27c842d0b8a 0x9410a80270436))) (q (q (w 0x1fc1328837011e 0x38bc10240259906 0x1aa425a83790432 0xc442b83610d6a) (w 0x1fc2c7826a80ff 0x23c07680f506c2 0x21540188857165e 0x14e40b2407f804a)) (q (w 0x1c74031811110be 0x7e409087b1156a 0xde439b817b03ee 0x1b1413588590df6) (w 0x12d40d086a90d92 0x13cc2ac855703ca 0xd8407386b50aaa 0x3b407a803110ae)))) (q (q (q (w 0x3ee40c80f30ff2 0x155c3548e2f0a25 0x51c42a41b789e6 0x9ac0db8265804a) (w 0xc442b86b506c2 0x215407680f5128e 0x51a0dbc08f004a 0x9442a81b70ab2)) (q (w 0x2ba40ff8a88836f 0x23c1b086c306f2 0x215c01288550d6a 0x1882018c1b70062) (w 0x11cc03f883701f6 0x99427985590aae 0x9442a803110de 0xc62958025811e))) (q (q (w 0x17ca03fc5690b35 0x23e0a78c331986 0xda07dc1970619 0xf941c941b78006) (w 0x744012886484cb 0xaec43741d190ca 0x291428941d183a2 0xde457480d50b82)) (q (w 0x1b0c511863d0c82 0xe5441980c081ab 0x1c2451a831d0436 0x3674225878d013a) (w 0x1ad413785fd1782 0x23fc209409d8c0e 0x217c1cc84db0126 0x1484433851d0062))))) (q (q (q (q (w 0x9429787f90766 0xa960e8885b10ca 0x206401880fb10bd 0x2194012852f0ff2) (w 0xe64152885503a2 0x159a012c1d110b6 0x1b3c39283c5036a 0xc61b184870582)) (q (w 0x32ea07dca551159 0x7640d941b589b6 0x74618c82728367 0x13ec27484e70df5) (w 0x14340dc830684e7 0x38243af84ed012a 0x11242ee831b0652 0x2dc0a742a58d62))) (q (q (w 0x10d2029c05308ce 0xa5c33e42bb8e36 0xedc6e042f989b6 0xcf63f384c4860f) (w 0x921a0c3890049 0xc3fd435386a6 0x3ac2ac8676870f 0x35fc07884fa8713)) (q (w 0x3c6304852d084e 0x921c5c4bb1765 0x1a8c2cd439396a2 0x1fec044887903aa) (w 0x48c32b883904ee 0x220431086f10092 0x1ad416f84d708e6 0x1bca13bc6dd0ad2)))) (q (q (q (w 0x4c413b813108e6 0xffc00d413190ea 0x19142a1869884ef 0x2624574840917c6) (w 0xf9c3618a2303e6 0x11cc2b043f78d6a 0x1a62205c4d709b6 0x104e204840d07ca)) (q (w 0x249205bc0b71599 0x18520d6c1b1035a 0x206c223830d0802 0x190c442887f03fa) (w 0x6c636b86d50aaa 0x7f60f883730831 0x92200c6b10925 0xc482424f849e))) (q (q (w 0xc408441b901a 0x91e1238024885b 0x53221ac4db0b4d 0x6a0a6c1190a46) (w 0x14e416e84350a9a 0x3294714444589b6 0x55c41844678232 0x121e49883fe88df)) (q (w 0x2a3a13bc4db04ed 0x260401244938d62 0x127e3288024893b 0xb82256c5430ab5) (w 0xfa446f42e1866e 0x1bda19bc6c31a56 0xe721f4c47309ae 0x112424940c7818e)))))) (q (q (q (q (q (w 0x11fc29980488963 0xda41ed872a88ff 0x136c14b82dc896b 0x132607a8c9a85bb) (w 0x3252267c11f1001 0xa7c38744df8bfa 0x13d614f80f889e7 0x15641764501803e)) (q (w 0x16dc27580f88a0f 0x33c0ef896d003e 0x9bc3008d5706f6 0x137c3fd850986c2) (w 0x1436195897889bf 0x7c64b83110909 0x2cd209fc141027e 0x24220a0c979182a))) (q (q (w 0xcd419e451189d6 0x50418885110eb6 0x178c2db8119022e 0x77c2fe892712ea) (w 0x9bc30086b51b3a 0x60e0c18184867b 0x321a0c2c33d09bd 0x3cc02d4095812a)) (q (w 0x2b2c3c5874f0476 0x29bc234801f127e 0x16e02b80b50172 0x4fc04a840514dd) (w 0x18042cc875b00b6 0x16e188811704de 0x1604026801f18f9 0x112c3c687950e12)))) (q (q (q (w 0x504188811700b6 0x11f202dc60104de 0x14743ce84db0c32 0x160400e80ab00e2) (w 0x112c3c687950e12 0x504188805b0a62 0x45c34e85b7088e 0x25d40ef85e3124e)) (q (w 0x180414a86b51b3a 0x137c0c285bd04de 0x180408c897480b7 0x16e26f805b04de) (w 0x25602d813d0a11 0xc8c211821517ed 0x4fe30089268157 0x178a003c00710fd))) (q (q (w 0x220443c81418892 0x208418688ba830b 0x1864349423b832e 0x8a4279430d89b6) (w 0xc461b083791286 0x26a191c39912c5 0x101602d833d8766 0x2442141c2830049)) (q (w 0x25444086ab0bfa 0x10142fe88848847 0x2cac43f4469812a 0x10d423a85550842) (w 0x6144cb853909b6 0x11a42de8399080a 0x16c13786010d6a 0x61621180950092))))) (q (q (q (q (w 0x4c443f84eb03bd 0x10163558185012a 0x14140c88cd502c9 0xb3c1ff82770abe) (w 0x9408883d307a2 0x22cc239812312ea 0x136c0028d6107ce 0x17f447388c70a72)) (q (w 0x5040c28405027e 0x180435a83850846 0xde2091c05b04de 0x5061b083110432) (w 0x4fc1f3816b1111 0x261209fc0950246 0x1ad40ef8be90d3a 0x61602d81230a6a))) (q (q (w 0x48c0c286951111 0x4fc43a8399012a 0xf6c4f94095812a 0x61629a8be8827f) (w 0x48c29a84d717d1 0x614091419180b6 0x1b9455d405b80b6 0x25435a81df0d3a)) (q (w 0x16c2b481910bfa 0x295417b895680b7 0x2ac44480959392 0x2e54300813f106a) (w 0x1b241b4895f04de 0x244c20b41238d6a 0x220429081b0830b 0x614364802514aa)))) (q (q (q (w 0x1bdc2b484d70a0a 0x21d20c2c1f106e6 0x2563648185012a 0x13942908ded17e5) (w 0xfa437b88c30ad2 0x48c0c2c65708e6 0x16c1b48a810d92 0x19cc0fe41918d6a)) (q (w 0x6441b983b30dee 0x16c32b8123012a 0x25635a83691502 0x2346648bb702b9) (w 0x1fd408c882c8247 0x135c28289130e7e 0x6140aec3730dee 0xc8a0c2c6570d6a))) (q (q (w 0x61409f883503d6 0x1b241b48123004a 0x330c540805b012a 0x257c1378395172a) (w 0x1fd204ac6b506d2 0x1bdc28288ff0e7e 0x160a091c80106e6 0x9466483d9066a)) (q (w 0x48c6ce88c102ba 0x2e546618a810cae 0xda41ca895f07de 0x16c300890d04de) (w 0x25435a826f172a 0x8a410c84f48247 0x22240c2c957128a 0x2e5409f88350156))))))) (q (q (q (q (q (q (w 0xdcc00340ab827a 0x2ac09e81851182 0x2a0430080950246 0xda435a826f12be) (w 0x2ae05a82a8812b 0x110a091c34d0049 0x20fa09fc3990a1e 0x920c2c88d0046)) (q (w 0xc742ce419185fe 0xb3c01241b18636 0x155c2ac851283bf 0x34436c80f90e5e) (w 0xf141e382c105c6 0x874117837b0d92 0x168401240d186f2 0x1adc0dd823e83fb))) (q (q (w 0xb3e4f080248583 0x1c2217bc52b1b3d 0x119c3c6814d009a 0x2bec1b5836d089a) (w 0x2b120a6c11912f6 0x1a0426242ff81d6 0x346419a832d128e 0x1d6c4bc8b99044a)) (q (w 0xc4613780570b32 0x21dc37181bb07f9 0x1a941b485e10896 0xc743bd878d0006) (w 0x121419a83d88637 0xc7418d8395022e 0x9bc6ce82250e12 0x4642254117842e)))) (q (q (q (w 0x45c6c5838f0bc2 0x89410b87090f1a 0xc6a08bc26f1b3a 0x30468c8395146a) (w 0xa9c41982c3009a 0x16c2978311022e 0x1ad413786011b3a 0x3c421381f4809b)) (q (w 0x45e0288c2a8183 0x7d6171893b0595 0x92125c24b0049 0x96401242a7869e) (w 0x95e12b802484b3 0x92122c2450049 0x194c012424d849a 0xc4632580248597))) (q (q (w 0x92184c3090049 0x21401243018602 0xc161828024810b 0x92181c3030049) (w 0xb7c16d431b92aa 0xc7616f835e85b7 0x9212ec2df04b9 0x20c01243238696)) (q (w 0xcb616f86548107 0x9216bc2d70049 0xd5401243438686 0xbce17980248697) (w 0x9217ec2fd0049 0xb4401242cd859a 0x1ee03d802485a3 0x9203ec07d0049))))) (q (q (q (q (w 0x23bc012434d934a 0xd564f58024869f 0x921afca5f0049 0x1c2c012436b9632) (w 0x67e0cf8024878b 0x921f4c90b0049 0x258c01243ef9172 0x108e16f8b12880b)) (q (w 0x92221c92b0049 0x29ec01244679a9a 0x11d63b8802488d3 0x9226fc6e10049) (w 0x35cc01244f38b22 0x1426711802489eb 0x92288c6350049 0x15e401245199a8a))) (q (q (w 0x148e6b380248a3f 0x1e120bcc1790049 0x1ebc012452d85be 0x61e0c380248a7b) (w 0x1dda29fc7c90049 0x19d401242df85be 0x15463f080248a8f 0x92004c0090049)) (q (w 0x1c9c01245538f8a 0x15963d380248ac7 0x922b3c5eb0049 0x2f6401242e985d2) (w 0x6560ca80248ae3 0x922bcc6830049 0x71401240918122 0xbd617a8024838b)))) (q (q (q (w 0x92062c0c50049 0x12c012403b8076 0x118e23180248097 0x2082012c15d0049) (w 0x10b4463410b8216 0x10b630b880282bb 0x24222bdc017001e 0xc3fe415d82ba)) (q (w 0x1646446858f912e 0x181c213852b04b5 0x16662fc80908b2f 0x15ea01ec03d1821) (w 0x31dc2d1457b8032 0xb54204814f0d02 0x124c2ef846d08b6 0xe7c29881d50856))) (q (q (w 0x1c243e180f90502 0xd940698a0305da 0xdfc1bc864104f6 0x16bc5528a291386) (w 0x34e23585f91a0e 0x7464f681d10bbd 0x102467b80b519d5 0x1f0c3ac81d1080e)) (q (w 0xd9c50187090ede 0x8d42d785f908d6 0x9aa05ac22b0442 0x171c36d86d5094a) (w 0x34720e8c5f90b5e 0x26437685db007e 0xf4c09c853a807f 0x201400188e08273)))))) (q (q (q (q (q (w 0x9c4134883a83ab 0x76e0ed841484e3 0x362c1f283e3041d 0x99608e826485ab) (w 0xe7e201836111d1 0x88c1a98563082d 0x15ea20ac223093e 0x2282215c36b144a)) (q (w 0x4ba22dc9430332 0xd6430d83ab068a 0xd16263848a825f 0xc46580f308b5) (w 0xec45b43ab921a 0x281c41a845b8446 0x232c1d588531492 0x116a1d5c90d0006))) (q (q (w 0x101222dc37f12ae 0x11b600188cb009a 0x12ec2a786691a79 0x23ac0a687e9122a) (w 0xe640f5846d0a5e 0x2aea245c0031196 0x1c243c6844f148e 0x20442980570a5e)) (q (w 0x158c5cc84048ac7 0x15c0a782ff0232 0x2284236848b0c16 0x20d42d681eb14fe) (w 0x14bc4658399181a 0x204429890d0006 0xc3a1d5c3ab1112 0x276303809d04de)))) (q (q (q (w 0x16b453f848b1141 0xc3e04088530732 0x116c450812f10a5 0x1aac44480f31286) (w 0xc465813d08b2 0x116c429446d906a 0x3cc55888a115ca 0x20d4236830f1112)) (q (w 0x232c1cc83ab0396 0x152187c90d0006 0x232a1d5c3ab0396 0x96a1d5c3ab0386) (w 0x15643ce8d7f05fe 0x116421380f100ae 0x29fc450890d0916 0xe6448f86070b5a))) (q (q (w 0xeac42981c31196 0x20d2078c835061e 0x251432188b70076 0x3c4444822b18fe) (w 0x214c30381c31196 0xee187891f0756 0x56438186211069 0x15a4412882d1056)) (q (w 0x120c2ba85390a6a 0x19dc38240f1898e 0x97c00441c383fe 0xd8c1c081f103ff) (w 0x50408e83fc861f 0x9bc6ab8b430362 0xe6a08ec6b100b6 0x6c61e883ad0f96))))) (q (q (q (q (w 0x4741bc8d5d0ef9 0x1fd40d8881d06c2 0x47640b881f0806 0x20741b986950271) (w 0x1ce408e813d1562 0x476187881f106a 0x26a0a0c13d0281 0x9bc0a081b1877a)) (q (w 0xdd4358881d0056 0x14ea08ec11d102e 0x240e5814b0222 0x14bc08e830f103e) (w 0x7c41f4414181e6 0x4740a087f5061f 0x4445608592823b 0x3cc0e5852f0296))) (q (q (w 0x4740fe81f10fea 0x97c08e81fd031e 0x5062778828823b 0x4dc40b8d5f0f01) (w 0x20b209bc11d1036 0x15a426b80251826 0x63c40e857d0cda 0xd4c04d8417074a)) (q (w 0x47440d81370246 0x1e02012c83506e6 0xe6421a41238c86 0x1c8c060809c826f) (w 0x14bc51186d7176e 0x180402d802b009a 0xecc40b881d0fea 0x1b0c04d83b1074a)))) (q (q (q (w 0x1ac408e881b004a 0x15c45838182804b 0xea41e98e7d0886 0x3c40a0402b9036) (w 0x11cc57c84870de6 0x20d42aa80030fea 0x276012882102b2 0x9bc41284f3102d)) (q (w 0x20c4067839505ee 0x1ccc35580f7103a 0x207c2d280290056 0x1b1c3628b7f094e) (w 0x1b5c57e86a10d92 0x1fd435883750246 0x27401288210006 0xa40a3881a8053))) (q (q (w 0x5ac41a4029813a 0xa4290882d02b2 0x102a014c0251042 0x56436d88350aaa) (w 0xa400187f50a6a 0x1e02015c0251042 0xa401588250bf6 0x1b1411f402b9036)) (q (w 0x1b545db81b90ab2 0x34dc3818afb0db6 0x148401486b1104a 0x276012882102b2) (w 0x44420084331825 0x1b541cd839d04c6 0x20840ac88350052 0x259440b40c1804a))))))))) (q (q (q (q (q (q (q (q (w 0x3042fc86011062 0xc3fa809d0a72 0x1fd41d480251042 0x206c01288210006) (w 0x3060158049105a 0x1f0402d89ed12bd 0x3c4044881681e3 0x156435086c50b2a)) (q (w 0x27436d86d5176e 0x124060881d04a6 0xc3fa802b105a 0xae01480251042) (w 0x274060c0490111 0xc3fa81210a06 0x7e440b87370d62 0x35741bd80f50472))) (q (q (w 0x156413581ab0ea2 0xde412f87390db6 0x208401486d50d42 0x1a2078c02b004a) (w 0x375c1ff809d0132 0x20741d78b0f0046 0x13dc6ae881701e2 0x1a84135837b06f2)) (q (w 0x1ce436d86d50ab2 0x1fd435880290056 0x9601288210006 0xa610c836506f1) (w 0x1842015c3a9162d 0x13e45064069854e 0x235c1bc837f19de 0x20d204cc2951062)))) (q (q (q (w 0x20840ac809d856e 0x207412f830f01e3 0x1fd207bc02506c2 0x3de1bc80f71492) (w 0x100c1a981f1033d 0xc2208ec02501e2 0xd4c1cc849d119e 0x4743fa80031042)) (q (w 0x8541118393093e 0x9404c801301ee 0xb7412f84048133 0x9400188210732) (w 0x88c07b4123904a 0x182c09187f5023a 0x6dc04e40998132 0x26440d86ab004a))) (q (q (w 0x1b0c04e40f79042 0x11c43fa409d804a 0x26c20b83b30396 0x14ac1cc8607013a) (w 0x4761138b22813b 0x27441282dd082d 0xd4a04ec399004a 0x206c303809d0efe)) (q (w 0x206c3c080f70132 0x941fd40998132 0x206a04ec099102e 0x205c04d83b11562) (w 0x26e04e881d0132 0x1fd404ec3b7040d 0x26440b83590136 0x96415802501e2))))) (q (q (q (q (w 0x98436683e103f5 0x19c417284c48133 0x156c2518db48137 0x31dc24240f19ba2) (w 0xf8c10c82290a02 0x2a94137831f1aae 0x3de30086b11286 0x1b9c0f985430e45)) (q (w 0x82a091ca230d86 0xd8c06a41418d72 0x17c34840d58d5e 0x52e2fb85f909c2) (w 0x100c1db89931071 0x7e62fc805e8307 0x214a0fdc03b1029 0x7f648f80810f06))) (q (q (w 0xf1405481df0321 0x1edc04182571bca 0x30c23a84430e1a 0x1445b8403004a) (w 0xc40a80431142 0x34f20c8c081121a 0x119c25d854f06d6 0x205420180c303ca)) (q (w 0x642061c0250006 0x78c141419183fa 0x9401d88150766 0x7ae0f5802483fb) (w 0x644465815703f5 0x4740fe4157804a 0x55c475891f121a 0x30a08ec08110a6)))) (q (q (q (w 0x232c00288b70efe 0x214c48f8607023a 0x10c450890d0102 0x474465803b102a) (w 0x2222021c6ab0102 0x2434040c04303fe 0x9401d881503c6 0x97c486403b9196)) (q (w 0x2452061c0431112 0x22dc29084430422 0x137c48681d700b2 0x222208ec0431112) (w 0x24340abc04302be 0x4740c8c8eb02bf 0xbb407c41d7804a 0x9ec1b283670c82))) (q (q (w 0x341c1bf83790b92 0x8ac678860719de 0x10c44481d7123e 0xb3410941d7827a) (w 0x30c0eb41e3850e 0x9201dc1fb0076 0xebc1df80c383ca 0x39c450803b10a6)) (q (w 0x214c20788cb0322 0xab20c8c8a10076 0x112415783291ba2 0x1b5425484d90872) (w 0x2b4c35086a506ca 0x11ac475852506f6 0x228401d88530046 0x6460c880431112)))))) (q (q (q (q (q (w 0x824486825f0a7d 0x940f283bf19f6 0xebc0c8853900de 0x222401d88531142) (w 0x243201dc1fb0086 0x22dc233855505ee 0x39c71381e7004a 0x10c444803b1286)) (q (w 0x2bfc0af88ca8323 0x4401e415f91d6 0x143c0e3804902ca 0x15343198d3d1232) (w 0xa8c00d855f0966 0x187c29c827d09b6 0x27120afc15f00de 0x30c0af41d78486))) (q (q (w 0x39c15383dc82bf 0xde44a18969042a 0x14e430f836108d6 0x222401281e500de) (w 0x232a0fec03b0086 0x7f447583990322 0x6460af802503ca 0xa9c5c4806f0699)) (q (w 0x55c12f851d11d6 0x11ac0f2890d00b2 0xe644658191123e 0x250c073836102be) (w 0x9402188890076 0x55c08e88ea80b3 0x940f280811196 0x2cbc48f8b15121a)))) (q (q (q (w 0x222402c88530076 0x317455a403b8086 0x10e10c8267137a 0x1d9a01dc03b03f5) (w 0x1cc01d40598912 0x20626d833e80e7 0x273c08ec2b70075 0x41401241578bf2)) (q (w 0x64647f820682bf 0xda41ed82e11011 0x20fc001884883cb 0x5cc3168c8883f7) (w 0x15bc3d5873d0b2a 0x93429141fd86d2 0x82e2358c228413 0x11ea098c13110e1))) (q (q (w 0x2c5442442118732 0xb6c54b4213912e 0xe2a10cc2110692 0x363c43a42398a9e) (w 0x21d412f88c084a7 0x9ee20d88c284c3 0x22ea05ec0bd1181 0x6cc012427d83aa)) (q (w 0x2f5420f80888367 0x6400780170af6 0x234c2958b72801f 0xa1e68683788507) (w 0xab62fc8601109d 0xabe46381b71211 0xdba0ecc1d90049 0x7a401242cd910e))))) (q (q (q (q (w 0xb860d982aa83d3 0x80c152811500a5 0x14e2248a950c0a 0x18e208ac55d05e1) (w 0x56428a420385a2 0x1352152c03b0806 0x14dc05442d1810a 0x49c3dd42f1878a)) (q (w 0x1de1cb807685ef 0x942d6814d104d 0x1abc2378811061f 0x244429083990076) (w 0x363401981ff1b2a 0x239c463839905ba 0x180430582a5052a 0xe6418741ff8c0e))) (q (q (w 0x153c012430f8a42 0x7fa1a6c575067f 0x289401243678d56 0xb4621b82d086df) (w 0x10541bc86a70c25 0x14cc0008569120a 0x157c21a85750a3a 0x1b0c1cc84db05ba)) (q (w 0x4921b9c87f004a 0x4401283730a9e 0x49647084db0732 0x243458457031d) (w 0xe6412f8353093e 0x18040ff8367024a 0x4962fb803b0c16 0x24ec5db85590999)))) (q (q (q (w 0xdce4ab89451392 0x15d427e82110049 0xb743278bb3067e 0x8461cc84db0022) (w 0x864479866f0779 0x15d421a8001038e 0xe6426d82dd052a 0x9411c835311fe)) (q (w 0xe640088211061a 0xd9c092887909b6 0x7fc300860b0bee 0x228c1b18372824b) (w 0x21d446082610aa6 0x24ec2668944838f 0x846451836312ae 0x943618559144a))) (q (q (w 0xb445d881470a82 0x984290849f004a 0x94c43a88c11186 0x15da10cc6c3038e) (w 0x10ec44a8bb10aba 0xa2c17c847d086e 0x71c10c84510a66 0xa5426d82530d86)) (q (w 0x49445d86ab038f 0x180430582a50bee 0x18e2092c1ff0076 0xe6401940a7814e) (w 0x76e1d981da8067 0x1c7a0d3c1a70049 0xcc48841ff8732 0x1ad472088e7029a))))))) (q (q (q (q (q (q (w 0x536484804d0a5e 0x86648489470e0d 0x86417f82991b39 0x1ad429787a9029a) (w 0x5364848125189e 0xcd44fe85d50dcd 0xcf440842198b2a 0x1ad410c814d0473)) (q (w 0x231c3618b15110a 0x8e20a6c03b07ee 0x231c484814d009a 0x2c54442803b07ee) (w 0x156432286d2829b 0x86601d86c31212 0x532145cbb71211 0x536145821905be))) (q (q (w 0xab42c180af0551 0xa5415b805b04de 0xcbc66483e50dba 0x5341998a8d080e) (w 0xec37e8306815f 0x86626b803a829b 0x19042e08a450ab5 0xa2e68386d70daa)) (q (w 0xa66110822b0981 0x2040a5834f114d 0x17e40fc857908e6 0x156c25285c70c0a) (w 0x1b1c01d82990db6 0x1f6c145869d0d86 0x2a740b4800306f2 0x52e2358d0719fe)))) (q (q (q (w 0x15e434784c717a9 0x2d402f819515f2 0x341c67f86dd08e6 0x1b54115863b06c2) (w 0x5042ec40b58d42 0x2d401d833703e6 0x2b3c26085410a86 0x2a74115823506ee)) (q (w 0x28341b28d0719fe 0x2f9a05ac6a10daa 0x2c4140814f00a6 0x1ae4164840d0bf2) (w 0xc567862f0f86 0xcdc1bf80ef153a 0x1b941f5843108d6 0x3bc36a833703e6))) (q (q (w 0x15ea029c46b06fe 0x15e434784c715f2 0xec069847300be 0x156c2a0854300a6) (w 0x1b5431d8641016a 0x1a941b28361141a 0x33fc001813d0d42 0x52c01240539a0e)) (q (w 0x177c5f7405380a6 0x1b941f58e090a86 0xcdc0a286e715d2 0x11cc32b803b0d86) (w 0xa9c30f80690d1a 0x8d411582310a52 0x14c3ce84db0442 0x170431e86410c76))))) (q (q (q (q (w 0x7ec23585c3153a 0x742058c22b0806 0x1a841bd80e9159e 0xc4c32f40b58daa) (w 0x1b54361811c81d3 0x20401d40b5816a 0x150c20686e50656 0x144c0a485f901d2)) (q (w 0xa0450687c304d6 0x2a74567837f06f2 0x2d4058863d0c82 0x11ac02985310f3a) (w 0x11cc01d40538006 0x12ec1b5857a8103 0x4f401280c50a9e 0x11cc01d8aa110fe))) (q (q (w 0x48a058c87f000e 0xf8435780370b7a 0x2d645686cd0dae 0x73c0e68697080d) (w 0x22b41f08409066e 0x28c400040c5816a 0x155405a813d018a 0x22b41f086cd0dae)) (q (w 0x3a616b8638818b 0x1b5c2aa82f50049 0x22b420681cb0d86 0x2382091c40707c2) (w 0x29ac2cd80490112 0x1c5c424802309b2 0x12a425686f90a8a 0x47c091863f0dae)))) (q (q (q (w 0x48e2c686c30daa 0x49c4dd80e50049 0x186c1e189290fa6 0xcac1998849075e) (w 0x39433580b481cb 0x1b0c36b85550246 0xfdc05840b5823e 0x141f388ad063e)) (q (w 0x10e205ac0b5112e 0xebc28188630182 0x16340de88970046 0x2d436e81251092) (w 0x2c406240b5823e 0x1ae42ec84088163 0x30619b8c771c42 0x10aa04dc1cd0135))) (q (q (w 0x48e01280e586be 0x392092c50b0169 0x49424f824f054e 0x4f41f088ad004a) (w 0x2d42c680c11092 0x39605a81cf0812 0x2d42c6809b0811 0x26c17285d88137)) (q (w 0x48a04dc0b50b1a 0x93c24f80c5027a 0x2124072809b054e 0xcdc05a858d0182) (w 0x14c05889db0137 0xde04d8909006e 0x14c04dc0070102 0xdc08e40539212)))))) (q (q (q (q (q (w 0x2d628480248163 0x1c3401240c190fe 0x3040f388ad018b 0x9423a88e08183) (w 0x1a146eb8263152a 0x30444b83af0046 0x98c38e88e08183 0x18c12682b10096)) (q (w 0xebc01184250fa6 0x2412072c2a70b5e 0x98c4708a950382 0x118c158804b0bce) (w 0xa9c3e98063049a 0x21fc0f388ac8097 0x12c01285090886 0xec06080e5112e))) (q (q (w 0x3114020404b806e 0x18c126808309ea 0x9422187d311a2 0xed443f81e7115a) (w 0xa9c07288970096 0x2c42fc85af0182 0x12e48480531016 0x30601b822b01a5)) (q (w 0x304069c473000d 0x212448480370076 0x316c0c340c18096 0x4141d487ed03c2) (w 0x394545887e81cb 0x22b400286c9112e 0xdfc4d8837881cb 0x34c3e9822b003a)))) (q (q (q (w 0x304072870d0886 0x14c40580370076 0x9402588491212 0x11cc4da80068097) (w 0x12c48480370076 0x1e01b803b1192 0x225c0258e271211 0xdc01d80d3000e)) (q (w 0x1e025890901b6 0xea025c4730179 0x100c025405380be 0x1c5a025c0370076) (w 0x26c25d85110666 0x234c0588601027a 0x11cc57c86f309de 0x9401b803b0096))) (q (q (w 0x1f2c0b5815480bf 0x100c02f83c10736 0xdd401b803b0096 0x12e05888490136) (w 0x12c44b80f70161 0x234a025c09b1092 0x1bcc48c84ef068a 0x186c2398af9010e)) (q (w 0x1c01b803b0096 0xde0848024800f 0x3492025c2930605 0x31c617405f898e) (w 0xfcc3734087874a 0x26e36686af0586 0x145a058c003000d 0xea05ec1350a1e))))) (q (q (q (q (w 0x25fc01d40c189de 0x34e18b8bac818f 0x230206dc0051079 0x56400340e5800e) (w 0x4160db800681ef 0x14f2084c3ad0741 0x4c0084123854e 0x4961ac84768023)) (q (w 0x78a09ac4390bd9 0x14e413b4141848e 0x5263608264828b 0x1112045c6b30115) (w 0x6bc0d6414b8732 0x4be207812e829f 0x2920aac6af0dc9 0x1af405940a58a4a))) (q (q (w 0x5660fa82c68167 0xea01fc35b007d 0x199401d41698dfa 0x61e336803a82d7) (w 0xea0cac4550075 0x1bdc01d41ad8a0a 0x6f6378803a836f 0x11a01dc6f30075)) (q (w 0x5ec01240478dba 0x62e0c5802482f7 0x920bac1750049 0x64c012417782ee) (w 0x5f60be80248327 0x92042c0850049 0x3f401241018202 0x40e081802481fb)))) (q (q (q (w 0x92041c0830049 0x12ec012407d80fa 0x6860d080248383 0x920d2c1a50049) (w 0x67401241a38346 0x3461b180d0804b 0x136c04080530d11 0x182c45d8601038e)) (q (w 0x91c0628822833b 0x2514451825f04b2 0x7363558875042a 0x14a0e7c1870151) (w 0x6f20e8c6570962 0xc440e241e1830e 0x79e48c8a2e83c7 0x7ce10c85871185))) (q (q (w 0x246430f805f0bb5 0x1b402f847e83eb 0x136c054891903ea 0x7a41a6405f8c3e) (w 0x7d60e08bb080db 0x208a0fcc1d90151 0x208a11ac10301fa 0x2c0a01bc0370202)) (q (w 0x20c10480a903d2 0xba4221882300ce 0x4061e9817702f6 0x632104c07d0195) (w 0x63624288d505de 0x196032810302d9 0xde407a83650df5 0x5ec28c424d86fe)))))))) (q (q (q (q (q (q (w 0x69611a81a484cb 0x119213bc17b1045 0x230a140c4490a4e 0x147429085730432) (w 0x181c1158c7e8517 0xe4c66e81a68533 0xdfc07381cd04be 0x11640cb80130186)) (q (w 0x5dc0d241cd8476 0xf1413582110886 0x29e40a3819f0ab2 0x35741c9842119ba) (w 0x1ce40e682150446 0x65c11d84590a56 0x69607280130186 0x19043c484c90b2d))) (q (q (w 0x8ec14c852b084e 0x694463860701ca 0x68c17983d4834b 0x2edc2ac821102ee) (w 0x22ec1e2852b028e 0x94c0e3825f033e 0x1b0c1ba801301ca 0x7360d280810186)) (q (w 0x33bc36b84f91321 0x231c303822b06fe 0x204361813d039a 0x14bc07241a5834a) (w 0x300416241cd9002 0x8a4353893f09fe 0x2a740798a4915e6 0x2924111849e8423)))) (q (q (q (w 0xa64463880101ca 0x672114c1a50c76 0xc9c0e9419d8bee 0x22343a48a71197e) (w 0xa45588c690422 0x200407280f3033a 0x16f411483750782 0x67614a81a5039a)) (q (w 0x7361158a4901c9 0x694400819d118e 0x69614b8314833b 0x1a4c2ba81d90789) (w 0x7640f482f083a7 0xdc03e81a68423 0xa6603e81a28453 0x1ba2152c053013d))) (q (q (w 0xaa636683cd17be 0x126c05182db0301 0x5c0bf89668303 0x367466183d8802f) (w 0x14c0b481bc82ff 0xade2bd8bb08563 0xa8a161c081036d 0x14e403783bf007a)) (q (w 0xa8e0af8382807b 0x213c42580b31085 0x1e742958804858b 0xb4610c81b68593) (w 0x2be44e80af118d 0x47a16bc1ad11fd 0x67441f42db8162 0xeb4084819085bb))))) (q (q (q (q (w 0x20c08181a68213 0xd740b484188323 0x12bc4c7830885bf 0x114a03dc07b0972) (w 0x282172c06105a2 0x230a050c195014e 0x14c0de40a78162 0xbc6002889c85df)) (q (w 0x4b2179c2190075 0x482096c535035a 0x1e343ca8a350e76 0xae60f882b88243) (w 0x21d217ac3990675 0x5dc1e942f981ee 0x21c409987fa85ff 0xc441658bb28267))) (q (q (w 0x16ac05c8c02860f 0xa8414084a10576 0x21c4097883900ae 0x46444285b50632) (w 0x124c2ee85e31432 0x5542b6856b17ae 0x1b0c35785ff0892 0x1f405440b990f2)) (q (w 0x486090844a8233 0xe0c097c15f02b9 0x10403d843e8503 0x5ec3dd825700ba) (w 0x7bc01281a71612 0xbfc1e280a900fa 0x22cc1aa812f0886 0x96201815d05e2)))) (q (q (q (w 0xa041228e7d0f75 0x57401283a90ae2 0x1c8412e40258806 0x2f2403282f68083) (w 0x3406185390752 0x94201884f015e 0xea4020838280bb 0x213c01280af00ba)) (q (w 0x1c42020c403025e 0x350c0128333027a 0xea46be884f0082 0x100c0978025015e) (w 0x3143dd4041909e 0x22cc1c182510482 0xa54097802503ca 0x962018041076a))) (q (q (w 0x1eea02ec3b50739 0x49c1c182510482 0xed4012889d00ba 0x574201812f0082) (w 0x1d7405440258806 0x1ac463404187fe 0xb5c463405d804a 0x1ad45b8406b804a)) (q (w 0x16c47f8a9080f7 0x136c29980330126 0x941cc88c68127 0x5dc054405d80ba) (w 0xa5c03b40af87a6 0x4be04187ba80ef 0x7fc20b8349015d 0x231c0f2c1eb02bb)))))) (q (q (q (q (q (w 0x944638399004a 0x195c02d805283ff 0x5a4128c1bd0483 0xa060f5841684bb) (w 0x1e7429480931221 0x9bc1028cbc8127 0x85c112817f0226 0x144c08b833518a2)) (q (w 0x330c61983690b56 0x5c45b48908840b 0x231c02e83a5113a 0x12fc36c4171804a) (w 0x45c35485450a96 0x9bc0b886311402 0x1b243d48c4f02fe 0x30cc1d8884f06d2))) (q (q (w 0x1741d2889d0d6a 0xf1a08bc025118e 0x23c354838d0a96 0x99c137829b0e52) (w 0x330c619858106d2 0x9041688910811f 0x1ee1b48b9500f6 0x81408b8335011d)) (q (w 0x1ad41d8884f0d92 0x9446383a5113a 0x1ac20b408f80ba 0x288c12081eb036e) (w 0x22741d8884f0732 0x94463805d074a 0xe64047807a80d7 0xec442781ff1166)))) (q (q (q (w 0x231c02e83a5113a 0x1ac31f8645004a 0xe64035863b0126 0xec442783a5113a) (w 0x1ae01288c700ba 0x1ee1a983990501 0x1ae01288c700d6 0xcc488830f1211)) (q (w 0x213c3058d430d6a 0x1ac15683a5113a 0x94463805d0762 0x1760958d5a8067) (w 0x9446380330471 0x940048884804b 0x231c0f58909118e 0xce27086f48013))) (q (q (w 0x4ba035c38505e1 0x23e0d081a702f6 0x24e59081030f75 0xcfc0e0836b1bb9) (w 0x30c2218093011e 0x1f431d831a811f 0x6b405486d5078a 0x6f401d816b030e)) (q (w 0x15640e183788127 0x1b5c07a80ed0aae 0x8c27286a906f6 0x2c4408846b109e) (w 0xa72076c025110a 0x377403e83411612 0x6b406080a9078a 0xec0b5818700a6))))) (q (q (q (q (w 0x3b414a80c3037a 0xd8c364806b113a 0x100c157808f1166 0x2400380b11022) (w 0x15da003c025110a 0x2042035c0e3096e 0x23e00480b1011e 0x22cc04c8c6f000d)) (q (w 0x944428009011e 0x7741aa80a8800f 0x97c003400983de 0x1e4848025110a) (w 0x2d1a012c1eb00a9 0x6e451340558432 0x2660d68144811f 0x15d2071c343078a))) (q (q (w 0x2f1c0ce40ed835a 0x20fc45d80e50456 0x8ec0724117800e 0x45e040811708b2) (w 0xe0c09382451045 0x4be1d48bc90ae2 0x1a8c2748c4304e9 0xe0c10a871482e3)) (q (w 0x204128888d0752 0x59410c813a82f7 0x1cc5d8413b8ae6 0x20441f80d90142) (w 0x6a413a40a1870a 0x114c05085c1045a 0x20c03a813b0a6a 0x69c0d0807d010a)))) (q (q (w 0x5c427d85550da2 0x181c06183850d6a 0x14ac2138081107e 0x1d2050c63b1176) (w 0x155401581a700fa 0x230c1228a7d1046 0xea461a85710706 0x14ac0bd80a1111a)) (w 0x20fc06188bb084e 0xa182be 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,990894183341555753),(1,5704785945),(2,4362559543),(3,1867876),(4,102815142977580),(7,8634058123378512371752),(8,1153050712592744550),(9,15638241382),(11,8633995048241497014419),(12,128657491853475),(13,1153043564894748832),(15,468396903785209861),(16,1785062510947989906970636508667913),(17,100616656592982),(18,1581225),(20,3557105699),(21,6752323570481449033864),(22,574464631271698236443916009613),(24,32340942629207549694590980),(25,6494015110253986848908),(26,6752319071829623316532),(27,864790645130305600),(29,17181687934),(30,68916926084239134094000281),(31,633894216302315666135517044881),(32,9445732883615500714137),(33,3837170494450901999641),(34,13423403111),(35,1076488965479981159),(36,14362927207),(37,584362711161498060632718368812),(38,3800412115392084123673),(41,16040050790),(42,7969961822626344280190),(44,164384102629452),(45,60480052191273),(46,106115154305177),(47,77378816525725682053136487),(48,130857454583910),(50,7969898764533436194949),(52,1153051260469190700),(53,66498890009095434948272279),(54,1153043565096075409),(56,756688309946753156),(57,140752186228838),(58,900812294115631236),(59,7933005278036761051238),(60,50033685340180),(61,1581100),(62,9731940396),(63,1004359347591594057),(64,2105470),(65,9463439404),(66,13758472236),(67,140750441865397),(68,110514207531161),(69,490951190168395849),(70,5704884269),(71,235234299130376132534986792981),(72,824258248953348140),(73,1153023767644946476),(74,56628808704041),(75,130857454321766),(76,9445638284932575076478),(77,4685941401522220113956),(78,106114684625049),(79,1071965574308085862),(80,33234594565451872694319243957289615404),(82,55617339782617703566205001),(83,117660629778457),(84,11678236816),(85,3837107435809244585992),(87,12550783120),(88,532505),(89,311992325771710000764004507721),(90,99517144965164),(91,3837319124235667644433),(92,272257964813297280542673118237161515548697),(93,8560194582591139094669),(94,118761685704863),(96,14967070846),(97,1319065),(98,1532051),(99,15972941919),(100,1153052362330144913),(104,279255616047128600),(105,4095375366388906606596),(106,69825766842421),(107,1071984269025935462),(109,837761894030172200),(111,32946955232154640814743570),(113,9445638286581439643692),(114,1572948),(116,1071986469458370604),(118,9445723872017259946110),(120,2393586807954728411386724387201094),(123,1040449),(124,3099206139966084235268),(125,837715713736417321),(126,10268876947),(127,905316444572622988),(128,7416455911575374004268),(129,10268876933),(130,15301861441),(131,7379521881134630494280),(132,106115154362521),(133,7084364957756342927404),(134,810733155279609988),(135,1153042465383063712),(138,9445723878068265287881),(139,68915856024447025920081973),(140,95668115972140),(141,837757501822165033),(142,1032294),(143,83571407069208),(144,2393537280680938633873722039222276),(145,1153047412648255532),(146,129755862540457),(148,972895730300821651),(150,968382782207369342),(151,58035191665068833208008748),(152,864791196093284397),(153,3691844252222281754401416835285044),(154,900820541056557159),(155,120959769518233),(156,7896048737294595850343),(159,122609976484000),(160,1031424931727171628),(161,247727119315181573),(162,1153043563887837337),(163,50583441154101),(164,391848905400533023),(165,8560275649033497944166),(166,106114214731902),(167,396364599655669791),(169,571991241496371244),(170,69827176546398),(171,7047258157),(172,10994736874783047458850),(173,70124191552762045392953493),(174,140750441898144),(175,12147957909),(176,269902968419188923580549472274),(177,32040260867456313921413138),(180,17248559230),(181,16040943742),(184,31435797948646749895163945),(186,10671579283),(187,12550660251),(188,824258248953724972),(190,14698373275),(192,986391133604274221),(193,869296443176157224),(194,7084238822330750910504),(195,16040452222),(196,3911137635074820374558),(197,10805797005),(198,14622806164038132594604325276481617924),(199,12953436321),(200,990879889220476972),(201,14832328845),(202,131407411134566),(203,121501739647029),(204,12953510057),(205,118210990227558),(207,6493974536619681030188),(208,120957017735316),(209,120957017735308),(210,1153052362329890918),(211,120957017686156),(212,4501537032622934777875),(213,1787984580960362514),(214,14966579326),(216,869294795721605272),(217,1425569),(218,14027366532),(219,140753462083710),(223,2048768509300675169246986050641941),(224,1810637),(226,9445804952206936621100),(227,4706086065340787038598845354737705),(230,864746657349443609),(231,131402243899518),(232,1076429586952806473),(233,77379960363496232195850284),(234,109961363914817),(235,70126146939164004134969480),(236,1319071),(237,140750441848985),(239,102816082649132),(240,17181302910),(241,9445804951657180807212),(242,17181450427),(243,9445804936813304160414),(244,1319057),(245,1581217),(246,106114550341785),(248,12953329817),(249,67404698560750064560054336),(250,1053963823470870592),(252,11678261392),(253,105564390883353),(254,172883715374355161223259846559228691202066),(256,1004350551364132889),(257,1071986469458272300),(259,106115221553305),(260,7674638256168252801068),(261,12215287927),(262,783718705347731559),(263,454910294695854096),(264,8707908152264472969260),(265,819747496795742253),(268,14967038078),(276,544751652403359848949153792044),(282,864780199165861952),(285,77378336694158048713244725),(286,55531243479117),(287,4649056940368151019550),(288,131400095686697),(290,99516876611628),(291,125905155678252),(292,46732801359917),(293,99517145063468),(294,32039855016568694174416914),(295,125905424130092),(296,140745944522793),(297,121508921245760),(299,99516876365868),(300,125905155432492),(301,2109620689267213691231374051262468),(302,106111328247849),(303,5704687661),(304,105565196386349),(306,129205166825516),(309,26576117836),(312,819747498070695971),(313,262471096869361559476845690884),(314,2109620692289638961264785891672068),(315,7084391986505630908480),(317,117660630319190),(318,109964048924744),(319,977396031058018480),(320,17181450416),(321,1053962173263970393),(322,100616656707686),(323,6715371477258046160941),(324,96218475946086),(325,633891798118463874873013477440),(326,100617059360870),(327,572003885880107053),(328,783718705347706983),(329,100067035111527),(331,15638012006),(332,990879889287684140),(334,1049464070926041191),(335,531454995149791251),(337,101167217803417),(338,891805646093008998),(339,11879653420),(340,21103887910941168751548009974436388868),(341,9445732885817208340632),(344,12953043046),(347,1053962173263904920),(348,999917878492274841),(351,15637749862),(352,311992929939422356704791478296),(353,15973728382),(354,37887338810752079082853087881561022504),(356,109961364054101),(357,15906480172),(358,7084373982002524897382),(359,8707705475438841454636),(360,140753462026366),(361,842269348928454819),(362,30529029783437687298244624),(364,572004985391734809),(365,10201587777),(366,864783494277496885),(367,869295893890867326),(368,9445732885817208455320),(370,9445804950007376232550),(371,55617339886201041664155656),(372,97318121750572),(374,3911092591379750338564),(375,17180901478),(377,17181630590),(378,12953510041),(380,105565196902452),(381,71335183583371458252169318),(382,130304007315500),(383,1532063),(384,1062946280492531756),(385,8707655929794820931628),(386,1062946280492335148),(387,1067472970534256684),(388,1062946280089681964),(390,1153051262348501168),(392,15906725932),(398,7084346957107299483693),(400,131403519107230),(401,106114751733804),(403,455617246650586417088082116625),(404,5963320608758734235036160794886178),(406,1067481769849749549),(407,35737819275309),(413,140750441865369),(415,1810651),(417,11879702572),(418,1153049063325278384),(421,11879456812),(424,100616656593043),(425,12953460780),(426,12550791212),(437,15772114988),(439,1794235),(451,810731501515186228),(452,250093812281182046009059090436),(455,34088551759894),(457,1044961020786016300),(460,2105537),(463,106115086327859),(479,7416419872882147139732),(482,11879563308),(484,7950996749916597936591788721905699),(487,7248511035),(502,4501537032622934810643),(503,65893984305373307787018284),(506,572022027821768727),(509,106115154387046),(511,11678261401),(514,140750441676844),(520,55314591999032214910992485),(521,3320756242577218707488),(525,117657945423937),(526,108312768168068),(529,128654337433645),(530,100616656674969),(534,729666712316706881),(542,66497819971824075770593324),(544,112163609419908),(545,12550692908),(550,179227241021511),(551,179227241136199),(553,14362935495),(555,16040452198),(558,70125113921492577663877265),(560,98530701312902803938115592),(561,70124486732194070666453036),(564,1058471818325942316),(565,974901),(576,1071982617677865062),(580,222658218901580),(582,112710814679172),(586,29140078370836),(587,120407396073604),(588,129203489095812),(591,15906676780),(597,4501537034272000925731),(602,35738087776296),(609,1784988232429828100859857903714308),(610,217706389553168),(611,1712333),(613,6044460151296494579917000215379994),(615,105563317854232),(617,184723389906960),(620,100616656592998),(621,1712329),(622,14027399313),(624,1712273),(625,837757501822681129),(629,56631493304364),(643,3911128625124571627524),(646,6530611312989726621721),(649,217710416576588),(652,129205166882860),(655,125907236102188),(657,6899870506421901688876),(662,8412580081103282741285),(665,14564384969),(666,14564384921),(668,14564270233),(669,842273746907742311),(675,1031434277172854828),(680,9445804952204318916652),(681,129205166456876),(685,477432693832450124),(687,1153042465383121056),(688,1153043565163249872),(690,842266049990410284),(691,8707894634869057962028),(697,1153043565163249824),(698,1153043565163184288),(701,1053962173263577153),(703,69825297080375),(704,224853215133712),(706,1053962173263577112),(708,69826370822199),(709,224307486343244),(711,100065759207478),(712,105565331324982),(714,216061149134924),(715,30528513234075623891288068),(716,6752323575426029756460),(717,463922444504809545),(722,220459195646028),(724,213862125879372),(725,3911115109377417396240),(744,4021867644610805334060),(754,3247018808627530489881),(758,109962437927015),(761,288255667133988880),(765,486445391383535689),(769,122060220735590),(775,67076987985997),(776,1153051260469248169),(793,633895425966095133300089233584),(795,102266795630643),(817,129208186880102),(819,5192871329514251331994331001659550),(820,129207046316134),(827,3726688208735562776580),(844,3320756242576816054302),(845,9999671349),(863,257522056869060610790890029060),(885,3726656682439398301769),(890,62870636635070971071570060),(893,3911115109376611991556),(895,224307687669805),(896,302093036734698111710867800108),(897,463922444504834121),(899,26575806509),(900,216056316706820),(904,3837215527698396643352),(905,36876259271292665987350532),(906,486444290798067748),(908,12483002452),(910,463924643527991334),(913,4095668131704727093292),(914,549471593689333786),(918,1360506087669567373629948946908575261727539204),(924,5704687635),(929,32644834507276465109377092),(931,819744746271850540),(939,486447590608248900),(961,6778363945),(964,396363501016621075),(967,3252551),(974,13422501913),(976,8523710556),(977,4501537032622733172755),(986,756693807639068712),(999,810737003167514676),(1016,108863933456486),(1017,38551344259603541972541437687999569988),(1041,864780198695960640),(1049,468396903785332753),(1056,819744202422255670),(1073,101167352062054),(1078,71937211045518453808709654),(1083,423386199433338905),(1098,756693258285949060),(1103,129208187142246),(1129,128657491853396),(1133,14698373267),(1164,11879653534),(1175,900820541996081253),(1181,884795),(1183,224852409729028),(1185,3691421716),(1186,3959857188),(1187,218255339962372),(1188,106114751733918),(1191,486445391383207977),(1195,3959857172),(1196,55528894382121),(1205,572024229194113079),(1206,29140413947945),(1207,1810540),(1208,1941725),(1214,117661167190105),(1225,833265447134036008),(1226,77379960363496781145694330),(1229,837758600931737658),(1230,531478637602889778),(1233,833258850064269364),(1235,97318120980524),(1239,47834460618772),(1247,50583374045204),(1251,8412580045369423429668),(1252,753723),(1255,8523653165),(1272,7969822190145161560087),(1276,3136275284443231682585),(1277,1810559),(1279,55528894341161),(1283,46733204037657),(1286,753715),(1287,69822948237334),(1294,48384216309765),(1297,1040492),(1300,59380540940324),(1302,46732801245189),(1306,216057726263300),(1316,46732801245209),(1324,328785314464317460),(1329,574469467897426504574728593493),(1336,3136275277845557878804),(1337,118209849516185),(1339,31435797948646748888268820),(1340,50033685340228),(1342,414379550068875332),(1345,51682885673030),(1348,36876591371251481760382997),(1358,3556974611),(1359,396363501016621081),(1362,3691421732),(1368,46732935602201),(1392,1153043563283464256),(1396,1040476),(1397,2251609940123301666887350513639463),(1400,486439343197167684),(1401,46732801359897),(1405,4353827965997123420182),(1406,50583441154116),(1414,46732801286149),(1415,101167352111273),(1416,1153027619761160345),(1418,30240126902313),(1425,454910296507916324),(1439,3984965149811403989012),(1441,463904850171043881),(1445,486444290798067732),(1447,117657945448533),(1457,38387305910397901178519568),(1461,486445941139071012),(1465,1053962173263970376),(1468,57181383196717),(1470,102266796204086),(1482,69822948237350),(1491,35738289020969),(1496,1053962173263904832),(1497,1053962173263806516),(1499,745557),(1504,463926291654434857),(1507,463926292661215268),(1508,100617461899414),(1514,1053962173263708200),(1515,33249297426088779860983830),(1517,2474746156930573076588095393259541),(1526,38387748600715076633305108),(1528,35738087710761),(1529,4353854988144777797702),(1545,51682885672982),(1550,486445941138989091),(1561,531457195313979417),(1562,118209782390937),(1569,3837377684775725506565),(1578,455616642335322652947054788693),(1590,3984965149812410720297),(1599,486445941139087396),(1606,4686022466316049661978),(1623,3800421139085892444185),(1631,3136275277845490769940),(1633,531457195314110505),(1636,876589),(1639,454910296507981849),(1642,905319193217540233),(1646,13423386765),(1655,468429891147571236),(1667,876645),(1707,463901001746030614),(1716,1941631),(1727,31435797948646747076239365),(1730,38387195193896963911598121),(1740,14462634679850527547410),(1745,1053962173935091798),(1751,572013781484757033),(1753,56631627194404),(1768,4353850486194484994118),(1776,842274297670336615),(1805,60755754297986471634763909),(1811,55529028624429),(1818,1270061829732941851),(1838,33551602663468979917799451),(1842,968374536876777616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2479550 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x25c40d682410389 0x4bc2af801b111a 0x204050853909b6 0x45c43a815f01ca) (w 0x28641f80c3000e 0x2ec40b5894f0349 0x157c19f81c112e2 0x2c8c45d853909b6)) (q (w 0x1c32180c30102 0x20fc050852d01ca 0xd5408c81a68143 0xd5405740d985fe) (w 0x466514811c822f 0x47408b829d0191 0xa6c23040c98102 0x83c16a84d30292))) (q (q (w 0x1e9438883310672 0x29e435285950f1a 0x181c213852b0b96 0x4ee00288a6825f) (w 0x1c12080c9025e 0x13841a586928193 0x20408e8117053a 0xb040678c12825f)) (q (w 0x7c22f86bf089e 0xcc419c827909a6 0x1e343ac87a50e22 0x29e42e585b30b2a) (w 0x109c2958bc714ee 0x190431e8607027a 0x229c3648092803f 0x1904064812f003e)))) (q (q (q (w 0x1c08c863b0c7a 0x94200fc081027a 0x17ec08e40938102 0x24e00380931122) (w 0x9cc36881a90b2d 0x1ad4320863d0a56 0x5bc26540c98276 0x6843b3837117e2)) (q (w 0x2edc2aa84890df6 0x222c5be852b15fa 0x170409780c91122 0x18ec31e86410b8a) (w 0x86c1c183a90126 0x57c00f8215045a 0x7e00380c30d5a 0x61c66a82090151))) (q (q (w 0x25c40d683c5038a 0x14e426d855f0036 0x2840618081003e 0x16a43a78236803f) (w 0x1d5c01385b3037e 0x18145a585cf0b8e 0x6aa013c52b084e 0x24e41c8cef0f12)) (q (w 0x20ec61a82c505dd 0x144c049812f01b6 0x204013863b0c7a 0x109c295823d14f2) (w 0x28400388430c0a 0x5ac0e24093803e 0x3040e08971001e 0x136c00d855f035a))))) (q (q (q (q (w 0x24c007c5390102 0x39405080c3003e 0x89c1998710803f 0x3262138b788127) (w 0x14e426d896f0abd 0x30c04080c91086 0x7c0ab80930c86 0x394003813d0142)) (q (w 0x24e1148116803f 0x33e00080a18886 0x7c40081cd000d 0x7140d681b68233) (w 0x29f421388bb09b6 0xadc0b582d11186 0x155419f81c112e2 0x4be400852f0102))) (q (q (w 0x7640f481e10151 0x394040812f019e 0x7c003811910ea 0x78c0d682c2819f) (w 0x29f421381d509b6 0x5ac168841b169e 0x155419f81c10af6 0xbc21641198102)) (q (w 0xa6406581a701c2 0x45c1e2807d09c2 0xbe000844305fe 0x10341ef8339041d) (w 0xc2c1aa87ff0812 0x72c0ec81e90152 0x3940018119005e 0x1e0c00f8007019e)))) (q (q (q (w 0x7ec3fb402f800e 0x7e00f802f0197 0x262017c539021d 0x61c0db40998146) (w 0x25a067c1450147 0x264c1df40e1852e 0x43e14a80c302be 0x29e4013855915e1)) (q (w 0x33bc06f8027884e 0x1814213878914f2 0x37e061823b0516 0x30403681f90ae9) (w 0xc4416581871762 0x136c03486910233 0x200466788bb0c3e 0xa5443a825301be))) (q (q (w 0xe0a06fc9a701ca 0x13fa097c15f1326 0x38d40b9813b81d6 0x1ad41b48c330796) (w 0x42c0bc41458a5e 0x228c3648145111a 0x1d0415e807d022e 0x19042d283010612)) (q (w 0x9c53c863b0c7a 0x4bc400852f084e 0x4be07282950496 0x1a434889710231) (w 0x4bc45d861f09b6 0x7c00389a701be 0x466029855081bf 0xa9206fc08101bd)))))) (q (q (q (q (q (w 0x1ad40c2412f850a 0x98c14f41458d66 0x156415f86770fe6 0x2d2c53c85fb0b8e) (w 0x8c411989a30e86 0x109c2958715042a 0x190c14a81450c0a 0x8ec43a4145800e)) (q (w 0x51445d810f821e 0x2234072801f01be 0x744142809e828b 0x22ec22986050166) (w 0x27e2908503000e 0x27c22c810f01c9 0x7c04081450046 0x2640f3410f81ca))) (q (q (w 0xe220a2c4db00a6 0x2d2c3a185c70466 0x14bc3218a790e2a 0x18ca0a4c4270c0a) (w 0x15840ec833f1232 0x14cc30f84db0036 0x5ac344401b8432 0xcfc0e089711762)) (q (w 0x7a40e781e682af 0x8040ab82ab03b2 0x6c461861f09b6 0x223407281491176) (w 0x7c06f810f1002 0xaaa00dc081000e 0xcb20b2c1d9035a 0x5ac0c3805300be)))) (q (q (q (w 0x59448c81e70c22 0x27c30f84db02ae 0x43c06f801f1186 0x39200dc0e50036) (w 0x55c2b0405f8292 0x22ec30f84db0a66 0x1c00d821900be 0x43c40080df003e)) (q (w 0x137437a401b8102 0xd5417480a900fa 0x9aa02fc0c305fe 0x1b6c36a81ab0ab2) (w 0x2a9204fc73918fe 0x43e44c80df82c2 0x148405980df1121 0x19040348119021e))) (q (q (w 0x341c5db809f0c76 0x1f401940698e72 0x21ca019c2a70186 0x1a44388005022e) (w 0x2dca019c0b50066 0xc44165802f00e6 0x17e4302811912e2 0x3a019c0c30066)) (q (w 0x6b401d400f8186 0x46405981068077 0x8c290809f0c76 0x17e449782a48047) (w 0xd400784530046 0x3940198295016a 0x341c5db8162801f 0x9a011caa50e72))))) (q (q (q (q (w 0x3fc18481d50c76 0x1ffc08b81e900fa 0x92c14a84b5054e 0x1ff411e80230ff6) (w 0x106c07285210006 0x93411086fa8047 0x156439c8a1d1a0e 0xc3fd81470aae)) (q (w 0x1a4432b84108067 0x75430f84db0736 0xe9c2cc80910166 0x1acc29082a70066) (w 0x394007841b0046 0x204179400f8102 0x7c00d800f0047 0x124029400f800e))) (q (q (w 0x136c04c808903ce 0x1a612f81308067 0x1132039c6050191 0x1e3c10a8a831b66) (w 0x341c38383830582 0x57c11e832f176e 0xc47188910a42 0x1a41da803300e6)) (q (w 0x41c09740338102 0xf4017406988a6 0x2c3c1ff808100d2 0x1c01983af00e6) (w 0x512019c01b003e 0x8c019403d8102 0x562011c00f01ca 0x2b46d982eb043e)))) (q (q (q (w 0x2a0c34c820f089a 0x1e3c160814f0ece 0x341c5db84130912 0x1ff411e832f0e0e) (w 0xce00180730c86 0xfc2aa81650151 0x218c2fc804918aa 0xcc1d38b0f0102)) (q (w 0x190c3fd841b169e 0x7c12f807303aa 0x1c072800f0006 0x158200fc01b0046) (w 0x190c04084db12de 0x75400f82190a66 0x1c007802300e6 0x1ffa007c01b01ca))) (q (q (w 0x5a40f2401b896a 0x7ac0b48404803f 0x1012019c00f0047 0x974007403f83d6) (w 0x76c713883880d3 0x5a400380690fee 0x21c2034c033001e 0x27fc003407383b6)) (q (w 0x24458880728123 0x3c0f8806902d2 0x2c4441d40738066 0x3c0b481f100e6) (w 0x27fc3fb407380d2 0x24404387fa8123 0x5a400380730ffa 0x1a60198069001e))))))) (q (q (q (q (q (q (w 0xbba039c1690501 0x3c3218169129e 0xac2048c033000e 0x21dc424409f8bf2) (w 0x2b62b482191096 0x155400f83cf1079 0x63c20b867f0aea 0x5a405681b7030e)) (q (w 0x7e0038643001e 0x20e4118809f18fd 0x24400f883b010e 0x5a400380330c86) (w 0x1ca00fc069001e 0x3e00f800f06b2 0x7e14c810d034d 0x9bc5e081a90241))) (q (q (w 0x2406c40338b5e 0x1a60ca80e88013 0x1ce184807d022d 0x4c2043c1110599) (w 0x1740544035806a 0x1761d681ed05be 0xf52048c3490831 0x273c003409f8316)) (q (w 0xe1403b40ad801e 0x115c144886c80ef 0x335429084e51046 0x230c088812b024e) (w 0x1945398bc902da 0x19629c815f0186 0x2ce4468c351185 0x9da064c325008d)))) (q (q (q (w 0x3660d381a10106 0xf2206fc7471081 0x26fc03c86fb0b2a 0x162408981fc80f3) (w 0xb646198a0f0afe 0x3fe056807a81d3 0x41e125810b0705 0x362074c6af01d1)) (q (w 0xc0401b81df0366 0x40445d4037859e 0x228c01b863b004e 0x92c2aa855701d2) (w 0x1c11e86c3134e 0x2d42c884cf0a5e 0x2b40078105107e 0x1524646402781fe))) (q (q (w 0xfba074c57f01d2 0x3a44518037067e 0xc0418482bd010a 0x164401386d30c76) (w 0x8f436189a70496 0x2d4267852f000e 0x3fc0568105107e 0x20fc08383a7001e)) (q (w 0x3c08280ff015a 0xde11a80d8804f 0x6cc06a83551145 0x2b400389a7033e) (w 0x41407f8875107e 0xaa2013c00f004e 0x21650783f107ea 0x181c63684f9167d))))) (q (q (q (q (w 0x44c13380d2816b 0x283c5ca858901d2 0x228c3668d7f015a 0x9c303823d020a) (w 0x3fc267852f000e 0x3ac53840d3801e 0xa5c10840d58b2e 0x2fb42d540e989b6)) (q (w 0x12ac5ed883309ce 0x1c30386af04d2 0x3ae00786cd0a5e 0x17140758bb70df5) (w 0x3a42d783ed04b6 0x1b34056863b0c7a 0x22ec0d9830b1146 0x35fc11e81cb01aa))) (q (q (w 0x133c303852f0d5e 0x3c0828007004e 0x115c07040e981fe 0x14426240e1851a) (w 0x13e44a38bed02a2 0x3842d785c707da 0x22ec07487a1183a 0x72c0d9830b01aa)) (q (w 0x228c11e86cd1afe 0x181c267852f0d5e 0x34c4468007004e 0x14607f800f020a) (w 0x111c5f9883316c5 0x198c44f88c304c6 0x34e35782970cd2 0x14406ac9fb0001)))) (q (q (q (w 0xc12028c00f004e 0x1441a181df013e 0xada04fc0ad0366 0x27c165831106de) (w 0x27e07f8051015a 0x35fc0b8813b04b5 0xada070c6070a5e 0x24c0e0833f06d6)) (q (w 0x171452488750886 0x38404f8051015a 0x3fc267852f047a 0x1c0078027020a) (w 0x2d4050887481c3 0x27c07087a10aaa 0x1c01380ad00a2 0x146007810501fe))) (q (q (w 0x17042e283ed04e9 0x2bac646409f845a 0x2b40078b950b12 0x1d4015882281c3) (w 0xea41c18065048a 0xa5408280e1111a 0x18f400780270d86 0x1f404180ff000e)) (q (w 0x2b40d0816f034e 0xae02880c302be 0x14e426d806b02cd 0x2f1c44688bb0752) (w 0x30c0d0802b012a 0x228c04d805102be 0x181c00780ff020a 0x382015c007004e)))))) (q (q (q (q (q (w 0x3c2c4857f1cba 0x230c37588ba80cb 0x1944468c3501a6 0x26c028863d0c1e) (w 0x41407f86c3013e 0x9c303800f0d5e 0x1cb403c406b800e 0x16bc5e38c4307da)) (q (w 0x70419f8bb100d6 0x181c04f802b0aaa 0x9c3078051027a 0x1c31e86c30d5e) (w 0x3c08288a310ea 0x36bc032402b81fe 0xac29080b31986 0x1abc013860f1146))) (q (q (w 0x21d4003863d0d86 0x14407f800f020a 0x96c3d184fe8057 0x8b42e085c502e2) (w 0x95c70d40658c0e 0x208c0c988bb0842 0x99428c8bc7138e 0x70419f8bb10aa6)) (q (w 0x30c03284430126 0x1b0c35780270c1e 0x1440af80ad000e 0x3c08288750056) (w 0x310c019406581fe 0x230c05980770b5e 0x19429585211176 0x181c14a88750056)))) (q (q (q (w 0x1b0c028813d020a 0x1c00786af004e 0xd94176402b81fe 0xac1158a2d12b2) (w 0x1c013860f0c7a 0x562015c00f0d86 0x1624646862d00b2 0xa8c1d4888d1986)) (q (w 0xce00786c3042a 0x20cc0428a2904f1 0x1d9c3af8581058e 0x374244858b07ea) (w 0x13e427885b10cee 0x173c2e48b6b085e 0x183c05680330136 0x21d42ab8c1d0d86))) (q (q (w 0x1abc30387a1016a 0x2844518007001e 0x21d40af81a102de 0xac3d08555016a) (w 0x1c0138105015a 0x3c02880c301fe 0x1c07f80e4800f 0x3e0278464800f)) (q (w 0x20e2013c5bd000d 0x1aac003402b804a 0x13e30e80068067 0x1a028c437000d) (w 0x127c00340598c36 0x1ae2e9800680cb 0x1a03ac64f000d 0x186400340778876))))) (q (q (q (q (w 0x1f612a800680f3 0x1a041c243000d 0xe4c00340858c92 0x26e01385d08127) (w 0x1a04fc469000d 0x48c00340a18a3e 0x2ce0138700815b 0x1a05ac547000d)) (q (w 0x4400340138026 0x9e01387228023 0x1a069c481000d 0xc3400340dd848e) (w 0x3a62b3800681c3 0x1a075c24f000d 0x50400340ff84b2 0x41e0eb8006820b))) (q (q (w 0x1a085c345000d 0xe7c1434007838e 0x24c66e8308821b 0x21c41478872821f) (w 0x65c38c411390fe 0x14403541198aaa 0x48e0ba81c88243 0x18422380c717e5)) (q (w 0x492063c46b00a6 0xbec15a412f9ad2 0x1bc26d8089054e 0xc08f80eb00ca) (w 0x39415f88750262 0xd8412481008113 0x47e07282db0b22 0x30c1308565006d)))) (q (q (q (w 0x22407b8253023e 0xfc41308152806f 0x3dc44680371146 0xac401bc12f0112) (w 0x1402f88728113 0x4c443880030ff6 0x180a02fc0e510ea 0x2c4080411f8432)) (q (w 0x404063880c8203 0x47c5a7805f057e 0x17c072825f01ca 0x6c40040c7807a) (w 0x1644072829515e6 0x17c063803d0c6e 0x3a200dc0370112 0x5dc0d18cdd05fa))) (q (q (w 0x92201bc19f05d2 0x3dc01ec88d06c2 0x9407280b50262 0xe1c43a405f8036) (w 0x14c04082e48113 0xafc00d805f016b 0xd4c03286928037 0xa5c02fc39909b6)) (q (w 0x3a600d81b0818f 0x52c00881c11765 0xa5c1cc813709b6 0x65c09b401181d2) (w 0x4407484030426 0xb72008c01b018e 0x3a617c80c781ee 0x3a008c01b0022)))))))) (q (q (q (q (q (q (q (w 0xe640f2400f8852 0x47e03d81130203 0x3d621480f5135d 0x47c03d825f0425) (w 0x111c030411f8036 0x3662007c013001e 0xe3c1b68a350372 0x18604b82630722)) (q (w 0x3c030850301ad 0x4c4b586e70cae 0xf9c361860b0a56 0x21c443c88390006) (w 0xe072820b10ea 0x72c06189f9099d 0x47c0638002801f 0x692001c01b0022))) (q (q (w 0x46029808100ca 0x1f3a009c0130169 0x110c21e819101fa 0xc1c0348bb28037) (w 0x21cc00d833f0382 0x4c404480c3000a 0x21fc43882b110ea 0xc15840058006)) (q (w 0x97c00880128037 0xc002801b01ca 0x16032810e8007 0x2f52001c0330005) (w 0xcfc2b940118382 0x3fc03540138182 0x464000401b80ee 0x14e16d887f1092)))) (q (q (q (w 0xfec08080d51071 0x281c41e406183d6 0xb6c0cb80010fee 0xfec080805300c2) (w 0x2bea000c1eb0006 0x66c22380a7010e 0x1abc29782850fe2 0x14e00180e5099e)) (q (w 0xa5c0298007107d 0xb4291400785b6 0x3ac0ec81b30642 0xa1406982bf006e) (w 0x44419582e6805b 0x15c0078a59033e 0xb441f83c10c16 0x255c45180071176))) (q (q (w 0x94c26780f304be 0xc00080e510ea 0xa000c11d05b6 0x1364074800105ea) (w 0x22000c0030002 0xe1b5836f0022 0x601980010239 0xb2c09040078272)) (q (w 0xf5a008c0eb009e 0xd5c22e802d8846 0x126c02782d3015e 0xb415a403782fa) (w 0x60424b894900ce 0x236c24d804f006e 0x1f424b402d82fa 0xb646d802d0106))))) (q (q (q (q (w 0x24201bc0fb10fd 0x14e1d6805d02d2 0x13e41c804f00bd 0x2ecc060802d0225) (w 0x25c404280750aea 0x7ac09284db0732 0x20e40cc8839009e 0x234c51180c0805b)) (q (w 0x25c404280750aea 0x49426d83990c76 0x17a027c84903d6 0x97c027405780f2) (w 0x2202016c02d00ae 0x13e000804914c6 0xe640ae811b10e5 0x17e016805d83d6))) (q (q (w 0xe640f5815d006d 0xb402b805f04be 0xde02884bc805b 0x2652016c0330059) (w 0xe6403c82b912e2 0x1b0c29c813709b6 0x1e404c866680a3 0x5a429c813709b6)) (q (w 0x7ac02881690026 0x2009c02d0a72 0xa4c159402d8a76 0x403280eb0602) (w 0x3ac02c800480a3 0x15e0098323000b 0x20e200cc09f0031 0x67c424405f80ae)))) (q (q (q (w 0x7c41a9840300ae 0x150c0dd818880af 0x1a2c32b81550dce 0x288c66484a90c76) (w 0x435886c30dae 0x1861ac80590732 0xac030825f1091 0xb24405406180f6)) (q (w 0x1b8c05c40678f3a 0x112465785e50266 0x1ac443c87fb10e2 0x4009850312fa) (w 0xd84124855a80d3 0x288c3228cc915d2 0x15ac12f855a80ef 0x191434586570dca))) (q (q (w 0x288c5748cc90c76 0xe6435886c300d2 0x1641ac81990002 0x19146e8855a80d3) (w 0x112412f86d70c7e 0x20e442186c31446 0x140c4be86b100d2 0x403d801300c2)) (q (w 0x15e02b805e80d3 0x17e0c18359040d 0xd6404e407d9072 0x424106806a8107) (w 0x117c1a486870842 0x15cc2ba84d104fe 0x20ec1d680a50ad2 0x3744511863b00ee)))))) (q (q (q (q (q (w 0x14942248ae90aaa 0x4c04185ed1086 0xe6402b81f10d62 0x184034800100fa) (w 0x7ac08084e280af 0x15ca030c0570d86 0x7c429a813f13f6 0x1a9438e40698732)) (q (w 0x9bc03488811b0a 0x4009887910e2 0xe7a034c3990676 0x88c1bc83990676) (w 0x18402b807b00d2 0x1860b482f280af 0x1fdc41d8ab11091 0xf2a034c02b004a))) (q (q (w 0x1bfc171859b0a92 0x3c419486d90d46 0x24fc38480310eb2 0x251450380ef043a) (w 0x20f41b186c912ae 0x11241c28a9d000e 0x1ac42f680611096 0x4c42187f700ce)) (q (w 0x1ec01280690002 0x2202003c0570056 0x174003402585a2 0x1a840ae84e28057) (w 0x7ac0b4803f12da 0x1e0158057000e 0x6da015c29500bd 0x438e86a300fe)))) (q (q (q (w 0x9bc12080250063 0x21e40b4802b1072 0xae00088710026 0x368a01fc20316e5) (w 0x2a401f80310406 0x1940e284e1098e 0x6dc0608219035a 0x4137805b0cae)) (q (w 0x14d40968040807f 0x8bc07c89568083 0x2a9413884e509da 0x86442580310b36) (w 0x17600081b70ad2 0x2f5c2f1838d01a1 0x435884490a4a 0x212c10c804080bf))) (q (q (w 0x17432b818700be 0x5a40ae405d827a 0x210c02e883c80bf 0x17c00085ed008a) (w 0x4c58a81f102d2 0x434015814d0046 0x15c015814d0046 0x1c0f88053000e)) (q (w 0x142003c03300ae 0x2aa009c059054e 0xfe40c684c30042 0x2d0c0a180430cba) (w 0x32c02d826f0c02 0xeec12f837d0026 0x16441b082db0a5e 0x394267808901e6))))) (q (q (q (q (w 0x6ca009c0070002 0xa9c0cf830103be 0x1432010c06501d6 0x3c2f9819f04da) (w 0x97c0798a71197e 0x67a007c0070002 0x2f41e283550366 0xc9c007827d0a66)) (q (w 0x32c30083c10026 0x14bc4ab88a30042 0x224267825f01e6 0x400380e505b6) (w 0x225405d801e8027 0x1e400d847900e2 0x3a00fc06509b6 0x9f45388449016e))) (q (q (w 0x1244d78421003e 0x32c300801304f6 0x97c4ab88a30042 0x14bc04480f304a6) (w 0x426780e505b6 0x21d2007c033000e 0x2840198421153e 0x1c40080e50a5e)) (q (w 0x74c0d683c48027 0x19403c84db01c2 0xbcc155401f8102 0x9f453881f30396) (w 0x21d412980f3003e 0x4c41f80330102 0x4007880101ca 0x6cc0764013800e)))) (q (q (q (w 0x8604083471232 0x61c060811505c1 0x42c3488085056e 0x20426d80210d26) (w 0x2b82010c007001e 0x94c010827d03e6 0x1c007808101ca 0x8602c80330002)) (q (w 0xda011c0c100d9 0x2fc0118bb10382 0x1a240b58187063a 0x136c03c808101c2) (w 0x61c0d94023800e 0xadc06082c30aea 0x8c4b88075010a 0x1c007808109b6))) (q (q (w 0xae0b582c28047 0xde003833f03e9 0xaac2708e650a35 0x6cc01580370aea) (w 0x9f402281f30146 0x20fc026888d0046 0x39440080130042 0x4003800f0102)) (q (w 0x866f080008027 0xcfc0e0816b0b09 0x136c00f80790d12 0x3e007808100ca) (w 0x163a002c2a70009 0x9c3ff805b0042 0xbb436286d50e26 0x143fb83c10052))))))) (q (q (q (q (q (q (w 0x51c2ab8559143a 0x22412f800f00ce 0x400980b101ca 0x4f4002c033000e) (w 0x21d401a8838801f 0x2ca009c007000a 0x8600088990892 0x413782410061)) (q (w 0xc600380e48047 0x18c01c804b0569 0xd6002800101d6 0x1104023806f020d) (w 0x4002848f0936 0xc0c24880c8806f 0xe60008cdd0882 0xdc01c80110031))) (q (q (w 0x6d4056868d0102 0xa9c0508035083a 0x46032805901d6 0x22ec46183611b09) (w 0x14e443a883f111a 0x1400380010a6a 0x228c06180d88033 0x94c41f888d012a)) (q (w 0xd60008005000e 0x210201bc01101ee 0xe604087b504a2 0x6e03280790035) (w 0x20441f803f1119 0x15540c84043800e 0x11e29580c3028e 0x1400d88391086)))) (q (q (q (w 0x8c01240498062 0x8e120808110f2 0x2242012c081007d 0x1240128871008e) (w 0x4401b80390036 0x27c201bc0050062 0x223400c8d570186 0x141dc8875107e)) (q (w 0x6607b80070002 0xe626d80790d11 0x20fc44680430482 0xfe003808100ca) (w 0x20ec25a84431079 0xe4012403f807e 0x9604080650482 0x1b244e48a8912ad))) (q (q (w 0x21c427580df06c6 0x3400c803f004a 0xc43588011006e 0x118c20e400d8002) (w 0xa9c05083af084a 0x642008c00500b2 0x228a00cc0050186 0x724221816f0e4a)) (q (w 0x1b94314812b0ad2 0x67c013809b078a 0x1b0c51185570ab2 0x1400386b115d2) (w 0x2bea01bc0310002 0x230c3818449011e 0x7cc451804112ae 0xbc02288bb0012))))) (q (q (q (q (w 0xffc01b80810516 0x6441181f7020a 0xe14358825310ea 0x40078031001a) (w 0x24ea007c005000e 0x251c4cd826b0e26 0x287401480730ab2 0xec14183c5028e)) (q (w 0x125c032809300f2 0x1ed420e8499091a 0xc439c80810022 0x28342aa80088033) (w 0x8544a283791336 0x343e780f70032 0x45a004c005001e 0x6603280730696))) (q (q (w 0xde002853500a9 0x2edc01cc6c90165 0xc400086b110e6 0x28c14883a28077) (w 0x112457d85690222 0x21e429588810e06 0x11401b80810d62 0x20f201fc0310002)) (q (w 0x51c00185570072 0x210c425852b0892 0x11401b81350d62 0xe00280310002) (w 0x229c27283631339 0x401886b111c6 0x1c4c04588ae8073 0x162c13580418daa)))) (q (q (q (w 0x51c49f89470ab2 0x6401c852b0052 0x439c8bb709d6 0xfc00180438062) (w 0x6c02280f7006e 0x44004801d01fe 0x26000800f001a 0x220400f844910f1)) (q (w 0x111c36b80370aaa 0x110c439803b0d92 0x407b88390c02 0x19407180e0803b) (w 0x10a00fc0050102 0xdc01dc031161a 0x7400f80450006 0x3c00480dd01ee))) (q (q (w 0x26000800d0022 0x4c4006c25f0061 0x10e0038009001f 0x11e00382610011) (w 0xbc10c8555009d 0x136c29c8079019e 0xbe00280310102 0x21e401b87031101)) (q (w 0x6bc11f802f008a 0x2e9c0468cc9176e 0x4c199840d0396 0x34018800101ee) (w 0x2402180470027 0xbe21282348013 0xa9c0ad82930601 0x14000806501d6)))))) (q (q (q (q (w 0x223434d80088087 0x21d2023c00710ea 0x126003888d0d36 0x14023802f0011) (w 0x85400c402f800e 0x39c4ab88a306fe 0xbc41f8495000e 0x1c00480e710ea)) (q (w 0x10e02c8042805f 0x21c441c80f70049 0x10e0048043005e 0xdec1b1810301bd) (w 0x10c00280e71286 0x10e003800f0012 0x1f3c00d80f7007d 0x10c008802f003a))) (q (q (w 0x6401d883c8037 0xdec1b1837f042a 0x7c02280370022 0x24073801b01ee) (w 0x4c0008043005e 0x67a004c02f0086 0xc400282a70186 0x131c00b80a88023)) (q (w 0xf4008401789c2 0xd44003803110ea 0xd2008c0050012 0x4400480150092) (w 0x20fc43a888d162a 0x48a008c0070022 0x67c37283c50ad2 0x2ba45db80c3004e)))) (q (q (q (w 0xc435886c31446 0x15d200cc001000a 0x8d401580a3002e 0x7c45d81f30186) (w 0x49c00a80190102 0x40188007000a 0x94c43a8011001a 0x2b2006c0070012)) (q (w 0x20e2008c0a1036a 0x36a00bc8710046 0x4a200cc83b018a 0x141a00dc0050a6a) (w 0x3d401481470d8a 0x224444c852b0042 0x1ac45db8019004a 0x20400880170bda))) (q (q (w 0x7c022801b0016 0xc4004800d01ee 0x1e003800f0002 0x251c135804105d9) (w 0xa40a38a1d0ab2 0xc01680390a56 0x49c06684eb01fa 0xdc00580810022)) (q (w 0x4018801f008a 0x7c008803f000a 0x5400580f70102 0x4c003800d0012) (w 0x19800d000e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h28 h30 h33 h48 h56 h58 h60 h62 h64 h94 h95 h106 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3945,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z823 1),Z1579,(R u60 Z2656 60)⟩,⟨⟨Z289,Z4026,Z289,Z289⟩,Z948,(R u37 Z1873 37),(R u120 Z2896 120)⟩,⟨⟨Z472,Z4130,Z472,Z472⟩,(R Z1124 u94 94),(R (R Z2143 u58 58) u170 170),(R u120 Z3310 120)⟩,⟨Z641,(R u122 Z1330 122),Z2421,Z3611⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3965 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,Z873,Z1712,(R Z2697 u124 124)⟩,⟨⟨(R u71 Z328 71),Z4049,(R u71 Z328 71),(R u71 Z328 71)⟩,Z989,(R u37 Z1906 37),(R u57 Z2925 57)⟩,⟨⟨(R Z515 u3 3),Z4161,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1165 71),(R u60 Z2226 60),Z3382⟩,⟨(R Z701 u94 94),(R (R Z1392 u95 95) u123 123),Z2480,Z3670⟩⟩,⟨⟨⟨Z87,Z3986,Z87,Z87⟩,Z892,(R Z1760 u106 106),(R u62 Z2770 62)⟩,⟨⟨(R u71 Z364 71),(R Z4070 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1032,(R u37 (R u7 Z1962 7) 37),(R u57 Z3015 57)⟩,⟨Z548,Z1210,Z2276,Z3446⟩,⟨(R u71 Z740 71),(R Z1446 u124 124),Z2548,Z3820⟩⟩,⟨⟨⟨Z180,Z4006,Z180,Z180⟩,Z915,(R Z1840 u164 164),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z418 65),(R Z4105 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1080,(R u120 Z2057 120),Z3227⟩,⟨Z592,(R u57 Z1239 57),(R (R Z2376 u106 106) u126 126),Z3506⟩,⟨Z795,Z1557,(R Z2618 u179 179),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3950,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z830 1),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2663⟩,⟨⟨(R Z298 u69 69),Z4033,(R Z298 u69 69),(R Z298 u69 69)⟩,Z956,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2906 120)⟩,⟨⟨Z483,(R Z4134 u106 106),Z483,Z483⟩,(R Z1128 u94 94),(R Z2191 u171 171),Z3319⟩,⟨Z679,Z1353,Z2432,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3970 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,Z878,Z1727,(R u37 Z2710 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4054,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1913 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z523,(R Z1177 u95 95),(R u60 Z2233 60),Z3388⟩,⟨Z705,Z1423,Z2485,Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3990 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z899,Z1773,(R u120 Z2780 120)⟩,⟨⟨(R u71 Z370 71),Z4074,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1047 u5 5),(R u101 (R u71 Z1988 71) 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z559,(R u120 Z1217 120),(R u37 Z2291 37),Z3471⟩,⟨(R Z754 u95 95),(R (R Z1471 u30 30) u157 157),(R (R Z2563 u58 58) u178 178),Z3825⟩⟩,⟨⟨⟨Z184,(R Z4010 u48 48),Z184,Z184⟩,Z921,(R Z1844 u164 164),(R u120 Z2837 120)⟩,⟨⟨Z443,Z4109,Z443,Z443⟩,(R (R Z1098 u30 30) u150 150),(R u57 Z2074 57),(R (R Z3234 u64 64) u191 191)⟩,⟨Z596,(R u57 Z1248 57),Z2382,Z3525⟩,⟨Z799,Z1562,Z2639,(R Z3922 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z849 65),(R (R Z1653 u94 94) u95 95),Z2677⟩,⟨⟨(R u7 Z315 7),Z4038,(R u7 Z315 7),(R u7 Z315 7)⟩,Z966,(R u101 Z1892 101),(R u120 Z2910 120)⟩,⟨⟨Z493,Z4141,Z493,Z493⟩,(R u7 Z1137 7),Z2214,Z3324⟩,⟨Z685,(R (R Z1363 u28 28) u155 155),Z2463,Z3647⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3974 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,Z882,(R Z1734 u33 33),(R Z2722 u181 181)⟩,⟨⟨(R u7 Z340 7),(R Z4058 u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1017,(R u101 Z1934 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z531,Z1187,(R u60 Z2243 60),Z3415⟩,⟨(R u7 Z714 7),Z1431,(R u57 Z2493 57),Z3756⟩⟩,⟨⟨⟨Z158,Z3994,Z158,Z158⟩,Z904,Z1799,(R u120 Z2792 120)⟩,⟨⟨(R u1 Z392 1),(R Z4086 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1053,Z2011,(R u62 Z3166 62)⟩,⟨(R (R Z572 u28 28) u140 140),Z1222,(R u101 Z2317 101),Z3491⟩,⟨(R (R Z780 u14 14) u48 48),(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),Z2586,Z3896⟩⟩,⟨⟨⟨Z188,Z4017,Z188,Z188⟩,Z932,Z1858,Z2847⟩,⟨⟨Z455,Z4116,Z455,Z455⟩,Z1103,Z2122,(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z618,(R u57 Z1254 57),(R Z2406 u48 48),Z3548⟩,⟨Z803,Z1566,(R (R Z2644 u113 113) u123 123),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3961 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,Z866,(R Z1657 u95 95),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z320 71),Z4042,(R u71 Z320 71),(R u71 Z320 71)⟩,Z973,(R u101 Z1899 101),(R u57 Z2921 57)⟩,⟨⟨Z503,(R Z4148 u48 48),Z503,Z503⟩,(R u7 Z1146 7),(R (R Z2220 u105 105) u123 123),Z3351⟩,⟨Z693,(R (R Z1388 u89 89) u95 95),Z2468,Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3981,(R u65 Z68 65),(R u65 Z68 65)⟩,Z887,Z1751,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z344 7),Z4066,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1021,(R u101 Z1939 101),(R u57 Z3011 57)⟩,⟨Z541,Z1199,Z2267,Z3427⟩,⟨(R u7 Z723 7),(R Z1442 u124 124),(R u57 Z2506 57),Z3810⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4001,(R Z162 u3 3),(R Z162 u3 3)⟩,Z909,Z1818,Z2817⟩,⟨⟨(R u1 Z401 1),Z4094,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1060,(R u120 Z2053 120),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z581,(R u120 Z1226 120),(R u62 Z2346 62),Z3500⟩,⟨Z788,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2610,Z3904⟩⟩,⟨⟨⟨Z284,Z4022,Z284,Z284⟩,(R Z943 u3 3),Z1867,(R u120 Z2890 120)⟩,⟨⟨(R Z462 u14 14),Z4120,(R Z462 u14 14),(R Z462 u14 14)⟩,Z1112,Z2135,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z629,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2414,Z3606⟩,⟨(R u1 Z814 1),Z1572,(R u60 Z2649 60),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3947,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z825 1),Z1606,Z2657⟩,⟨⟨Z290,(R Z4027 u48 48),Z290,Z290⟩,Z950,(R u37 Z1879 37),(R u120 Z2897 120)⟩,⟨⟨Z477,Z4131,Z477,Z477⟩,Z1125,Z2170,(R (R Z3313 u124 124) u126 126)⟩,⟨Z644,(R (R Z1335 u89 89) u94 94),Z2424,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3967 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,Z875,Z1723,Z2700⟩,⟨⟨(R u71 Z330 71),Z4050,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1907 37),(R u57 Z2926 57)⟩,⟨(R Z519 u3 3),(R u71 Z1167 71),Z2227,Z3384⟩,⟨(R Z702 u94 94),(R (R (R Z1393 u89 89) u95 95) u123 123),Z2482,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3987,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z894,(R Z1762 u106 106),(R u62 Z2771 62)⟩,⟨⟨(R u71 Z365 71),Z4071,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1034,(R u37 (R u7 Z1971 7) 37),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z551,(R u120 Z1212 120),(R u37 Z2278 37),Z3449⟩,⟨(R u71 Z742 71),Z1447,Z2554,Z3821⟩⟩,⟨⟨⟨Z181,Z4007,Z181,Z181⟩,Z917,(R Z1841 u164 164),(R u120 Z2833 120)⟩,⟨⟨(R u65 Z424 65),Z4106,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1083,Z2059,Z3231⟩,⟨Z593,(R u57 Z1242 57),(R (R Z2378 u106 106) u126 126),Z3517⟩,⟨Z796,Z1558,(R Z2619 u179 179),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3951 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z833 u145 145),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2667 60)⟩,⟨⟨(R u7 Z304 7),Z4034,(R u7 Z304 7),(R u7 Z304 7)⟩,Z958,(R u101 Z1889 101),(R u120 Z2907 120)⟩,⟨⟨(R Z489 u106 106),(R Z4135 u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,Z1129,(R Z2193 u171 171),Z3321⟩,⟨Z680,Z1355,Z2433,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3971 u14 14) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,Z879,Z1728,(R u37 Z2712 37)⟩,⟨⟨Z334,Z4055,Z334,Z334⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1915 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z525,Z1182,(R u60 Z2237 60),Z3390⟩,⟨(R u7 Z707 7),Z1425,Z2486,Z3752⟩⟩,⟨⟨⟨Z141,Z3991,Z141,Z141⟩,Z901,(R (R Z1787 u3 3) u33 33),(R u120 Z2783 120)⟩,⟨⟨Z386,Z4078,Z386,Z386⟩,(R Z1049 u5 5),(R u101 (R u71 Z1997 71) 101),(R u57 Z3116 57)⟩,⟨(R (R Z569 u28 28) u140 140),Z1219,(R u37 Z2294 37),Z3472⟩,⟨Z758,(R (R Z1472 u30 30) u157 157),(R (R Z2565 u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨Z185,Z4011,Z185,Z185⟩,Z922,Z1848,(R u120 Z2839 120)⟩,⟨⟨Z444,Z4113,Z444,Z444⟩,(R (R Z1100 u30 30) u150 150),(R u57 Z2076 57),(R (R Z3235 u64 64) u191 191)⟩,⟨Z597,(R u57 Z1250 57),Z2394,Z3545⟩,⟨Z800,Z1563,(R (R Z2641 u113 113) u123 123),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z859 u89 89) u113 113),(R (R Z1654 u94 94) u95 95),(R u120 Z2679 120)⟩,⟨⟨(R u7 Z316 7),Z4039,(R u7 Z316 7),(R u7 Z316 7)⟩,Z969,(R u101 Z1895 101),(R u120 Z2911 120)⟩,⟨⟨Z496,Z4142,Z496,Z496⟩,(R u7 Z1139 7),(R (R Z2217 u105 105) u123 123),Z3325⟩,⟨Z687,(R (R Z1364 u28 28) u155 155),Z2464,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3975 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,Z883,(R Z1735 u33 33),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z341 7),Z4059,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1018,(R u101 Z1936 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z535,Z1193,Z2254,Z3417⟩,⟨(R u7 Z716 7),Z1432,(R u57 Z2497 57),Z3757⟩⟩,⟨⟨⟨Z159,Z3998,Z159,Z159⟩,Z905,Z1813,(R u120 Z2795 120)⟩,⟨⟨(R u1 Z395 1),Z4088,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1054,(R (R Z2035 u48 48) u56 56),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z573,(R u120 Z1223 120),(R (R Z2325 u105 105) u125 125),Z3495⟩,⟨(R (R Z782 u14 14) u48 48),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R Z2590 u113 113),(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z189,Z4018,Z189,Z189⟩,(R Z938 u3 3),Z1861,Z2850⟩,⟨⟨Z456,Z4117,Z456,Z456⟩,Z1105,Z2124,(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨(R (R Z621 u5 5) u14 14),Z1256,Z2409,Z3550⟩,⟨Z804,Z1568,(R Z2645 u123 123),Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3962 u14 14),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z868,(R Z1658 u94 94),(R u120 Z2686 120)⟩,⟨⟨(R u71 Z321 71),(R Z4043 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,Z976,(R u101 Z1901 101),(R u57 Z2922 57)⟩,⟨⟨Z509,(R Z4152 u48 48),Z509,Z509⟩,(R u7 Z1148 7),(R (R Z2222 u105 105) u123 123),Z3352⟩,⟨Z696,(R (R (R Z1389 u89 89) u95 95) u123 123),Z2470,Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3982,(R u65 Z69 65),(R u65 Z69 65)⟩,Z889,Z1754,Z2753⟩,⟨⟨(R u71 Z361 71),Z4067,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1022,(R u101 Z1940 101),(R u57 Z3012 57)⟩,⟨Z545,(R Z1205 u56 56),(R (R Z2270 u106 106) u124 124),Z3430⟩,⟨(R u7 Z725 7),(R Z1443 u124 124),(R Z2511 u33 33),Z3811⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4002,(R Z164 u3 3),(R Z164 u3 3)⟩,Z910,Z1822,Z2819⟩,⟨⟨(R u1 Z402 1),Z4102,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1072 u69 69),(R u120 Z2054 120),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z586,(R u120 Z1227 120),(R (R Z2351 u14 14) u48 48),Z3501⟩,⟨Z790,Z1554,Z2613,Z3906⟩⟩,⟨⟨⟨Z285,Z4023,Z285,Z285⟩,Z944,Z1868,(R u120 Z2893 120)⟩,⟨⟨(R Z465 u14 14),Z4121,(R Z465 u14 14),(R Z465 u14 14)⟩,Z1114,(R (R Z2138 u58 58) u170 170),(R u120 Z3298 120)⟩,⟨Z631,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2415,Z3608⟩,⟨(R u1 Z817 1),Z1574,Z2650,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3948,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z827 1),Z1614,(R u60 Z2661 60)⟩,⟨⟨Z293,Z4028,Z293,Z293⟩,Z952,(R u37 Z1880 37),(R u120 Z2903 120)⟩,⟨⟨Z478,(R Z4132 u106 106),Z478,Z478⟩,(R Z1126 u94 94),Z2175,Z3317⟩,⟨(R Z647 u69 69),Z1341,Z2427,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3968 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,Z876,Z1724,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z331 71),Z4052,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1910 37),(R u57 Z2927 57)⟩,⟨Z520,(R u71 Z1171 71),(R u60 Z2231 60),Z3385⟩,⟨(R Z703 u94 94),Z1421,Z2483,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3988,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z895,(R Z1763 u106 106),(R u62 Z2773 62)⟩,⟨⟨(R u71 Z366 71),(R Z4072 u48 48),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1041,(R u37 (R u7 Z1973 7) 37),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z553,Z1213,(R u37 Z2281 37),Z3469⟩,⟨(R u71 Z746 71),(R (R Z1469 u30 30) u157 157),Z2560,Z3823⟩⟩,⟨⟨⟨Z182,(R Z4008 u106 106),Z182,Z182⟩,Z918,(R Z1842 u164 164),(R u120 Z2834 120)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4107 u48 48),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1089,(R u57 Z2067 57),(R (R Z3232 u64 64) u191 191)⟩,⟨Z594,(R u57 Z1244 57),(R (R Z2380 u106 106) u126 126),Z3519⟩,⟨Z797,Z1559,(R Z2620 u179 179),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3952,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z840 65),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 Z2674 120)⟩,⟨⟨(R u7 Z305 7),Z4035,(R u7 Z305 7),(R u7 Z305 7)⟩,Z961,(R u101 Z1890 101),(R u120 Z2908 120)⟩,⟨⟨(R Z490 u106 106),(R Z4139 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u7 Z1132 7),(R Z2194 u171 171),Z3322⟩,⟨Z682,Z1358,Z2434,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3972 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,Z880,Z1729,(R u37 Z2716 37)⟩,⟨⟨(R u7 Z336 7),(R Z4056 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1000,(R u101 Z1932 101),(R (R (R u122 (R Z2998 u106 106) 122) u124 124) u126 126)⟩,⟨Z526,Z1183,Z2238,Z3412⟩,⟨(R u7 Z710 7),Z1426,Z2487,Z3753⟩⟩,⟨⟨⟨Z155,(R Z3992 u48 48),Z155,Z155⟩,Z902,(R (R Z1788 u3 3) u33 33),Z2786⟩,⟨⟨Z387,Z4080,Z387,Z387⟩,Z1050,(R u101 (R u71 Z1999 71) 101),(R u57 Z3118 57)⟩,⟨(R (R Z570 u28 28) u140 140),Z1220,(R u101 Z2304 101),Z3475⟩,⟨Z764,(R Z1473 u157 157),(R (R Z2566 u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨Z186,Z4012,Z186,Z186⟩,Z924,Z1849,(R u120 Z2841 120)⟩,⟨⟨Z450,(R Z4114 u106 106),Z450,Z450⟩,(R (R Z1101 u30 30) u150 150),(R u57 Z2080 57),(R (R Z3236 u64 64) u191 191)⟩,⟨Z598,(R u57 Z1251 57),Z2401,Z3546⟩,⟨Z801,Z1564,(R (R Z2642 u113 113) u123 123),(R Z3926 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3959,(R u65 Z31 65),(R u65 Z31 65)⟩,Z864,(R (R Z1655 u94 94) u95 95),(R u120 Z2680 120)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4040,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z970,(R u101 Z1896 101),(R u57 Z2919 57)⟩,⟨⟨Z497,Z4146,Z497,Z497⟩,(R u7 Z1143 7),(R Z2218 u105 105),Z3327⟩,⟨Z689,(R (R Z1365 u28 28) u155 155),Z2465,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3979 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,Z884,(R Z1737 u33 33),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z342 7),Z4060,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1019,(R u101 Z1937 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z538,Z1194,Z2256,Z3424⟩,⟨(R u7 Z719 7),Z1434,(R u57 Z2499 57),Z3773⟩⟩,⟨⟨⟨Z160,Z3999,Z160,Z160⟩,Z906,Z1814,(R Z2804 u126 126)⟩,⟨⟨(R u1 Z396 1),(R Z4090 u48 48),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1056,(R u120 Z2049 120),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z576,(R u120 Z1224 120),Z2329,Z3496⟩,⟨Z785,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2594,Z3900⟩⟩,⟨⟨⟨Z190,Z4019,Z190,Z190⟩,(R Z940 u3 3),Z1865,Z2858⟩,⟨⟨Z460,(R Z4118 u48 48),Z460,Z460⟩,Z1108,Z2126,(R (R Z3261 u95 95) u125 125)⟩,⟨Z626,Z1288,Z2411,Z3555⟩,⟨Z809,Z1569,(R (R Z2646 u113 113) u123 123),(R Z3939 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3963 u14 14),Z35,Z35⟩,Z869,(R u101 (R u65 Z1692 65) 101),Z2689⟩,⟨⟨(R u71 Z322 71),Z4044,(R u71 Z322 71),(R u71 Z322 71)⟩,Z982,(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57)⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,(R u7 Z1149 7),Z2223,Z3372⟩,⟨(R Z699 u94 94),(R (R (R Z1390 u89 89) u95 95) u123 123),Z2476,Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3983,(R u65 Z70 65),(R u65 Z70 65)⟩,Z890,Z1757,(R u62 Z2758 62)⟩,⟨⟨(R u71 Z362 71),Z4068,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1023,Z1957,(R u57 Z3013 57)⟩,⟨Z546,(R Z1206 u56 56),(R (R Z2273 u106 106) u124 124),Z3443⟩,⟨(R u71 Z733 71),(R Z1444 u124 124),Z2541,Z3813⟩⟩,⟨⟨⟨Z178,Z4004,Z178,Z178⟩,Z913,Z1834,Z2824⟩,⟨⟨(R Z410 u137 137),Z4103,(R Z410 u137 137),(R Z410 u137 137)⟩,(R Z1075 u69 69),Z2055,Z3211⟩,⟨Z588,(R u120 Z1228 120),Z2359,Z3503⟩,⟨Z791,Z1555,(R Z2615 u179 179),Z3908⟩⟩,⟨⟨⟨Z287,Z4024,Z287,Z287⟩,Z945,Z1869,(R u120 Z2894 120)⟩,⟨⟨Z467,Z4122,Z467,Z467⟩,Z1118,(R (R Z2140 u58 58) u170 170),(R u120 Z3299 120)⟩,⟨Z635,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2418,Z3609⟩,⟨(R u1 Z819 1),Z1577,Z2651,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3949,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u1 Z828 1),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u60 Z2662 60)⟩,⟨⟨(R Z295 u69 69),Z4029,(R Z295 u69 69),(R Z295 u69 69)⟩,Z954,(R u37 Z1885 37),(R u120 Z2904 120)⟩,⟨⟨Z480,(R (R Z4133 u48 48) u106 106),Z480,Z480⟩,(R Z1127 u94 94),Z2185,Z3318⟩,⟨(R Z651 u69 69),Z1352,Z2430,Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3969 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,Z877,Z1726,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z332 71),Z4053,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨Z522,(R u71 Z1174 71),Z2232,Z3386⟩,⟨(R Z704 u94 94),Z1422,Z2484,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3989,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z897,Z1765,(R Z2776 u56 56)⟩,⟨⟨(R u71 Z368 71),Z4073,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1974 7) 37),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z557,(R u120 Z1215 120),(R u37 Z2285 37),Z3470⟩,⟨(R u71 Z749 71),(R (R Z1470 u30 30) u157 157),(R (R Z2562 u58 58) u178 178),Z3824⟩⟩,⟨⟨⟨Z183,Z4009,Z183,Z183⟩,Z919,(R Z1843 u164 164),(R u120 Z2836 120)⟩,⟨⟨Z440,Z4108,Z440,Z440⟩,(R (R Z1097 u30 30) u150 150),(R u57 Z2070 57),(R (R Z3233 u64 64) u191 191)⟩,⟨Z595,(R u57 Z1245 57),(R (R Z2381 u106 106) u126 126),Z3524⟩,⟨Z798,Z1560,Z2630,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3953 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z843 65),Z1650,Z2676⟩,⟨⟨(R u7 Z306 7),Z4037,(R u7 Z306 7),(R u7 Z306 7)⟩,Z964,(R u101 Z1891 101),(R u120 Z2909 120)⟩,⟨⟨(R Z492 u106 106),(R Z4140 u48 48),(R Z492 u106 106),(R Z492 u106 106)⟩,(R u7 Z1135 7),(R Z2195 u171 171),Z3323⟩,⟨Z683,(R (R Z1362 u28 28) u155 155),Z2462,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3973 u14 14) u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,Z881,Z1732,(R u37 Z2719 37)⟩,⟨⟨(R u7 Z339 7),Z4057,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1004,(R u101 Z1933 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z529,Z1184,(R u60 Z2239 60),Z3413⟩,⟨(R u7 Z713 7),Z1428,(R u57 Z2490 57),Z3754⟩⟩,⟨⟨⟨Z157,Z3993,Z157,Z157⟩,Z903,(R (R Z1791 u3 3) u33 33),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z389 1),Z4084,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1051,(R u101 (R u71 Z2000 71) 101),(R u57 Z3123 57)⟩,⟨(R (R Z571 u28 28) u140 140),(R u120 Z1221 120),(R u101 Z2311 101),Z3488⟩,⟨Z775,(R (R (R Z1494 u89 89) u94 94) u95 95),(R (R Z2567 u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨Z187,Z4016,Z187,Z187⟩,Z926,Z1852,Z2843⟩,⟨⟨Z454,(R Z4115 u106 106),Z454,Z454⟩,(R (R Z1102 u30 30) u150 150),Z2121,(R (R Z3258 u123 123) u125 125)⟩,⟨Z599,(R u57 Z1253 57),(R Z2404 u48 48),Z3547⟩,⟨Z802,Z1565,(R Z2643 u113 113),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3960 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,Z865,(R (R Z1656 u94 94) u95 95),Z2683⟩,⟨⟨(R u71 Z319 71),(R Z4041 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,Z971,(R u101 Z1898 101),(R u57 Z2920 57)⟩,⟨⟨Z499,(R Z4147 u48 48),Z499,Z499⟩,(R u7 Z1145 7),(R (R Z2219 u105 105) u123 123),Z3328⟩,⟨Z691,(R (R Z1366 u28 28) u155 155),Z2467,Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3980,(R u65 Z67 65),(R u65 Z67 65)⟩,Z885,Z1750,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z343 7),Z4064,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1020,(R u101 Z1938 101),(R u57 Z3010 57)⟩,⟨Z540,Z1196,Z2258,Z3425⟩,⟨(R u7 Z722 7),Z1437,(R u57 Z2503 57),Z3774⟩⟩,⟨⟨⟨Z161,Z4000,Z161,Z161⟩,Z907,Z1817,Z2806⟩,⟨⟨(R u1 Z398 1),Z4092,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1058,(R u120 Z2051 120),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z580,Z1225,(R u62 Z2335 62),Z3498⟩,⟨Z787,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2606,Z3902⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4021,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R Z942 u3 3),Z1866,(R u120 Z2889 120)⟩,⟨⟨(R Z461 u14 14),(R Z4119 u48 48),(R Z461 u14 14),(R Z461 u14 14)⟩,Z1109,Z2130,(R (R Z3262 u95 95) u123 123)⟩,⟨Z628,Z1296,Z2412,Z3560⟩,⟨Z811,Z1571,Z2647,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3964 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,Z871,(R u101 (R u65 Z1698 65) 101),(R u120 Z2692 120)⟩,⟨⟨(R u71 Z327 71),Z4045,(R u71 Z327 71),(R u71 Z327 71)⟩,Z983,Z1905,(R u57 Z2924 57)⟩,⟨⟨(R Z514 u3 3),Z4157,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u71 Z1161 71),Z2225,Z3380⟩,⟨Z700,(R (R Z1391 u89 89) u123 123),Z2479,Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3984,(R u65 Z71 65),(R u65 Z71 65)⟩,Z891,(R Z1759 u106 106),(R u62 Z2762 62)⟩,⟨⟨(R u71 Z363 71),Z4069,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1028,Z1958,(R u57 Z3014 57)⟩,⟨Z547,Z1209,(R (R Z2275 u106 106) u124 124),Z3445⟩,⟨(R u71 Z736 71),(R Z1445 u124 124),Z2547,Z3816⟩⟩,⟨⟨⟨Z179,Z4005,Z179,Z179⟩,Z914,(R Z1839 u164 164),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z415 65),Z4104,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1076,(R u120 Z2056 120),Z3226⟩,⟨Z591,Z1229,Z2370,Z3505⟩,⟨Z794,Z1556,(R Z2616 u179 179),Z3910⟩⟩,⟨⟨⟨Z288,(R Z4025 u106 106),Z288,Z288⟩,Z947,Z1870,(R u120 Z2895 120)⟩,⟨⟨Z469,Z4123,Z469,Z469⟩,(R Z1123 u94 94),(R (R Z2141 u58 58) u170 170),Z3300⟩,⟨Z638,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2420,Z3610⟩,⟨(R u1 Z821 1),Z1578,(R u60 Z2655 60),Z3944⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
