import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2459268 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10469629980) (lf 155653) (lf 155653)) (lf 11745452199) (lf 14967087323) (lf 8389501021)) (node (node (lf 5435957257) (lf 1695811) (lf 5435957257) (lf 5435957257)) (lf 102816283967642) (lf 8302034753247350751392) (lf 3490065)) (node (lf 6375858207) (lf 40136939708425) (lf 136905372803273) (lf 3342663)) (node (lf 10847144907794593103878) (lf 62128917192781) (lf 62129856716849) (lf 3359091))) (node (node (node (lf 10000343173) (lf 13892911144) (lf 10000343173) (lf 10000343173)) (lf 11879702697) (lf 68725987057693) (lf 14093884496544902398014)) (node (node (lf 29138736029715) (lf 116561655005256) (lf 29138736029715) (lf 29138736029715)) (lf 35738356244511) (lf 129757943185604) (lf 3326241)) (node (lf 87046201075363972919820304) (lf 647245) (lf 16040943787) (lf 3342673)) (node (lf 57727649128457) (lf 8265082710607389065360) (lf 9445818464107209818288) (lf 3473789))) (node (node (node (lf 40133852274697) (lf 123157382692916) (lf 40133852274697) (lf 40133852274697)) (lf 12148170915) (lf 123709890863261) (lf 141304224751841)) (node (node (lf 18143619751945) (lf 16644694136) (lf 18143619751945) (lf 18143619751945)) (lf 1441187619047604256) (lf 1071984270166999206) (lf 3195179)) (node (lf 11476983971) (lf 1925315) (lf 1974509) (lf 3375457)) (node (lf 11745452195) (lf 119311307530437) (lf 1728691) (lf 13422362631))) (node (node (node (lf 112710479093893) (lf 136351925076026) (lf 112710479093893) (lf 112710479093893)) (lf 1564857) (lf 140202833862875) (lf 3350935)) (node (node (lf 88521223397525) (lf 131956831289446) (lf 88521223397525) (lf 88521223397525)) (lf 13758963909) (lf 16175145191) (lf 3326269)) (node (lf 12148056227) (lf 13758931085) (lf 69826438324271) (lf 3195245)) (node (lf 129754184630436) (lf 1827015) (lf 140754200363192) (lf 647192)))) (node (node (node (node (lf 1597573) (lf 126454307012636) (lf 1597573) (lf 1597573)) (lf 16040583343) (lf 14698569883) (lf 17181941996)) (node (node (lf 82209907429036952849055752) (lf 14228676692) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8389140539) (lf 9445746396616225063072) (lf 3408153)) (node (lf 35736342749209) (lf 12101532530700077023300) (lf 9150666052579047833768) (lf 3457353)) (node (lf 15503532199) (lf 62128917192721) (lf 13577312605488510795824) (lf 3375481))) (node (node (node (lf 11074117765) (lf 131952670539816) (lf 11074117765) (lf 11074117765)) (lf 16174686377) (lf 105181121531399715726917660) (lf 140754603065566)) (node (node (lf 29139004497941) (lf 136352864600136) (lf 29139004497941) (lf 29139004497941)) (lf 69823216705583) (lf 129757942939812) (lf 3195173)) (node (lf 15033704592) (lf 745551) (lf 68727060930667) (lf 3473749)) (node (lf 10920940892388331929608) (lf 1745107) (lf 974947) (lf 3383707))) (node (node (node (lf 110510650499205) (lf 138550545711156) (lf 110510650499205) (lf 110510650499205)) (lf 1482805) (lf 139103053717661) (lf 1157564759124410592)) (node (node (lf 1261025489527668744) (lf 17047347326) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 811075) (lf 1908841) (lf 3375413)) (node (lf 1351717) (lf 5436448837) (lf 16980484301) (lf 3490145)) (node (lf 15772115115) (lf 121510330671253) (lf 8523800679) (lf 15435874311))) (node (node (node (lf 647185) (lf 1597504) (lf 647185) (lf 647185)) (lf 104465954128038) (lf 1843297) (lf 3522821)) (node (node (lf 121506572230797) (lf 136355548954736) (lf 121506572230797) (lf 121506572230797)) (lf 13490495621) (lf 136905372803303) (lf 3408193)) (node (lf 99517145063557) (lf 8707854109071898083468) (lf 132507192090855) (lf 3211631)) (node (lf 1433647) (lf 16711885013) (lf 8523849851) (lf 15435874328)))) (node (node (node (node (lf 1409359877) (lf 139648446742556) (lf 1409359877) (lf 1409359877)) (lf 62125695688745) (lf 53332555816989) (lf 2089087)) (node (node (lf 11879456905) (lf 16107724912) (lf 11879456905) (lf 11879456905)) (lf 4362510365) (lf 1892579) (lf 3522841)) (node (lf 35736342732825) (lf 114912455598217) (lf 7315742763) (lf 3195211)) (node (lf 1035923583082487970) (lf 114912724066449) (lf 132507192107217) (lf 3473785))) (node (node (node (lf 13221798021) (lf 102266661453876) (lf 13221798021) (lf 13221798021)) (lf 1466419) (lf 123709890977949) (lf 140203706269886)) (node (node (lf 46732801155093) (lf 14228774996) (lf 46732801155093) (lf 46732801155093)) (lf 12819325103) (lf 108203214782563847118798886) (lf 3211559)) (node (lf 3422855203) (lf 12175328519692063703106) (lf 16175177963) (lf 3178845)) (node (lf 8560081976655523119240) (lf 51132995625029) (lf 1007699) (lf 3506559))) (node (node (node (lf 1155085) (lf 13087752250) (lf 1155085) (lf 1155085)) (lf 101716973625493) (lf 9298167940976811278492) (lf 3162371)) (node (node (lf 10404369013426366930962) (lf 136353669906516) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1859779) (lf 66527500755017) (lf 3506485)) (node (lf 1315073083908046852) (lf 7315497029) (lf 1957999) (lf 3408231)) (node (lf 1053944579064422562) (lf 990909030104334484) (lf 25233924214) (lf 10469212184))) (node (node (node (lf 1433745) (lf 14227767360) (lf 1433745) (lf 1433745)) (lf 136901614280873) (lf 53332555735073) (lf 3178765)) (node (node (lf 720662262378037388) (lf 139654620758136) (lf 720662262378037388) (lf 720662262378037388)) (lf 14295801989) (lf 136904835915945) (lf 3522881)) (node (lf 1482917) (lf 778319) (lf 140203773485287) (lf 3342703)) (node (lf 7449468971) (lf 123709622493385) (lf 8523833451) (lf 17046683672)))) (node (node (node (node (lf 4630683653) (lf 11274838056) (lf 4630683653) (lf 4630683653)) (lf 62125695639569) (lf 68725987057749) (lf 69826975096895)) (node (node (lf 14027202705) (lf 16913031292) (lf 14027202705) (lf 14027202705)) (lf 1423205656265441308) (lf 15504007331) (lf 3522845)) (node (lf 35736342700049) (lf 8560226109437932765320) (lf 16040960235) (lf 3342667)) (node (lf 26940786663433) (lf 132506252353737) (lf 141303419314353) (lf 3219847))) (node (node (node (lf 581639) (lf 109963242962996) (lf 581639) (lf 581639)) (lf 3959840803) (lf 123709890928845) (lf 141304358969585)) (node (node (lf 117110136283269) (lf 15436734566) (lf 117110136283269) (lf 117110136283269)) (lf 139650796044462) (lf 128108608643239) (lf 3424553)) (node (lf 11208532131) (lf 1925325) (lf 1941739) (lf 3244383)) (node (lf 1400875) (lf 1531274456545771540) (lf 679987) (lf 11274616839))) (node (node (node (lf 10537279629) (lf 116560715481146) (lf 10537279629) (lf 10537279629)) (lf 99517749035156) (lf 69825498701855) (lf 3252619)) (node (node (lf 1286173) (lf 131956428636256) (lf 1286173) (lf 1286173)) (lf 46734412128261) (lf 66528037642281) (lf 3506491)) (node (lf 99517145063587) (lf 14832771277) (lf 69826572574823) (lf 3539303)) (node (lf 11476967565) (lf 1827033) (lf 141303956185273) (lf 524312))) (node (node (node (lf 1187857) (lf 16643981376) (lf 1187857) (lf 1187857)) (lf 105015911211163) (lf 1585320401323032608) (lf 3244303)) (node (lf 990879889489035404) (lf 12027736546106338197510) (lf 16175145129) (lf 3227973)) (node (lf 56627600613411) (lf 1827023) (lf 9372026984762097385646) (lf 3457393)) (node (lf 11879702699) (lf 1117015867454554312) (lf 8255135803) (lf 10469507100))))) (node (node (node (node (node (lf 286725) (lf 13892812828) (lf 286725) (lf 286725)) (lf 12819226795) (lf 14832853147) (lf 1711436586065690716)) (node (node (lf 3288604689) (lf 1597519) (lf 3288604689) (lf 3288604689)) (lf 855786745484361882) (lf 9445746397716005191840) (lf 3391763)) (node (lf 10551960982613844549658) (lf 44535120453641) (lf 136905372803241) (lf 3375433)) (node (lf 11342766243) (lf 53331750395921) (lf 13577312605488510992464) (lf 3391859))) (node (node (node (lf 11074084997) (lf 116559507521576) (lf 11074084997) (lf 11074084997)) (lf 16174686383) (lf 68725718556749) (lf 14093884496544365527102)) (node (node (lf 46730922074131) (lf 123158724870216) (lf 46730922074131) (lf 46730922074131)) (lf 69823350956091) (lf 129757943185572) (lf 3391779)) (node (lf 123705863938193) (lf 630851) (lf 15772442795) (lf 3375445)) (node (lf 10920688686960707141640) (lf 1728595) (lf 9445818464106941382832) (lf 3506557))) (node (node (node (lf 40134926082057) (lf 126455917625396) (lf 40134926082057) (lf 40134926082057)) (lf 1532083) (lf 139103322218653) (lf 141304224686305)) (node (node (lf 153933775577108) (lf 16912449615) (lf 153933775577108) (lf 153933775577108)) (lf 565315) (lf 1044962122311188646) (lf 3309867)) (node (lf 15235080355) (lf 1925339) (lf 139104396091597) (lf 3408225)) (node (lf 12550791339) (lf 121510330785989) (lf 15168323762) (lf 1695751))) (node (node (node (lf 13758472325) (lf 138550948364346) (lf 13758472325) (lf 13758472325)) (lf 1515687) (lf 17114603743) (lf 3449251)) (node (node (lf 121506840682651) (lf 136354877866086) (lf 121506840682651) (lf 121506840682651)) (lf 112713432342661) (lf 16712016103) (lf 3277119)) (node (lf 12148088997) (lf 15906611405) (lf 69826438291503) (lf 3244397)) (node (lf 129754184630412) (lf 122060287918278) (lf 140754200232120) (lf 1695768)))) (node (node (node (node (lf 1597603) (lf 131951865233436) (lf 1597603) (lf 1597603)) (lf 8781505959783715651750) (lf 999920078253867162) (lf 17181941980)) (node (node (lf 10805715085) (lf 15033983072) (lf 10805715085) (lf 10805715085)) (lf 3959857181) (lf 1859683) (lf 3424537)) (node (lf 53328528793625) (lf 12101532526851584983048) (lf 1925227) (lf 3490121)) (node (lf 11745419427) (lf 101553310987325458780586000) (lf 13577312605488242360368) (lf 3408249))) (node (node (node (lf 13221601413) (lf 136350717116456) (lf 13221601413) (lf 13221601413)) (lf 16174686353) (lf 105181121517887267174711324) (lf 140754603065534)) (node (node (lf 46731190542357) (lf 138551887888456) (lf 46731190542357) (lf 46731190542357)) (lf 69823216705567) (lf 1892455) (lf 3227941)) (node (lf 1335331) (lf 876623) (lf 68727060930637) (lf 3490133)) (node (lf 10920940892388331913224) (lf 14698586323) (lf 974931) (lf 3408255))) (node (node (node (lf 110512261111941) (lf 139650057355316) (lf 110512261111941) (lf 110512261111941)) (lf 3557187621) (lf 139103053652125) (lf 1157564759124345056)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 1614019) (lf 66528037642343) (lf 3391797)) (node (lf 29139809902627) (lf 6241787981) (lf 2072813) (lf 3514795)) (node (lf 102816082649251) (lf 990910679573217476) (lf 2039929) (lf 16107044871))) (node (node (node (lf 647199) (lf 13422362688) (lf 647199) (lf 647199)) (lf 12416622761) (lf 53332690051153) (lf 3547567)) (node (node (lf 88521223348365) (lf 138554572243056) (lf 88521223348365) (lf 88521223348365)) (lf 14295867589) (lf 132506789404873) (lf 3440961)) (node (lf 12148088997) (lf 1695823) (lf 140203907735787) (lf 3244399)) (node (lf 3288719399) (lf 15101272265) (lf 8389615723) (lf 16107044888)))) (node (node (node (node (lf 2483101701) (lf 98967321215016) (lf 2483101701) (lf 2483101701)) (lf 62126769446959) (lf 68725718605909) (lf 69827243663455)) (node (node (lf 14026940553) (lf 16643981379) (lf 14026940553) (lf 14026940553)) (lf 8389140533) (lf 1925347) (lf 3195163)) (node (lf 53328528777241) (lf 128107668971721) (lf 7449960547) (lf 3244363)) (node (lf 1384489) (lf 132506252353741) (lf 141303419363561) (lf 3506553))) (node (node (node (lf 7231862348606289805445) (lf 12080119860) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3959857203) (lf 139103053766869) (lf 141304359002361)) (node (node (lf 99516339626117) (lf 15033172047) (lf 99516339626117) (lf 99516339626117)) (lf 17114325179) (lf 108203214755541699262988326) (lf 3227943)) (node (lf 6644080675) (lf 1695949) (lf 139104396091627) (lf 3244381)) (node (lf 8560118005452542083208) (lf 51132995624981) (lf 1007667) (lf 3539327))) (node (node (node (lf 1207006482650996740) (lf 109963645616186) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 101167217918116) (lf 9298154428528259072156) (lf 3187075)) (node (node (lf 120409073885339) (lf 138552693194836) (lf 120409073885339) (lf 120409073885339)) (lf 1613893) (lf 66527500754985) (lf 3522869)) (node (lf 1315079680977813508) (lf 5167947789) (lf 62129856929895) (lf 3424615)) (node (lf 11879669925) (lf 990910679573102740) (lf 206716307161192) (lf 11274616856))) (node (node (node (lf 1695889) (lf 15033172032) (lf 1695889) (lf 1695889)) (lf 136351858458792) (lf 1585320401457348688) (lf 3195149)) (node (node (lf 990879889489084564) (lf 139654889193596) (lf 990879889489084564) (lf 990879889489084564)) (lf 7822338331541218279556) (lf 128108608430249) (lf 3547567)) (node (lf 1351813) (lf 909391) (lf 140203773452463) (lf 3375473)) (node (lf 4228243495) (lf 136904298930389) (lf 8523833435) (lf 92369446043676)))) (node (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 62126769446929) (lf 53332555767837) (lf 69826438225983)) (node (node (lf 7674638256168252833928) (lf 17047249022) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1423205655862738972) (lf 15772442787) (lf 3359007)) (node (lf 53328528744465) (lf 8560262138234951729288) (lf 15906726115) (lf 3178833)) (node (lf 57727112241161) (lf 123709085524113) (lf 9445818464107210014928) (lf 3391869))) (node (node (node (lf 1122313) (lf 12080242740) (lf 1122313) (lf 1122313)) (lf 3959840787) (lf 139103322218709) (lf 141304358969569)) (node (node (lf 98966516703364) (lf 16107044943) (lf 98966516703364) (lf 98966516703364)) (lf 4362592305) (lf 131407277777095) (lf 3457321)) (node (lf 11476967587) (lf 1794255) (lf 16980484331) (lf 3277151)) (node (lf 1342104577880973346) (lf 1531270608053633044) (lf 13651140118577370775602) (lf 12080021511))) (node (node (node (lf 112710479126669) (lf 123157785346106) (lf 112710479126669) (lf 112710479126669)) (lf 101167217803412) (lf 12913153249393756454942) (lf 3285391)) (node (node (lf 2214830101) (lf 136354475212896) (lf 2214830101) (lf 2214830101)) (lf 11953832472922519257092) (lf 62129453998121) (lf 3195197)) (node (lf 11342749859) (lf 15906513101) (lf 62129856897071) (lf 3211625)) (node (lf 15906201765) (lf 1777863) (lf 141303956054201) (lf 548888))) (node (node (node (lf 5435957261) (lf 16912449600) (lf 5435957261) (lf 5435957261)) (lf 855786745484361882) (lf 141302345490653) (lf 3260687)) (node (lf 2214846491) (lf 15503794375) (lf 16712016073) (lf 3342661)) (node (lf 56628003282983) (lf 1958095) (lf 9372022478413690945710) (lf 3482023)) (node (lf 11879702695) (lf 1794139) (lf 2072701) (lf 10469531676))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116558702215196) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452267) (lf 14967070931) (lf 141304224653533)) (node (node (lf 5436088337) (lf 1695939) (lf 5436088337) (lf 5436088337)) (lf 4362559541) (lf 9445746397716005126304) (lf 3522835)) (node (lf 1318945) (lf 44535120437257) (lf 132506789159081) (lf 3408201)) (node (lf 127004935774371) (lf 62128917192777) (lf 13577312605488510992432) (lf 3473779))) (node (node (node (lf 13221568645) (lf 123156577386536) (lf 13221568645) (lf 13221568645)) (lf 132503030849705) (lf 51132995575837) (lf 14093884494345342271550)) (node (node (lf 46732801122323) (lf 126457259802696) (lf 46732801122323) (lf 46732801122323)) (lf 69823350956079) (lf 127558517031076) (lf 3522851)) (node (lf 10805805200) (lf 745549) (lf 1071986469458690218) (lf 3391829)) (node (lf 10920940892388331929636) (lf 6107603027) (lf 9445818463007429755056) (lf 3539325))) (node (node (node (lf 79791760605864921497911300) (lf 131953475846196) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1466531) (lf 139103053717709) (lf 141303956250849)) (node (node (lf 153933305774088) (lf 16913129596) (lf 153933305774088) (lf 153933305774088)) (lf 581699) (lf 1071984270166769830) (lf 3178801)) (node (lf 15235113123) (lf 1053962173398220994) (lf 16980517101) (lf 3440993)) (node (lf 12550758563) (lf 117112149942421) (lf 8523817079) (lf 14227767303))) (node (node (node (lf 13758603405) (lf 139650460008506) (lf 13758603405) (lf 13758603405)) (lf 1466535) (lf 17114587355) (lf 3482023)) (node (node (lf 86322065875085) (lf 138553901154406) (lf 86322065875085) (lf 86322065875085)) (lf 14295834821) (lf 15638257865) (lf 3350935)) (node (lf 11342749829) (lf 14832738445) (lf 110620845065368920025317422) (lf 3309933)) (node (lf 129753781928076) (lf 15101272277) (lf 136904768684216) (lf 14227767320)))) (node (node (node (node (lf 13020446852) (lf 136349911810076) (lf 13020446852) (lf 13020446852)) (lf 1450033) (lf 1810525) (lf 16980476124)) (node (node (lf 11879456909) (lf 15436636262) (lf 11879456909) (lf 11879456909)) (lf 8389091381) (lf 7181492323) (lf 3473689)) (node (lf 53330676293663) (lf 12101532530700077023240) (lf 7449976939) (lf 3539273)) (node (lf 15503515811) (lf 101553901283135817486237712) (lf 13577312604388730732592) (lf 3424633))) (node (node (node (lf 11074183301) (lf 138549740404776) (lf 11074183301) (lf 11074183301)) (lf 132503030800529) (lf 123709890978005) (lf 140754602934462)) (node (node (lf 29138736029701) (lf 139651399532616) (lf 29138736029701) (lf 29138736029701)) (lf 11732417495893935505438) (lf 61029808136231) (lf 3309861)) (node (lf 2617548835) (lf 745539) (lf 1639371844329750604) (lf 3539285)) (node (lf 6789194545579406164104) (lf 1794259) (lf 974899) (lf 3441023))) (node (node (node (lf 92368641532036) (lf 12482773050) (lf 92368641532036) (lf 92368641532036)) (lf 3557072917) (lf 9298167940976811344076) (lf 1157564758855909600)) (node (node (lf 10404368998033204142098) (lf 126458065109076) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1630403) (lf 62129454243913) (lf 3424565)) (node (lf 29139809902597) (lf 7315529805) (lf 1941709) (lf 3539297)) (node (lf 129205167055019) (lf 990910679573217428) (lf 206716307161192) (lf 16643981319))) (node (node (node (lf 647215) (lf 647232) (lf 647215) (lf 647215)) (lf 16711622837) (lf 53332690051105) (lf 3178761)) (node (node (lf 121506840682645) (lf 139654083887216) (lf 121506840682645) (lf 121506840682645)) (lf 117111747289221) (lf 132506789404841) (lf 3473729)) (node (lf 11342749829) (lf 663631) (lf 140203907735783) (lf 3285391)) (node (lf 4228259887) (lf 16711950553) (lf 8389615707) (lf 16643981336)))) (node (node (node (node (lf 4630585349) (lf 102265856147496) (lf 4630585349) (lf 4630585349)) (lf 35737416572945) (lf 51133398294557) (lf 69826975227999)) (node (node (lf 11879587985) (lf 16644595832) (lf 11879587985) (lf 11879587985)) (lf 8389140509) (lf 1859747) (lf 3277083)) (node (lf 35736342732817) (lf 8560262142083443769540) (lf 7449960491) (lf 3260747)) (node (lf 26940786663461) (lf 123709085556881) (lf 141303419363505) (lf 3539321))) (node (node (node (lf 73735) (lf 12080144436) (lf 73735) (lf 73735)) (lf 3557187619) (lf 121510733455517) (lf 141304359002353)) (node (node (lf 117108525670533) (lf 15034081376) (lf 117108525670533) (lf 117108525670533)) (lf 140200551866543) (lf 108203214782563847118569510) (lf 3375401)) (node (lf 3422871587) (lf 1679555) (lf 16175177963) (lf 3277149)) (node (lf 8560118009301034123400) (lf 51132995510293) (lf 811091) (lf 196615))) (node (node (node (lf 86321394720901) (lf 12482895930) (lf 86321394720901) (lf 86321394720901)) (lf 101167217918100) (lf 1826911) (lf 3195139)) (node (node (lf 14631010459) (lf 139652204838996) (lf 14631010459) (lf 14631010459)) (lf 46734412161093) (lf 57731273269289) (lf 3359035)) (node (lf 1315079681179164676) (lf 7315496973) (lf 69826572574827) (lf 3457383)) (node (lf 11879669901) (lf 14564352199) (lf 25233924200) (lf 12080021528))) (node (node (node (lf 1695919) (lf 15435874368) (lf 1695919) (lf 1695919)) (lf 1531963) (lf 1585320401457348640) (lf 3162383)) (node (lf 990879889489084556) (lf 1630279) (lf 16712081641) (lf 3178821)) (node (lf 12148056197) (lf 1712335) (lf 8855513644349823500462) (lf 3408241)) (node (lf 7449468967) (lf 136903762026697) (lf 8523833403) (lf 98966515908636)))) (node (node (node (node (lf 78582687194285503361908741) (lf 109962437656616) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11215908654132681310224) (lf 68725987057741) (lf 14093884496544902529118)) (node (node (lf 10109185075051814354963) (lf 13422420040) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 1564735) (lf 15906660549) (lf 3178785)) (node (lf 53330676293657) (lf 8560262142083443769480) (lf 15906726059) (lf 3211601)) (node (lf 26940786647049) (lf 132505178546321) (lf 9445818464107210014896) (lf 3416479))) (node (node (node (lf 22541666164741) (lf 13893009460) (lf 22541666164741) (lf 22541666164741)) (lf 1482931) (lf 123709890928797) (lf 141304358904033)) (node (node (lf 116558702747780) (lf 16107823216) (lf 116558702747780) (lf 116558702747780)) (lf 4362592289) (lf 131407143526599) (lf 3506473)) (node (lf 12013838499) (lf 1925327) (lf 16980517101) (lf 3318163)) (node (lf 1342130966160039970) (lf 12544200348022960848916) (lf 1859795) (lf 12482723847))) (node (node (node (lf 13758505101) (lf 126456320278586) (lf 13758505101) (lf 13758505101)) (lf 1515699) (lf 12913288357382577569822) (lf 3293443)) (node (node (lf 6241394717) (lf 138553498501216) (lf 6241394717) (lf 6241394717)) (lf 11953868503918561476612) (lf 66527500509225) (lf 3244349)) (node (lf 12148056227) (lf 14832738501) (lf 69826572574767) (lf 3391851)) (node (lf 15906201741) (lf 1827027) (lf 136904835801273) (lf 1597464))) (node (node (node (lf 2214731785) (lf 17046683712) (lf 2214731785) (lf 2214731785)) (lf 104466155454634) (lf 141302345474257) (lf 3293455)) (node (lf 4228128799) (lf 1035941177416278210) (lf 16712016041) (lf 3211591)) (node (lf 10846892702916925472774) (lf 1712209) (lf 1974385) (lf 3506545)) (node (lf 12819243183) (lf 6376104027) (lf 8389615725) (lf 13087506460))))) (node (node (node (node (node (lf 1335429) (lf 123155772080156) (lf 1335429) (lf 1335429)) (lf 16040452263) (lf 14967070875) (lf 140754468831452)) (node (node (lf 5436219409) (lf 14227767363) (lf 5436219409) (lf 5436219409)) (lf 4362559517) (lf 9445746397715736690848) (lf 3375385)) (node (lf 35736342749213) (lf 57729796874249) (lf 136904835670185) (lf 3424585)) (node (lf 11745435815) (lf 53331750363153) (lf 111225344864161882050265136) (lf 3252619))) (node (node (node (lf 10000375941) (lf 126455112319016) (lf 10000375941) (lf 10000375941)) (lf 11879653521) (lf 68725718556701) (lf 141304358887615)) (node (node (lf 15944596496389) (lf 131954818023496) (lf 15944596496389) (lf 15944596496389)) (lf 69823350956063) (lf 129757540286628) (lf 3178789)) (node (lf 15033704604) (lf 876621) (lf 1941613) (lf 3424597)) (node (lf 10920940888539839889416) (lf 5704933395) (lf 1007735) (lf 3359103))) (node (node (node (lf 92918464454789) (lf 136351522422836) (lf 92918464454789) (lf 92918464454789)) (lf 12550824099) (lf 121510330736797) (lf 1157564759124410608)) (node (node (lf 153933775577096) (lf 17046683727) (lf 153933775577096) (lf 153933775577096)) (lf 680003) (lf 1071983720075411622) (lf 3309873)) (node (lf 8338730055520019054755) (lf 1679437) (lf 16175177933) (lf 3473761)) (node (lf 15771984035) (lf 121510599237829) (lf 8121147495) (lf 15033171975))) (node (node (node (lf 918820095555379332) (lf 548928) (lf 918820095555379332) (lf 918820095555379332)) (lf 1564839) (lf 1144037465621479630) (lf 3514795)) (node (node (lf 121506572230805) (lf 139653412798566) (lf 121506572230805) (lf 121506572230805)) (lf 117111478853765) (lf 15638257833) (lf 3375425)) (node (lf 1384613) (lf 15906480269) (lf 110621361574202983892762670) (lf 3162479)) (node (lf 129754184581260) (lf 14564368585) (lf 1153058409375531192) (lf 15033171992)))) (node (node (node (node (lf 1089541) (lf 138548935098396) (lf 1089541) (lf 1089541)) (lf 35737416622121) (lf 53332555817045) (lf 140754468831452)) (node (node (lf 10805715081) (lf 16107044931) (lf 10805715081) (lf 10805715081)) (lf 8389091357) (lf 6913024035) (lf 3490073)) (node (lf 18143888220177) (lf 12101532530700077006856) (lf 7315742819) (lf 3162443)) (node (lf 15503581351) (lf 123709085556937) (lf 141303419363565) (lf 3449251))) (node (node (node (lf 13221666949) (lf 139649252048936) (lf 13221666949) (lf 13221666949)) (lf 1080961229026295952) (lf 139103322218715) (lf 1153061708313116862)) (node (node (lf 46730922074117) (lf 14227767375) (lf 46730922074117) (lf 46730922074117)) (lf 11732696719070832476190) (lf 108203214782563847118798918) (lf 3326245)) (node (lf 2885984291) (lf 876635) (lf 1639378441399517260) (lf 3440987)) (node (lf 8560118009301034123428) (lf 1744981) (lf 1007715) (lf 3473791))) (node (node (node (lf 109960827576452) (lf 12482797626) (lf 109960827576452) (lf 109960827576452)) (lf 1387137825643986964) (lf 8265136760400524181660) (lf 1157563659344281824)) (node (node (lf 10404369013426501156891) (lf 131955623329876) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1728707) (lf 62129454243881) (lf 3473717)) (node (lf 10773132748219717271556) (lf 6241755205) (lf 16980484301) (lf 3359079)) (node (lf 129205167022243) (lf 972894631594852500) (lf 206716307161192) (lf 16912449543))) (node (node (node (lf 9961593105864873607174) (lf 1695808) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16711622825) (lf 53332689952801) (lf 3326217)) (node (node (lf 121506572181645) (lf 138555109113976) (lf 121506572181645) (lf 121506572181645)) (lf 13758931077) (lf 136904835915977) (lf 3506497)) (node (lf 12148056197) (lf 647239) (lf 140203907735727) (lf 3309935)) (node (lf 7449485359) (lf 16711885001) (lf 8389615675) (lf 16912449560)))) (node (node (node (node (lf 4630618117) (lf 11274813480) (lf 4630618117) (lf 4630618117)) (lf 62126769446953) (lf 53332555767885) (lf 69826975227967)) (node (node (lf 14027071633) (lf 16912449603) (lf 14027071633) (lf 14027071633)) (lf 8389042205) (lf 15772475619) (lf 3391773)) (node (lf 53330676293661) (lf 7969930299079227113608) (lf 109412288176133265261609002) (lf 3293515)) (node (lf 22542605918217) (lf 132505178579089) (lf 141303419347153) (lf 3187075))) (node (node (node (lf 319495) (lf 13087703092) (lf 319495) (lf 319495)) (lf 3557187603) (lf 139103053766813) (lf 141304359002337)) (node (node (lf 117110136348821) (lf 15435874383) (lf 117110136348821) (lf 117110136348821)) (lf 17114325167) (lf 131407277777123) (lf 3408169)) (node (lf 87650737709102135901454371) (lf 1794253) (lf 16980484331) (lf 3211615)) (node (lf 8560118009301034107016) (lf 1531274456545771588) (lf 811059) (lf 10469212167))) (node (node (node (lf 9731940485) (lf 13893058618) (lf 9731940485) (lf 9731940485)) (lf 828761849185206420) (lf 69825498701915) (lf 3227907)) (node (node (lf 14631256219) (lf 126458870415456) (lf 14631256219) (lf 14631256219)) (lf 46734143692805) (lf 66528037642313) (lf 3391803)) (node (lf 11342749859) (lf 14027432133) (lf 62129856929839) (lf 3506535)) (node (lf 15906250923) (lf 1777875) (lf 141303956185305) (lf 12482723864))) (node (node (node (lf 13825851536) (lf 16107044928) (lf 13825851536) (lf 13825851536)) (lf 94905178124557991190806554) (lf 1585320401457250336) (lf 3211535)) (node (lf 990878240020267148) (lf 12027628456416746422278) (lf 16175145161) (lf 3195205)) (node (lf 1368103) (lf 1695943) (lf 9372026984762365821102) (lf 3441009)) (node (lf 7449600047) (lf 136904298930377) (lf 8255266875) (lf 102265050841116)))) (node (node (node (node (lf 9463472261) (lf 11274936360) (lf 9463472261) (lf 9463472261)) (lf 11216124826914795094032) (lf 53332555702301) (lf 14093884496544902529086)) (node (node (lf 1220629) (lf 13893173320) (lf 1220629) (lf 1220629)) (lf 35738356244527) (lf 15906709701) (lf 3211553)) (node (lf 53330676293649) (lf 8560262142083443753096) (lf 16040943843) (lf 3244369)) (node (lf 57727112224777) (lf 132506252353681) (lf 8892402629997261095088) (lf 3441021))) (node (node (node (lf 22541666230281) (lf 116560312827956) (lf 22541666230281) (lf 22541666230281)) (lf 12550840499) (lf 139103322218701) (lf 141304224751857)) (node (node (lf 116560313360516) (lf 16643981391) (lf 116560313360516) (lf 116560313360516)) (lf 4362477601) (lf 1071984270166999238) (lf 3522857)) (node (lf 15235063971) (lf 1794243) (lf 16175177933) (lf 3342687)) (node (lf 1342130966965370923) (lf 1531274456545656852) (lf 1859763) (lf 524295))) (node (node (node (lf 10537246853) (lf 131953878499386) (lf 10537246853) (lf 10537246853)) (lf 12819308711) (lf 15101321435) (lf 3326211)) (node (node (lf 85837127537679366701088780) (lf 139653010145376) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 117111747322053) (lf 13282196226605860044872) (lf 3277117)) (node (lf 1351843) (lf 15906480325) (lf 69826438324327) (lf 3178861)) (node (lf 96768433094796) (lf 1728711) (lf 140754200363224) (lf 13422362648))) (node (node (node (lf 3288473609) (lf 13423370312) (lf 3288473609) (lf 3288473609)) (lf 104466155454618) (lf 9445746397716005191888) (lf 3326223)) (node (lf 6375612447) (lf 1646665) (lf 15638012073) (lf 3227975)) (node (lf 10847144907794660253702) (lf 53331750395977) (lf 62129856946257) (lf 3539313)) (node (lf 16040468655) (lf 104576584825608357357961242) (lf 8389615709) (lf 109961632350236))))))
set_option maxRecDepth 524288 in
private def p2459268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x168a55fc24304fd2af619a833f08992aee1c2858c957313642e74a0789ee1282025c04b140d2ade0c48a0e956b0d642d24aa789222a9a559c491092615ea558c16d09452abe0e28146955b17a431046518f2e194400246f98f0e1be2555c58b15531e343c78776954f15b425f4aa58932170a551c27104b51ad648986b4925324a41dc4aa188922a7e1d483d093330a4c43e47198e320cc2347c68f1332174254ec23f04b12a6e2f285e30a02192a495c92b0d952406293860c8f371e6c48085d0953314842cf4a9784ae17041e74663870a1754331878c952b1d1423c4a9381620322548c41907712a3e2d883b8951b010c545c385061d2a261698527094d1b2e3658725132b093c2dc83b88d77265435d4a8787da178a542c1790965087610e86c58d8a01ba541c11308f11a2e3c7868a8d230324335c66b0d212a061f483cc8cef19dc037466583561aec332868d018d29fe1f485de94fb027c5104a7b81ae03d253cc06503c926764ce86ba94ef199435d4a6994d2095253ac17704d129ce037871b0f2e19d2538c50707de1792537c54f144929b61358a6b831209a247bc89b11ed29a601680bc94cf027c1dc4a6587de178a35cc78f0d71298e0b58a4e94c305c412c4a5f86c2129a52ec4e10945296e0558a3c94b3254423c466782ee1a3c0d486670d79295e32088de8cb306ac16086590d71295632c870694a7010c0d54a51870a11e2389c7130661293e1358252949b1aec3bd868c949724ac3924a498292094a523c0b1148b04740614a4387de177a520c113018528fe27e826f0bc128f60898a329477059c2514a3985a60efa51bc3ed0bbd28d627d85de9467010c06448e78b8e239a518c149049d28be27384a2945b02c41dd405b80b603d2515c54f0c1d28a6171802706d1289e0c182688e2b0bac253465b8662196c38a4a2580ca079a511c0430baa287650e80c49443175450fc0c3143b1e4c50dc74b0d1d286617484a4942f19643454a1583920792509c9ff02da06cc25184a506be00941794a1189b60e141864a0f89220bec27284c2941b0d8c28e83449417100c06a4a09847e094a157c06f055e1b8e33d876d0dc5281e0b681b2940b05cc0af800c94070bac1e54a0189220b9427284a493ff05b417884a493fb171c2e849fb8b8a17424fcc45f075a0f8a112c22500ed27de29889f5892612824f7c9f513de202a4fac5d50992136426584d70fe620243ff849105f6062426149ef8baa27bc3ff85d1099217142e38811101227ce2b682fb13e3124425f49ef8baa132426e84d10fe620242e884910b8a20444f6c56d03121302387c5c50b9d07fe04a81ff00ed194e329870f066127ae10d83890b1927a613f84070c6101f603f807d0581189620384668c4718942d3862293cf16b42d9862093cb13742ea49e3919e190c46549e1840e07fc0da47278f1e1c9a4efc6431321277603b89d1838627424edc1c300ed276617284a093af15642c149d5892a128a4e9c71106612746158827c939f18cc30549cd856a01da4e5c53d10ed272631b89c788c618b24e2c2fb1085270e0ab81ac9383071414049bf88920ea41e649b184fe26c4140490d900e203c4088637121926f60da8139036d259620c84788e9f25943a749bb8c66177a4dcc2930fdd26de11489b582ce06da4d9c247001926c61018076935f124425049ad82ba09624d5c1711353152c25149a782ba094a34bc79d0d2d2696293859e934714f425149a186be0d74303499f8ada18aa4cec6650f21266e17284a49333199c3c9499783fa01da4cac6650d9d1a663358698930b26144c5499382b2094a4c8c5450c11263e1d583cc8cc711e43318744931b243c160498b88360efa349c7990d2526164c285d2931308a443b49878a961822360c7990d812616485878a9113222400649838996173a4c0c5bd079525fe458807692fb2144006497b8c6e21ca4bcc4f7108925de13685e292eb138c2ef45e784e213f42f349738dd6198c34580c292e308f44b7c3ad0b8525b630e896b928a1d024b4c23d04a5259e11e825892cb1ea43b9496380de0cc433b89618f321c424afc26d12bb0fa42f143c18b7a0f04252495b887a0f324acc4f50bbd2436304860b0a7624324abc4490c15255621d83cc92a7138c2f049518dde1d263a58748929f24643ba494d8b0a18744a5c9450ee51d4e3c78752929313f425149478836045c23a49458f521e9a47bc8f704a5250e3c7878c92831d3c258493f8922139c260493d896224ee489878892730ea42e149378892183249ac3e90bc924ce220843106891b4e33586d292630ea41f1492f818a24b6365892b8f3a1a22494c72b0da11e063c085ba924f0524251492580de011433a87970cd9248e05b82588e0301640f3467f8e02198603786610cfd247627a891c92430b4c1dd491f8a8205c4251491d8a82128a395c6670e55246e0f381e30276074248cc79d0f35245e1cf8484922b09b42f049138f521d3a488c5030bc1243e3c686598f1e1baa32bc0050cb2195a378c66b0de1243621984450689242e3ce872492130ee4483c09f04b1241600283310cae1e1c38946cd8cc61b32481c79b12031e743c548ff8f3a1b2a362c6750f2e1b1247ec16304a523ee13c81e291f3048c03b48f782b205a400643418682003220fc381083e11e247ac2e50795) (ReplayFast.packedGroup 6 0x19ce3cc86728cd31e5c33446d78f2e1d9a09bc6f3026d0276379809c803b1bcc00e46bf8de61afa352c78f0e0d19f63ce867c8a2f1e7428b46798f3a19e233ac79d0ce91a8e3ce86d681131d2c044469b8e961c2a342c77b0ef11a0e3bd87548d031dec38441038f52040a2ddc7850b7519f63c185ba8a2f1d7428b43ff8e5e0ffa198c717066104de35281368cf31a8c09b41038d36040a04ec685013919d6341809c81131a04044406f8cfa01ba334c67500dd197633c806e803b19a400e40058cba001232fc65f0009285631385190b1e15da509c4910b85168e56085a293bb002450949d184862772486c7fd12191c461b987108cc7135c3314925806a2492428c85710a126de29d8a149367090c4e849ad848226b24cbc4f9136d060601b818082fb00dc0be417f806e05fa1c6c36d07190b6e16182da8acb0dcc2b2456786e6159a22ec37108b9116e1b8845a85bb0b0c16e4045806a011217cc03905f10bde01c82f687170db41c5496186f62aca499c2b30c6107fe1bd81fe8f4f09044d342f385960bca1d0c375074115d61bd857488cf0de4233457786f615da2bcc37b0af115ee1bd857a85fb0b3417e479b81ce282a312c3790c491e3617d84be8cf719ec03746e38c3e1614108861d0b0a040410c82ad8dc60ab239bc45b0662258439b46558caa0012392c04703591b560e381e088a71154318427b88321e6a0ecc7a90da9075620c8452811b02340ec886f0b96092457a81d5012a09ea0eac095132d02364998af510d20234563886f01d207640ea80f501a60d1407c82430b960ebc12480bf005e09ec04c836903ae09f213dc24300ee08840fd827304d10236046893283bb12540a3408d95ea07640fe829d10de03a42e585fb056621f456f80770b8a21dc323808d044e026407c8817013e2ae43c4878d0f161ea43c7879d0f4e1e7c5568455090a21cc20c8aed0e49076657a82970ff20764437824303ba1064439812313b907763ec82970ff209ec563824303b221bc43486cb029226cc0ee81df038a09fc06980e1068a00341af8033011e27724edc5e90b8a1e6e3cd860284f72bd40ec87d9052e1fe443782b3056221f403b88f90bd2171404588730ba210643c686cb0f1e05243cf8ada83b321bc43480e9075e092414b87f915f22bd41218ac713b62c0c03281d9068a034c13d49db936607744ed4af990de03a41d7824915ea0ac403b805915f22c0e07c802d017d2bb60a4845295cb118c1cc83eb08fd1c96392886f15be21dc43688670f7e106454885b10c06149c294852b03ca2bb40e18ae5102d276e4ed80f901ea077c069851d017e0d14010835b013526ce0f081e7038a017c00647818f521e020eac1d500be26ca580c1c504f9077602f81dd136726cc13e49db93b6077a57fc1c7028d2bf61cd84808e230cc42b287110f321da257dc9450f112be607a827903bd2b7622a83e295a310043164a058c7a271a074c0e912670a5c3fc492990ae01da074c0e910de21a44998ad110de03a449481fd10d224cc2068add045601641138877102e136457a886903920acc43e8a0d0a4e28140f24add90de01da568c28d109a2b1e1218abd839209f2494c0e910de21a44998539125128362f4870f1207240c301492990de21a45688af48d9702c4229c6cb0f3a1e2c2e885ad0b5624a412740e981d22bd2226c5c7130503a62fd83af01d221f42e285e904862b74439886d10ce1efc5638abd081a17443c4878d0f521e3c3d3879f0c0614ac2948453141a2b64226835d06ca08342f485c50ba21e343c7879f0c0614a429585270f2a1bcc35f878b0f3a21b443387bf15ee205c26c8aed013e09340d5803b140a00cc0f281c500192bde1108ae5844e01da506c5e9053a0ac4556861f00ee116422b855d00f2258a229c40d0bf60ebc074887d0bd217142e8878d0f1e1e7c301852704862b1c55e845315b211341b28ae488a7149c158807700b22b92074c243158e2af4159827d04fe277456c81c5141a038c07380e9089a00341ae835908a6074c578c0910065114e22981e695bb2bd443b85fb075e2b1c56e8adf8456088c03b4add881a2bc443e85e90b8a17443c6878f0f3e180c29387890f521e9c12185fb0b96192443b83af158e2b7456f8ad9089a2ba45124adf853a0ac430f80770aa201642d0809715bd2bc643b85fb075e2bc457ac28d10992bce2a084a895e32b1c55e82430566277413e827f15b208ac02c81c5141a038c22681e7001a0d64229c02308a52bbe02c891a95db1c9436583b9029a052c1d383a512092b4649981c915a2078a575c61f0c06154429385a095d321a4502469d8d3a01ba573c491098d1a7633a87970d392b9650281e695c71504570c16709512b7e47d80f08edb15442c546b18d621aa63cc86a88dc71b8c037467b8eda19ea56ec5d10f161e74392878d0f1e1e7c206809f01de1b2c1dc81490b622b6e0f385270c052b66201827e958f0ccc19d844c8b472b1c2d1445381360d9402c845290a3214449987f692831ea44a04ad78ad614d42d04ad585f60f8a569c05f02ca0792568c05f01d226cc1404acf86f60ddc26245a38b4616941b1851906892b362a8861e91cf17144734acb86ba0d6418a4ac985a60c52562cac509ba13444134ac785960b3418a4ac5903a134c4524ac3856e01da560c37b06ea)) (q (ReplayFast.packedGroup 6 0x129c1d1892097f30fec2e183a307760b4c5f084a70a4e2fe2539ca7307152fe62c2858d17fa2fe458d8c1a9887231400580090ef131060b78340987f15443c64c3d850e201261dc37d09012ace4588ab298731e0c16d410f807e043c0644c378a7a152445e800b0012003261ac0b312f930ce0858a20986300fc617c11901913096153821716ee198435987210716010c58e8c25035130b60588a20985704e41344c2982ba28940054c27835606a43598c25825a0602611cbcf07722f7e1a78bde98430a143ea4c1f834a004c0d44c1d81661d9a60dc6550cae19dc2ab8712983305bc0064c17935a30560b7877a982707bc30f41a78086069a608cb910c99303e2078474981b00d40634c0b813e301a604c14912cd301e0b8896692f725ec43e4c05980623b432188de980718dc31a88d898030db41b9858a97ff0a84084898c97fb0d2c1a483be97f719ac0614bf988521cd433d85570cb5263626c8217131a17525fbc9430ba92fce3ca87930de21d245f986690cf61c6c39d838d08ba11da5fac2cf05a2170a5f9c20f17e30a7c1604bef8ba22fb63ca8beb8cd629125f4c36d06e211da5f3c351077d2f965f082da97c724042c24be1807a006c0d5434f87720d3c1dd4bdf8cb61cd42144a23979e288a5eec02d00192f6e5e7845a97b30b1c16183ba97af04745eac4d9144122ce459864311752f4e43e863510ed03fe2fa80ff01852f4608480c2944719ec5114bcf874a0ff41dc4bcd807e2f2e08d80c6979300fc0624bc78cd219dc37a8655074e0ee41dd834f05b503fe07e80ff0c411a7634e8120978b0dcc1b8861c855717d422c82aa978717d4154855d0c3d2f063c1886a976b20845da4bbf81f226b402f8716977b02cc0b7825a977708f41368b451773095401687a70e2d2ede1518620976b0024005871697670a8c5a74bb196e6218c4778ba3175a2122521c50114852ebe1f688dc975b2d145d5c16f02ba1de25d4c255027200b43bc4ba7974621225d2c84910c62e8e142887a974315642e4861c973f044c5be4b9d850a21e25bfcb7f049d2e6e23b85810c452e661d2840f07712e5e2c5846f0c450aae1558620940f0b845034b958e921af202dc0d700b52536267855912992e4e0558a44972315143064b8f850e20325c6c94b0b092e2e0328a7a971314dc3064b8782ea05843b04b8590b20a1441f4ab380122aca5c1c04301892c564378b1495b7002456d4b81806a03125bfc6d116fb286c0614b7b82be1d725bcc6e7128a188a367c6ff106e0bdc12784af0d061b3a5bbc2a5054e19725bac24f0da2286c5224b738a9618325b8c38d0ca61c6a5b5c6bf0cd62daa348c38508f21a443a64b6f87de214a5b6c5490a6e2c5e41e8b1696d708f40d5814904ae2da604f80c496cf14642ba4b65823a04444034b0b842e047458582c096c709b459a4b0f870a162c3bf87770efa19ac5874b6188ce0f8a5afcb5b16892d763a4877c96b705840ba875c96b302ac20d83b896af124427184a296ab09b42f24b538dd61a2c5224b5182922d125a7c5f516552c2e37787490dd61a943458b0a969b098c2614b4b965a2d261318a0e968f0ba42504b4584da25a25a1c26d047a2d060b88252967f12fc26182070aed2cee3428b3a967b103c20b8718967715442c24b3986fa121259bc38706fe2c8259ac3ef166713ec2f24b3189221a04342858d0b16149c2a884a1097e0b4c597c2f506112cb61f784ef0bc92cae2e485590c3d2ca60b78766964f1a943bb4b2587de28d2576c00915d92c8e2a2860e942b002450a41bd80de19ec3618695037a033413b4b2188ae11644b14b1f807e046c0644b1d8086136c0d54b1b874e0ee258cc63310f92c5e00580090ea92c5600580090eb91dbe35f870c8a2b02cc3b041f18bea187c13b81f10a2a01bc3b78564962702cc07c4b118702258a587c6a5160f1d245834b0d8c7e13a42f04b0b823a2c1a584c5bd07c52c1e02184db070a28cc1dac30f076a11e2582c5270b192c0e0a489069133044c20d889914b52be617d831695db002c4be4adb80161cf2560c04314212ace005888894471cec22d4a1580161d824e9c64110e524361df847905a60df418f489b85ae0efa44cc3850d162a5217cc36f0cfe0be244ac4e309221294251835f05e5224631f84e90bbd22362b884be911701640ef4885842614a44b148838ae2125c292487f8926170a434c247067d20de11a82370cad206e12182b304f91ff6023809a8fbb091c14047a98b820f423cec8b1038a072400488888f330b2c1e847978386071438480768f1f21bc0e480090f0f07143ae4785900624323c1c4dd14450d161048a1485fb0ddc17e42f986de0be217bc36f05ed0be616282f885ef0b1417b400b80160d12004c00906890036448800c8ef7222c0064779913200323b3c7dd00191d8644a800c8ebb21a40064755906e00323a5c88d00191cf63fe800c8e5f226c006471790360032385c87f00191c26442800c8dcb220c006433f867e0032166c2cd00190b3e167800c866b0cd400642cb85960032168c2d10019197e372865e8dc31b9437046af8dca1aba350c6e50d4119be372866e86631cf4198406f8e7a01ba002c73d00091ace3c386b28d571e1c35546ff8f0e1bfa383c79913a519563cc86548def1e643b046f38f321bda36dc7990db5) (ReplayFast.packedGroup 6 0x21642ea878b1216154c39c49218e261bfc17b4553909a0a543fb817112ce0aa604f82a918690066042873910b2006442f884d052a1fdc2a0817112ce02cc61a8495123e315c25340198fae17543c88685109a085c2c6878b12161e5435f8855109e1ef42a985b10bfe17ac2f683b7077200641a480a30e321c4c32f86f9025a010c16d4553909a0a543fb85fb0b9615f432786470baa1e2c48c860317fe104c2a9476584a6096c1208c348aa71f5c2ea87910d0a213410b85850aa216341be84690f2a19ac42a884f0f7a215c0b88967013e02cc618897d0eca21742a9855b0e0e258c38e810914660e2a3b2c49502e208f40c684c7028e070453d83db0901021639c80850a591a8604f83be8a5b0a243ec40858e720214105c289051a20ca042c739041602141d8c28910e10cc629683310ec90aa624a869e810b0a242ea878b12160a3c3fc8085024305c44b3809f01661a7c24a875c810b0a3c433886d10ee17543c589190f2a19ac2f786030832104c21188730c7a21f4605808381062f2438c86a10baa03fc0908a20810717543fc87bf10da21dc3c9869b0f16242c3ca866b0d7e0aa401f80c9010602140d581490a82259c059875d092a248425183b109ee0c3c43542a98baa03fc3c489450b8a316415485618ac2187a62cc69d1441315e2cc84f7144a0bca105c7390512082c4384c4d88aa14843184c4b900e02cc3bd4c2f80860c325ffc42317f314ac3014bf3843202142c64bf186da0dc42394675858e0b0c1db455786da0dcc2c1420b851e17543c886850f162464485857d0bde172c2fd886d10ce1efc437864f0c8e1fe4234817112ce027c059875d0256125434f86031442104c21180fb041a1e0c435846307d612041be839b0b062b0c03b85510316070410540fb8baa1e4434287950cd61e2c2c68585010a155c07d8783018a0e2c01e86748d3f149c3008a39094d19d638f865704760e9c33a455782421a7434f85570e0d2f8624884e509452ec65c08bd912c524864b384a7013e24824b8c1610e2d1ce60008815176225c439c4a5394a620525ebc3eb090525c64b88816977f2e242488a0f05f612fc0c7857692e320b45c8897114a70a144094971905a20a4265882709222e24306854912e22ed239cc7390c1620b239cc823105a2e4439c8816922f010406447398fa60a144098739013e02ac5df87f28e7320a42ea878b12161e5433586f10f12251441687b9103e172c39c86110b8a17d45e182a301fe19343108469144601f461747398baa1e54335882f0c6e2914412400197622dcc4318c4d16e6000443d46a78d4e054a000cb7310c600041428c0b10911cc608c865c80032ec45b987ef0002042451045f9892a0b42000cbb116e6234c39c85f90fde17543ca86bf0de21e244a2886311861f3c48b80010bea0a8c310861f08aa1cc410781f517e206a446e8043090a0e6445547318f16242c3c489450bea0a8c31087950cd630c45228a2280032ec45b988d30fde218c39c85d50bf20a1442488c511e62fb446e800103d20a1c407854102e229ec4b3848501660e641c9877905e617de24a84a68003234c3f785d50f2a0a14424878b121619ac35f878903b2230c44b87cf14a6003c01e80c90222203c000820d0a8205c43bc8a25092a247c253800389ee0bca000c03d019204440008003186219842fb86690e622f841dd83bf0b720e9421482bd064e06f2529c8d30fde17543c5890b0f2a19ac61882851092294c1068c4b0a8205c40f38027017a05c40f380271186225c3e788d3144a1de40958495178e129c17f82f294a71fbc2ea87950cd630c4142878b12161afc143880f11861f3c33486a710921fbc44b817112ce02cc3bc812b178e054c5294a7b88c201dc02c8a7a922f1e2c48587950cd623142d585c50b8e0d3c47988e50ada2f5c519811d11ba118c48b8ac30c5d2f5e479856d0f2a19ac618857d0f16242c46187cf0c52118c46e811d17322fca2fcc863050a212460587ef0baa1e543358c3110c623ac10b8287101e2ffc14288490f221a143c5890b0d7e230c44b87cf17ae05c44b380b317f117de2d885f70bf20d3c38c4c5597da175239ccbb116e6218c39c8c4d90f6134c472849109b223ac264891f18930a144244c4582262e9e0558a20825b06ac09681a88e732ec45b988d310c631143f78739174e027c0588c4b1091307e0ce80c6974f23ac2ea87950cd603fc479863d11ba291443d40ff8f2a19ac3c489450b8a03fa39ccba70fde1ce460f809f0156028c057880f189203e2625cbab12cd312640788c3112e1f3c43d8215041e197402f8c4d0cad307e47585d518921e2c48587950cd61e244a288c30f9e237431e887b11e630c410785c50bea0a8c51186208e73302c47587ef0baa1e2c48587950cd61afc3c489451186225c3e78c4b11ba18f443d88f3050e30c42e285f50546203c310861f02e22f3c511856112ce07d461180b308b6307c1d387790e7204ac32b4c5382262882628c1f503512fc608e8bf0989f06040d44c4d82561de2625c5d518932fb443d4c4596e6218c5d38b73188a21ea623c5c7095d31162be8bb116e61fbc46985d50f221a143c5890b0f2a19ac35f88631186225c3e785cb042e2ffc3278469050e203c0b88967013e02cc6188bf98ef204ac120849517f22e2c62185390b86))) (q (q (ReplayFast.packedGroup 6 0x31c3eb4135930e33a42eb8cbb109a18fc319886510be216c3de884f10aa0fbc1f487d710a6216408e83851a0a32d409a82d302fa217424884a1094a149c54b8583075a0ed42e18043027a20540b6897c82fb0b541698855109e1ef465d885b130e18fc42f863310ca213408e8d05196a0e142e48cc3102a05f43b9877f076a244c37883011a1212bc2468b2082fb160c2938ae0826b215442787bd1976216c4c3863f10be18cc4328ce907de214c1f48859109a1f5c08e85d71a0a32d41c2845708b2341c6618815026a1a04342830f0b1600ec0be4135902a17241c2811d0f7a213c42a86ed0e8e342423c865d0cee105c35987070be21234381830f007604d425889130ee6162c0bec20d136904d6346817d026a16ec1d980c28e07123438186a512261ddc258858b02ee08340b381ae9a1b244c3814d0790aa213c3de8cb5070a116442e8d070dda342417c83090d4a1ddc2c58583042e149c40a8d0b82ce2d5a684c2a504260b02683c6810d0a0c242c5821305f132d61c284590ab215742aa82f91642105c16a8479196a0c22682c385023a086c02083b50b16156430d885d05822cc437643b58efe1ddc3be866b0d4a1d241da80c899d3179467485e51a0a138c42e4d0585fe261c3198865109a32ec31f85e510be216c25582fd1a0e115464c88590fae330c6824d078ab20e1427e8815042e33c43be874919de11da682c4fd1029340e1d483ca991317cc4b1446f842e0e242378c890cfd340633b86db053533fe01d820d035933f624b85c299f710cc1e64cf98be61872588c389162133de27a85e0947b02a451e4cf580620bca679c4f10bc1337666e858a92a318a43158455053a11dc4a882c099e30e1426d858a99df04743eb4ced8866182a675c90b077133a627d885299cf1dfc672c66b018d338e08e82c099c3047466fc043018d33763a784ae99b710dc5764cd9841215d265dccbb19b2215c21f842f0a762bb266cc6410c11335e136883099ab09bc40a4cd38c822a1a668c63f09ea2452667c2f1005a12a2666c3e711e9332e3ca866b1479332608e821700860e1426d80c90d1a1a2c34286eb0e8a162c160861b08ed331e01782d09953215c2198ca8998b18fc48a4cc3899e085c08e8b0b161e0a742a8855910ca3306319862a997f13f42f04cbd887632ee320860a997305a40ac897c996f08f41368254996b1a043a34cb3842e2c72658c3e9079d32be0af8cad82e60d0254bc8570a6e1524576425784ae2a5c1208ca4995712442614ca9888a2bb2653c3e7079d268e27c89a2994b0bc41654ca385263286144883098e30a246384c9f8d0a1bb2624cbad189132764268b5f0415326e0b584a499330fa44984c9784e2323a37ec6fd05ed2c063bc822d848e2c02112c22d0449325632285df09d2140417e4c9384de2a1a647c1631411321664285d910f6323c648c2911091323e1d780d914d308f45348b4499130b0434186ec990b32246424c8d852221ea645c0530ce619da644c87b052231dc424467f896212bc0bd867e990f16ac5ac4c8591ba13d427d84fd11d622ac44c882c8cff19fc17b4c8397f61cb2053c03d014e0322640c245059531fe1728c7b094931f6231893098f716f41e74c798c3a252c2c14c7784da2a1a63ac68b0e8931ce342858c98e30a4c14a88310fee1d940b7815d12f931be1df8b9905aa258a577c56b15dd31b652580c498d705c45794c69892a247a633c64507320fdc2444c6581560444519496d92da11ca631c80901661d2a623c419188e180a630c6810e51317e120876092cb0e2408d896498bb0bec25f84c316c2081c1a1857698b720e4277884297932d140b78b8b82ba0032189c4850626120a00cc7390032132426984d91716217442f8c2517912e2e39c8b8b041531662e288e7115a0e641f58a0f05f6063418e8315004a0b2a62bc2e90595311e3cf8727077d2e2e00c84d909a613745c5873893e7228c4f988d6984b124448f4bf3914e020c4704b8b851221ac43a88770a82020e0b88be080331ce404180191791154e50788528033020c00c885f0e72213414a87f7180e30d40ae80070a82125448f84a709ee0bcc19b8b8a8033020c39c88590baa1e2c4858553003216c42ff8c0b0771006604187d710b217543c88685109a085c2c6837d0b0a1e2c48c87950cd61afc3c4894510aa1ef400c873917fe180c20c885b090a11545f985c50c420a942ac8c25181630c25f9c85b08c62192041c7390106082a5ebc02d068114b602f875481071ce4296808307621ce253dc0b3111108ee11d83a70cf91a9e0fa81ef034919460f78710810b194435340838baa1e2c485873901060a2404248b78ad618a2111ca75034904861b9836f0916124462388b681ff02cc37240fb8f6e1fec4b14085851e04843fc40838baa1e2c48c87950cd61ce42f780190c060a2414784190826108c43688670ff221cc605808510ee03ec041887c81f721bc2ea87930d3603ec29a80ff06fa0e644358043061e0b4c0b88493094d03fe2428ad7044629ea07dc0fb090a0e645e040fb88c22e2c58a40858baa1e2c48c85ef0512180c211841318161064439828f0ff21efc433886d0f221a14510817117e6259c059875d025603ec108869d01fe21f43c1886b08c62f5a00cc739010a00645e4c8310526213200cc019010a) (ReplayFast.packedGroup 6 0xbca6ccc26f14e1365e37582c09b2b264c551872e9b270ea44684d918a76183a071c0570062008c0e981db04fe026c1b480e301a9363e0c48caa8e4b0594392492188ae2482025c4ff009536360c484f30981362e05a8aa094eb090c53a4d8985e2129c3068493086611140044cab89ce32aa6c3c5370c1126d624884bf167e0ce428c89b48367024402781b2830f090c0c382b104d1361605a8754998f0f2c66383cc9b0705cc3aa430f861e0eda6c0c4fd12690f6e1ed85e4870f0e1c08f84789aff00bc1794d7d8fde1f5414987d89af717a430e49bd809e26f26bcc2b3138d35de05c87669aeb05640b4800c9ae7061c15b82689ae3089c0238165036d289e1228a268e9f1d3c2c24d6f8312130415c82689adb18fc4884d6b8b920a942b1861e8b13149c2c44cd5822e106c66a4d6982b205a43b349938482264a551c0b31545359e059875c954705a45514d65881a182a6b1c8eb0c6623b26b0c8d30c7e233a6afc8770c7e21ea6aec87d0c7221da6adc64510ed356631985e09aaf15bc3154cd599aa11d26aac54b0951354e2f285e107ee192a6a8c37b06f218a26a6c2c705860ef2567c11d146525561f289548c4f118431641af848a0b32048c1af012206ca25ec0d5050106d6679818909e212f43138acf0b2a06d2646c29719192df627885e513c30f6c67981891a9a06d44f08595031205f4313c5bf092e09a4313857687b706241ed8b7c9a9f12440b6815b059a130a6a6c4f10bca0f6c567c18909e22b3c5be84c30b7e12641348bf50412011c03b4d4b847e09fa56dc80315b53526121849109c6130c59f84bf031a14642e18b57094200c41674d4789e217926a2c8c10a6e152450a4d439182150c2998a1494bf17443c589191216106434f8d3c86cf0d9c52f4d41801202ea69fc5350da934f654786028823104422b84749a77103423c4d398152290269bc1a5133a174a69aca1f0ba134ce09a85d510c134c6359865c9a5f07bc0f584b0933f18d44cf4d2d89c226ba612c4e1184934ae22585430c1934a62b484970f19349e2b48497098132a609a88611952171c2e2885d10ca0ed442f856d0922132409a88610f1a1304429818909ba20521dac13510c213641da8d288ecb09ac3b24cb984522892654c84d1972218c693878b1216132409a88611952205426c84d309ba217c42e88530a7a12444ec84a110b20b4c174860d081a0edc1d18cdb9902170a654c4c9026a2184654885f09ae132c429885d0a96059c5f04ca98a7a336c418816b1346183425485bf0926103465482d304b21a8442c4cdb8a7a215c14887f702ce08a451289a30c1a124c66d4d29826a218426b8552997334a442f884d026a218426c8cb9102934a6264813510c22134695881509a621742488d289a57213465ccca304d631c23b2ccb90ec928ee2488541147534a648f8ca29a4f04d42e888609a4b005416e4aa789c22a9a691c4630c7a18a2690c5c709a6173a68fc3f10031347610681b495030ea45404d1b80e2013a442c21b0a56221263acc75018d34660a484a498cf04742d1c41908e9121e1fb864507320c5418e8025009a023c0488c67090e10042d14d178cd61eca4b5c62112d611d268ac40108cd344e3228a369a23027c0644b8d971a187a687c0a3015e1952683cb2b0ab22e32682c6850b09275e27e85e4929f17a4301894f13ad33d627185e4826b04d4426491184de2442677c26f19e533ae15282a712c5141e2838ce987ea179266bc55d0aaa258a630c021005a06ca5bec4f109890ae6313820905711e8e5be87a2861f31841874cd599d61d0a09ac13512fa218a661c3a911e932ee04f8b7c959b0a7453a81a89207240c2e6497d994609b4638484f82be05cc4be475985e615243a9c35d0c191b3e1c2847688df25145664135997621344c386330c7e217c09a846f0bb6219442d826f04da205441887d71992027c05880a910b226fc3fb46cd99121d12237c13519aa11bc42989870c7e217c26786cc88df04d466b885308de1b365a5885c88df21344c3863f10be214c66182171976216c319886508de1f5c36687ad0eee0a9415387bd109e21542ac85c90b1616141c4838119d219a432e87590ebe1b4c35f8cef0ea606940d58179007a195c05086ce8ea7149c42682910fee261c09a85d90bf6215c0a4852f16e612a4285835d19b51b364c3863310ca214c661884d08de2d2c42e85c90c7e217c2ac87530d9a32ec42d87d7023a0a9c10b87bd10aa33bc33f803f191133be4c381350bb2122c2db854b094612840a482e5049e02c442c4ce98b9215641c483810cfe16bc2468b210c3911be42689870c7e217c4298cc3042e18cc4328cbb10b61ef442a87d719c61b9c37689450d0a2d2c42e85590b922cac311858b0b5e11642374cc399aa04d265ac581162217c430f4c898d721a2c064824d03552dbe24883390a6e26d65ab8cf509410ed60c48814826b33a45b78135130e33a42eb863f10be133426d83b510291c0e2a58d0a8b770b0464f8588876b2174248818902fb0f6c2614135930e33a42eb8cbb109a18fc319886510be216c09a8cef02fa0e145b743018be232220bec4770e9a1d1c35f868502fa15442ac885d060205dc0c48815042e06942c681490a4e2d5a180c491098105f623b874d0e8e1a14335858b041a085c40a89b50076)) (q (ReplayFast.packedGroup 6 0x21bc10b88bd107a0ddc1bc837b193222c44bb83ef113e1f8c26d80431616047414e8b0f0c5e232430d86cf04da2daa6a8c8bd18ee20f25b5cb6b0e9922f645e886e993f327c2c548bd852622f24f8c4e313e122f64c388c48323064445e8d5104da20f245ece3b117a0dd41bd819109ea166c31f88c510de38cc45e819109ea247c0b885bf04a5354645e819106f60dd471d84f50b3621bc31f82931189269e0b589a2921f1e9c0ba87088323064446281d386660cec19e886f052a2b6c1448aed052620f411f89a704c2074a128cd0f0ced074e7208a9d045a38c20c8c8c104a238ec45e837506f6167c2cd86350c8622d4464886f041a064442b82a30fc627ec4878ce2832323041288e3b117a0dd41bd859f0b3618d432188b5119221bc10687e3023a27ec3ca86f105820a74121827f04fa0dec1ba8e3b117a167c114822d03a618343cd8d5104e609a471d88bd00ea29740c84d51847e390412c425184a223146a88e3b117a190c3044e358886183a6a8c8c104a221bc26488bd118a38d42e687950de238ec6a8883d1c8a052430687e3081a0cec19e83330d9622c4224829115b5391619e833b06660a145768e3b067601cc19e833305222b6c7228e3b117a16643044d51917a23146a888c9047a231445a8e3b067601d4039833d0666394442b828705462b6c720825304b2248c13587e30252338c39c820d01de246a728ce3b117a01cc30485991c822a740f081e7004e1e5a128c86f04a238ca727c37706f20f944984e4583c2079c02f87969c7f05c454e4e2f9612131a128c8bd1c5e22d44378e3b067601cc19e837506f20ccc11e8289052a2bb456d89a71c7e0944059879703c207942cc80ef01d6121271fce4112cd269e72280b3134e1c22717c86f1c7e23241bc837b126638ba71fc86f117a230426485c50b9e1e5433584f909ee208444f817106760cf4199828915da2a7404f8e3e9c9b05946e74e4b82ca392601381e69c8f01cc384879702ae0782722ce4104b5099e13384c69c6b171471a4e43928617421ebc3d70b8539060b7815d0e1138fe56787e29c7b38cc4374e3b8a8222f271cc26b191d38de149886e9c6b354446449f186ee0dec4f84d518c6a35424b4c26b12d138ce149883c9c6302cc3844e2f8512215a716c44b086e002a6a9c40d0892378445849499292354a715c4371b5d25267158495129138ae4e08e2b0c0a28fa715c60b02b60ddc1bc8247000e060c0e281470b7a09bc1f18a710bae06ca714c6411bad389e2258e258a9218326cdc37b06f2232431986289aa71254123826f030609a4159857d000e056c27e8cbf13ae128c2528d530c960d7c6cd494982b625221eac3d50b85388e0c380769c4313bc3c64e1f84e2264a70ec2bd0185386e56f854703c5386608282c09c2f1bc46714a4d808606a452680c49c2b03a44384e138f56187a3d2c0b10832180c3d2879f0da61c9c4ca4af987de2be25cbc6eb0eee2e5c1604e1189b21752557c185155d37fe477829310f127066ff8007138207147044e0f852621d2706c82d0526205a705c43d090138260af8df903c9381e422821710251c560af854d0e2938163ea884510722c744094e039c060b026fcc5391bf1380e08e8e0193721f526ffc05913a137f62a7853b001537ee0ae89229bf315340054df7908a2cac4214df585261f526f9c293108937c617380b5079d37be01882ca9bdb09c46794deb8c6637a630483630c15379e43e863b10e5379611f82549383034c43489c09bc70fd447a4de181620ee26efc23f157937760518b1a9bb708641088b208aff15fc2ae847908e6046c5904dd98be6115c30e857f08e5267626c85d5133a2c726ebc4430c15375617887a89ba705c449147dd839e1f726e8c0d301e9373e02f81e69b9b250c2e64dcb9216246469e4dc9899216726e3c90b1329000e25384a306ba000a6e2c5310945370e0e181de9b83034c13f4dbf8a3a09f26dec5330c1136ee2678b4b119936e602c81e29b6f05340a58656960f2c1c46e8ac7048636dc462827f1602034c17780089b6f2b1c12188c513a209fc580805901a60024220854d072a0da2583c8eb09b6047458385d511de085c58785511132203c0218c491b6e218442480b1191233243a288f30d9e11544994db784da2ef2583c7950f2619ac34d8b06977b1e9c5de8778955f091c24c8157155d36d62a38535188536ce06980f69b63072429a85690a4936be069840a9a9b16f42504cd78866181a65ac36d1969308e5ec8c2292430b1449043db89e20f6a4aac3a912a91b8e5e286e2978f2f645e34c6f9a9a31ba511c3711445308e1b88c22961f136c5874c1b86e6306a59bc371166d331e1b98cd696230db4588494d8b922532590c371164124861b8892093bb16f466340fb900203ea025c04b13b90f6e13783da9a9f139c6a74cb98a8e32e2243c501090d1b5629c86d48e4b089c3924dad84de351a5bec26f16f929762488a5c993b25f464e4a078a7e281a624c28918910be601c82f89b57356c4394d2989d634a2696c53d1a5929ee05b8a7a9b5314dc61b488d892e2232576c85715d928564608a1490c304d443046d582be1b526cec8c9001236726d3c29316e623ca0a0c1410321369626782170349368e31f89909b43024c0264d9f885a10e40054d9d9192002c3974d9b87e6) (ReplayFast.packedGroup 6 0x22fa09bc11d0582186415382a50c2e04dc20b85c5052602c406880a1029605340a485c917d211dc0df872d0e5219ac342819a837f02c42e485c50b5628b416981bf06f7093447188e91a5a23ba126cb7311ca23ac2748af2837f2c3c1c48bc70f9a1f245a587c0833704746068acf01922c7c334819f0e360e342c285270c1a040c4774137823a16ac6f0872d0e4e1bc43a286c281a3028408e85ab081a0a4406880b11bc21cb439386f10cd61d140648475033a06fa068c293014217242e280d10ed2093466486bc81a317242e2828501a22182050c5c90b8a04dc04f80b101520a14430829301420dec068c7690e6a0d0c05680d10892202440583e9112103466b08da90c1102b647288eb092e36c2050c11d015a03441498137015202c404f85c90b8a0284659819b0ed21af608186bd08921ffc40484ef169233a2361c475037f1864160419b88d217242e28611033506463268190833732cc0df817703362a0435ec8cd169622820cdc8e3141e22a2050c137014202a4058811d015a034435b86bd0d72286c3a486eb0eee0a145f482c10526186423a84770712066a0dfc57d1966069426481bf150236ec45041bf91c6364c46888a907ce0cec62e4137823a1b0a081c8e5169622aa056c5ad007a02b4064892d049d034610a8217041e04742e485c5026e0a4c14882850576034422a810306fe1b0c04f80b106f606fc3b4c8d1101a112447746c38b5a2dfa0dfc1bf0a9618246b0863f0892202a0dfc8e511a622ac17d8c98820704741078217042a04dc1498291050a0aec06884590b5a2dfc2e28321013e02c4050837b081a11e43a6866b181a01bc33b86c3037e066406340d1864e0c9419085c90b5a0d2c3a0874d128a1b4c3358623049e30342b280a10ed21dc4349866101a2040a1a5c475069611da2d4ccdf071904de10a8217041e04742d6829305220a1415d8b7f0b8a17242d485ad013e02c4050837b081a1cd42858803107a11d43a0874d128a19ac3118c0d018e15940cc876b0ed2195c3608136907b115c22c8b2101f61f3c22487c49007224c3fd8887112e0fa44df47358fc61c2439a88d08fc7234c4078447086a310a39ac7091ac226444674709889210cc2228ada86f70cb4191860b15023582196c8ef172223a2191ca8111a506fe2d485ad06460c9c32a8137837e04da0cdc34b054e0a9430b811d181a16a42d6867b0cd201bc33b87350e361d7c361842b018e0cb419780430caa06fc1c68679033614bc2c24379803e27443b081650e010dde33586f104d20a7406382c10076347219dc4990b7a0bec1f3893116c210044ee43338f16242c3ca86d30b5616b405881d3945a093c1698d1883230a4c14888ef12ae20320a7ca3f11c501d6471850311c1007e00f837b118101ce13785e4803f007c0e9854b1189007e03a826f1162200c0c8886f00ea29c444f814f0ab213340c881d3118a190445a807514e2227c1c287e3023a007c106858b0efa1d2469d860c803f0de41bb807503a6231453886411932200c308833b00e60ccc5b085d7003e26f4384401f80ea05940db801f03cd0cce0e988c500ea0cec19985c111fa20f414288570c1a391c726844e9173327c16048b183a61824462437586ea11e2440c40d0c19200e0e98d9b11890dee1bd88031079208600a8924900701d43e1c26b047a23f2356c0b11c390dee43786ad10ae172c1bc837b0522200c49981d3118a06442be8b73130e110c32646ad850a21ba317c3850b150dae0098924867b0e142668419129d053e4f888b8800b0014356814e84f309ac12d4075904201d41b5833b067a0ccc437829505120a4c56d8aed107a08fc13c828080eb0cec06b836b1c7a01d411f827d0676035413cc0730f2e03960598e3e80eb18bc46087e3032213640c9857d00ea01cc14e827910de08bc0728bf70dd503960c88217047e0cec19e83330582044456d8e4104b203940ef4375881a24021b5c86f118a0dac45e829d067a0cec1998b6b11920a8c57687e3048609fc15e8375107a09f403980d50f2e3904059825886eb18bc460819109b2288472780b111610dae46288bd08d218bc4608191042e1364440836b06760cf41ba837906660dec5f18933119217143f185d5131a1e243ca8791020a042408c8111128a1afc3428adb088612041f5889f008606a409687c30c3e16142c586230e6f17c42f9834d0e6d1f0e0c887c306d615642ae8d3103012f8e42b88c5117a18bc460819109b2064c19d833d06ea0de419985d5131a1e5408286bf050a0a1c41e8adb047a110c2408d1f113e1f8c0008cb30292248a5b5c37906f618c245ec62f1182064426c85d50f2a1bc445a821706f20dec3f18ce3053a18c431788c10322085c26c88b50fc604742ea87950de2338c14e857d06760cf419988c90c9a0a8c576824304fe09f445e883d05222b6c4ab8c2d116122f630586090f36076c54e462f917a20f43178b6b116a19047184b6b90de1f8c1bb8379193222c4234862f117a20f471988c901622dac0c8857d06760dec10b8cc90c96227c1f78b610b7a0e8c5228e210d121a3445c890b0d0a133c2ac8d5317c538ce3198e319c6e2312366c11d042e136c02186cd0d9d35466db871296d70ccc19d833d15b622f441e829110dd243e0b08175059d22f6136890f168918be6a888b50322)))) (q (q (q (ReplayFast.packedGroup 6 0x27c412786d10e562a444f0887293e3007c0a4870115be2d5c2ba49dd93ae15344ee49e191f20e5407c802f06d127764968b2509ea253a4ebc0b51501274e2ec89bd8a9a24b24a7c293105a234c58388aa925f02d417683d2925b05cc493c2ef095123f6646880f05261fe2464c99911e51f0600f8ad90f8122d603a86bd116923163058de90c1238a4460c42f0a762b6a45ac5cb10fa2c646f5860b0c1222d445ec53b162922d6568843705661fe414588608d7b007c03a85cb050a218414889b3116a0acc408807700b21af446a8b730e6b02c403a88110b5616b42068735086e37846ce872d136e1b4c51846bd803e20444e084490c1a1af429d854f01ee367405a833e916b172c1428861048608b42e58291050a218413f86bd15b21cd444ac01f158e1f060048bf48e6b37ac22588108d7b182c30686330a76153c40880d31b3917960e487088a0f0b4c1e944c582ca06c4012832d80420f4a050cbeb0e5901d62e28075014237fa131c4e70989028603a85c510f21f242e2807510f202841488191901a110c306853b0a9e285422f8704814301d42e285c911c60284415818910f20a44406819111d213b469385451a56183421b8a14832301d42e288db032221e4308857d04c619346b241918b8a01d42e488e311a2364c0c883e5087611ec35e41918b8a01d40c88b9d10c106462e2807510f217242fd88d11b26238c12185c3092e06441488735065906462e2807510f218442be819088f70f2c01783cc829f10cc2228a1480eb172423d80750142209c2e285070bae053a283c01f0b9211ec03a83ed11ae0fa446680a1104e09bc2e28875050a098c430841b048620244e089d11ae22fd223dc07507da141c137847b00ea17143088cf3036a2184142864b0afa0a346af450788f60284706447b80ea11ec13784f113c106d60c4826f07b613c40c381b502f913162488d4f009606ca23dc0a1104a028403a83e91046205c1318283881a2dca0dfc49117122cfa09bce0f11c901d62e480750142225203ac075014206fa03ac0750f8202846d68e0c80eb028403a8dad1046209409b840d102e098e2d58de10e5a074e3358a46826f138c0508dad00ea15f430885df0bca205c3258285102a090c09b84910b860eb45b78e25176904de12182fb03a616f424b83e304c6098431284c5050608142bb4075826e02842e485c508f6209c03a807288f7028409b81bf9b5a20a44488e0c826f141c2e480a1075218440df82ff026e209c17e826f19322574200847b16c104de28380a11b5a04dc21e881705221fca09bc6110a0e15f41d484e30bbe192c302849116ae26bc09b85c291630a4c41645078b9202842838827113f09bc6c0486f850a2052283ca8107520f2c017849119b506fe283886f113e24d403981bf1039141e41388a504de141a44fc86f126a01cc35d881c912b209c13789d690df13c4277881c8d770cec0e9c2fb169902862e286bb10c20a342e286bb10c202840e983af11de2dcc1458768900700b43b046bb8b92171405088e30922074c1d78d9304bb090c2e140a18142074c2e488750922138c49a83a904ba170a191c4e31269074e40186bb01421724308887510e202c427181d310e628dc19189d310d621ec021892f003e16b414b87f9049e32740a48b57112a14e42a6800910af117c386c4310e0b0eb46d741d389c6124443880b10afa16ac2d68b4b10d626d402182f514221c3438286d31216074a401c6bb0142172443a887110ee215c1f688731006357c4c8887a900702c42d585ad1005215e05888770b5616b4448887b12ea36ac401ca910e5a1b4c127854102922d5a35dc0a10b8a21e228fc02b06ce0bca047c08f0099028614980a0864713bc1f685e5037f098c00f83ed05f627e427784c50986147c24c82d100120b8c1c7831483370bec24340a1814217242e28611033606fc47788dd11ca185436188eb0522203c40183230d7622ac1428861107b0bec6a44323813e02c4191480391de05245ab85390a9a310c22f83ad1b5e1f2235dc5ad049e1aec65947c9850a21823e0c64112e91dae142885a8d7b1d841228aa4837f2dcc0cdc0a10b8a066c30a81bf11b6110c35e41bf881a02842e485ab0b5a0fb446b83e9119602c46f0872d0da612440df4615975e23ba0cdc40d0b9217140cd861511de2394148880f087a234c67a8b491156040e02181028d8719144ac4615888617242e286150d7b0a4440646158c8225d41bdc2911011066e20680a10b9217142d585ad11ae236c46e8291100e112446580b11bc21cb40cd86d30b7a06fe271824f0a96249a0cdc9750922138c30285c3094626bc09bc0311901040e2d580b118da3782068c5c307960f340178c808143028414980d0814306fc09b80a1029204742e485c511c623440cd8a0111521b3426d83850c32185445c40d181a217240818b7311c9040e09b80d1014217240a48b57049a152c1918103013e3322126c54b0a8223aa0cdc8e3033623a20dfc0a10292034410b85c905262dcc47288eb0337150452e413781a202840a4811d0b9217142d580b1052604dc10b819d01921a244858a2d05a60dea09bc11d016225cc2e2811d052602c406880a1029605340a485c90b560b0415282a7026e1d343a187470cd6242c3428c0d159e032458f8a2d033e2f1c1698c01049a) (ReplayFast.packedGroup 6 0xcbc2974cf78ada348a679ccf71199330e1f5843b198521be31b863d11d51e161498cdb06f60994148846900ea21bc31b8c6d12ae1e12437c5c711a621bc4724ce9804202ea25cc11101850dee132837b10e612e461449f389b227cc46c44b985220a144038ce910b50dee66d837b04ca16ac25c8871102e02c4679887b03aa2a4447e828d0292242c426878b1382090c159827f0baa2b1c3ae80d30992249c58a4cf380ea33cc2ea85ab0f16242c685c2831bc133ce26c8bd3132221da25cc26509720a4c4168291050a1fcc40a8b730566112c21b8ac7176912e6679811d19b6171c1bd8265052604dc25c88d305f602c45538bd511d533ce66d837b19e6099267bc8cf05f62a9a679c11d0b560a441428b73081a33cc3658de10e5a242c335878b1526067c2ea4cf3900a216422584370f3a206a674cb731382090c159844b086e225266dc265020621e4666c103052623bc148828516e62034430844b086e285435ec1c910350dee1bd86bd1c1930a614988dc89730a4c25c88aa8d9b0b9c1e946bd8d9a0dec35e88dd052621ca35ec5c704ca092435e887b10ea12441d4825d17af082c42646bd8b8e047435e886f09722292437c491075221ba550c00b0e1521be149828504ba218a35ec5c7026e124427289d914020a4c142886302be153429c83a90d7a3332366c37b020637fa1bdc10306f6205c366882a8ed70acc43746cd8752171c41384910b86090c437437b8ed60dec13283af0d9a171c452887511ae336c08e88e113ca18d43ca8b230cd6112461446cd82061b3443c476b86f609942488aa110e60ea42e182430ed52a862488aa10752170c1218245109a1d74178828b1b161fe2550c49117ae0ea42e18aa119cb18d44c84aa198b217543ca866b19b6229c5678245013e02a4006880b05e22a8266dc11d05222dcc20684490cc61ffa62cc4dd09b2229a5ebc10310f2040c1d786cc916b18d459146cd8bf60a443b48b7286f71b342e388b510ea0ea4666844906f522d613283e704920bec498846505f60f9c1d482e5199a13941e784450892223456146cd82060ea41f382e5199a0f3c2228433142a3514249887f094e09145eb45ad9b822852132c07510fa20bc13285ad1191178e62c88ec8b5b11a403a82911632369a132c075020623c443e88df023a09942d68075020623c447383e711aa0a4c47984e50922178c1998e1111d9178e6948d2d0922281c1748d9d190225ba132c07510fa237c08e810311e209942d6c8ad097313742ea8043067733943ca426580ea21f446f811d020623c4132833b11aa02c41498a2111e613644c888ec867701d408188f111ce0bec1d4893116c2100447a426580ea21f446f810311e2239c2d6864d0c9213ac13288d50162291c34488ff049e14f40a48be084cb0bec1d4833b0b860994261436394220d66315856f00ed040e25c8359020622d465f807506b2040c2f1887d06c6090c159881b04d218ac10281408d7b090c15987c08bc71b341ac81030bc6172c14986bd0c292c6646f844310212c16305853b086e2aca366c359020632fc1ac81030bc213241248cf709f62c143668df3130e23aa366c29316321b344c3882c9633261c4554b05820601d4149898711e51b361c2811d042e010c4a88c890aa21ddc67844b986b2254c081c4b90bf6040c1ac80750b56169c3668de71b0221c40588419152223f41b1872713821e7c3ae860313a205944ccca310a4e1c02366c293097301d425c8cdb02060d64366863309fa0d8c1598b011ae2274239ac49102ce1292366c07514ae366447988ad0c7e2c646b1838509fa047403a85ab0a96059c25482d3145a1c9c3a28479081a369a25cc3591b02040e03a86cd19e61b3467484b9052610644358103102d12e639a86cd06b226642fd829306c621c412182b3103626cc1348141097224e24ccc3590d9a0a4c49a88708e6b1b3403a89988d9b33a41ac807514ae1cd4319863910f620b44558d630522203c3668455160a336c5858363053a253a582c3e9126a24c417e84bb12660d8a39ac07514ae33a441788f30e6a22b431f8b1919b6010c6b1811d0522085c26d838510221124644860d0eee2c12679c2931bcd295e6798a5711e533ce319863b11b933a61ac8b348e6b172c03a88f316320a44408828510c2274402c87351b4d336e46a863311a532ce2b684c0993f1b4450d8a4698db261c4694c5d888a2c52614c8a5101202a45194bf7878e12a4250813f0b7e124c5f1c00917e92ebe2de83c3094d2e8e2938d0a973b10f45b7c3a91999007e00f8e2c96d7007c7114b4d803e386a5a4c01f1bf92c1e00f8df895ef007c6cf4af1803e38224e0c01f13812b7e00f8d889587007c6a04225803e0892552c01f1851002600f80089463007c57b400b803e002a508c01f1585273600f89cc93e3007c56f49b1803e26c24e8c01f13a101de00f807691f3007c47c49e1892215044ec435984de0d624eec4910945249e2a6892693af10dc4e9c53b1b3903c607880f90806035a1acc8b506b20d8e2e58861193a2e8a1acc01f116a23f403a88c904860acc40d89c104fe27440698bf500ae22544e980e706ba0d8c1ac80e315e21c024e9c01f116a23f44e0807504862324159827f01a622545fa89d100ae26cc56385ab0b5a274c31589d713ba21ec43880b10a9a)) (q (ReplayFast.packedGroup 6 0x3ce21b80f29c5b27c43264e2382ea1de2710c65d16ee382610782c09bff0d7468e4c119822182a458c8b110250186225806101f136660868474974b328c5d24d1d9a5a14f4179803114b926d627189b4998b18fc2f04b0f9a8618320acc15902d21d8254ac16f0ec100962d582d3004a0edc18e872706fa2a52401c99304aa200c1294a6f893234724dfc02300620c622cbc60b0b2e18324ccc0b7137d185e08e8055102621147038b0b0c2e2c3a191c4e9198901d605c8bf480ab01d419185c70fd201544cc404b8b7e06240258d9880ab01d43ec80751bfe382403a805514de1f4a70dc4451c2129be14882850fa21f5c1218aaf158e09fc53787669c23002400587669c130acc7044e0f805e129a706c1c300ed382e049859e80ab01d419181930b96092413980550fb1369e31b8986813314e4253405580ea37fc02a87eb0ada2a9c1428da70fad015619180751bfe085c26c82910baa1f443ca86bf050a1f5c159824304d205dc0c7818d034a06a403b8767029200ec02a8ac704fe034c004854d05de289401980990f360da2704c2850fad37fe19185c500ea1fc21f0c3e10c6137f623286309bf30bc46f0c173094d36ee47985c911c926a60b389a897c735145f047a18b56169c3d0872917c6180a6d8c2f10eb9220e0e48882864701d419187ec9b5f02642ce4d1d831a130a4dcc87f17810c8e03a87d9064601d439280750c6626e25f1c3b70a4e347257bc21719e12bd621b8d9c8097139c02544f189e2275e1f68072864701d419187ec8ca314343284323864626624e1c60b1bd218244eb881086470c8c03a87d913730a4414287d10fae2704121860b1bd2182421b853b17c50c8e191899980ea1c964dc87d8864718fc392807506460f563f885c90fd10c8e191849109c633d403a87d9050a1f5c596824307aa26d2392c07504c21f641488293050a1f443f787d70977090c13f89c1158e034c3b38e2700110cce31b862884cb10b457b410387d613cc17d8b09098501d603a8103066612ec4cc82651b5e171c43a8137050a18dc6bc885c8977239c4784333933209940818075066623246d784c5056612ea262c24915e912ee47e84bb133e118c31885710ae623e426282930119131647e887b050a218c1218b0113a209fc02f8047044e034c04d8395188512ee23183e51262062425d8631056e284413088f9044e1c9470582cd0126270a25dc43d0ae612ec03b88f9044e382c2628093059a055c0d84daf9b5e21e26a7c6371bad0f7e1ef8ccd85220a143fb4999999a171c6a782651332235c439829105260a1440388dd10b60acc1218aaf04fe2b1c537877a933333342e38d4f04ca266443a813705220a14404885d13820acc1218ac704fe1d2c537c9d101a605941138a6f001126666a7826504920ccc0c4899905662bd657a8bd797ae21ea57ac293050a218a4cccaf5133e02c466688fd04ca09242d585a71b6221ec0ea84191522082c0a48727109a1e7c4e889990c0536c6058811d05260a1443189d11602089c0b28047036232ae2648a20933f21c414988d286672bd46a7899f056636b46558ce5066536b6438828510b1267e6a7899f04ca2bd46d6833319572adc13243df909a0a2c3fc433384ca33341ef887710d6135c2ea84e709220cca1efc28504ca062466684e7092232ac19985d519520f7c12e4dad90e20a44142880510b2090c40d8aaf04fe222406989d102ca1e741138dac999b040c43c8ccd1a9d36be14988ef06f30a44142880d10c20acc1218ac713820de26d6c54f0e0136ae21b844b14290de64e8827f044e0de40698d818a9e28526a4c537094d2bd66c085c71a9236ac43a83a90922097457a4dab852635266a482651b02171c43a83a91b35369e1f089329b3f111452d4d499b02171c1488d4911ca20242248b729b37139c24889ff0b8636660c481af19551f8e1d787090fc5360608188790526040c43c83af1a9e364c6c04d8b990236262e18495059536064778291050a20343b488610c1a153c29d8a1508ca36ba44ac0d31129358621b860a9aa711142198d9c9a9f01d408188f110fa0994473818909ce124450788ad1aa6235414988f30666175426b88ed1a9e268a6a9c075020623c44738d49892209940c484e719560ea44ff81af0b852bde21c83e515ee002416689309a832b0c1e74d3b87ca2f046814d31875a102a693c4391a05347e04f87829a3b0b4c4d740d188760ea41f280d094b70024005877a94972d645258a5a9a330a3442e4cdb852e20225e0c2f105d624be00582ca8f0b0ea412e476b888a28aa3b1c7930e9211ca283c4950b850dee175854d09510cbe223892e84cb0cbc40b8293065e0dec1328817105a18dc3b589c6865f336c1bd8265065e141c43880b11782141c438876310f603a423183eb0f0a11fc316839b14211e161f584630b8e21d417d83e30b7a141c438863d10ee136427283330ba91d8e23186370c5a0acc426828b1bae1fe2283c4630b8e21d41f2893105ea0bec435804309ba1e0c4f2809f01521e4c3fc869b087a141c185432f85260dec2348cdb0f0a0cbc13285c710de1d8c4c88cf711c91d8e43789c7056610a6142885e865f02c42d5821709b20a442ea87950f161e44149866b0d7e242c3428c311bc228b41a7878317ca1bcc37c871d0e661d8c1c584290b1a) (ReplayFast.packedGroup 6 0x5241d185b1136e188452d84551c55028675980b117d6028414e81d3050a04d414881b70462368c40541b79d6602c40db879c83732b6422741b781420aec14882a5054e0a740e98eb3023a0a1409a80b112160b1c235824304fe18940db8389148a1a3434586850e8a11e423b840d0c36162430641b7850a04d4121827f136608b440087b7121602c40dc814904261fcc1378b7d14e201dc518873d1416035417e8047036e182c20485d707c511ae0e980a1050a04d414e82319c4e2704121889504fd06e64858b9911fe371c127840d082e08c42d985b70c1a331c13e8bc50a4e06e428b8962842702c4664814d1c5902860e98eb301620a440508beb023a368c40587fb10021edc10986e90e860b04607821b1635084e6d1880b023a02c4109821b05821bac34580c9163e01043f9826f1d31084e058890b1732202c3fd88010f6e047475f87f304de2df440485591656188c2d885f11d3211641a78963070a133410988b88143074c050846a843f1b1410f446b850a3a0409a40a183a63acc08e8285026a02c42dd8e4f17d602c423580a117b111ae6e1811d08d61ba43a18c0f16372e6c4cac417070211e2235c8ff121611aa2ddceab0d161bac16082170f7209bc5388e9688d702c41428135048626540a48ebf08d62744113854b0e0111ae0588b991b8604742dd840d082e1834293846b08b22c6a2ddc3b9074616c42e18b2b0922209a235ccc71d1e3a34109846b0b752e6e68482c11d1e11645cd4beb97d61eca75fc0b11d7b085c75dcb5319c526565cc824f132a16cc4f384170c3e3ae622c8cc69d6f034c7084eb58926128a759c1d305221f4414281351d63270473c876681e7034c07980f700b204a2757c74d08f1371e47f8dc683a7074c4cf81d30e4a0a4c05888dd17de23ba756c013016200fc0218e2d82962f1a67fc189127d2c6e52386870d16251437587451635074e75481d28f3b1a2452241d38f3a0a144308291101a074c0a489d100b226dc64fcdab1821074e3ce87ed11b6074c468497f80de187a3cec79d11963aa44bf4c238c462b4e2d885f1184528b60648cff058125fe3f3828510b61b2c0a48291100e274402c8e2c80ff01fc063479d8ba21e5433582910f3a1f4452388048f3b174414287950cd63ab45168ad3104626cc4bf822700b23044225843715661e7429d81e295a717443ca866b148e1f4c60889c1089610dc70887670a7607245694a2d852217443c5890b058e1e543358eab0f261d243788c9f0fa22014400811d152600fc5168ea9881a3042516c11d023e37743658db71c410b1e16382c3110e28b43ed4c9f9d523aba0e9c0b103a61cb464f89949d5f0a1443089c11cf21d82754c2850ba23aa43ca866b1d5b09243eb8a471ca13aae3e28a470f6938de2f984571c6e1882754c5d10f2a19ac7544223853a0aec1114ea9938239e43b38a4711113a9e0e987949d4b13ec25484a305d217e23acc4fd0a96059c3ac4d4989263522558c4930a6e2ac267dc3ab19f5019e29d81c9136e078411380669d4737946384ea193821d7274fc09f04b53a760b1825a9d3729c441c4e9994e21ffa74bc4fd0a96059c73c87598eb212a26ccc4930a6e128a08fc4591b3101be160847903de01ba043c11f0582021c23c49a38a96059c30684370896268c58b4e7182ce152c3068dab1347124c4c389a30c99370e1b983710c453456342858a844308846e14c159896305412d477195020f3c17282fd1a2a3262197c9c10b820eac167827d065e072400447118fea045c73882c08acb091c2e143839622159438887710706198274ac43317813a4e2df87c09cb3156472c4e9182e61d72747ccc70602187a746c6230c4217cc6634b1b97360b02052c0a516352d7610b8cf116ba2942745c559042e116416088b90dce0e141c483811226251433f85af1c252de610b855916f20b02744c63f12b13a1e248824d09461284742c17302be0b2a741c60b1bd2182421b8533156539fe421883909c639fa740cda3138239e40064e7f89b62cc2448c8431122211273ec63f1a56182c30484370a662c5a73dc0d3001139e65b984370896017c0b989b7001132d623c807b01bd1b1e20684191cdd01be043806f196a1b1c10f4a958512218454e89c1152939de0b782589ceb0584733c1750e952dc60408478821b188431185b10be217cc2b1855916e204347334d9f8866367a08ac215022a0b024d5c4e5092226aa739c48d096139c66d18e069cdf304443d4e6d84b61e9c7114e6b8be21c42734c5e917fe331a733c11f0cc20c0459e84731ccb0d241db4e63958a238c26a88a881e7034c0794e61847e170a4b8c17512e1397e1068a610a8205c40f3805f18bd397614289c110c9396e34087909cb3244c4a284b10b5e2e8272bc60b0c1236fc6d5493b9276173235ac6b50969395624985249ca71cac3d84c5d88663172728cdad107d393e03c89d09c8f0b9427b83149c8b0df423c4c0f88ae303a662c5031989055e0ab8a310359390614382850fe91e6616787989c27187c6b5855f1641184e2d78613096119f6246855f0cfa384a46ccde911b214cc21b8a5a9c7b150457ac9f103cd08062998af48283090c13e82690402050271dcaad1c6f0af423a4b7185820d2c23b821516e138ce2a585f69c630a1c1ef88309c5b152c4c38e2d03cd))) (q (q (ReplayFast.packedGroup 6 0x52400987bf10ce21b458f89cb14ba21d414184d307720efc6ee8c330b6a0b4c6db841f0cba07cc25842998466004c08688730da20a641ef891107be05242a58b5710ea133c3ec887101622dcc20686dd1a92124c16984a3077e13ec394886b0d022a3214cc7d908d6162440b8149053a2dcc49584fd053226a4116835d1d2516263fc814910e221cc44c858910d511ae5b986dd138211aa368c10d046621c42be864d1aca1b42395c54f16291b463ec887301620b1c3c5890b0f2a19ac1df89270e561b7460842c78ba221e2025c491009635ba119c10d10e221cc36882c708361fe411989119482205a119c10d10e221cc368841b0ff2103400985fb0fb202c4488884d000208cc0828b7e92232e2414e89108da30434009887310e21f640588dc70d121b4440b872b0fb21b2c43c8a4182ce291c5b946d190e21f6405888731b8e1a24368872b94821fe2368c8710fb21b2c43c80b11b8e1a2414e85fb04622134119824f0da2152c39583bf05a6030c06281050086000443586dd09f627d2488c60d0a922c540698abe842732bc6a44013821a004c47d810d10e2084c00982c70fb221cc05888790ba21e2c48587930e921e543358789128a21dc1dc83bf1bba16c4169801b0c3e188422c841f11ff19bc08988ff0ff119be1df8479019202045fe8305071a0114337872091ff304449386dc883f1efc433886d163e36dc32e8d2d0ac621d2009c911021a084c438828300250a6627e8d5480271f644398299102e02c43df886710da23fc391872d0e4e2514335874514e21fe40898411019211e420f801307120e1423680450be2194c3364a7196e60524523c92b0db9279e02f875c925713f46cc48ff8fb221cc14c881701620efc47f87b1124e24ac5cf87f892571b745b9492785a605246a448ff877216c447f4299829217ec05887bf10da152c5ab88750ab206541df829905a609d46a4860d07be1b762258437162906562ac84cf0e461cb43948913128a19ac3428b2b0c462c7c2d7861308b219fc0ca8cf0853302c43df8867077237742d88db70c3e1b743d88b9f05312446086887310e21f6410988790ba20aac163c6c710e50aae058878b12162e643c987490f2a19ac3c489450f7e219c43683b90b62188430f8b2b08b215742aa838308f2046c16380c4842704343ec887310e2084c2fd82ab102e249c43b8d5f1221249e40b87d910e6084c05889270d921b444a2872b0e920be420d89450bf6219c43688ff0bea17c459e86e105310be65cc87bf10ce21b41dc85b10c42187c22c855d0aaa0be4588886b08f2046c6374927902e1f6443982130162093c2d988ff0f560a0c6e348ff8c3e2cac2a883db10e90aae08687d910e621c410982ab11f7368c43b42ab821a0aac438446d8c3e3ae431042f987720e8c2d8862116560fbc22a8ad510e90aae3ec8873042602c4236884d0466093c36486d1128a286c34d82ab17862d3c58f82f910ea2b045a5886a88db02c4121846d049e1b2436889450e560a0c1dc83a30b62170c595849110e911b612189d104ea17ec3df886700f211b408987f90532270436e8837001e2fd2236c7bf10ce0a0c11b82350b6602c46e3896b0d121d0c3d5845708b2032423c861f007a0e0460d4213816221e42e886cb0f121e544a286d30cd6093c4f3846d01850436109810d133d225610f879d80f201da086c213021a30a2362c54103a5093614a880683a727441158700821b074c10986c50e4a23f4086829d050a04d41498ac7048623ac126814909ea2c0413f89271cf5093614281351c9e0a4c14e8285026a230c3e7889516ed043610988fd03a61b143928249021a22c414988eb0a060a1409a89c104de09346b88778849b09bc5b5410d8492043410788fb1c0504361428135052623ac3ce845913e204340a4824d06971c044e8410d8162043437386e9128a23fc4f3824e821b0a4c46187cf112e0474058834b049e1b24368894514361cac3a486210c462b3c086434b81622fac4f3410d973204341a58e6a8f3b0a1409a89c1052623ac3ce814909ea2bcc3bc802b1c791e7612480b112561e7250bc03d019124ae10a8b1f142e380a3cec79d11f71bac3458a468f3b0924701820d0f3a0a1409a82930f9e230c32e889581622dd43e78897106e003c580479d85260a1409a88eb056201dc3ce88e511d613a4743479d850a04d42558059052602c427a854111f6078c0e4857b0b3e0e7404b88ab01ea2b3c206892a8d8b084c26286c50426074c14e87250afa192c47e8a3f0afa2c944a746c5842630a40e98213049215f432587250d8a28fc45846c58162092410b8b531c05084e0508213052220122ebc5bb16f1084e0e98213050a04d2109c0a1042516ee2678e8a8427270473c888883732c8c6ff8d2c836f182c6f481b8814302840e981b7053a0a8c10981348b13152c7524213852208c440341b781421f9c0e98291050a04d40db8689100e389c4e080b113a2016406181050426296c65689c114b626dc02f8340899b14ec0e481e088d739e41a042c7802602c41dc83bf0b620e9430f855d198e3ab416a8924836f074c0508291100e0a1409a8e270fce02c44e88059036e1ecc33580c3020a084c52d853b136e18340a4840d1b8d084e21b8dd0836f0a444038285026a274402c8e2701620a0c4858dc70772) (ReplayFast.packedGroup 6 0x303216cc58900260b644098d6d108a1b4414e82a3026a090c13f86250cca282c5b946d18026210400e82d9102616246b688450da21fd4055841b0d8e1d0c48583bf05a613f42a58ae08d8f106c36346d18026210400e82d9102616246b682830da1199627e89490a861992368c0d9108a047441d87bb0bf61b1c3a0874d128a1bc4160820d04361b4417f846b04ea1a0422c86230ab21c0c42146d18eb2152c72646c7823a1ade528826f1d351a0608e8d091a0119965b6860d08962c5c55887548b13004c420801d023a211c4fd87930e92303c3ca86f10f12251416c883b106a1eec2c48845132a18bc7548011854e04744fd87950de234243c987490cd611e43318389018e030c00889248c5f0b0410d8b9a8b13004c420801d108e27ec3c987490f16242c3ca866b05b204742be85890fea02ac20d85bb9316032400a866e8b13004c16c89a310250896112850508f20df42b1857f8a662a622b1c5431a562c5a2a1c4370e0911ae41c8845026a17d41518b4f07de187c6fb862118b6154417d878d08aa2c2216cc2d9003a004c23587f51b46210408e81930836107c70380ab09f6211442083ef1696210c2678665018600ec344868b12161d1448644df80260fe4420446b85b2007400988411cfa11ac20684df053a0a8c09a85238c1a090c13f80d316d9137e2068845023a20ec41a87bb161620e42eb884318b62efa235c0131082007408e819305b239f420f83f9053a0a8c09a824304fe09f406984fb16da1834752844b02762c5c3aa8523168d107e4228e07107238145ca8a5087f321140c98e07023a20ec41a87bb19c62c2c37386e90dde20e44a2890b0e92303c23c847506fa0e041c485bb08da210c62d85b107de0bec56483b685b300740098841108e0b641cec5d10f2a19ac5c9434b8156030a16cc01310820074423819304e63aa42e887950de2064c08e82d91c0e211416084d9053a0a8c69b8a7510610b6608e87f50f2a19ac0c982d9053a0a8c418824304fe34ac0a080d3162e031c69482f9808620e216cc57d0f261d2408e847906fa047c3ca86f10f12251441d87bb0bf6338c043820d041e19ec2a286df053617d430f85510b3e1e54335811d018e010c4bc8838832b1e9c60e401d803a1fac6d18194858f150c30742ab847a09ac6b4825285331f4460e823584d6264a0cac7e70fda17443c987490f16242c3ca8699003a1fac00987d5032a0a6414e82a3054e0a943eb823d04fa352c065823500f7027c3da87e1077e0ee41d18e61028a30743b387d1001e045c06f847906a601ec6454299832a1f9c3f6801d00261f5475485d10f16242c3c987490f2a1bc43c489450fd6021c11bc09f077216c431083bf05a6047c3da87db0fc234b43f48e131ad60b545fe82d908f22f1c08b812b183a1f420cac013032908d6206841b0c1a1f4429985431d6d068e3e0860c805300a44df80f9073a04a200ec013003a004c5a187d4803b15f43f387d50c9a068c6b2801c83470a7415187d70486352c304860b1bd2100c6df8e10803b1fb42e887910d0a1e4c3a4878b12161e5435f86f10f1225144a187b50fb6021c0d18b9907720efc2d8861f165611b42a887e906a20b5400e87df092236343e941a3813e065660387d4821b1f4c13c87d4803b047c26c8217034a2e5c2c681f50aaa38dc5884013821a1f644398871002621ec47e84c5003a05240ca829d034621dc11a89c109ea150425185bf092609fc069875d125a2c5211ac877029221cc3ec8871083217a4058886710da21e4163827b0f121e2c293894512162e6454883bf07460b4c1a883310952143427084f71af60fe417e8adc834704343ec887310e2004c00e819510f602c42be864b034608d451f8816846b052420c85e901621efc433886d046a149c294852b16ae21d42ac82330e461ca44a286851742376c5928cf110d508ce0588232846b10642f487bf10ce311c3018dcb0f3e1a243a18775164a1c9c58f823510d62e641c284db05aa331c2c141a3829210642f487bf10ce21b443c82c704f61e243c587930f22149c294852b128a242c3a486850afe37641df8965046a1c4c169801b12c61be425481ed05b61324317419590f6065443b8149098a1b1447e4195829210642f480b105560b1c0d185270a5214ac0ca881709fa2e8c254887505a62cac72983be832b0aac163814901621efc433886d16ae21d40ca8233973237746a841a3883217a43018dcb0f3e1d0c3d5872705f1007643987d910f623f426285e90f4a007440b81a31312149c0b3834a8347007440b87d9016221cc43d81d510f215f43258a3e803b1f64058887310f610646e387430bd21e9429381d510f223f426289c1051a007411a87d90162371c35b81a3046508d622c80fd0b45068e0f681f30346010c4358e911d4908ce3ec80b11b8e1a2458f87bf007b21b4156401d816210646e38689163e1eac0ea85e90f4a1efc433886d0c3e188422b8459046614340588dc70d6e0cc41a88355077e1cb4369824f046a08dc00e88370caa19743ad81ef0d4e158c0fa84df0086068a00ec03d003908ce2958cc68027043414c88fb021a21cc43882c7053208cc3ec80130d8e21cc058878b12161e4c3a487950cd60efc00d88fe802704343ec887110e602c4163878b12161e543358789122621e414c88770466)) (q (ReplayFast.packedGroup 6 0x201c46d801d13f61e2c48587950d7e1bc43c489450f8e17ec30f86210e520b0408281190212000421b844b14b614ec304864d0d4e1324249891e8d4f06ac35380c114451ca646d89fb0f1225142fa86210f8620943c5890b0f2a19ac3e38215041e1c9c04f8bd114451c9e11e8c1704b11c8e40389c11822389c625843704b2310452d46658cca087e3778749023a100c10f4719853a0a8c09a823f04fa1c5e65b8b45005a04ec5fa4703823a2c7c10a868b1b2d0cee16086eb0d160cec061408185b22d0c04046e19b861b82350c7c317751a5e059800c8d2b1fcc4e080b30e2d19c64b982c08ccb1bac377868b0e922dc4064457f84360e2452c82c0808b0b0c00a8217198e0b5402245138bea25ac22b89950cea11b2201c459023e25ac3a1834992162a3a10fc479181e1b9c37486eb128a242c3458c0d1b8603241df8a8f17fa0b0c10f433b813e32da193c23d04d60952053c23d0afd0206754801d023a162404082a5054e0a8c14e82d90bf6004c11d88bf10c22b1c6a58c110196100c6d5844f101a0d1c6f480ab0c9a15f43e1882b014e0c9c08786890d161a5c3a28cb4864f198433487210ce20e340298eae814f0aec19340538cd61a64053805301bd0c9e17f80ab0326010c567868d14ee309473181aa847704742e887950cd60d2c08e85d10f261d2423c87950cd61c1408e85d10f261d245f482a5054e0a8c680421f860a11b4289408184760cec406841b003a02ac45f811d043e23a404087b30f561ec4378866b12161d241608d0901920efc08f808714a2085c41040818676087c474823b101a106c00e80ab0f9a224c08e82d9064e1ba437586ef12161a2c3a48a8f0192303c08f8479132a187c0408cc6864f203408e82c1050e085c4308e391055087e11d833b101a106c00e80ab0f9a22fc08e857d043e1ecc3d587b10de219ac4858749058203241df811f08f2021c00a8bfd060a0e34337871b041e19a210fc57d04760cec406841b003a02ac3e68893117e047410f86e90dd61bbc485868b0e920efc0648c0f023e11e40408bfd064d087e2be833b0476203420d801d01561f3445f811d05b20b041a4874d0e8619ac48580c9077e01f41698a8f12d6187c22c81ef043e010c454858189ee31aa1c1ce13184a238a1a4c80d023a106c05584790692320c5fe4349823a106c23c837d010e047c4a38c0f050e218411f82c10a8a15f43e68893117e144c1a48a6310550d2610687cd112622fc10780430602199219dc23b003a04742fd80130ba216243c487950f2625143788749067601bc6078dc30836105c3fd862f101501be08e85d10f261d246078789128a370c3c5890b0f2a1bc433a847900de0e04317433b8afa007408e85890bf6004c754806f823a17443c98749181e1e244a28dc30f16242c3ca866b0de219d4037811f08f2021c055898b17fa0324193c3050a2508ee00e801304761934193860b1b0e36aa193c64d023a16246b280d90bf601be2e887930e92047423c811f0f16242c33a87950de2021c60782c10f1225146e1868f0c3e160403781ef1c421bfc193804306750c9e2e88789128a370c33b878b121619d4289832706920e0c17b86a08d1f19d42d88e650db9165e2a18b0e8aff09ac401423b847610345c8423b847615fc34a87ac8aff007408e823b05b21a3c381874d0e8a1bc44a182c113f60834454850502c615142bf81e700be317c12c80ef0b2d1c0e08e847906fa1c0c375894313f622a4282857e8e0b0204063457f82c608a42a281e10afe36ac3064703823a16240c9857d0e0622a428282c1041a11e41be81630a8a07842bf8c9e8e07021c08e82c108f2047c6078dc30ba21e543c5866b121619d4289834917fa0edc05785b10c3e07bc49280c68d1f08ec34787450d2b250c4fd8e708d1f007408e85890476004c738847906fe0e1c08f8dc3032615f406c85fb0ba21e543c586f112160b0433a86e08477007408e823b105617443c487950f161e4c4a286f112161d243478ea90d291b8636e8c13043d1a5640e82c1041a303c40c87b9103e15f408f8479010e0df42898349076e16c430f85510a7a13dc2cf468f803a047411d882b0ba21e4c3a48c0f0f2a1bc43c4894500263aa440c87b9103e03642fd847906fe047c03786dd0c3d08ee3478745128627ec34a823b05b11b762fa85f10be60a6c37087188d2b007408e868f0e9a19ac66f468f9d52007434786eb128627ec08e8479023e0b6437389450d16338444986e91216303c5f485890afa1a545e685128d2b2ff404f8561970e259a289c38d0e3a1c6c38386690be2158211dc8a909ee304448f84931b5507c62e887950cd61e240ec878b0c3e04745f484590cf61a5433b8c0f1642384c289823b019a07c411c8d0f01851b46285891a8d1f004c00e82d91d5204741608215041e2fa42c4857d01b217ec08f847508f219ec334837d0dbe1c6c14d85f50da20e341a4868e8d43174426987890f16244c48583bf076e343c2da8a848d1f083429e86a109ee167c2a8861f0f561eb448589430d1e0efa350c8a90ba205c43c5896712161a82368c5f506fa010c1bf86d086770cec2e846d1823a0b0410a820d0a7a199408e87b30f5a19ac4a180c90d1f27ec04f8e5e8ccb04742c4861f0aa2167c27080c714361e4c4fd88931c26238a2c4c7cd0d1e) (q (ReplayFast.packedGroup 6 0x83c1a68b2093130a5408e84190292259c04f892701921a2450d890b1b961e4c34f85d1092a1454406497992221444037826d02920a541518967013e2fb42e8886102ff05fc40649278e06067410f8ce28a2301bc0a481f1941231c2037c611075e004c040806f03e209b430883af01021444037801303e2249c09a828712c32ef440749278c220ebc009808100de07c444ac23f1681221611f8ba904a519e614a8ea318e2323c34a461b847e323c5dc82528b430fbc54d45118c220ebc0378013010207c42e5828910c208fc5a08611075e004c040806f04da07c220fc171083d143e53085bf123d107e2a0891f0b3e07840e1896086ef02bc50b4305852a1f4463889271d4507c60f88377147e212420c87d5023a0c14592841e86ef07c4182864a860f05943aa4305854604d4424829506071fd44e0875500be088e0b98e3c83e307c451f822285f321242f4883b106a1eec3a0874d0e86251437889190c3e380c3018551041a149c44288450a061672111cba51026088c3ea884908320fe42f487410e9a1d0c4a286f11232187c70186030aa2083429384f50b39088e3ea884908320fe408e82950fea270423c837d044627c42d0423b8a8216920f8c8490faa106414a87f5174a20ec41a87bb0c9607c410ac503032615f42f4811d12d611641378187042a1d043a689450de2187c70181ef112908560c382430452064c2f4811d12d6115c23c837d04760b643d987ab06ee24640c486030a4e167c2bd81c91b7227420f8cba510261f5408e81f1042a1d343358b3505f2031a10ac57d109217a43ea8419023a25ac22b883b106a11e418186e70dd2251448c861f042a180a181c849052a1fd44e0822384461d520f8c8490bd2106414a87f5138217644f8875500be0c0c3a189190c06149c0f8430390921f5420c811d08f2088c1be823b8bd21b9c37489451232187c30185511349088e42482950fea017c701820d0a8207c60b981e682ff270428a406f80260204324822303e201bc1518979023a162411d817f1c7221820bfc4190bd2064c2e8827b0f121e543c58793122625143358749178a38ec008861b023a11e41a68c0f121619d4198850f0a221c144858675023a0a941538b770cd219dc359871b071a031c5228305060e0c0c68783b7095e16e40bf867884770a8c11d886302c6106c135880f04b627044bfc0b30ef125e63f787d7052a25260b1826b0fa2096c493c9c1183901be0c98927023a162403785e908320a54144807f13f624ae43085a9901a270428a8e3e8b4317a437386e9128a2464575407f92d6115c1b887890f2a1e2c3c989450de2242c3a4867505b101be08e85890326225c46188ef00de27ec20d8417081e1e243ca879312922514378866b0e921884160862f08b201fc37041f180260204324822303e216a42d04893808613740d545a9854616a44168815052a206611e869514c116a62d4841b052a08ee08e8589047623ba2d4c11d0b1220642d482a310c220344e085151529223e3a48c668b5310642f4811d054a0a9c2e8827b0f121e543c58793128a19ac4858749178a19d46078479069a20845e682a5054e198439085a8904314a45884819823a162415282a70546230c47789fb0f2a19ac36fc29b0dbe2f3433d45a185461fbc3eb8295047a20843e841f1802602043248223124e04742c4846f03e2106c14a806f11dd11be416882b1032207c2f484190ba225ac3c487950f26115c4a286f10e920b620f8c92b023a07c437386e90dd61bbc4a2891912861d246e189fb181e224c47785e90832187c3018479042b14341a6833083e324ac08e8ce3041a07c4407880d101617a42e885a108de1e220f8c92b19c6083410a820f03e2223c11141f183e21eb44a189fb12e723bc4b2c28910c107c608e85891b86252430f855103e20a2443085a110bd07c608e85891b86252431084590cf61b7c44b88ef00de0a6c4fd84170f261d240f8488f99c6223c3d6894313f62594474488f84ea338c1078215041a04742c48dc31292187c310855108b219ec36f829b12e6224c2d0888e92e71064310861f19c6083c10a811d0b1225cc47485d104f61e4c286874916420d3423c4973823a338c30f8551041a16844b2c9c10a2a397a2d0c4190ba209ec3c985270e9239142d049498bd2225c477806f082e1b72495c11d0b1224ac416882b1032207c2f484190ba209ec4b587890f2a1e4c2958457128a1bc43a4862e925704742c4898d042e224c4778ce30bd2106437386e912d615fc4a2891908ae2ffc23649278fde244614a890d851223fe3e887d7047e20864e08651983a2982111c7d510921eec41a883b108e04742f484190ba20a2413d87890f2a1e4c4188527128a1bc43a48e3708f20df4111819305b20044422822909f2169216cc11f12fd088e3ea811d108e21242e887930e9211e41be8789128a38dc71d87950d7e1bc429385e9106a1eec409827305b2090c11184c909b221144f885a485b311e41a6898d010e187c7018e130ca1020616c801d01020364353c26d14d1020604082d9003a32dc5a2816118950076040801d0d4e200e46d87cd93f61f1e3ca87b1822219ac1a547a5847a09ac4c98c4b04a91d6e5ef8a8e8eb31e9c60a4723847e1c8a353c08105b208f4391885b0546020416c823d0e46216c2fa87c3104a) (ReplayFast.packedGroup 6 0x2d1465b8269005a04e43bd40058c220ebc009806f010e01ec3ea87bb106a20ec0078847008a00442e88789023a01f405580a3015e01fc0028417076604c409986dd0f01004603d8611075e004c0438849008a0a7415188310faa20ec00788470ba21e5433586990f16242c3c98749048609fc06580170fea18947548813053a0a8c418824304fa0a9408e883b106a1eec008847508f221141128839166e142c2b14017823a02ac20d80df1316005c17c40458c220ebc009807b0faa003c42385d10f2a19ac378811d00de011460f82c0808b18441d78013010e01ec3ea800f108e17443ca839d0cd620ec3dd82a3054a0a9c36f400f80f618441d78013010e21243ea8053102601bc0078d6d108a047441d88350f76033407981350bea01142078417025e1b9c37589450d1611ac48b846c825f17d408e88350f760b0410d846d17f61eca022c11d08060112079c0cd00f618441d7801300de1f540438849001e014c4098d6d108a055441d87bb04ea0a0c08e8403058615fc34040cd80f618441d7801300de1f540438849001e014c4098d6d108a055441d88350f76027c0798135050604742bf80cd0dce1ba4377894512161d2428940cd8bea04744b5845708b215fc0518d090cee1a4c68780cd047204bc13b86d90d461d243d582d881e701ec30883af002601bc3ea80871092003c02988131ada21140aa87f51c4e0674206860d0a7603cc58b419d810e18441d7801300f6212403787d5001e014c4098d6d108a05543fa8e27023a05240ce86ef0e921ada0cec7f50faa047442482c1041a133458b843701e50556409811d107620d43dd80ab08361b1c201874306920112029c07b0c220ebc009808710921f54037800f00a61fd408e883b106a1eec73e88451616175c41c884318b6137c2068bbe80a7064c06c80ab08361c44381821e801f1f54029881304de0a8c418829d030e20ec3dd807700f22ddc355881304de289c3aa800f02a9014e14e82a31062090c13f80cb0326047441d87bb046208b46d187f5108a381c055841b1992014c3a687430cd61a6435f890b163e032406f83bf16ee067c1a9810d8df22f92029c0ab1992106c15382a5023a20ec3dd899508f20e245bb86770df219cc3aa8053001e1cb416d83be80f701bc0a489670c220ebc009808700f60fe4086819d023a162404f823700fb17443c4878b128a242c6e18bd900f908de11b83f9033a20ac40682350a290b0e08e8664846f027c086811d07f201ec0ce858908360b0c11b85d085870fe40ce82998f8620aa03fc7930e921e2c485807f0d1e11e203ec11d0f261d2460787950de20b043358789128a032403e82370836105c36e862f0c42116437042378f16242c547807e833b01bc03d83f9021a18440a48087033a259c04f8ea90e0604742c48927043e032467186870d121a2c50d8217128a242c3a28793151e0efc23c847513f60b0c5fe838311d1067608e88ef0ba21e54378866b19c6067460580c8821b01bc0a48611075e004c11b810d00f60fe43f682370fa60a6430885d10f16242c3da806f02920ebc0098117083601fc086809f151d08de308806f0292021c3f783f900f61fb44b382370fa230742e8878b1216027c7548149077e0b4c71942378ba21e4c3a4878b12161e543788789128a045c20d8115131a08dc3f54045823a15fc10f8d090cd219b4160896b08ae0dac3a0874d0e862514335890b0c3e032402283be86d704742bf821f1a1229444ca862f0f6619ac1b580c8803f03bc21b801f1692071c0f243f996a201ba10ac97f101d01ee0378149054601ec3eb8861047a085217cc11d002219ba08fc26b105901ee308806f010e0a7415282a7023e01ec17c8149047e09646a5879b18210be611f814911de08564838bee80f708fc0a487ef0fda352c2e88259019609f43ca878b0f261a6448587491d5201ea08fc2a3026a09b411f8a48810f18441d780130bd2106423787d50f76047410a811f108e021c2e8411f88de18441d78013023e0be4137881285f311bc30883af00261f5410a8ca3052a1fd420c806f02921b141fc4215823e18441d7801308de1f5441d841900de052414e82a3106208544238273052a064c3fa801112f237ca10ac46f0c220ebc009811f0faa01bc0a4826f10260a5415d87f5054620c408e84190bf6184436288450c962c9441c8a51070a2d743a385591cfd047e30883af002611bc3ea811d0f7610642f4806f0292085442385d113b60a543c4879319461fd44a28749023e38dc23c82f9010f021c03f42f99382149c41a87bb054a20846f989f11b9e1d5210ac46f0c220ebc0098953102610642f487d5023a14444b5845708b217ec65182950fea20ec41a87bb1d36085430887d5023a211432582f914a1254e2378611075e004c20c87d50a2201bc4a983f8805700ac179495399460a543fa81490d89144630883af002611bc151883100de1f5428888130292254a4bcc243158e32e46e08b1692a717ec3088cbf0c960a542a081d30fe9144608e84190bf605240c982a310620a743088511123a211432585e112a613ec42188390ab22d72288c491028111be2fd806f0a22244408e826d0b1225e44c4826b08dd26261368988810f10642f4811d12d6276c4fd87890f2a1e2c3c989450de2242c3a4861f19c6021c33a84790a1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x894044812d057a18041bb8ddd01090d7e495884686a71fbc3f587d30036133c3f685cf0f1225145d9829511fe1f52028c845052a202c144805110bd0d266e687ac868b153429c8b168037006c27e89d700090c963208c9285f30444055867085b3140c32289151086191467740178212005a00dc005003606cc16c42db80122a8216cc01b05860012164c2c50c16230430442c5887e28aa161c2b100fb190403e42b18c8231da13bc42f1c21094e14887d08367190414888c480fb18243058de90a7610bc58b401b800a006c03e819d8b9611a430a86c280fb0a4c00d807d09d2344c002407d800a006c03e83f7192a121a0cbc16f1539028e0d9880880fb0bf4002801b0c8a0a5403e87f519460fb40518a86826b1a2406240a393f20984051407d800a01f400d40a3958e2c5c1c9844100ca122447c81c3169901f6136807c8037001430883af003604d40cb819d0492138c24888fd174a090c1298277135e12940ed854d0a72310c05185c284ef270412ac2e90ef1094e1248ba511fa04bc24884e3129e28dc12f82b1098215dc1a28caf16ad09460848730849b04b4627419d826a006c002884904da04ba0cbc7ef026b04d40ce40519382014209ac19711620a5414488190269092e34a8a9c84730a4c41d41978526006c11c8289026a0a5410b800509c61244097826d0fea270411884c10aa2065c2938d8316ad065e2f48611025e09b40cb8b8c84632704121825f046108e600d82a3026a090c14e8295000a138c097826d0fea08de4e08231958e370458b854d125a1d520cbc4db107a20e20acc03501822ff411240cf938214b407c409d806a00dc0d4401b800a11a40ac801b105a1f3c44b88c311d6239410b84cf0ab209b462488490fde04d40588291032e08c44e88079046e16bc2d880cf02f6027408482c111721bb41a68d04819f12c43a8890b069d027610b84cf046e16c42d983250162156433b86610cba1a4c39f80cf0472093c6db80b10ab2116c311809d0f6508e6364894508b6188a11bc5591656341c3d7834d1a2908c60588559042e08c42d785f10be62744329870700f21d7c11b817b0cee04243384237899e12c4297874e846315642678217000a11a45958d070f661ebc37886bf0d0a0b042c58109023202240a6814b049608c438e8677071605ec02181a884631bdc32a852f074e19f20cbc01b02b223ac41688e504da21243e7889711861fbc6248135048623f41d7829d054a0a9c563894f03760d1c0cb8e4f060106ee6e08c42832f0bfc3e788c3189204d40588e4f054e0a942ac84cf042e00142348b770cc21be439f87210716162c3b9877f0eea251435f890b1742116c1fe83a517ca0ef200dc159003609b4458401b82b2006c1368df280a31a5c60c8a9c80370564136813702b209b410b85e9000a11a42678559189200e410f82930faa20d40288b2b1a0e1ecc3d587af0a5214ac30086f10d7e242c34186850582162c08481190112065c09681a902f619dc4b186a91a1e0e940a9801b0779065e0608197077216d42584089899e085c6d281ab02f60892028c13505260a543fa89c1106a1f542f48217099e087c2ac8039000a0a7415e8ac70376149c294852b0472052411b858b0efa08c403c803f011201440f381e5038608ba118c29d158e20d4675823107f62c5c53c83951c1908e641a87d50ab2133c10b82370b161dfc35f8e05035600fc675823107f60e3c58b423786fa393c118c83519d60fec58b844100ca0da41778754844b00fc0218a72837717a410b84cf043e156401c85850ee61dfc3ba89130cd61afc48c8bff0c06104c0dd80c7007e065c7398cea83770a9c1528559099e085c6d281ab02f200fc6758677091a145c36081ba843f2f144a58c00807300e401a80370d6a06a20d9c9c118c6399c54e419f847e094c12a87a717b905660ac882d0cf222c20acc15911ca0a540cf8137826e210a0cfcb45196e0574631415982b223ac0cecbc91be505660ac800508d2085c2678559189204d4121819d03662124058819f1156010c47e80d9149a03140bb86870d1209a44a2890b053a308c59541b38b9611a430a8b55190a25820cec0051686067c14984cf0bd2090c10b87bb106a20ec41c8043033a06cc6fb87b30de21afc16081a9025a042408c817b04a106ce14e82bd04d2199c063419f87ee2cca0cec043018a1a1c346894514ee2b346fb41599c02055618287ee8267289c3b0413198c206ca097c3ed19e903ce305842f1a861822066c39305e5028e2048280810f2cac57d844c81030b1416484ae80ff39845048de5005a0b3a03ec645150d01ee3eb8de5005a09f409d8766808b0564415401182d625c2002c0050022209430883af00261f0c420401d86be00ca00bc1190ced00463088005008a236c3f385d10f2a1bc400b8193075e004c420801111ba00744018149100e1c8c4b3885b18961ca400f82c1020a0062008c611000a0ebc0098841049a0a54008806f8512216a022c0050c220ebc009884116a218441d7800501022374022897c80a705844ea40458c220ebc00980051082020446e824d01b227046258cb6802f184400283af0026210414e82a310b608fc00787e7002e200c0a488071382312c4b34017800a18441d7808111ba0a8c42d801310820a5440380119382312c71f400f84da) (ReplayFast.packedGroup 6 0x20e220bc57d0072171420b88ef12ca105c2be80390b8a116e4778425852a16a220bc57d007217140ca8415989221820cac26d112901ee03d80550faa17143f6826d032905561368154832b105443082870fa2065465b44159bca06546f28a09005a0ebc05e41ad8aa6217208ac3df0fe9019e4db802700cd037e273811481b7132426581ac80f700142be807b0072006c1d787ed01b610543e884430ba21f5c2fd87950de2105c14280de882f1f4c39c82171c31105606d82870fad036e2be803901b61f44002840388862dca044c36d0111038e19b80e2806b0db401a41818b8a060204ec5e90139089611e8716806b00d4112404b89ce012a033c33900cd00660c9801881e7190c07943ff92ae3a0a007c23d001d0ff62d3861287f3036471843bd89c228ea1dac4e70e690ece27089e0874f10dc5b9439d892a1c521c5c43b1b3d0d562a28db484ef09046fd40db8036036c14880df020d06b64218115892226a2083c7ed09b21f4a06dc03900f6036c3e9829101bf1f0c3ea40db80361fb42e787910d0a1e2c48587950de21e244a280d90486001410b81150582036c08381ad085e037c110c1c9097906b63f087db0f6a1834293854f0a7616142c68e110aba0fec5fe8e8e80f70a8c3eb807b0072001414e82430fa2110c6e0860d1b7e1524708407b852201ea065c5cf00a3132c0284037806a00dc3dc821709b206a203dc2a301961f5c151829d00f506ae2c2858b069a0e2a03dc2430faa09ac03d40cb85461f5c1a987d30faa0af44d9879d0195037e21f827681970a7426c85cf0f221a143c5890b0f2a1a643c489451286352c0658217054e0a94002846909b21f843ed87b501be040e04f8e3e81bf19ec39d810317b618740d58cc7084a2ff406f83550b1906ae1d2841507fd01ee03d8a08820716c408140398036001423481ab0f9e225c46188ef11d608842e887890f2a1e2c4a286f10cd6242c01c80b1035a0e0c148809d06bf2f440c041ad803623bc08fc0b10ba21e543358e1c807306ac01c884882070d3c1804039807206ac4758221023e006c47785d10f2a19ac135835f11ca06240d6801b11de17443ca86f10582042447287910d0a1e244a2800502060e74311410391ca230c44b846908aa040c45584d7074e187c2c287370b150e9e472839d8aa224fa0d6c20d02c606b412d803b16d10d7e01c81ab11d6088408f801b11de17443c5890b0f2a19ac3c48945000a11a42ac80870c4609ac0c38ad3013e39b20c3c1110695047e00d88ef0ba21e2c485878903260014234829d05460a941538863023e08fc53588e5099629ac47285591226230c44b87cf030e09a403b817700f212c472c867b0cee123c39d8d0f17b508863f781ab835637cc0d58039052a202c144885f02c6270434b827883570a4c2f4803904420d7c2e88789128a187c2a881ab19fe37da0d5c22106be06ac2e8878b123217a43c489450c3e1e54335890b178a2ab45ff85550aba1bc41c1839d013e0c9c01c439d97a22f3c5d843838232086c160435f8072006c183c7c3108d088601c829d05460a5411088310fee09ac0b1825b144e30d2110c03906be088426584d71c72210c55b8838844300e40d5835f052a0a7400283830fea270415e8307158e090c6e08b1700ca1104510809f019e088447c4383857a09ac51081711d3d0d7e151801b108e2184135829502fe3a720d5c1ab05370a243eb41ab80720a544a487d480a30ed442e403980360014234803900a220b43e78897118623bc475821709b2173c3c487950f16251437882911216021416087ef0162042408c8181013b17c42f9809c8303187c310855d144502762d8875a810b1f3c46188970cd61b4c15282a70fde02c461882bd16ee0ddc54988371d5a093a028c2930073006c01c8051105a225c46188ef11d6085c26c85cf0f121e543c889450de21a14042809d058204440c0855d0b0a187c2c5834d0db9060641687cf1186006c477809d09b2173c3ca86f1042e0b0408c810902221e2c4858789128a21240028469002e1b6c14d81710bea259c310809f1445027600d88ef09b2173c3c886850f2a19ac10b884911ca0af4063804311561244272809d0a4e2f840298e22813b010c45584d9187e1612042c7ef00a3014404e8085102503061448814810b0a541448084813b0e742f480390c22006c323800508d2085c1af8ab909b21e243ca878b0f22087c4a286f10cd61afc48589190d0a06044c6861f0c42041422a83830c0219d404e855d0232042410b80171cd22f3c060812d1a1d060626c8217054a0a9c15e8c0d06ee0e9c0d481ab025a054c3588180874f17a45ff8217007e010c1128e210b1a162c37c860117ca19d41db83a51cd10d7e14a801b05120d7a1cec295121a1f521c7c0a310b90e0e506858d081a2ce21a9c01b0fd900e600d800508d20d4c01c882d0f9e225c46188ef11d6212426782171a4215643c886850b1616141a6836b0be217cc329875f0a5d0dae2ac84cf042e34843c886850b0a162c1a687950d7e19ac3c48945010e35ac15382250112052415e8d1112cd00e602885e9003600e44158813052a021c15180859032205201cc5590bd2006c0028469099e085c01c8295043e0a241af8ab9010e1e243ca878b0f220a9415389130cd61afc48589190d0a02045ff858b0b0a)) (q (ReplayFast.packedGroup 6 0x320c8c4931b89063e3218291101a05662a28e3482ab090c418407b80f604fe3ea8df50fde0a1414887d71d621f42097c4ef0d75047e05a876680f701ec13687ec81972e1c12c407d9c7e1f5a03dc24900f60c143f287ed0fde08f41f483a913321f4414387d7141237942e1813f00e901ee3f683530096184403d87d504da1fac58683d480f705543ea404b80f6032c02580b100fa0a440d5407d809601f43e4404b875e15f409785fb011201f4065804b0b8a17443ca86f1000a20c414387f50886047c2fa808701be210a08fce071c321ce2025c07d0112211c00d85c91086047c677826f0095047e044884700361724421807b0afa047c0ac8840823f022442382c3025d032e03e808900f60a8c418886100aa047a03ec089025e01ec03e80cb0b8a00140c781ab013e02c43fa8443019e26cc47c418f8196171403d85d10f2a19ac35680cb011204bc2e2800500fa1fd4221829d0a45032e04480cb00aa17244238843031e09bc0da8d46831f01ec0658055011204bc03e87f5108e38a442085c9108615f40acc617169620e2065c12f000a01f400d8403101901f603d81110156032c03e80890522211c00d85c916fa210a03ec07b0156044403e80cb8b8a34d203ec089025e056400d80551026032c03e884082b30a44423408982b206440c78089037e06ac04f8326837f0a8c3b287f68113063c0c88159011220541518c0b0357171403d85d10f16242c3ca866b17022f6403d85c50ba21e5437883830f1225146e1878b121619ac0028469013a0d7a0c8c089031e08fc5318818831f01ec3e6815982b2022414c415981121a82065c07b0b56085c0558b5919aa1cb430c8e168113085c097807b0afa184411880890b5617242e288e30196056446d8b0b19c622a437482fb12162d6440684e5037e10dc0c04159819608c404485c50b92238c03d812f0bf60ebc0ac81910886000447c818f047a2e1c12c8515093207040a341918112171403d812f0462172447180cb02b22e3c4304181970e2f8a0acc23d042e0642065c0890b8a08c42e488e30c2208f4097857d075e0a741518861046e193472b81b6811308f403d8193025e0ebc00284690112032c2e8898d0f121e543c581050222042408c89450d7e242c01b81590032110c3fb85f5049a06020acc00508d2032c26c808900f626342e887950d7e1e2c48587910d0a1e244a28dc3032600dc0d584ab02b2149c088823d025e18342068443087e10bc25e8adb039e33f439e83a302ea2422126c09f14c1056603d8109042e16342c2855d04a2056461341ab80f6064c2e887950d7e00dc3c489451b861e443428913131a0464084811109b200142348217025e06ac221843f085e202456d855906d6142c2c2858b0c4617cc1fe834d02f603ea0d5c98d020a04bc2fd83af0002085c03d85d10f221a144c6811109b204bc13a860d0a4e16142ac838e81970224002823100f6085c09785fb075e06ac06588610bea093440684430002041447c82c1031e1b9c37589450d161ae4310861f08aa154413388a914662c7404f8c0884cf0bec1f58e2e849b032c0d6c28710c1064611b819101b2044416086eb0d16319445482fb07d627e425e81ad0c1a10fc50a84970a42099a0d6c51d1b0106ae04480050462085c09785fb075e238c065886117661ecc14386f1101a0b0422181050001032e1188005025e032c0c8410d88be150a065c23d01b2152c306843f085e285406a8b870fba0d046a4802f04b10226002807b042e04bc2fd83af054a0a8c04484ab021a21843de8855019613643ca866b0d7e0934021834f0fee110c00081231252063c0d6410d811212ac15282a7053a00142348231047a01ec10b8193025e09f411b84d90ba21e543c587910cd61afc4858685006e30041268043007e19a438d81ab0aa2124473083a3021a027c4b38149027605d469b82cd02ee2b9a126c0c7049a1acc128434f80f60cee3e385d0846f08f41d78491046e2e1c7308259075a02f46a28e0e81130a8c19d88610f7a022442e433b853a0014118823d00f6064c097833b0ba21e5433586bf030e00dc0448809088637047138b89060300240058bf4821b30c41dd834f021a2dda044c4d9042e01ec2e887910d0a30043ca86bf0cd61e2448982a5054e0014234823d0ab202042c2858b06d60d3404483010292241c618433b825e152c306843f085e2b1c50a4237888637047138b89142908c603d8217025e172c00d826d0b9208c443082a3046e334c59684171146047419d441784da04bc66985cb00f6006c2e4823110c20a8c1438b0b0eb108de66988d716162cd4452423184da085c0c98de5013e08c403fc4910f4e01fa118c14119a60a7475d88d6825f15f4308803900aa17242e28417108e210c097881319de13c4325412f882e2e9420b857d0072015403d8849052a1fd410b81930c22172442185c5108e0ebc097823709c620f424889b510720bd430b84db008621041f682310982154423585850a4e2d5c4d7814905a638143b7830a88d71dcc3bf87770d0a251437886a50f42188c160830d081a11540828c3a846f15f401c8055082e090c42482950fea172442185c5108e0a742718236825f15f401c8055082e172442185c5108e11ac03d81930afa00e42e48055082e210c2e288470c2e04bc420446b965a) (ReplayFast.packedGroup 6 0x309405184d304921e4c34d86bf0f122514079880f1002005c3ff40f3802617142e887950cd6019c71f809f1702012c01c8c250146134c12487930d361afc3c48945138202cc10a80ff0e16005e2f48043146635ac15e82bf002e187c44981a9025a1aa4256815305ae0c2a033c0130b8a012c01c85d10f2a19ac1d78541184a05c44b3809f1862019c3fb80b3186a1254634800309ee006442981051465019e00985c50ba21e543358b810f16242c3c48945000a11a415185f5051218844728bd11ad6288a025c0130b8a001402583af13be063c42280f3105205ac0ac80d9050e217c2a58a9d0c1a019c21f842f001202f20acc04b0026171400289df02b1063e14881598806202a079c0130b8a17443ca866b030e004c2e280050ba21e5437889df00960ebc405844301e62e242fd885f00020a8c082854b058205c41d3820d12ce2a9434b40c1818220b2086c8b109f215040b3822903ce2bcc015c361005503ce221860d021a36a2050c04b00361fac4ef807b8fde24446be40298c8605643fa401b8026171400287e4802700a4049801b00261844661854b00f6053c249898713b213dc326407b80262dbc014c01b11a2012c4748093002601ec0508847047a06cc07980050b56172447184eb05f634a4537818f005220320c7c0f311b6047411e8b590e5a151437882c10ec2032c5c3820d1c91028600d88d1009623a4049861100aa063c05040299b56145412c80290ec106ce049801b11a2012c474801300f6184414e82a310c203cc6a588db000a18942d585c90c32238c694812f101a36ac2cb412f8156335203fc2e509fe05ac252807f18fd024e00d88ef033a006c4778295003616a44b2407f892a01d200dc093002601fc308801b025e2cb200dc0930752004c1fa807f0036184427d8b2516de0e0c3b88b55088a10cc2248605199e2b0c0d7887e83370a4449b8806812701fc00d801307de024c15883fc81a318fc521409396c6004a03fc01b00260fdc3208cbd12ee06cc03f404d88f60f2c012c2df125d006e009861107de0094068884900aa006c46980930b42131414888fd04c20132049c02501a2212402a801b11a6024c00940d1975a009600983ef04ce034401283a90526328c14a87f5138237c43aa402580260fbc03d83fd0096006c6f980550b9214044208843023a1064651829505f61fd44e08755004a0c6c02489d081a3099c00983ef0c2203420bec9c10e95024e1d483ef09f62c941728b6f173a0f3c23e8ce9063d01364e08ac7065e1f8c0da402385ca0c6c18a8093009a008c0108c7e81a309b454d407f802620fc025801b108a172442182d90335004e03f80d1108e1f240be8013075e01fc06888470bf618440df8c1105221da20dfc3a908760f944aa860d08f6351422f85430175004e03f80d1108e01540be861111a2004c02580f311d1034603f80d102fa18440df82b910c20a1c1d785fb0ed2304215cc3a9047e304443f814e837f01fc068817d11a2012c00288e90b92238c29e8b8714b903460be807f01e623a402588d11b2610ec1f281b5092a034203fc07f113e01fc0be832500fe05f41388a3f02d618fc5048861037e30f45518e1f111106fe025801b0b9208f447083db14da0ae46f6407f82fa184403f81bf10460c8c40982c30f910c8e0be807f037e0eec41141bf80360c8c02a881280ff0d7c0be807b0c2201fc1f48417197a0b0c1c1886105ea11ac74483d5037e116a20bc17d00fe0eee3088cbd07d209b41c18cf505f901fe0be807f07750ac6025846d003501fe0be8cd100f605f4158835f0c22105c03f886108de233c465821709b60e140df811d11720bd42ac89b5119911be025828704da202c65b87a70d2d01fe021823f00fe233c465821709b6332408e8b030cb101fe025801b0b9209b403f88e08647012c00d88290b920c8c41343fd907e01541fe446d80aa1724448446b850a20e222dc2851081105e450804b114d0f1e1e389f4882b0fcc36143fd8c22004c41f43d5850a21121afc17d05462184308871907760b0e1d483e90486170c24882fd06be10ec16143bb877601542e4883f1086012c422863f03710eee00d8611107e004c3208986864b18441dd8055064a004a1ddc83f04de012c6628844871f0a44405436b847e248a0cac23d1ba505f60be819512e50c161218ac70b5906560be88ef032a06761498846832b116c0bec195033a10541218305092205f449c88d282fb1244271801b00aa21241368b55110a05f2182c6111b76006c46983e906bd06760ca819d11a60fcc624886104860dac18282fc86d70ea44fc82c3087221fc621419d80960674475435381721dea0cac267032a0d4c1b5896487070ea464c8b610802340c23d8d8a86d7184412183a914260d7e1d4824305fa32645b084011a0611ec6c4435387d206521a7c48d095d099e1498266860b124449c42c3875227e443f8d3a84cf25940ca829516861fd44d9843d11f227046c280ce832b18441338195033f0154009419592ca065400d85c9033e0a545a182c30fea12444e08d83123906560ca883e85872d0c421426792ca0a4c13342a7938229ec71f419f8096067a133c3ed0d86067c0258b43107d067e422826d033d094605a80f8846f151c2d24231816a1dea0dfc2171582295467141b5879611ec16541ab8172))) (q (q (ReplayFast.packedGroup 6 0x22e041829d138e18b446e8455128e04bc3a285ab1c8500d609680831092022c2e582bd0576020c14e823d14c620b40ff857d09b2193c2ea846908c61e543c886310cd61a142a880c70b1616141a6832510c60a7c150803483ff08dc475414584fa05141ee85c2811704b40418849053a020c31585510c5a11544e388dd112e1f3c15e82bb075e098411e8a63105a13642ea87930f221d24342847508ee1614206840f0a4e0c944318739053e0a840ff812901162c4403886d084c30a74041862b0aa218b42328455138e237444b88c311d615b42b7856b11ca01dc62185c700f20d1c2e887890f2a1e4c489866b0e9211d423b840f047a298c41684d3018e010c1c6871f0e3a1bfc38382f7069d04b604188ef10920a7409683bb0c7223ac1ea880f050e32144318c97105a226413088aa87ab0a7406c823d168a32dc1368c2b04290c9611f832487770a74041813310910d863198deb0c12146458b435b8c56182c5688de906b618221afc62b0c1637a4304843706b7146418043599c4e0c02102c521040a15d2192c18716010b7e331847508ba0b7c5cc43238f621d3218fc3a507710c0e0b88a61003e063a16fc0c7015e249216cc4cb104e389c29b849112de0c020a9c7430e8a242c4a1815285af20a426484d318b2238424985710f190b0e31a8d2b116a18ac568856b0601054e4f7823d02a60ae664385d0846f2eac11e818704b21de404f8a21099231a2096c8dd025a23ba0ebc4650a8503f643789c6810700142fd808301fa232442540fd852603f202ec05d146239341ad87fc83a70e5c115823681fb0a2404181d70572074c6f985cb1082106408e829d10c2090c14a881b04fe2b1c4d9822d0fea034c58b80770eaa03f42d1847914a211541be88390c620b8c0248af90ae903f604182950fea172c430829d048609fc2fd89b300ee01e40698ac7162e01641168755023a1eec41d80050e9a1d1c335868501fa0abc0fb8a45013e00744588af710720e4417180490585007602c8047003903f62e58861053a090c13f89b300ee0164116875501a62b1c58b80fd018e027c01d801d1162010c41c839105c60b0e0718032803b28c40b2801d1449074e041829d0c7218b4315836308ca15ac58b8289072e020c14e85cb10c2090c14a881b0fea27042a381d301c61d5215cc08303ae21042fd829d108e0ae46f9864f043618b43c98455111d0ae61448083053a20c41218295103609fc3fa8ac713a2270406982b1962e08ac3aa83970a8e099e071870083af0a4c0eb40fd81fa030a0ebc083053a033e14a8ca310361fd412189b313a22b1c4e080591b8223e458b875508820e54067802f00420da404dc1d70135086e2ea844d09b2135c4218813107227146c741a183421752041c083000a086c144886484370a2413385cb010617ec14e821b10b60a546548d330f261d2463384550c5a18c432785930199086e11e829d01060ac410d81e903ee07b414a8ca90fee34cc3c5879112161a1415c885f0b0a0aa6530817105510ae631e82790c56189c02c822b0ad6246c2a38aec856308f4133808301fa32a41268a208437020c42a87bd053a00141578079023209e442f821b195234cc3ca87910cd61a1423186310aa21c142c542798c7a0d62133c08312c909861f78b54826718b41ec8976808b20ac022826b04b602cc099405b8882016a12ac62d037f101c06a40e59382061c3974083852a0a740028083102208b4072872e810708fc14e827d010611a414a82bd0bf60ebc0df822d03861a9c40689ef0f261d242d18455126618b4327858f0b2a030639e816f018106fe14e81be82d308fc0c7410d82de0cd2041c295047e0a74002827d0106237c408822d0392070c6e0872f1b3a23e40b44083847e0a7413e8295057a0aec00281bf100e07240e1810d13de1e4434287950cd608fc23189c7126618f42a88575101629b43f984d9018e1614021852701061ffa125c551126508964f480d4837f08fc11681b394c2063e0598bf4830f02cc73b417f8ba2175447384c914da20bc26c89e50bc5054e2e885d50b8e132446b8a6d104a27944f9410d847e09f4086800f02a604b40bf4169888201945894139805a04e43974159828a170a0a9c22511e1003e00788da825b18ec4e3410d996e16a207fcbc50bd2230a025c443009503ce0b482788183079c02b80768147017c0f2409d81ee01644d8406780be05bc57a404b8c862c8a01cc40d02921b2a014c0291089005e11589d0800b004c2e283af009600e400b8ba5010a001408688b102ce019c14980a311f9019e03387f4810b0a546484005802617140258039002e2e9400282930605019e4e084f715e60ba43aa40058096005c5d280130b8a00e42e8878b12161e5435f866b0f12251400284691186225c3e7880f109202c4618809d00ce028c45584dd008628cc0428109057e187c3108c511445028e4e084f704aa2bca033c9c102e61de200bc04b002e028c143829500ce218a051c0130b8a00e405180cd09f20302066cc690a1e08541448c350fed028e00985c50072001430883af0a8205c471f824b09f208a4579841f1c960e6406640679c7220b200bc0130b8a17443ca866b030e019c00985c5009600e40028611002e0e6427b89f1083d005e00985c50ba21e5433580671c7e027c5c0804b0072) (ReplayFast.packedGroup 6 0x370413f8841162e1d5400e88b1161620e4024c39105c6012402e40bd875e06ec4778c49168a32dc430802d027602f20ddc3af0512218410d813b0d4d04ce2068dca808b04cc5d28085046e203c12182b3158e2c0402281ba846f04cc5d2808505261fd44e0804784860acc40d89d1158e37041584033808e05940194133846e23bc31c8c490266218211bc28910c2086c31c813284370a24212886083ff09c46ca41f78c160b1429d842f1b3907ce03b89cd1aad076e37589430dd2242c15c41cd942209e20e5c3eb15f9049e1598126836f110c230862706660adc2a888f91672161a0c7c09f147105a631e8ae4827708f4159827d168a32dc09d818e82670acc099413988622b5c62140c78f4a209202dc33700b5026e414826b064e264c34b4083847a09ac47b400d800a020c00688f30136031c3028b72818f0034002808311e60a74063884b05220a14306881110ca112c21b8ac71b39031e0068005053a031c11e826d168a32dc09c8268818f001414e800d010623cc06384690c1a026c1d7864d047a05a406c828710ca2b64227835d06ca05c40bfc4a90b32079a0b4c005001a020c4798155847a0c0c40840c78c1a237c063842f087e0a1c6ce8ddf10c9031e58c860c81370034002808311e60a7404d884b050a182c6f4860910ca08b429d82430f81026e002800d010623cc1d7829d018e026c432812b850e270a063c00d000a31dc478800d000a020c4798dd7102208f40068005053a1ec43ca817e813708fc6a581b701a637a43048dbf1b39003600680c70b961f2414e809b018e18cc093c24306b5032e4d08549135d031e15e809b001a02c402a8291050a34d414e880d10c2389c182409b801a026c12184c48137020c006829d075e23f42628dc104fa09fc58081c90386017c6218077008a00744a7804907220b8c071803301ce038404d8a2880bb0fbc57c83170aea0f8200ec05d01c20072022c27d038601dc6e0835513e20e5c1334035872a089c3fe400f8c6a182c30484371a8500360068045001e39040aa400f801a0a7401a82bd0576003c42380cb04ea0a7c150812b018d032e00681550089003e3198d61001d0116006829d006a011442380cb0fea339442287c70435032e006829d006a011442382bd0576032c14f82a1024d054e2c584770aa2114a095c63506c61514115862b00e22bba093c2c3018f211408683a710761eec00289c91082086c3c886850f261d2406386610e7e19dc37989950f16242c3ca86bf0cd6389c41a8b170a16258c59e83a514a20edc5f282de821b09d426c80db14a5032e006829d006a011415e88311b8209f442389c910820b0c422821b0f261d24028860d1b7e389c58b4051881a112c23a8c4d162d0116319835a801f0d84660400d847a0a7401a800d001e001404189c902a60d6c31a8127057a0ebc531804504ea0a1c14f82a10e721edc40087fb100e202c4f787f3081a04b43ca878b08ea11e4335890b07120ddc6ee86610cba195c39f8a210256117404f83fb04b204342274045853a00d4006800f06b618d415e80450fee217c0288ba6808b0a7401a8a63001a003c4e48153057a008402280cb01fb02ac0968a2081970af45f4829d006a00840028a6305761edc4f787f30f2a1e4426c86bf0d0a031c06582af02020a0c23a40cb8fe60a746a581f703e616140d28527029218343cd8258808b003c14e89c9057a201c41280ab17a90086531835b0c6a202c41480ab00c22882007c29d06b618d431989c9057a003c40688e914c60a1c4158861113208b456389b311520c8c20d894708f211541be86310aea0bec5fa80cb005e008418c8317096e0f5a006c035057a003413a823d01060a740228a6301fa04b40c38a7d135a2fd2096c4cb09b2135c41389ab103903f653182c31052061c0308a7d17160962030c4dd09a6152c5f9404586be18cc1d78a630196004628a815d003e183439c8b4901c21194698400d800a0a7401a89c9057a0aec11e82c3001a218442d88550f7a217c5318051102a17543ca87930f221afc3a48685018e004415781f703e616140d285270292183412c801f1869004643085d50f261d243c88685053a040423a840d0c1a149c2c285511bfa2a5a006c29d047a370401a827d13920af415d8a63025a011400681f703e6018400885d50f261e443a486850b0a149c306840d089611d4626830080c308f45318dc1058620a403085d50f2a1afc0d2814901f9003614e8005047a298c13e800d002217543ca87930f2219ac3a48685181a2fa406382af1866040404f847504b2103403cc1db0c19004626484cb09b2209c16c801113b9003614e823d14c6370416187cb1176003403c82af020201842ea87930e9211d4206860d1b7e30da030c2d706b1003611e8dc104fa0b0c0948077039a072c180816900c20032022c29d047a0d7c3198045019506061be8c72808b08f41af86331b820b0c47480450302352c04f818f01ce030c0a289010d1a2cec3184181899e136c4718181115104b611e8a6306be18cc60188db104a136406680fd94fa0962066c23d04fa04ec0c3877a818f0e241ba89ea811713240664035810604b401a880f01160a1c431829d109208fc05585cb057a298c41680fd0c9e054c06386310ada04be47284d3144103f65ea80fc818f1154231894711b9)) (q (ReplayFast.packedGroup 6 0x7c2014c0290532211c00088d1006a1f2201dc1671a9100d61598ac7029e2dca014c8ef1056029c0ce40218a0a059c1728af2803b0e143b6895080231dac29e88b519ae2fda007c5af19b9003631c83e912b100161f28c7c80030014000800d10960a144328291102223244e08e790e5d003600280010022219414488f3050e003400785cb02aa3042006c00f000a00040088865051223cc0958287102200341d7846908863014041882f0e7204144c6400f800a00040088865051223cc09582871022003447881ff001e295c6b1801d105d0046000800d000a00844088111015600a446f801111e2076c16087c3105e00d4396890b0cd61e2c0d080c8806b2d642d5833a80230004002802110220a54479800d1b46325c4768011105d00a600280010042204414a88f3022200344ef88ed00521904478898d0f8620ba014c1f70c11008611f8001000a039200ecb0b16c622b2007c63f1a56182c100860880030074000800f07f20452007c01d000200d40078ce500422d940068029050e202c4c680bc8053003442f898d0075008631b82c50592182c3048287085e14ec5764001803a00d400780010042047402482bf0c6e110c16280291b22183c2938047050a043458b85d5155206da023c2bf020a32a45768d3308c21e440c08484804300740008035001e0034023898d14a6369c0108285021a21042ea87950f261bc43a482c1041a152c1d38b7302ce07840f3805100b22842023c035003a0004014800f00960a1442286350a8a2c8c206844b086e2c5c023856b0e8a250c4f88dc90ba9012e00e8001001e00864188ca91859000606c801d006a17ec1d7823d1a9e0084082811d018e0c0c0004021806a003c01087c3025a17543ca866b1816030a01dc7c31029008601a8d4f047a003c01d80210136018402d404988b6216a014c0d90052012c21440218c6a22d430484371b51007601a8243056609fc00e802101222d92010c243056600d46e08ac706b10076010803504860acc13f800f003a022c02480910182015414885d11d4e201a060c00d131a1fd440980ab01b62882048c63704a9022e12182b304fe18d412a401d80420acc121800f001a022c4c6801d00aa02c469a401d803a204a045c2430566370401a8da904860acc0454021806a090c159827f001e0d6c31b80210222047415f8b65018e00ec26c85d50f221a14066896701ce312c480814504961612010c0351c72003c00680910042263407e80bd8f861fca010c00d001e00d412182b30042024612180d914c602444c688188123090c1598dc11b52022e4e08e27158e068a024c38f108900ee601803b0c15011e4208b1708ea115445b403b91b2182201ac0350076011c4318287101d011e14a82890fed00ee01a88fd001e003401d8849101e044405582b31a96011c416898d11d604bc159823f0ada0892023c7c3109100ee007800d052a27bc3fa87950f261bc43a482b3136608b471c87f300762d9440382c1131a319c106880b08aa24cc316858f018100ee1598d4b136600ec081800f052a27bc71c87f31016136410b87910d0a1e0c3ff82b3158e08fc0b882250aa215d42c2852717c100ee1598a04806b00d401d8ba5047a0364007800d008e237408e8049105a2634475808b00b7093462a4049847a058c1358d7304b6027c10a818300ee32ac0484047806a00ec4318ba5047a0364007800d075e011c4168049131a0414000840d088210c4621850b001e1364006898d02320424231824d0baa1e2c4858ddd0f12244c0ec87cf11860ee454783a30b7216ac2da83a50f0622ac1f583e305ea0bec47284b302f605e40de404991d621bc0e6812304560e7c000805b0271011e01a87c3174900ee01a8ba5047a003c144803b10b609341448ca918a900ee1448035001e2e9465485d50f2a19ac01d88150f16242c11e83af008e041400c840d055209346e5403b82c609ac12d809f186a060c0ab803b0189011e0078035051232a42ea87950cd61bc45d2800d075e011c40a898d10be18f406c84631a4622dc2b788511252048c00c4047801a058c135825b013e30d40c18a2c808b2c1c2534035801e011402a8293008e0114124800f006a22c414980b104860acc4d98ac713a2370458088f90012110423181cb0f0622aa01ac045052601540078035008f237475385d0806b01141498243056626cc56389d11b822c0447c800900b200d2022c00f001a01144e080491082047405e88b1131a011c42240bd808a0acc121801c8093011442482b3019d011611f89c10365003e022800f0c66261a007c049008a0034415800f101a33944748011842e0be2007c011009202c44158045001a353c00788db1d7a23a2008c0450bf6012442383af017a00442b040bd808a075c423823f1a9e236c08e80491056003c474800d042e0b0437787491c4e0c0405e840d08ea115440d8521126502f6306851d103501761598ad0809301140248633147d01260228379060d00764e089d1158e370413f8755003a2c5a022c045017a2e94042805d11de203c09d88b10376090c15989b313a237045638b010092310a0ddc00511d600344558b0b11ba295c6bc413b974a02144078243056627446e08ac7160209fc00e8c4280bb02f45d28085008a00341498847108a1fd44e08243056626cc4e880cf158e) (q (ReplayFast.packedGroup 6 0x222416583410fc6081405e877a840b01543ae8001111217443ca866b0bf629141a0809f01521f8c3cc40fd895603f20a2c4ab040903de0a280f682af055c07b4035806a03da048c09101ed0ae665980f6856f12ac5b340cb819603da06fc0df01ed06e60dc80f6828312ac0a042b1935603da157cd1d01ed0ab667e80f68553220c07b42a1877a03da14fcd9b01ed0a661da80f684f729bc07b4279876603da131c26301ed09c655780f684df37b407b4269984a03da133c78d01ed099659f80f684c326bc07b425f9a5203da12aca5d01ed094669680f6849b2f8407b424b96ae03da11dc88d01ed08de59880f6845712ac5624225942603da10dca0101ed085650780f6830b061407b418d831a03da100c2fb01ed07fe2b980f683ef15c407b41f38ad203da0f8c49901ed06260c480f683d3138c07b41db89ce03da0ecc4f301ed075e27280f683ab13ac07b41d3895615d20e7c4c701ed073626180f6839712fc07b41bd8ada03da0ddc4ab0af106de24880f6836712ac2bd41af89560bf20d6c4e101ed068e25585088303104c18f409982e2124c04c40a1800202820a3c4d70b9903f61a180fc81ef03dc3f441378226287a07bc13711ca03dc0a3884310ea000414888cd0892202209bc5fb026d04360548c5281ef051c4218b7311ca336c5b988e5030223340a3884301ee34644e0810d0e9504de0a3813681ef03dc0d6417d848a170a07bc0f710ba051c421828510e903de0be880910ea051c07b417d816a05f20d0c0550ba105e627b89d8828f21d40bc88750346068440480b90e9639d40a3404587560f140224147892a08f4143885d112a07140a3825f04f9068e11e81a2835b060446641a39cea09620d0c0b702f305e4466419d80be09420c0c87502f300043f441698b7e297a0b1ca1d0e1d053658385f6808b16f402282ce81ef0a4442140a7885a3502051c64307fd001e07b887b014e21c420c8007106605342d385d10f16372c04f80a2829b10644ed887d04f6180c2e3879f10ea250c4f285d510d6136417d8aa710ed03de07b84dd000e20cc0b885d50f2a19ac3ec896700862da207bc0071066149c053887110f621ac0b88be110ea171c4b3809f14be12546b340e985ca329a053c007106602dc051cb5b12cd001e43d800710e601543df88670ba21e2c3c9890b12321d240538871098a03a420c80a502c6028c04f81d51a7a0efc3ec814d02960d4432f86fb1871028e4e08169020a11e41be875d00be03dc069813b01460bbc1b4416393823a42053c4c513823a4401fc9c1014e00fc6d88178807f111c21a813b0145001e02a887b0326058c3ec8181016217443ca866b051a2134003886b146604144e0803f0eba017c0b980f501a604ec71e80a303ca079c1b481c3072a08ba01fc169138200bc3ae400790f60a3442689c1000e0ba43ae400790f60a3442689c10342139401f82b308c6001c74885bf094e1c3409d403f89ca21d443d819d0afa1f640c080550ba21e54146866b0f1225140b185cb0f7e21b443e86470bd2021c5d0810108aa0c4c08288f9152607a401f82ac83430a3442689c11d2212a442b813a833b21dc27b819d10f60a3442682e91d4106765748af2830321c443d8181014e0a344e0884c83030ea41f2895a82f30f442de83ab0276129a0b4c9c113ce03e20b1c0e9087a21c2051c9c10f1e028c3ae4157892228ba0aac01710f1053e06980f7013a017c434400788c609f431686310c7a0812001c00702c2000a012c2e7004904e6005800905960b3c1e540e78c22039a063c55b02f612d2023c0470c82031a023c047029e138c27d8138829f26ec0a78cbd028a04e20a7c14f0b7a124c62e8de2829f0b944ec899b0a6e030c62e83d2828b0fa41d480170afa25d424884e30706192c2e181af08f60bc430284a08277153429c8b1482730bf41c1412f8c8218cc09640e787d20fb4096404180822f2a00bc87709ea005a008c4f500222562057c53b0e55011e31980c6802f039c00b812e805b02bc44d4017827200b4073887711f6131447e83ed07d204b40f981d300b20acc02380168273039c2ef412f922a20ca016c0e710ee13d453f887709ea00b40738915017d04b60cf887c805b21dc016802f09ea2bca073cd5b10ee35746af86390c7e32745af8833033e23f407389c10eba017c0258017088e2a0200bcb150f1e14d400b81e2825708641088962803b047400e411984ee2ca41b5410d85e22a7a084c0a10fc903f607e8cd90c4d040e2198e1a81fb1184199406780ce1d9a073c9c1014d039621d80bc81b7073c13e40cf8026235400087f0819b187c080861c81930fd451a40c78c1618246f484331179030e0168b7a818301542e740bd87ca340a053c0b50eb9026e27c823a812313b44f6408b847a2fd202ec3e71be100d6500816102ea0b32002c463000a22dc132816919ee0bf2014c05d006a00a400088230c6637ac304860b0a7610cc5da405d806a00a4319805d04de2572041c6090c1610cc6d4405d8c66000402d8805035a000431986091bd6182c29d805d1565016e7138b050c1100d601a882d12ca00d4014805b1161018612189c1158e06d422387c080b709b430d40518c722562025c4351b65012629c8eb4806b00a444f8034808f2b446d940358002234c4118029133e000441f827102c6) (ReplayFast.packedGroup 6 0x1ba181c44300dd0bf621d806e85f7190c03742f98c6e01ba17bc3f300dd0bbe320806e85bb18ec03742c987e201ba154c8af000a227400881d70551006e31a864300350aa6002889d002206dc2a589d884cb086c4ff82a8849f028445741e38016002437241cd8f261d240f141519552160a072c2010399001605388bf000a135c132881f002201542e787910d0a155c29380a382ce055a002c15100de22ec05188c710da18f4002814e814722ec0a8806f014e22fc02a82490ba21e244a280ff10da1f8400088af014603944aa802f017505462348151014e22fc1b7836d00aa093c16982c91176135c07e42c9918e099440f801105790b0672d8308857b06dc048424f918e099440f8011049e22bc0ed81b713fe1294154c15b0dc9078e0f187e08183029c06088be81fb03f4184424f84ca207c05388bf002201540ed81b7049e230c12882a911761ddc26b8dcc849f029c45f8265103e004402a824f0e8a250c0a3809111750aa60db837306da094425088bb0a4e135c2c14265814e22fc1b7836d00aa06843f0424f88322fc20d0c4dd00860c3407ece5b0ba5029e00881e9014e1f84436800114fe22ba053c5cb01fa029c154419f86e20dcc1b685e918f106666ac85e10c82006a09cc3ed00dd0046132801081fb22fc31d80dd118d004600882a4802b04b44364011802a22fc461801100de0374463843b0c820fcc20a876b1b2203f409c40dd802621b2008c0dd0e8e1a143a286a50e82244c00a88bf118611a40538055033e0fa4463837306de0db42ef84c9096a004451a84fd1176227440f858b03320c320cfc46902a3184400d40dd91862fa400a88bf08d2029c4ab880102261f82053c63300350056190837106de0db402a80a70b6e123c0cf88c7034201bc15e889d09a2174c3ca87930da61a6c3a48309061a00540a888c308e6103445a88bb05820b7437c873306520c841b8836d08e62fa406e842a82a30054169832106e20db4239840d083222bc16e83a90df60f44357809f0fc2093c0218150857b0684037837106da015415e88af0592230c20c87630ba10b2615e88af058222ec0cf8ce5118d0b060d0806f089a1e4c3a48bf1081a10645b988c2857b029c245837306da0b9415e88bb099611343c886850b06149c253817302be1b9215ec54102f10a9615287e08553230c132c29310d906860cf88c710da0a4c6d388c2833f015405385af178a1eb44a181a0814f029c45d80550996039c48987890591029e0cf881f00aa06843c4891301ce134444e81a10f261d2427c824904ca1f8405382a5915e0004436426580de1f8443681e3823a2fa2053c0a705ca0fc469340a785ca0fc44fb83a916de2e74053419f80aa134c0b2c93b01cd053e457812d80021f8207bc4d306e60db410b8aab1a41039e1b78373095d032629d82a8815b072c132851904c100fe49b8e2713a5006e00d803f019e004c14282911192218440889370892389c4e0853b1b3a1cbc05a814e80bb270419781b4807f00fc00d8879002e15f4325812d01920b0407b403f803621e4096887d01ce011a00dc06f007e006c43d87d910fa04b44fd87950cd601742248d390ff1017600d85cb007e39ba025c9fb0f2a19ac69c401b80aa01bc00d85d10f2a19ac025805d102202a4522405d8096172c0cf88fd05220f7c60884330bca090c25e404b807e0bbc00d88f300de01542e887950de2047414288630002234c4e082bd016a017c02587930e9219ac6068789128a244c17b800902ca103423c8475075202b402e88aa815b142c1428863112e01541248663166e02b41528d6b09a2380c2d78d2e82cb072405a805f1382067409480951116078c0b28def0a6a20b43d488eb157a0a744c642f78002234c05a844705da2a7a177c01b0002172c17b82ef11a90bde0cf84490b96304200dc03f0b961fbc3f8801b05221f44177c449182100fe14982e70bf601bc003812d102e13144e0875d02ca00fa173c5fb11f90b160e0807680df01bc43941978172065a0cdc2f5039901be0cd806f03360b1414a880705ce0a4c420816f06d50b9e4e0877a85c7072429c81e485bf134451042d989fe286216bc96f17810b2602a8982857306b40db82b885870b9463f83c107a10b060d782c083370b0c46d88730026295c0cd884112be0b12014c19300510b0e161887282c71364021816285870b5c42d82c30592066c42080b7050e201a16bc2c30336210446e85cb047e0b241a9822d057e0acc2198c108593066c3938840846312544d3404d871601320cdc19b10e505f60f8817c83370b1446e8291050a066c403885b0a76153c22489c10462053c52d42c38586232a162c8cb10e60b0e00087e680c30cbc03042c187d20e0a15fc1c5138212f215dc3e707c508163ae80bd8ece022e19a833f06820aec3bc808b017a2852045c00111120aec3bc82cf0596172c009872f0116081422480bb19610aee14482ba80470f9c01140bd811602f215ec2bd017a0b0400088890f2a19ac15f42c18002222416782d1066a0cfc1a08709050e398457642bf8f32027c53d84b90e790af63bc82bd05261d5215ec7790002222419a833f06820a5439e80b7051238fc57642bb86820cd419f8aed059e0b4412e4205866a0cfc1a08205047a0c02102c0bd139e1d8205ec7550eba0a442fd875d0002))))) (q (q (q (ReplayFast.packedGroup 6 0x21ec2f784190f46180a049c81701661d740ae83af0126029c003807e814f270400f80a68127024c40b40a78bf61ce2049c0b30eba0d3c4e0815d003201fe5a2887880db10242e1401581d6079c00a81e480d70ebc29380b30eba0574035887700da01fc0e389f1154901fe293807e80db02cc036875c80ff27c40f0406d875a0904283406b8a4e205c059875d048205742be806b092a17dc03f80ef06ba079c179806d1d4a002c43c8007069d01fe24a824112de12544e0824102ba024c03680d700fd024e36a8aa480ff002c1b38a79002a03d2036caff038e07ec0f28059045d01ae059806b0eb901a605980010ece057403487ef003e2dca035c15d003e1832034c00101661d9c4e0829a802b02541624011864a075410083330629001600282a4801f0fa45aa4005800a22fc053883b001e230c4368295032a2002002c00f11860cac194832100da01ac034800500aa20ec0ca80fb052a21b2002c01510760014008838e800b001444e8011043604f43728005113a00440b9821a802b030400a84c900fe16fc0498175094901fe068889d099201fc05c817507ce31fa03fc0d1113a0374269881f07ce01fa06ec0ff0435034626484d109ba06dc64d881e802b003c461801506e20db42e687930e9211cc2068421100202dc54f40c186de0db416982e505e2227404980fd05ca227426880d0812709043724015801e230c00a832b06520c84036806b00d221b404988c7060e22ec060883b032a0372068c3a9055a06dc16b409390da003c461823901a2005404980f7025a207a07bc26b065601a4036806b06420ca400788c31d4602dc06ec29501f50346007801501ba024e00788bf05ba024a00ac01501ee22ec06881310286048444e82c905ca0544060883b001e230c1d48b6f063e0f3c18b88c70172078c0cf86e50926149c0b084a682630054007831f012721b404988c68243030441d8143029e05ac1b9836f06da17343c487930f22244c34d868502420c24544858281ef00540b2889d026222fc17b80f682cb0b2417284f713ee05440f183171302281a0a8c401080a0f2a098c015028604c40a7c81f0fc20dbc1b681a08287171418f88c682630cd427c8131000a09ac41d4131800a20ec0b582ff06e60dbc1b68257017204c437281770286061425285c709a212d41698d0d061100560a7889d000a005441d40ff82c21b9200ac015066a03dc07380ff118e054445b81e282a30eac19d8355079a013405b8124829f005419a80e7064a0b9427b835313ee0cec0f140ff801e171407f8e430f5904b626984dd006a227207bc959117d039e18c831706a500d60eb803481a3030441d80d10996133c45f881f05ee179a068c4c9018220ec01a889d09b6135c40f826f117d00d6164803505ca086c18d831502d605d46d040c1814e001400888bf113a034406084c909b2207c0db826481830dcc1b6815101810346002889d0022149c044c1d7036e276200ac0d110760cd41d48931002a06bc5b782e5062e0cec1e781e301721b94120887e802b22ec00a808901a220ec19a83a90402227407382d301ed039e1e783cb01720c5c19d86e503c6090415640dd91860dc41b985e9069103461d480050022227404bc2010575022626584d704022272026c355012e0d4a00ac8bf014e05944ae400f802a004441d80d101ba003c45f82ef12ed003e43680d1001e22ec459804d05fa022412788c7063e22da026c0d110da039c18f88c7049e03440738351001e22cc45d80dd002a0ea468182d3009a227426880f6809b0134299860681ef0dbc1b682c10ba9039e068800f1166037400a801110760d541a98097054a266409240dd90da034419a814e81130344189838c801f005443680d10afa003c46382f9063e18b43148209056e181c17e814e801f0054265886d0b8e0344008883b011222bc1d482fd066a06d40078217046a207a007c37306de0db4007821e81a321b406880dd0026231c01487e081bb07344fe801481a3207c073886d002a171c06880dd06e20dcc1b685d50f121e4c4a287490c3a11cc463840d01ee22d445d40e7903e21b400a80d1117e039c45d839306e60db40098217118e162c593812c872700440b2c26d1075039e45f80150022334441d40d1802a134c26a84cf117e227406888ba81bb037445f80150b5e169c0b240dd802a16bc2d380e70eae1a6c008883b01ba231c136812d8c660dbc1b68a65113a30bc3f040dd8b96037200ac015113a001441d823d10da04b4457838f836e24e21adc21713390d262e282a98692187200ac86d002a20ec09682a8802b075c436838f002a22bc1f3861104020ea449887e106b602e413d808a86b733ec1e6835b05f90e3e436814f118e0f9c10083a904f608f4498823b036a01d42008025079d0e361a681e287170c7c314438385fa182a026c2c90099031e26780c686f313e4571437788d2192a1bac4690c9104a6234812886d711a4228436588d2113a1b1c4690c990d86234864e86bf11a41d0435b88d2119a037c48100dd0d66242806e86ab120c037435388fe01ba1a8c45f00dd0d3e218806e869b10bc037433b885a01ba19ac3e500dd0cce1f5806e865f0e6c0374325873201ba191c46100dd0c7e231806e86330e4c0374317887201ba189c43f00dd0c1e31e806e860b10f403741238246) (ReplayFast.packedGroup 6 0x1d436641df840607f40ef424f862e2c5200ac28f002a1fe2104cb070945027621b809c835708240e9411f849e21da014c877005223a412b88450fd60004467826b132606ac08f425389362bfa11bc35704c10766422825710ed054e1328844823f35d412d402990ee172c11b80290fd5041e2e2855909960aa202ec30500b9040e02d883e80d301a43f689870c661fc403cc0670fb101a63ec80670fe201a43ea80790fae0acc25d825280f33084034c069050e047c034811705561f4c14f87eb042e172c083823d00ce1fc43eb82b310362b1c4d9822d0baa1e4c3c887490d0a054c1c287df00f21f944a384551266074c158407983b2040c03c429f80ce33943f8411f857a047c3f886090c160a7c28c838a857b0be43f8811f823e1f62111c9e9067e074c03b805704450a7e1a683131c2109de2fd807a8233149c0b884a6821327945548af681d705d40eb8a1880d31f4407587e500d21f444d6823d0ca103ae0ca87d080cf04643f7811f0026172c084861101d61f5c14282870faa1f44224827700ce0d8c30540678a8a019a075c1190fde047c00985cb0212184407587d5047e0a7c15f84330c1618342a28362853f0424075829f0fa903ae08c87ef023e004c2e581090c2207c414880ea823304242fd8289052a1c943eb87d102321f5214fc1970ecd047e14f87ef02120a2414a87250fae047c3e887d513820c140cb8798853f04242a580c684c706dc156423b875604820fdc3a9053d03ae4ab87d0818f0bf43064097865620ca012c36d018e1324056884713f6212c07585c704c620e404b89c507ce119411d827b162e00943aa8acb065a07ea131c0ad108e135c26e8845057a204a075c0ad0ba2211a063c0ad0baa211a060c4cf0ab20e141c08913128a0c6c063861d0b5e17c425780c10df9031e2678559070a0e241c0845901d612345908921018d09461868d25061106e61288b231d2a06e211bc8ed0026005a004c00b00120b320f0c41d17f103460c080d117b502b62e5801d06cd01860c4826280a306dc056401d8faa20cc1b780511066172c0148e071026211419884db003a18cc16e838503c207a411b86ed19c62e9414e806083c3047419885cb0052204c02182ff00a2000441f8845035e326422a8c750d9d007619882ff00a220cc2e580291c0e204c000883f108a177c0f481af03c2010c26d811d19ce0072028c05110660dbe1f4836d865620fa0e5c5e90f3e1ddc3d686030b06187420681ca86cf20cc009884a86a736143fa4061800220fc03088488663172c419801310960cc4319884906a60acc3ea8001107e018614a80610fe90d4e2e588330026212c198863319422122198ca3510710cae00087d4865317041d6827d045a2fd40e489bd00110c8619a89308637115c67c431986062dca10fcdaf06bd056e0ad821e81b7091c06d431588422a0a17bc3a9066a0f32096c2c9025907be2c181ef01d90bbe24a856485b3243c12c40ff8a4e127c24e80ff0b050b5e2118be6858b01542e8878b121618043658ddd1b6d0b0e0a4869e834f13740d342c1828a09f215dc23d04490ab611e893883b301d412c418583b2061210fc495043d0a960f4826083c30ea40f0406d80da102a14dc5c70996156404385cd0b5e24f212bc257119e0a4c475826505fa0a44142880b10be18344e88da9024601646e84265852623ac12b88cf0b960a44142880b10be255c49b82431b5209941b14159866a0ea40ac426f89fe0b0a132c2b31b81095e00087ea849f1fac00088ce848311541aa411f8fae1f444e0811e800f001c3fc423982da0b62068c0d10e7508ce0b8854b15be18346a98099079226b439741298afa04a43f841f180360d8a0c2c18503e2039210fc4ff133508764c38b7306c60bf20c3c60d0672061a102c16b032107ee18e83570635078e14a8289100a0a9c42c41e1863e075609c83e2839b016c5c241cb88aa0df41a941c7824601da0d0c7950f221afc34281a50b0a0524293824c833f0bd40e7418786860d920c1c171049905760db824d0a3e129a0acc31f07c5016e0ac885902ba234c02d8805050e21c20b2c28910b105760ac83b110b105664388c6d052a050c40241518b9621c400988d5133e18cc0a7c987133d050e4e0823f030e222209ec18303b90276069809c82670d34189806a8263134c26e88a109b2233c09888d3056204ac41f413189a621c41498269107d000e24a8002825b0eac19d88f4825304a446a88ed0a8a24da095c01b130d04a6476800117a62642090c23d0b85025e1d48096808f21c41f4804681ff15440e540fd9066152c07e812f0c1103f602385db0bba181c1e38c5c800b001409540fb800a241207bc00519d503be002823281db001410e40eb800a19fa070c0050d390376002833081a3001432d40c1800a1c1a053c0050e25024e009887880ff002c00480bc80d7002c0048204803302ac66585cc802b01a43e1881701661d744e0815d013e0ebc0358093002a029c43d80c110ee01fc1d784d90baa0064099878a818303042a3853516290306059875d13e2057469f8aa4802b024c03580b30eba05743ec80d1020a2704426809f002a02bc06040d181d6024c059875d024601dc0e08af0812702cc3ae824102ba0eb404980ed01c2034406bc3510815034607583ad025202540ac81de8183)) (q (ReplayFast.packedGroup 6 0x298400f8a7a81ab03ac44480d5046a2e12075c0eb01aa05b45278b8481d7035411e8e5081ab009c06a8003007e28c40a181670566090c2a582a904fe26cc0df812681ab08a407584f9000600fc159824301aa14fc08188d3052a059c1548044820714fc31a8ab5116903ae001803f092614c42b581c90a490356001803f0566009c55980eb0c6215bc159824301aa088a075c00308ca00fa06ac1670486071409e409184e60502031c2a705660352013c063036e009c41f80eb042a06344444063804e075c0db8003007e03e4468821504ce33cc0bb855100c6208c11c81851111018e02a8217157213640d04027800600fc031802711a60be44c3406381f2234445080631046024408f838509ae17540b380c9853203fc0ab409180c6208c0db8003012200fa031c8a10212054403182af0285018e07c88d1114213744f28109023e040c1b082170f221a1455d852702a2064c0db8003007e032441f817104ca0574179802f03ca38fc03140c9800600fc1488045074e2acc0648dac8207053c081410981f22344001803f0aa206f4084811e82a30d1c07c88d113ca1e5435f84dd02ca05d40a88103052631b20bac0f911a227943c886850f261a6c26e81b7000600fc0bb82b9039e047c17a838502122aec12881f50a1a1bd436b856682cb083410b811f0a8206b411b859e82a306dc07c81a5029205441b085490ea6129a0a8c53f04a9050e01388d281f32d0c0a880ac80b70acc01f400380060a4c00185fb0026172c30881030c8e15f41ba80f902c9009e14981e3107d000e308801311a6172c001883f052207040224011875a0972001c8d30022216402d80130b9618440018363047e2dcc1538133069a0882001c8d300b614f45c88003017a05d44b38027005e05fa008c067002609d46d6883f00221f0c411401191a6216430885cb036a0a1c02280110afa0d8c18c401190b2184400888d3054617d42e281b5110e1f1408f89e30a8a04742ea87890f2a1e4c4a286f10e922edc30f8ce30aa20834107888108f20df42cf81ad09ee157c59b88a081f3047c41f8143008a077c14a88d281e30c1c01f4009825a0b24172832509ee0ea472389f7058e002204ac21f0b35023e6e0804480c726b4306860905f2014402f806306ca0d0c20081d103fe080c318405183ce07e411781d1012a0ce41a180f106c9008e07c80448023008c0288011001a023a0aacdef04950046008802310f10146264801102aa0664100827b0ec206dc133820105d2014413084a50b2226fa0ccc15509920034100805104f6315a07ec24901fa06620aac0110046133c0aa4161892a05844cd408f811e21da061c5391bf1023e26d886a8023008c26e84d3002221ac10d80c301d1004626c84d309ba172c01184c9032621dc43582e710660044047887b03e22642047c5fb00df0a5c0ac401190ee064c0ef8325032a097c100833300220c7417082e9011e2c541a8806e84bf097c43b42e790ee06dc48f42cd886e0112142c1df115504c621a8044804700fc00984d30992064c09882850402008a142c03f02620ea400984d3036e1374142812110710a160db82850f0a214a098c013014204c212dc30504b50b1e18b8a02856f0ba46f0426d813e02a404e82f684b70a54022423385ba21ea10ec31f007d077e17d81df069a182a0efc2fb03be01ac09982c683bf0bec6de41dd869a0c4c58a41cd859a21aa0dac1cd10e106760568846832b20cc70a887a82b321e40a6c007102d02de05b8044815f02bc411412982b200fa074c3a901d10456172812d029902be40b80010fa50176305834d015e1822018c4c511fa0c144e0805d036a0b3c05a805f033a0f4c0e3803103bd02761828044807f065443e87f10002235408a884b008a232408a884b050a04a44328243013a00fa0e0c98703e20c620c5c18b038207720cac11510960a4443e4115822a23cc0ca829510f9065602287f110fa00040ca88d483fb0c6402241158fe221f4000823311a9044604f80b71466044402240ff85a61e4434287930d362cbc07f40bb875607f2022c0450a9609b4022854b101e096c402854d0a722b6c1d5821d0ff2061c14482ef0fed011610e809f0ff2096c4028115101a01142de8493092a061c3fa89ef0f2a19ac39e87d1017611ec522833481770a4c3f1404584b620146fc80bb02e208f402285c2843b087460387f4843b096c40287f9022a23f466682b716e608742f2881a81ab2b1c12189b3045a09fc11180d4856f04ac47e426d91fa1fd20e9c54104a9061e05c808b1aed049e318862d056e074c0c382f8822b045412d8804822b04544ae8127101e172c319830c84b7096c3fc412785ce2d0c0564115863609b405688fd0c66049c08a431b8b960c3640880130ff105360af814c825302d405b884b1cba1cba067c0b91bf216fc530401d82de02f2006c00d0b9615f400b8013019e204400e829101590076136801c819f0074136800d0b9615f400b801302522324056401d8afa005c00685cb09ea24d4067400d8afa005c186800d05ba0a4c5a1801c861b18e44c84309800201a216ec7ef0002234a166c7df0002228215ec09f14650aae014882885531c04726879704f9064627c8190853f04dc2e8426582e2152c253425b80021f4212bc4fb143107f60cb82bf059d01d60da85c1059e) (ReplayFast.packedGroup 6 0x1de092807680bb21ec06a805c815b024405640e781ce0a1c43140e780b6065c116808a809b03c410e833501ce0684035833b06aa013407a41b9812207641ad8838817b02cc05e41a1834207020d2c2010c15062e06a8382830b001443c4179808e1d520abc51b0a32099a097c0c10b1500764d6801d04b104960d2812e81ef0eac58b40d986860ce4092853301b2103428587bb106a20cc08b849302f220e44f287950f261bc43a4838708f211d41bf8dbd0332104459b80f71c1105561e182f1190226e20a5c4f705ca31aa09cc23d0122090c4188287027200040a8814183f22dca09cc243174904d6021818b1cb62792097c1c304f904a614388308223183409480eb0c1233b429d806a80cf044403341298a8a07c2082c3c91afd000e000800281fb06bc09440fb81220672065c5e9120502560ef81b90a7a06b406581f3012903be1d5825c80e7059c1bd8049162e01cc2198b7280e707ec424816706f6012458b83ab032601cc155837905e20bbc16540738bd20eac00985c50ab2132c3878789128a187414a8455026201ca071c0130b9603864c38b7303e20bf206bc03f1099033600d860a818b21dc0ef887a808b0164022407381a6102a016c0b5059d003605a875c800b2d7c419800d000a054464684c5005a02d4023875c805b00345af8833098a3234016800502a201cc0628b15178207dc1e940c58186055c3ae40738262263a023c247007d005e02d82c1002d00fe0e2815701a60a02016c00507d2054200bc05b007d0036023800596be20cc002886b02aa21ec14b800510d6033424a82d105d200345af883302aa13ec24985bd137a05cc58a80d701a61312006cb5f10660334002886b02aa21ec24a85bf001a2c940f18017051a21344d9805b04fe09f403b80d3041e1e3c168839101c5005e002886b16be20cc0aa8c8c802307d410140058fb2038443d801105fe06bc06685bd00e6205c5af883300aa005c0588043005a00140628de6800b010c05884cf10ce1efc20c83850d22042c07785b10bd617b42fe830f1b960b543ba8005157503be20c80b110ce1efc07d890b1232371c6e5852903c203ba07dc04302690296058890b01de371a016c073102e010c5af88330162038443d80cd0926122c0088055002e003443387bf01fa10641c28691023604140d5845508e61d0c48589191b8e372c5cc802d151e02940f0814b0a5203ea082c3850832133c19e85590bd225b429585291bb62c84678817b12821dca07ecb5f00e6205c02188330162004417f81af019a16f402a801701fa03162ac85e902720f8c22a80c51a2e187207ec01105fe06bc06685bd03a903865af8833075e0382066c3af16be20cc06680e1825e261a066c0fd10d608243ec8073102e2d7c41980b1028221ec00b80110f7e082c14b828d098a06142ff8601081a010c05884cf00aa04e40ff8559019a072c0708c89129a0414120420b81fa21ac3ec8073102e010c5af8833016204d2104c87b01fa21ac039881716be20cc20c87d90162010c09a81859216372c1618dc6828321ec006818503c601cc5af883300220a34426824300b6170c0a085d90651061643d80fd10d6005c03988170022133c5af883300aa1efc6f387d90ab217a40588043052e082c06680e1018a17a434386890d1a25144858a770d0a2c7416186e2819b2e0c3438945019903861088219007a03845958d171465055627d820881fb13ec5af883301fa05545af8bd682ab2d7c4198155030a13ec3ae815f0946152c6464155830a13ec0aa80d310d21e1c140418582e6095a0aac13b030a0adc3ae401183d22d7c41980fd098a06dc008813b030a0554152420d836a070610e81c083ff379c0dfc21d00b606fa06bc4a9027607fc06b4073841a13f409c8072841b08340b384fd16be20cc64684c50092087c0698065946204ec58a806503cd087e106800d043e078c51f421f841a2d7c41984c50486016c13f420f81a604ec752420d89fa08265af80fd10650816059875c835707040d581be83ab08740ea4203859a2c5206cc0d906c9049606c836a81eb0364092404581ea0112091c12300890806181804483ff0d3c022405980b2011202fc05f008902d605a8044816702cc02241f988920112032c065008907de223804483eb112c02240d381a601120f8c61106c5078e308837683a318441ba41cf8c22191a0ddc611037506ce30881b2838f18442bb403f8c6200fa0e0c629007d06fe316803e837b18ac01f41b583ee00fa0d2c2b5007d06862b5803e833318d401f40d197b20342060c5c90181006626e80188317135c545418582be08220bfc5c105b105d62f4861e82cb057c0c54157848e0afa04dc4f90409015e114809a8067015c01940c38926030a05dc23f017503ce05c80f2814302840014151800621c20a7c5371ca9050e0ef811e827b071c02241278002000c03f8df882130c8c01f41038676310a03fc54d0a7201fa07cc6bd007d03ae2228e24812302441248291008a152c49b801e81ab0be401f4091898a0a4c16e8291008a270404887790752011402f82f102e60b8c3f183d0812302d43bc402790f200043f6401f8006007c01340638612000a013c30905b9007e00180011be9000e07c8027000600fc06a801f00c60acc048401f828621646d6828716e620fc022823d02e2))) (q (q (ReplayFast.packedGroup 6 0x32c05a804b012201cc409801303be02442e581410222036422280c680e7032c05a804b0afa00a4048814100e604a2025c0cb016a077c0098833019a012c0fc40cb802601e406580090166034406a809104b605e440940d5802600240598833102e09b43c140d18afa033e014854106f2018c65240cb802617ec2e581d100420324048829500c3055c1d482ef00c103262fd8833052e0532010c0010afa00a42a0805706f2059c114802105d606442ce835f00e206ca063c43300d5013e2be802906f208a44cb802105e2346c02740b581922122059c839012221aa01cc039000102964858259013e02cc2fc80d681270aac0ef882c810f0cd4085893080fb00041c284cb0d9e03e4239406f800207ac0f6829a80c301840fb8131162e030c1a04063892a057c2514061830a02d43cc404f8002059c1bc89970a820644178804f0366382a02ac001099615642e381130baa1e243ca8791122619ac3428081181a04ba029c54b01fe033c2fc4051997603a2024c001084e132c2f485c9010e041c22680cb02021e2c294852b121602ac0684039840e06ca01ac0010b8e03a404f829e805b02ac09b8d20804f0b94164809d022a0f4c01683ca803716fc24a816f05a1003e0b8854109ee014c25480930595001e0ad82e504de0f440b682ce8003001c007800100c60012000c00702a2003c0008004801f001c007802711a1003e007806100fa012401a80070286006c0a88069015e0734001803901aa014410681dc80a300d4024800f000e054403e801b0286018403480af039a00e406a823d0c0e014403740398156058a01ac049001e01f400d8061000e0aec1d1815100d202bc52581cc8037018411e80350402006a007c0070092007c03481511066015401c807d039a003c08f814705161e2c426890b048608941d18d0a80fb01f4024403980aa0124034800700720734007811f028e1e2c00381510f7e219c2a580df03fa18340578135081a004416a850b014900e600381510072012200dc225075a006a01cc54b0c1a00e412640b985a6352203ec1d70a960984742824c8093001c11980b9018e018400381b702a202bc02481cd13ca1e2c147817100fa0396485842701af1a7c6e5404983ae05c402481830a9a01ac1d682ba818f001c05c823302a2031c000c00100f5031e00380bd82a208f40b889670112005406b40618312085403040b9800e054404b8091000e054443d80a7811a20ca04ac2c50a52029a049c2e902e612a2044c0bd040901f604f80ab00f901461d68224806b09a400381b70a9605c413282b116e605741ae810503ca26b471f80508063052416984a6803718345c485490601003e00d8094800f001c00780b8800f00c4003809116e610cc62e81550425001e0038031031600d4131819c80df152429b8300806b00c403481b701ee001c018806903f606dc0448263021220e407788131066211416980e506b500c601a809110f607ec0378030800f024c00380c700d103de2a4853700d60eac11d8225027220ca072c149094d031e2a580c701ca02440fd81b70a9602244fd87950cd6205c5b9854b086611140fc8155147a129c65782da81cb06dc07f80e5073a09140c6815f04a603dc0be40e5836e152c6fc80ff0ea9001e00380928193024443d4007806a001c018c3350061001e01a80e5012227ec43d886b052e056400382a102ce032415540b585e202d454f411b9902090c253828d109d03261c284d7019104260cc809481ff152c6fc82650a96183416583c9135903be40987d5107204d4422402989f200a205cc0ad0009003e0f4800e806b098c01a40a382e220b4455887b11de01fe4f287950cd6019c4b3406184d60182036c0b90235010e1d4887e807f2f04035854d094d00d64248833004a1e4c34d87950d7e1f5409c819d036e00fc07781d901fe00d4036883900fe135c05188131c0e06e402181490352129c0bb82d317820c2c0da819e81ff0674419802501de07643c886850faa0a5408e81ad1072042407f84dd070a198c70386010b1903be0cd8186807f20cc3ea8139033a06dc1448831038203bc40981a7024e01fc04482950372052425389b9007e0b3a0d6c2e50112086c1a2815f075604c40c283d0834f204c0ce89fb03371e4c34d87950d7e06b43ea819d036e09e42a081d3107209840a4804309ba0b4c0d3830b02ee066a084c833033a00940c982a101fe0762072c1b70112075c13c80e480db042419d83ab00d9040e4d68a610ef2030c0678dd50a9a040a0e3c29510ee0a5408984210cc621aa05bc171016d07060db81db13fe09c43aa4035825a022401a834481ff204c41c80a30532135c1c280fe830f15040518269102502de05b8966830b02dc1a9416f82de02cc12c41799a3e0bda02fc285114d008e011805f0eb9055e5d288328237061c3ae410b88aa0d22009c01303090396133815701ca081c0e340fb8156044c20d89fb0f2a1e2c3c9866b12161d242dd404b809601e207cc10b023611c40e0405b81f60612019c1390122011c03b805b011603e458b817905da00ca0e1c1f7026201aa0e0c1ef0b19054e3e18832824b054c2a2819919ae181c09280f48343337c435419782260d2a092c44501b22c5a02dc05b011d03d6304860b059a36a2045c0b50115007611e8295016e007205fc0bf0045) (ReplayFast.packedGroup 6 0x31ec01f400f9066001c006800b052e0172003c00d0016001c007887b016e02f2003c0011066001c00680090afa001443c800b03fa21ec0098195051a2134023801900ee048c02c8045002a008c05f80d3034605cc017813b09510066146824310990056002887903fa06540918059065e011405f80d305d205cc09d836905c62c52009c0010023009c07e40078f86001a007c97b0349001e005800d1066001c0a881fd10f600140468878800f000404e800701f90036000800510f2002426587d90baa1e54335800d02a2065c000800d02a2001443c800f0fb2002426585d50f16242c0ac801102e2006c5b9896704ca10340c740118002001443c84cb0baa1e2c48588330162152c5b9840d00221b2c1df84930061003e000800b0fb2001443c8009099600340a88153000a21e42ea878b121602c40078b73081a0054008400f8002059c00288790baa1e2c48c890b0b8e21ec20c8d3d02d21314293807700b2089c0f3400d80021f6400288790012132c2ea87930f2a19ac0068113001e205c02881a0801f003c419823d01e60ea42fc85c2801f0004002887909960432006c005001a05040ac400d8f860004004801d10d60e140028879028221ec2be836103261f6426585d50f221a143c987490f7e20cc007800d08aa11cc300807c801f14e406184930236010a006c001001606aa004c00910ee001443c87d90016003440b800f02a2004c06280f1051e06fc4264013805a0002007c00910ee002c0268001000a21e4006881709a6002443b800b0baa1e54335800f10f62f4c041400f8fb2044c0028879102e03240b8814b00e50036000800910ee001443c85c70fb20de4169800d02a202ac2e8878b1216262c1df842701890026005801310ee001443c800902a208cc00780a680272f4c07a4009800221dc002887900160504006814d001203f2006c0cf10ed002e00580190026172c03c800d000600a40108053005600d441680a3042e0b9414380550132218c09682c901760b1c621403580160a54006402b80a60a5447540298f8600860058079001a000c00c80e301090036000800b0032004c2e580790b92219c3df8877001a205c01481710042054405585d10f121e2c3c9890b0e9200ac119854b0c1a261c20681f1077e02e4099402b8002004c02480c1062900860008029002621dc2e4805310f617a455c80210f1225145d0845500560b9409682c9022a02641278074805700040d783208053000400985cb10660a5c05a828b109a261c5b981f1136604cc0dd81c9029d00360b38969001900860098035038d00360008013003221dc00585cb00f220cc054844d0f16242c0068151052e02d44c38b7303e210340998015877e0b4c01d400d802600642e5800d01c202d2006c833052e002a003c15b001a001a005c0010032004c2e585c900420544050811f0f7e1564265844d0f121e2c3c889450d0a00ac11981cf0bd205d41a4829d08aa00a44198171003600dc057814d12ce08f400a8089014a2134371816501b610340478119027a002c1ab8358806f00840508153005300040108151003200ac1198013023e01e4226878b123217a45ff87910d0a242c3c489450996156405087bf10ce17240588181051a00a405780950dc500ae00985cb03fa07c44c340298002059c01080130032047c2268789128a156405085c902ea0a3414e884d04862b1c0478064804302dc00081410032004c0ec80b50996008438787890f2a1e4435f8685005200042e4801303b2156426589130102172c0ac8091006e381c0978812804300040a080b5002600640ec80210053009c0d780010ab2004c26585e9010d008603c8141002600640ec802101220182010c0010026050405a844d0f221a143ca866b0ab217a4265834908b2064c3df801d01660e142c5804100de03b200ec15b001a03a200cc00100f2004c2e4857d003a054405088670f7e006406285e9004202bc2698d210f121e543c58913128a19ac48580290156109c147810f0302276c1dc82d701ba16d42af8349096205d4080817b007900a600e80a1009615f400c80c5001f05440b88541047a298400d816f001e005404484a705e600ac42681c5066e2bc2010c7c300950066000801d0026054403c8029015e134c6228001003a02840a88013005202bc690878b12160064119804b00422e44249840d02420e8c533817e8053007400c8233002602840a88079009615f40c9809b01f600860088b908033000400e80a102a2012c03c80130b9217ec01080af029a134c00c80ab130a073416985808043004c2e585fb03a2012c0b5809b000215f4014854106f208a402b859d06ae06cc01c807103620c441af401d8002012c2be80130042077c004807f009e08ac2ea87950cd6007402f809300ce040a00ec07f003a012a03fc04f102e004c0108079001221ac02581710a8208f4530806d0bee0f240bc404f809609ac027402180f2012c0108097013e004c0b8814b00a622ac03f882c813f15f4014809f046201b4193409f8002004c08e8327013e01b40b082df1155025e010804b10f62e4462e849305590086025801d000217ec03c8013009617240108817029a1744089879502e2052c335807390d60af44b340218026172c2fd81d10041012e02581510142025c039812b016901ce04680128097)) (q (ReplayFast.packedGroup 3 0x1a006c005027e04e4048854b00b6002c0ec81250332204c5918cd702ce0de45d789b88013001414a8000800f13fc25440018002016c0058141016a0044002814100f6000400280ad000e05042be83610016024409c811d0012204c4c68ca3053a09f40a281bc8013001400580331945001e002814100f607640028091023a00943ca866b019e204c0038cdf0165001e2a0800509ee0b940318d4d13ee022c0e183d0800b0034005805d0002001443c85c70012132c3ec801302a217343c580070156003c0b8800d0afa002c14780e5109a16fc10e801680270004007800d001603f40b882e5025a0b2408a809900da) (q (ReplayFast.packedGroup 2 0xc13b4001800e0014000805300f5001e0008053000e001414a800b01cd001e05b8001800a007c00580010012062c05a40018002016c0028117001202d42a58091027e04e4006800f0166001c409898d07f20a740758b7304fa10cc0e4806a800f059c003400f800a045c01287930e920a0c528400785ca) (ReplayFast.packedGroup 0 0x20014001800700d208ca003c0050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459268 : (runProg 6 (evenMask 217) (s2459268,get4 s2459268 0) p2459268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h50 h58 h64 h75 h86 h91 h96 h107 h114 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2459268 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3969,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1167 71),(R u101 Z2304 101),(R u30 Z3178 30)⟩,⟨⟨(R u7 Z341 7),Z4082,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1498 u94 94) u125 125),Z2483,Z3397⟩,⟨(R u7 Z725 7),Z1822,Z2690,Z3651⟩,⟨(R Z943 u27 27),Z2025,Z2869,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3989,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u86 Z1209 86),Z2345,(R Z3234 u64 64)⟩,⟨⟨Z443,Z4105,Z443,Z443⟩,Z1556,(R (R u114 Z2588 114) u122 122),Z3475⟩,⟨Z782,(R u37 Z1873 37),(R u101 Z2742 101),Z3696⟩,⟨Z989,Z2059,Z2909,Z3877⟩⟩,⟨⟨⟨Z159,Z4027,Z159,Z159⟩,(R u121 Z1270 121),Z2370,Z3302⟩,⟨⟨Z557,Z4127,Z557,Z557⟩,(R (R Z1631 u28 28) u64 64),(R Z2642 u123 123),Z3519⟩,⟨(R u65 Z849 65),(R u101 Z1899 101),(R u114 (R u86 Z2792 86) 114),Z3758⟩,⟨(R u86 Z1050 86),Z2145,(R u121 Z2944 121),Z3915⟩⟩,⟨⟨⟨Z291,Z4062,Z291,Z291⟩,(R u91 (R u75 Z1373 75) 91),Z2411,Z3328⟩,⟨⟨Z679,Z4158,Z679,Z679⟩,(R u114 Z1750 114),(R u114 Z2674 114),Z3604⟩,⟨(R u114 Z899 114),(R u101 Z1938 101),Z2821,Z3811⟩,⟨(R (R u86 Z1124 86) u94 94),(R u107 (R u75 Z2214 75) 107),(R (R Z3100 u122 122) u123 123),(R Z3949 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3975,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1175 71),(R u101 Z2320 101),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z360,Z4086,Z360,Z360⟩,(R u30 Z1504 30),Z2487,Z3433⟩,⟨Z764,(R Z1839 u44 44),Z2698,Z3656⟩,⟨(R u91 Z952 91),Z2031,(R Z2883 u64 64),Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3995,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u86 Z1221 86),Z2353,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z452,Z4111,Z452,Z452⟩,Z1568,(R (R u114 Z2593 114) u122 122),Z3489⟩,⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R u37 Z1879 37),Z2755,Z3712⟩,⟨(R Z995 u28 28),(R u121 (R u107 Z2093 107) 121),(R u57 Z2920 57),Z3881⟩⟩,⟨⟨⟨Z180,Z4032,Z180,Z180⟩,Z1288,Z2374,(R Z3313 u96 96)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4131,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u37 (R u1 Z1678 1) 37),Z2647,Z3563⟩,⟨Z864,(R u37 Z1906 37),(R u114 Z2796 114),Z3762⟩,⟨(R u86 Z1058 86),Z2161,(R u57 Z3010 57),Z3929⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4066 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u91 Z1389 91) u123 123),Z2435,Z3338⟩,⟨⟨Z687,Z4162,Z687,Z687⟩,(R u114 Z1754 114),Z2678,Z3615⟩,⟨Z904,Z1957,Z2833,Z3820⟩,⟨Z1129,(R u107 Z2252 107),(R u57 Z3106 57),(R Z3955 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3979,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1189,Z2333,Z3211⟩,⟨⟨(R u71 Z366 71),Z4096,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u30 Z1512 30),(R u121 (R u114 Z2516 114) 121),Z3439⟩,⟨Z770,Z1857,(R u37 Z2710 37),Z3663⟩,⟨(R Z966 u67 67),Z2050,Z2888,Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4018,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1235,Z2359,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z456,Z4115,Z456,Z456⟩,(R u91 Z1590 91),Z2616,Z3500⟩,⟨(R u1 Z819 1),(R u37 (R Z1888 u5 5) 37),(R u114 Z2780 114),Z3742⟩,⟨Z1019,Z2122,(R u57 Z2924 57),Z3885⟩⟩,⟨⟨⟨Z247,Z4052,Z247,Z247⟩,Z1328,Z2379,Z3317⟩,⟨⟨(R Z624 u5 5),Z4137,(R Z624 u5 5),(R Z624 u5 5)⟩,(R u101 (R u65 Z1704 65) 101),Z2655,Z3569⟩,⟨(R (R Z887 u22 22) u50 50),(R u37 Z1911 37),Z2806,Z3786⟩,⟨(R Z1075 u69 69),(R Z2168 u122 122),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4070 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1435,Z2450,Z3372⟩,⟨⟨(R Z699 u94 94),Z4166,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u114 Z1758 114),Z2682,Z3619⟩,⟨(R u114 (R u86 Z908 86) 114),(R u37 (R u7 Z1973 7) 37),Z2843,Z3825⟩,⟨(R u7 Z1145 7),Z2260,(R u57 Z3116 57),(R Z3959 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3985,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1201,Z2341,Z3230⟩,⟨⟨(R u71 Z370 71),Z4100,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u30 (R Z1524 u22 22) 30),(R u121 Z2529 121),Z3458⟩,⟨Z775,Z1867,(R u101 Z2729 101),Z3670⟩,⟨Z976,Z2054,Z2903,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4022,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1253 57),Z2366,Z3295⟩,⟨⟨Z486,Z4123,Z486,Z486⟩,(R (R Z1603 u79 79) u96 96),Z2624,Z3510⟩,⟨(R u65 Z840 65),(R u101 Z1892 101),(R u114 (R u86 Z2786 86) 114),Z3753⟩,⟨Z1023,(R (R Z2140 u44 44) u58 58),(R u57 Z2928 57),Z3899⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4056,(R u86 Z287 86),(R u86 Z287 86)⟩,(R (R Z1339 u94 94) u122 122),Z2392,Z3322⟩,⟨⟨Z652,Z4149,Z652,Z652⟩,Z1730,Z2665,Z3595⟩,⟨Z892,(R u101 Z1933 101),Z2811,Z3792⟩,⟨(R u86 Z1108 86),(R u107 (R u75 Z2203 75) 107),Z3096,(R (R Z3945 u76 76) u96 96)⟩⟩,⟨⟨⟨Z334,(R Z4076 u96 96),Z334,Z334⟩,Z1487,(R (R Z2461 u44 44) u64 64),Z3385⟩,⟨(R Z704 u94 94),(R Z1791 u43 43),(R u114 Z2686 114),Z3635⟩,⟨Z921,(R u101 (R u71 Z1999 71) 101),Z2857,Z3829⟩,⟨(R u71 Z1158 71),(R Z2275 u76 76),(R u57 Z3124 57),(R Z3965 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3970,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1169 71),(R u101 Z2311 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4083,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1499 u125 125),Z2484,Z3403⟩,⟨(R Z728 u11 11),Z1825,Z2691,Z3652⟩,⟨(R u91 Z945 91),Z2026,(R Z2880 u64 64),Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3990,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u86 Z1212 86),Z2346,(R Z3235 u64 64)⟩,⟨⟨Z444,Z4107,Z444,Z444⟩,Z1557,(R (R u114 Z2589 114) u122 122),Z3479⟩,⟨Z799,(R u37 Z1874 37),(R u101 Z2745 101),Z3707⟩,⟨(R Z991 u28 28),Z2064,Z2910,Z3878⟩⟩,⟨⟨⟨Z161,Z4029,Z161,Z161⟩,(R u121 (R u91 Z1274 91) 121),Z2371,Z3304⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z4128,(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2644 u123 123),Z3524⟩,⟨(R u65 Z853 65),(R u101 Z1901 101),Z2793,Z3759⟩,⟨(R u86 Z1051 86),Z2148,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3918⟩⟩,⟨⟨⟨(R u86 Z292 86),Z4063,(R u86 Z292 86),(R u86 Z292 86)⟩,(R u91 (R u75 Z1375 75) 91),(R u107 Z2414 107),Z3333⟩,⟨⟨Z682,Z4159,Z682,Z682⟩,Z1751,(R u114 Z2675 114),Z3610⟩,⟨(R u86 Z901 86),(R u101 Z1939 101),Z2824,Z3813⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R u107 Z2217 107) u123 123),(R (R Z3101 u122 122) u123 123),(R Z3950 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3976,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1177,(R Z2325 u125 125),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z362 71),Z4090,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u30 Z1506 30),Z2488,Z3434⟩,⟨Z765,(R Z1842 u44 44),Z2700,Z3658⟩,⟨(R u91 Z954 91),Z2033,(R Z2884 u64 64),Z3859⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3996,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u86 Z1224 86),Z2354,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z453,Z4112,Z453,Z453⟩,Z1569,Z2594,Z3491⟩,⟨Z811,(R u37 Z1880 37),Z2767,Z3713⟩,⟨(R Z996 u28 28),(R u121 Z2096 121),(R u57 Z2921 57),Z3882⟩⟩,⟨⟨⟨Z183,Z4033,Z183,Z183⟩,(R u30 Z1293 30),Z2375,(R Z3314 u96 96)⟩,⟨⟨Z599,Z4133,Z599,Z599⟩,(R u101 (R u65 Z1692 65) 101),Z2652,Z3564⟩,⟨Z866,(R u37 Z1907 37),(R u114 (R u86 Z2797 86) 114),Z3763⟩,⟨Z1060,(R Z2164 u122 122),Z3052,Z3931⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4067 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u91 Z1422 91),Z2437,Z3339⟩,⟨⟨Z689,Z4163,Z689,Z689⟩,(R u114 Z1755 114),Z2679,Z3616⟩,⟨(R u114 Z905 114),Z1958,Z2834,Z3821⟩,⟨(R u7 Z1135 7),(R u107 Z2254 107),(R u57 Z3110 57),(R Z3956 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3981,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1191,Z2335,Z3225⟩,⟨⟨(R u71 Z367 71),Z4097,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u30 Z1513 30),(R u121 (R u114 Z2519 114) 121),Z3443⟩,⟨Z771,Z1861,(R u37 Z2712 37),Z3665⟩,⟨Z970,Z2051,Z2890,Z3863⟩⟩,⟨⟨⟨Z87,(R Z4019 u96 96),Z87,Z87⟩,(R u57 Z1242 57),Z2361,Z3291⟩,⟨⟨Z483,Z4118,Z483,Z483⟩,(R u91 Z1592 91),Z2618,Z3501⟩,⟨(R u1 Z821 1),(R u101 Z1889 101),Z2781,Z3745⟩,⟨Z1020,Z2124,(R u57 Z2925 57),Z3886⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4053,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R (R Z1336 u94 94) u122 122),Z2380,Z3318⟩,⟨⟨Z635,Z4138,Z635,Z635⟩,Z1712,Z2656,Z3570⟩,⟨(R (R Z889 u22 22) u50 50),(R u37 Z1912 37),Z2807,Z3787⟩,⟨(R u86 Z1103 86),(R Z2169 u122 122),(R (R (R Z3076 u28 28) u44 44) u58 58),(R Z3940 u76 76)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4072 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1446 u76 76) u96 96),(R (R Z2456 u44 44) u64 64),Z3373⟩,⟨⟨(R Z701 u94 94),Z4167,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1760,Z2683,Z3620⟩,⟨(R u114 (R u86 Z909 86) 114),(R u37 (R u7 Z1974 7) 37),Z2850,Z3826⟩,⟨(R u7 Z1146 7),Z2261,(R u57 Z3117 57),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3986,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1202,Z2342,Z3231⟩,⟨⟨Z386,Z4102,Z386,Z386⟩,(R u30 (R Z1525 u22 22) 30),(R u121 Z2532 121),Z3460⟩,⟨Z776,Z1868,(R u101 Z2732 101),Z3689⟩,⟨Z980,Z2055,Z2906,Z3874⟩⟩,⟨⟨⟨Z141,Z4023,Z141,Z141⟩,(R u57 Z1254 57),Z2367,Z3296⟩,⟨⟨(R (R Z487 u73 73) u76 76),Z4124,(R (R Z487 u73 73) u76 76),(R (R Z487 u73 73) u76 76)⟩,(R u30 Z1608 30),Z2626,Z3512⟩,⟨(R u65 Z843 65),(R u101 Z1895 101),(R u86 Z2788 86),Z3754⟩,⟨(R (R Z1044 u5 5) u22 22),(R (R Z2141 u44 44) u58 58),(R (R u57 Z2929 57) u58 58),Z3903⟩⟩,⟨⟨⟨Z288,Z4058,Z288,Z288⟩,(R (R Z1340 u94 94) u122 122),(R Z2404 u43 43),Z3324⟩,⟨⟨(R u30 Z664 30),Z4150,(R u30 Z664 30),(R u30 Z664 30)⟩,(R Z1735 u50 50),Z2666,Z3599⟩,⟨(R u114 Z894 114),(R u101 Z1934 101),Z2813,Z3794⟩,⟨(R u86 Z1109 86),(R u107 (R u75 Z2205 75) 107),Z3097,(R Z3946 u76 76)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4077 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1494 u94 94),Z2464,Z3386⟩,⟨(R u7 Z707 7),(R u107 Z1799 107),(R u114 Z2687 114),Z3641⟩,⟨Z924,(R u101 (R u71 Z2000 71) 101),Z2858,Z3830⟩,⟨(R u71 Z1161 71),Z2276,Z3158,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3971,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1171 71),(R u101 Z2313 101),Z3198⟩,⟨⟨(R u7 Z343 7),Z4084,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u30 Z1501 30),Z2485,Z3410⟩,⟨Z758,Z1831,Z2692,Z3653⟩,⟨Z947,Z2028,(R Z2881 u64 64),Z3839⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3992,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1215,Z2347,(R Z3236 u64 64)⟩,⟨⟨Z450,Z4109,Z450,Z450⟩,Z1562,(R (R u114 Z2591 114) u122 122),Z3486⟩,⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R u37 Z1875 37),(R Z2748 u125 125),Z3708⟩,⟨(R Z992 u28 28),(R u57 Z2070 57),Z2911,Z3879⟩⟩,⟨⟨⟨Z164,Z4030,Z164,Z164⟩,(R u121 (R u91 Z1276 91) 121),Z2372,Z3307⟩,⟨⟨(R (R (R Z570 u11 11) u28 28) u44 44),Z4129,(R (R (R Z570 u11 11) u28 28) u44 44),(R (R (R Z570 u11 11) u28 28) u44 44)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2645 u123 123),Z3545⟩,⟨(R u65 Z856 65),(R u101 (R Z1904 u69 69) 101),(R u86 Z2794 86),Z3760⟩,⟨(R u86 Z1054 86),Z2152,(R u57 Z3000 57),Z3921⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4064,(R u86 Z293 86),(R u86 Z293 86)⟩,(R u91 (R u75 Z1381 75) 91),(R u107 Z2420 107),Z3335⟩,⟨⟨Z683,Z4160,Z683,Z683⟩,(R u114 Z1752 114),(R u114 Z2676 114),Z3613⟩,⟨(R u86 Z902 86),(R u101 Z1940 101),Z2829,Z3816⟩,⟨(R (R u86 Z1127 86) u94 94),(R u107 Z2250 107),(R (R Z3102 u122 122) u123 123),(R Z3951 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z3977,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1182,Z2329,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z363 71),Z4094,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u30 Z1507 30),(R u57 Z2499 57),Z3436⟩,⟨Z768,(R Z1843 u44 44),(R u37 Z2703 37),Z3660⟩,⟨(R u91 Z958 91),Z2034,(R Z2885 u64 64),Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3997,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1227,Z2356,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z454,Z4113,Z454,Z454⟩,(R Z1574 u27 27),Z2613,Z3495⟩,⟨(R u1 Z814 1),(R u37 Z1882 37),(R (R Z2776 u22 22) u50 50),Z3715⟩,⟨Z1017,(R u121 (R u107 Z2102 107) 121),(R u57 Z2922 57),Z3883⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),(R Z4050 u96 96),(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,(R u30 Z1305 30),Z2376,(R Z3315 u96 96)⟩,⟨⟨(R Z621 u5 5),Z4135,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u101 (R u65 Z1698 65) 101),Z2653,Z3566⟩,⟨Z878,(R u37 Z1908 37),(R u114 (R u86 Z2798 86) 114),Z3764⟩,⟨Z1064,(R Z2166 u122 122),(R (R (R Z3073 u44 44) u58 58) u64 64),Z3933⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4068 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u91 Z1424 91),Z2439,Z3351⟩,⟨⟨Z691,Z4164,Z691,Z691⟩,Z1756,Z2680,Z3617⟩,⟨(R u114 Z906 114),(R u37 (R u7 Z1962 7) 37),Z2837,Z3823⟩,⟨(R u7 Z1137 7),(R u107 Z2255 107),(R u57 Z3111 57),(R Z3957 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3983,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1199,Z2336,Z3228⟩,⟨⟨(R u71 Z368 71),Z4098,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u30 Z1516 30),(R u121 (R u114 Z2523 114) 121),Z3446⟩,⟨Z772,Z1865,(R u37 Z2716 37),Z3666⟩,⟨Z971,Z2052,Z2894,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4020,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1244 57),Z2362,Z3292⟩,⟨⟨Z484,Z4119,Z484,Z484⟩,Z1594,Z2619,Z3508⟩,⟨(R u1 Z825 1),(R u101 Z1890 101),(R u86 Z2783 86),Z3746⟩,⟨Z1021,Z2135,(R u57 Z2926 57),(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z284,Z4054,Z284,Z284⟩,(R (R Z1337 u94 94) u122 122),Z2382,Z3319⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z4139,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,Z1723,Z2657,Z3589⟩,⟨(R (R Z890 u22 22) u50 50),(R u37 Z1915 37),Z2808,Z3789⟩,⟨(R u86 Z1105 86),(R u107 Z2198 107),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R Z3942 u76 76)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4074 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1447,(R (R Z2458 u44 44) u64 64),Z3382⟩,⟨(R Z702 u94 94),Z1765,(R u114 Z2684 114),Z3632⟩,⟨(R u114 Z910 114),(R u101 (R u71 Z1988 71) 101),Z2855,Z3827⟩,⟨(R u7 Z1148 7),Z2263,(R u57 Z3118 57),Z3962⟩⟩⟩,⟨⟨⟨⟨Z61,Z3987,Z61,Z61⟩,(R Z1203 u22 22),Z2343,(R Z3232 u64 64)⟩,⟨⟨(R Z410 u11 11),Z4103,(R Z410 u11 11),(R Z410 u11 11)⟩,Z1553,(R u114 Z2573 114),Z3469⟩,⟨Z777,Z1869,(R u101 Z2736 101),Z3690⟩,⟨Z982,Z2056,Z2907,Z3875⟩⟩,⟨⟨⟨Z155,Z4024,Z155,Z155⟩,(R u121 (R u91 Z1265 91) 121),Z2368,Z3298⟩,⟨⟨(R (R Z488 u73 73) u76 76),Z4125,(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,(R u30 Z1609 30),Z2632,Z3514⟩,⟨(R u65 Z845 65),(R u101 Z1896 101),(R u114 Z2790 114),Z3756⟩,⟨(R (R Z1046 u5 5) u22 22),(R Z2142 u58 58),(R u121 Z2942 121),Z3907⟩⟩,⟨⟨⟨(R u86 Z289 86),Z4060,(R u86 Z289 86),(R u86 Z289 86)⟩,(R u91 (R u75 Z1370 75) 91),(R Z2408 u43 43),Z3325⟩,⟨⟨(R u30 Z668 30),Z4151,(R u30 Z668 30),(R u30 Z668 30)⟩,(R Z1737 u50 50),Z2667,Z3601⟩,⟨(R u86 Z895 86),(R u101 Z1936 101),Z2815,Z3803⟩,⟨(R u86 Z1112 86),(R u107 (R u75 Z2209 75) 107),Z3098,(R Z3947 u76 76)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4078 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1495 u94 94) u125 125),Z2475,Z3388⟩,⟨(R u7 Z713 7),(R Z1814 u67 67),(R u114 Z2688 114),Z3644⟩,⟨(R Z938 u27 27),Z2011,Z2859,Z3831⟩,⟨(R u71 Z1163 71),(R u37 Z2278 37),(R u30 Z3167 30),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3973,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1174 71),(R u101 Z2317 101),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u7 Z344 7),Z4085,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u30 Z1503 30),Z2486,Z3432⟩,⟨Z761,Z1837,Z2693,Z3654⟩,⟨(R u91 Z948 91),Z2029,Z2882,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3994,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u86 Z1220 86),Z2348,Z3246⟩,⟨⟨Z451,Z4110,Z451,Z451⟩,Z1563,(R (R u114 Z2592 114) u122 122),Z3488⟩,⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R u37 Z1876 37),Z2753,Z3710⟩,⟨(R Z994 u28 28),(R u57 Z2074 57),(R u57 Z2919 57),Z3880⟩⟩,⟨⟨⟨Z179,Z4031,Z179,Z179⟩,(R u121 Z1279 121),Z2373,(R Z3312 u96 96)⟩,⟨⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z4130,(R (R (R Z571 u11 11) u28 28) u44 44),(R (R (R Z571 u11 11) u28 28) u44 44)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2646 u123 123),Z3550⟩,⟨Z859,Z1905,(R u86 Z2795 86),Z3761⟩,⟨(R u86 Z1056 86),Z2154,(R u57 Z3001 57),Z3925⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4065 u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u91 (R u75 Z1384 75) 91),(R Z2432 u79 79),Z3337⟩,⟨⟨Z685,Z4161,Z685,Z685⟩,Z1753,(R u114 Z2677 114),Z3614⟩,⟨(R u114 (R u86 Z903 86) 114),(R u101 Z1941 101),Z2832,Z3818⟩,⟨(R (R u86 Z1128 86) u94 94),(R u107 Z2251 107),(R Z3104 u122 122),(R Z3953 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3978,Z35,Z35⟩,Z1187,Z2330,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u71 Z365 71),Z4095,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u30 Z1510 30),(R u57 Z2503 57),Z3437⟩,⟨Z769,(R Z1844 u44 44),(R u37 Z2706 37),Z3661⟩,⟨(R u91 Z961 91),Z2048,Z2887,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3998,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1233 u96 96),Z2358,(R Z3262 u123 123)⟩,⟨⟨Z455,Z4114,Z455,Z455⟩,(R Z1579 u27 27),Z2615,Z3496⟩,⟨(R u1 Z817 1),(R u37 Z1885 37),(R (R Z2778 u22 22) u50 50),Z3737⟩,⟨Z1018,Z2117,(R u57 Z2923 57),Z3884⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4051,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R (R Z1312 u28 28) u58 58),Z2377,(R Z3316 u96 96)⟩,⟨⟨(R Z623 u5 5),Z4136,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u101 (R u65 Z1703 65) 101),Z2654,Z3568⟩,⟨(R Z885 u22 22),(R u37 Z1910 37),(R u86 Z2799 86),Z3784⟩,⟨Z1067,(R Z2167 u122 122),(R (R (R Z3074 u28 28) u58 58) u64 64),Z3935⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4069 u96 96),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u91 Z1429 91),Z2444,Z3359⟩,⟨⟨Z696,Z4165,Z696,Z696⟩,(R u114 Z1757 114),Z2681,Z3618⟩,⟨(R u86 Z907 86),(R u37 (R u7 Z1971 7) 37),Z2841,Z3824⟩,⟨(R u7 Z1139 7),(R u107 Z2257 107),(R u57 Z3112 57),(R Z3958 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3984 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1200,Z2340,Z3229⟩,⟨⟨(R u71 Z369 71),Z4099,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u30 Z1519 30),(R u121 Z2525 121),Z3452⟩,⟨Z774,Z1866,Z2722,Z3668⟩,⟨Z973,Z2053,Z2899,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4021,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1245 57),Z2365,Z3293⟩,⟨⟨Z485,Z4122,Z485,Z485⟩,(R u91 Z1597 91),Z2621,Z3509⟩,⟨Z833,(R u101 Z1891 101),(R u114 Z2784 114),Z3752⟩,⟨Z1022,(R (R Z2138 u44 44) u58 58),(R u57 Z2927 57),Z3897⟩⟩,⟨⟨⟨(R u86 Z285 86),Z4055,(R u86 Z285 86),(R u86 Z285 86)⟩,(R Z1338 u122 122),Z2385,Z3321⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z4148,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,Z1727,Z2664,Z3591⟩,⟨(R u86 Z891 86),(R u101 Z1932 101),Z2810,Z3791⟩,⟨(R u86 Z1106 86),(R u107 (R u75 Z2200 75) 107),Z3095,(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R Z4075 u96 96),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,Z1473,(R (R Z2460 u44 44) u64 64),Z3384⟩,⟨(R Z703 u94 94),(R Z1787 u43 43),(R u114 Z2685 114),Z3633⟩,⟨Z917,(R u101 (R u71 Z1997 71) 101),Z2856,Z3828⟩,⟨(R u7 Z1149 7),Z2266,(R u57 Z3123 57),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3988,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1205 u22 22),Z2344,(R Z3233 u64 64)⟩,⟨⟨Z440,Z4104,Z440,Z440⟩,Z1555,(R u114 Z2579 114),Z3470⟩,⟨Z778,Z1870,(R u101 Z2738 101),Z3691⟩,⟨Z986,Z2057,Z2908,Z3876⟩⟩,⟨⟨⟨Z158,Z4025,Z158,Z158⟩,(R u121 Z1268 121),Z2369,Z3301⟩,⟨⟨(R (R Z490 u73 73) u76 76),Z4126,(R (R Z490 u73 73) u76 76),(R (R Z490 u73 73) u76 76)⟩,(R u30 Z1620 30),(R Z2641 u123 123),Z3515⟩,⟨(R u65 Z847 65),(R u101 Z1898 101),(R u114 Z2791 114),Z3757⟩,⟨(R (R Z1047 u5 5) u22 22),(R (R Z2143 u44 44) u58 58),(R u121 Z2943 121),(R Z3909 u96 96)⟩⟩,⟨⟨⟨(R u86 Z290 86),Z4061,(R u86 Z290 86),(R u86 Z290 86)⟩,(R u91 Z1372 91),(R u107 Z2409 107),Z3327⟩,⟨⟨Z674,Z4152,Z674,Z674⟩,Z1749,(R Z2668 u50 50),Z3602⟩,⟨(R u114 (R u86 Z897 86) 114),(R u101 Z1937 101),Z2817,Z3810⟩,⟨(R (R u86 Z1123 86) u94 94),(R u107 (R u75 Z2211 75) 107),(R (R Z3099 u122 122) u123 123),(R Z3948 u76 76)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4080,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1496 u94 94) u125 125),Z2482,Z3390⟩,⟨(R u7 Z714 7),Z1818,(R u114 Z2689 114),Z3645⟩,⟨(R Z942 u27 27),Z2022,Z2862,Z3832⟩,⟨(R u71 Z1165 71),Z2299,(R u30 Z3168 30),Z3968⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459268 ok2459268)
