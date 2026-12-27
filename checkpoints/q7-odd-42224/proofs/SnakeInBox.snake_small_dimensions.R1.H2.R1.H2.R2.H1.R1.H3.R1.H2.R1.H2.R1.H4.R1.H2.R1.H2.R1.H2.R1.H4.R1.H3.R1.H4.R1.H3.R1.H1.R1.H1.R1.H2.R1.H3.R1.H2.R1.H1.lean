import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2292856 : Store4 := (node (node (node (node (node (lf 286725) (lf 128105521160329) (lf 999917878962077846) (lf 3178801)) (node (lf 5436219409) (lf 62125695672337) (lf 843875) (lf 94569274638376)) (node (lf 120409073868947) (lf 12550750362) (lf 7315742765) (lf 120409073868947)) (node (lf 1335331) (lf 468418346611163204) (lf 8523800679) (lf 1335331))) (node (node (lf 4630814725) (lf 837765199746654370) (lf 4501428942933745877018) (lf 3195211)) (node (lf 5570256915) (lf 106114751766673) (lf 4353927054535982366758) (lf 131952938975276)) (node (lf 2214846487) (lf 35738356211743) (lf 69826572574823) (lf 2214846487)) (node (lf 2751766563) (lf 1925325) (lf 69826438225983) (lf 2751766563))) (node (node (lf 92918464454789) (lf 130303739125925) (lf 1008927827197264028) (lf 3318163)) (node (lf 10256777031044749778962) (lf 3959840787) (lf 7047274537) (lf 123158187999296)) (node (lf 35736342749213) (lf 35738289143840) (lf 1144046262788374702) (lf 35736342749213)) (node (lf 92370051022980) (lf 15906611405) (lf 17248821441) (lf 92370051022980))) (node (node (lf 95118293049477) (lf 11879702699) (lf 122610245099679) (lf 100065759117336)) (node (lf 119307280507017) (lf 12282282134) (lf 131957033582792) (lf 139653412798566)) (node (lf 88521357631641) (lf 13691822212) (lf 9445818464106941382832) (lf 88521357631641)) (node (lf 127005338443943) (lf 132506252353737) (lf 3162383) (lf 127005338443943)))) (node (node (node (lf 1335429) (lf 8560118009301034123400) (lf 119311441666201) (lf 3309885)) (node (lf 14026940557) (lf 62126769446929) (lf 7315431461) (lf 109962437656616)) (node (lf 4093878299) (lf 4094124077) (lf 7315497005) (lf 4093878299)) (node (lf 2886000675) (lf 128107668906183) (lf 7986798647) (lf 2886000675))) (node (node (lf 13221601413) (lf 33538393350181) (lf 122060556427418) (lf 3342667)) (node (lf 237587) (lf 132504104607913) (lf 1071984270166769830) (lf 1490998)) (node (lf 6375596059) (lf 34638576148511) (lf 13503521126143666995246) (lf 6375596059)) (node (lf 3020234789) (lf 6241787981) (lf 572024230268092478) (lf 3020234789))) (node (node (lf 110511187435657) (lf 1062946280693907596) (lf 53332690034719) (lf 3309933)) (node (lf 100615985504407) (lf 34638307680295) (lf 7584161833) (lf 126457259802696)) (node (lf 53330676293663) (lf 106115221553312) (lf 508967238281003088) (lf 53330676293663)) (node (lf 56627600613411) (lf 1712209) (lf 3195139) (lf 56627600613411))) (node (node (lf 148437157003280) (lf 16040452267) (lf 1843297) (lf 117657945423896)) (node (lf 972865490711134344) (lf 106115288604825) (lf 1925227) (lf 972865490711134344)) (node (lf 123705863954585) (lf 179227241021511) (lf 974899) (lf 123705863954585)) (node (lf 1035923583082487970) (lf 1080987069898653840) (lf 3293455) (lf 1035923583082487970)))) (node (node (node (lf 872488965) (lf 10994736881380318609451) (lf 119311374549144) (lf 3178821)) (node (lf 14027202705) (lf 97318524526761) (lf 59380205125668) (lf 131952670539816)) (node (lf 88521223397517) (lf 35738221912093) (lf 15906726061) (lf 88521223397517)) (node (lf 3615787041520735256611) (lf 8560226109437932765320) (lf 8523833403) (lf 3615787041520735256611))) (node (node (lf 22541666164741) (lf 3984766962290204688420) (lf 1567303803656044572) (lf 3277139)) (node (lf 1243008891927805956) (lf 450611) (lf 7584161895) (lf 1523770)) (node (lf 3468267126628559306774) (lf 69823216672815) (lf 140203907735787) (lf 3468267126628559306774)) (node (lf 335909) (lf 7315628109) (lf 140754603065566) (lf 335909))) (node (node (lf 1155085) (lf 3288719399) (lf 69825364451359) (lf 3309935)) (node (lf 819742003801809042) (lf 531458844581576726) (lf 7584161865) (lf 1884262)) (node (lf 53328528777233) (lf 1153027619828400288) (lf 508966138500743216) (lf 53328528777233)) (node (lf 56628540137507) (lf 62128917192777) (lf 3293443) (lf 56628540137507))) (node (node (lf 1187857) (lf 35737416622125) (lf 436900847076114464) (lf 94568469331996)) (node (lf 10404368998033204142098) (lf 4501284810151336230954) (lf 8255299691) (lf 10404368998033204142098)) (node (lf 123705863938201) (lf 15436677319) (lf 811091) (lf 123705863938201)) (node (lf 26940786647049) (lf 1761367) (lf 3277079) (lf 26940786647049)))) (node (node (node (lf 106501) (lf 102815948431523) (lf 6241869907) (lf 3211591)) (node (lf 417811) (lf 132504104607919) (lf 61029808136231) (lf 1409068)) (node (lf 990879889489084556) (lf 35738356244527) (lf 15906480301) (lf 990879889489084556)) (node (lf 93469629776035) (lf 876621) (lf 17181802716) (lf 93469629776035))) (node (node (lf 40134926082057) (lf 3984766962290204639244) (lf 15101305037) (lf 3277149)) (node (lf 47832447000599) (lf 3959873587) (lf 7584161895) (lf 131953878499386)) (node (lf 10671579287) (lf 35738356260913) (lf 140203907735727) (lf 10671579287)) (node (lf 303109) (lf 14832771277) (lf 17249067201) (lf 303109))) (node (node (lf 95117487743109) (lf 7449468971) (lf 140202833862875) (lf 3219847)) (node (lf 18143619768329) (lf 12349530278) (lf 132506789404873) (lf 131955757547606)) (node (lf 53330676293657) (lf 4899512325) (lf 132507057660081) (lf 53330676293657)) (node (lf 10847144912193109418018) (lf 12396644407632368042000) (lf 3211529) (lf 10847144912193109418018))) (node (node (lf 3288473609) (lf 35737416605737) (lf 123709890896033) (lf 123155772080156)) (node (lf 120407060603027) (lf 1532074) (lf 130857723322538) (lf 120407060603027)) (node (lf 106113677861009) (lf 40136939708425) (lf 1040503) (lf 106113677861009)) (node (lf 468400752277356552) (lf 531476438915366934) (lf 3227943) (lf 468400752277356552))))) (node (node (node (node (lf 286739) (lf 6789194545579406164104) (lf 118761685827734) (lf 3244337)) (node (lf 2951695242168969035784) (lf 35737416572945) (lf 876643) (lf 100066832859176)) (node (lf 981871590655615122) (lf 4362575931) (lf 7584194637) (lf 981871590655615122)) (node (lf 2617548835) (lf 360328107062231048) (lf 8523800663) (lf 2617548835))) (node (node (lf 11074084997) (lf 1053937981860438178) (lf 14967087323) (lf 3244363)) (node (lf 10403111059) (lf 132504104607917) (lf 131407143297191) (lf 139649520484396)) (node (lf 4228128799) (lf 69823350956087) (lf 62129856897071) (lf 4228128799)) (node (lf 3020202019) (lf 1925339) (lf 572024230805094494) (lf 3020202019))) (node (node (lf 92919001325701) (lf 130304007577741) (lf 1826911) (lf 3342687)) (node (lf 10256777044239291965458) (lf 499749) (lf 57731273269289) (lf 126456722931776)) (node (lf 53328528793629) (lf 292768064666468384) (lf 1974385) (lf 53328528793629)) (node (lf 94569275629700) (lf 14832738445) (lf 1157564758318907584) (lf 94569275629700))) (node (node (lf 112711552966797) (lf 11879702695) (lf 140202699612319) (lf 102264782405656)) (node (lf 119309428072601) (lf 106115288719529) (lf 131957033582760) (lf 139654083887216)) (node (lf 106113677910173) (lf 1630279) (lf 9445818463007429755056) (lf 106113677910173)) (node (lf 127005875314855) (lf 132505178546321) (lf 3211535) (lf 127005875314855)))) (node (node (node (lf 1335443) (lf 8560118009301034107016) (lf 123709622395033) (lf 3326269)) (node (lf 10805715081) (lf 91880723694654925561987088) (lf 59380608024644) (lf 1376296)) (node (lf 4093911069) (lf 4094124061) (lf 13429734148749316948012) (lf 4093911069)) (node (lf 3422871587) (lf 128107132035269) (lf 7986667575) (lf 3422871587))) (node (node (lf 13221798021) (lf 59927477755949) (lf 1810525) (lf 3178833)) (node (lf 237593) (lf 132503030800529) (lf 127558852591782) (lf 117659958689846)) (node (lf 4228112407) (lf 69823216705591) (lf 13503584177088541573166) (lf 4228112407)) (node (lf 24741763391493) (lf 7315529805) (lf 572022031244836926) (lf 24741763391493))) (node (node (lf 110512261177481) (lf 1062944631225090188) (lf 69825498701911) (lf 3211631)) (node (lf 118209782161559) (lf 34638307680279) (lf 860233) (lf 131954818023496)) (node (lf 35736342732825) (lf 140750441873584) (lf 508967238281003056) (lf 35736342732825)) (node (lf 30239724216359) (lf 53331750395977) (lf 3227907) (lf 30239724216359))) (node (node (lf 1302673) (lf 16040452263) (lf 53332689952801) (lf 131951596797976)) (node (lf 972878685320454294) (lf 101717040758936) (lf 7449976939) (lf 972878685320454294)) (node (lf 123708011454623) (lf 179227241136199) (lf 1007715) (lf 123708011454623)) (node (lf 1384489) (lf 6107619411) (lf 3326223) (lf 1384489)))) (node (node (node (lf 73733) (lf 10994736881380318601250) (lf 123159866572952) (lf 3195205)) (node (lf 7674638256168252833928) (lf 106114751783085) (lf 59380607778852) (lf 139649252048936)) (node (lf 121506840682651) (lf 4094009373) (lf 16175177933) (lf 121506840682651)) (node (lf 11208532131) (lf 8560262138234951729288) (lf 8255266875) (lf 11208532131))) (node (node (lf 40134925950981) (lf 3984712917445207425036) (lf 15101305051) (lf 3293523)) (node (lf 1237015) (lf 483379) (lf 860263) (lf 117660227125306)) (node (lf 10805829787) (lf 69823216672799) (lf 132507192090799) (lf 10805829787)) (node (lf 2751766533) (lf 7315496973) (lf 17114710238) (lf 2751766533))) (node (node (lf 24740957888517) (lf 4228259887) (lf 12913153249393756520478) (lf 3342703)) (node (lf 963857191877664914) (lf 531454995955236886) (lf 7584161833) (lf 1966192)) (node (lf 53330676293661) (lf 1153027619828400288) (lf 132507192107217) (lf 53330676293661)) (node (lf 56628540203047) (lf 53331750363153) (lf 3326211) (lf 56628540203047))) (node (node (lf 2214731789) (lf 62125695688749) (lf 53332622835744) (lf 102265050841116)) (node (lf 87421711769747) (lf 4501284810151336230938) (lf 7449960491) (lf 87421711769747)) (node (lf 106113677893777) (lf 15436792007) (lf 811059) (lf 106113677893777)) (node (lf 468400752277372964) (lf 47834326425623) (lf 3244315) (lf 468400752277372964)))) (node (node (node (lf 2483134469) (lf 129204227498147) (lf 8255152219) (lf 3227975)) (node (lf 679955) (lf 106114751766697) (lf 4353927054535982596166) (lf 117659287601196)) (node (lf 120957017759884) (lf 35738356244511) (lf 1080994218401956012) (lf 120957017759884)) (node (lf 1351717) (lf 876635) (lf 2089087) (lf 1351717))) (node (node (lf 9740061028098951421956) (lf 97318390292645) (lf 123709890863261) (lf 3342685)) (node (lf 47832446984211) (lf 3691405347) (lf 62129454243913) (lf 139650460008506)) (node (lf 14966579355) (lf 35738356260897) (lf 140203773485287) (lf 14966579355)) (node (lf 95119098552483) (lf 14832738501) (lf 141304358904001) (lf 95119098552483))) (node (node (lf 95118293082253) (lf 4228243495) (lf 140202833862871) (lf 85772107743256)) (node (lf 2214797321) (lf 12349530262) (lf 132506789404841) (lf 126458870415456)) (node (lf 53330676293649) (lf 1459208065542299652) (lf 9445818464107210014928) (lf 53330676293649)) (node (lf 100616656707747) (lf 12396716465226405969936) (lf 3227913) (lf 100616656707747))) (node (node (lf 5435957257) (lf 62125695672361) (lf 9445746397716005191840) (lf 126454307012636)) (node (lf 120409073885339) (lf 1532058) (lf 1941613) (lf 120409073885339)) (node (lf 123705863905425) (lf 57729796874311) (lf 974951) (lf 123705863905425)) (node (lf 101716168335497) (lf 531472590289027094) (lf 3309863) (lf 101716168335497))))) (node (node (node (node (lf 141839281831940) (lf 8560118009301034123428) (lf 122060220711062) (lf 3309873)) (node (lf 10805715085) (lf 62126769446953) (lf 811043) (lf 102265856147496)) (node (lf 981886983952621714) (lf 35738222026797) (lf 7584194605) (lf 981886983952621714)) (node (lf 2885984291) (lf 468418346611163144) (lf 8523800631) (lf 2885984291))) (node (node (lf 13221568645) (lf 1053944579064422562) (lf 14832853147) (lf 3260747)) (node (lf 10335994003) (lf 132503030833297) (lf 130857454854342) (lf 102266795671606)) (node (lf 6375612447) (lf 69823350956079) (lf 69826572574767) (lf 6375612447)) (node (lf 3020202019) (lf 15705260236) (lf 572024230805094462) (lf 3020202019))) (node (node (lf 110511187370117) (lf 792728653582860428) (lf 53332690034775) (lf 3178861)) (node (lf 100615582834835) (lf 4026941476) (lf 925801) (lf 131954281152576)) (node (lf 35736342749209) (lf 35738289045536) (lf 62129856946257) (lf 35736342749209)) (node (lf 1368103) (lf 15906480269) (lf 3162371) (lf 1368103))) (node (node (lf 253969) (lf 16040468655) (lf 140202699579551) (lf 105563317338136)) (node (lf 119309428007049) (lf 106115288719513) (lf 128108541313192) (lf 119309428007049)) (node (lf 123705863954589) (lf 56630687899719) (lf 1007735) (lf 123705863954589)) (node (lf 127005875364007) (lf 132506252353681) (lf 3244303) (lf 127005875364007)))) (node (node (node (lf 10872832132) (lf 1400875) (lf 123159866687688) (lf 3277119)) (node (lf 11879587985) (lf 91882494582086001678942224) (lf 59380608024612) (lf 117659019165736)) (node (lf 51131384602653) (lf 4362575917) (lf 16175177963) (lf 51131384602653)) (node (lf 6644097059) (lf 8560262142083443769540) (lf 8523833451) (lf 6644097059))) (node (node (lf 882795696314450053) (lf 33538124849165) (lf 53332555816989) (lf 3244369)) (node (lf 204805) (lf 132504104607889) (lf 130857387475110) (lf 126456051843126)) (node (lf 6375596055) (lf 69823216705583) (lf 13503584176538450182190) (lf 6375596055)) (node (lf 3020234789) (lf 6241755205) (lf 17181958382) (lf 3020234789))) (node (node (lf 110512261243017) (lf 1062946280693858444) (lf 53332690001951) (lf 3244399)) (node (lf 118209782145171) (lf 34638307581975) (lf 860201) (lf 1753174)) (node (lf 53328528777241) (lf 140750441873568) (lf 4169459615997977296944) (lf 53328528777241)) (node (lf 56628003282983) (lf 62128917192781) (lf 3252619) (lf 56628003282983))) (node (node (lf 1433759) (lf 1450033) (lf 53332622934096) (lf 139648178307096)) (node (lf 972878685320454280) (lf 105565532782744) (lf 7315742763) (lf 972878685320454280)) (node (lf 88521223381137) (lf 127008023060679) (lf 1007699) (lf 88521223381137)) (node (lf 26940786663461) (lf 5839151123) (lf 3178773) (lf 26940786663461)))) (node (node (node (lf 2483101701) (lf 102816082665643) (lf 1794139) (lf 3227973)) (node (lf 188435) (lf 106114751783081) (lf 1892455) (lf 102266124582956)) (node (lf 87971467575436) (lf 11658630518499585654812) (lf 16175177901) (lf 87971467575436)) (node (lf 11476967587) (lf 8560262142083443769480) (lf 2105581) (lf 11476967587))) (node (node (lf 22541666230281) (lf 3984766962290204688396) (lf 123709890977949) (lf 3195229)) (node (lf 30238247673875) (lf 417827) (lf 7047274569) (lf 123157785346106)) (node (lf 10805829783) (lf 96114251522628260181950494) (lf 140203907735783) (lf 10805829783)) (node (lf 3020201989) (lf 3984911095072614285324) (lf 17249067249) (lf 3020201989))) (node (node (lf 42334217805837) (lf 7449485359) (lf 12913288357382577635358) (lf 3252619)) (node (lf 1253401) (lf 101717107859607) (lf 62129453998121) (lf 2080894)) (node (lf 35736342700049) (lf 1613893) (lf 132507192107185) (lf 35736342700049)) (node (lf 10846928735012546469922) (lf 62127843385361) (lf 3350935) (lf 10846928735012546469922))) (node (node (lf 5435957261) (lf 35737416622121) (lf 53332488618016) (lf 105563585773596)) (node (lf 102815008792731) (lf 4501275802401721630746) (lf 16040960235) (lf 102815008792731)) (node (lf 123705863938193) (lf 1646665) (lf 679987) (lf 123705863938193)) (node (lf 468396903785332744) (lf 52232641372183) (lf 3178785) (lf 468396903785332744)))) (node (node (node (lf 303109) (lf 129205167038635) (lf 6376087635) (lf 3342663)) (node (lf 3422740499) (lf 97318390276241) (lf 4353927054535982596134) (lf 123156845821996)) (node (lf 1302559) (lf 69823350956091) (lf 1957999) (lf 1302559)) (node (lf 24741763391523) (lf 181426532859980) (lf 69827243663455) (lf 24741763391523))) (node (node (lf 9740205143287027277828) (lf 130304007577771) (lf 15101304989) (lf 3211615)) (node (lf 47832447049751) (lf 3691405331) (lf 62129454243881) (lf 109964048269376)) (node (lf 14966579351) (lf 35738356162593) (lf 140203773452463) (lf 14966579351)) (node (lf 95119098552453) (lf 15906480325) (lf 17248952545) (lf 95119098552453))) (node (node (lf 112710479126669) (lf 7449468967) (lf 140202833862815) (lf 92369177608216)) (node (lf 17593863946248) (lf 101167352037526) (lf 128108608430249) (lf 139653010145376)) (node (lf 87045020344130017658339344) (lf 112713432342661) (lf 9445818464107210014896) (lf 87045020344130017658339344)) (node (lf 127004935774371) (lf 132505178579145) (lf 3178765) (lf 127004935774371))) (node (node (lf 3288604689) (lf 35737416605713) (lf 9445746397716005126304) (lf 131951865233436)) (node (lf 102815008776339) (lf 12550750362) (lf 7584194667) (lf 102815008776339)) (node (lf 123708011454617) (lf 44535120453641) (lf 974935) (lf 123708011454617)) (node (lf 128105521160357) (lf 531476438915268630) (lf 3195179) (lf 128105521160357))))) (node (node (node (node (lf 1204357) (lf 8560081976655523119240) (lf 123709622509721) (lf 3326257)) (node (lf 11879456909) (lf 62125695639569) (lf 7181492323) (lf 105564391079976)) (node (lf 1286173) (lf 35738222026781) (lf 62129722466349) (lf 1286173)) (node (lf 6644080675) (lf 468418346611146760) (lf 7986798679) (lf 6644080675))) (node (node (lf 11074117765) (lf 1417261) (lf 14967070875) (lf 3293515)) (node (lf 204819) (lf 106114751733905) (lf 130857454854310) (lf 105565330604086)) (node (lf 2080595991) (lf 69823350956063) (lf 69826438324327) (lf 2080595991)) (node (lf 303139) (lf 5436448837) (lf 572024230804963390) (lf 303139))) (node (node (lf 92919001391241) (lf 1062946280693907620) (lf 69825498701915) (lf 3195245)) (node (lf 118207768879251) (lf 1499191) (lf 7584161865) (lf 1638472)) (node (lf 53328528793625) (lf 35738154827808) (lf 62129856946225) (lf 53328528793625)) (node (lf 30239321546787) (lf 8707854109071898083468) (lf 3187075) (lf 30239321546787))) (node (node (lf 385055) (lf 11745452199) (lf 1144037465621479582) (lf 1245208)) (node (lf 828750302635278472) (lf 101717107875993) (lf 131957033337000) (lf 828750302635278472)) (node (lf 106113677910169) (lf 179226167279687) (lf 974947) (lf 106113677910169)) (node (lf 819750800968704162) (lf 1008921229187940496) (lf 3260687) (lf 819750800968704162)))) (node (node (node (lf 1089541) (lf 10994736874783114616866) (lf 123159866687640) (lf 3350935)) (node (lf 14027071633) (lf 91882494649641645491191824) (lf 57181181870116) (lf 123156577386536)) (node (lf 6241624093) (lf 4362575901) (lf 132507057873069) (lf 6241624093)) (node (lf 3422904355) (lf 7969930299079227113608) (lf 8523833435) (lf 3422904355))) (node (node (lf 1122313) (lf 2213825486369090469900) (lf 53332555702301) (lf 3227987)) (node (lf 237573) (lf 8855234388183685070992) (lf 1908841) (lf 105565599039546)) (node (lf 6375858207) (lf 69823216705567) (lf 132507192090855) (lf 6375858207)) (node (lf 2751766533) (lf 7315497029) (lf 17181958366) (lf 2751766533))) (node (node (lf 756688309946753156) (lf 3288719403) (lf 69825498701855) (lf 3285391)) (node (lf 118209782210711) (lf 531458844581576742) (lf 7047028777) (lf 1835104)) (node (lf 35736342732817) (lf 140750441808032) (lf 508967238012370992) (lf 35736342732817)) (node (lf 56628540153895) (lf 53331750395921) (lf 3285391) (lf 56628540153895))) (node (node (lf 11678236816) (lf 26941189365801) (lf 53332622934048) (lf 92369446043676)) (node (lf 50031738707987) (lf 1531963) (lf 7449960547) (lf 50031738707987)) (node (lf 106113677893785) (lf 14362935495) (lf 1007667) (lf 106113677893785)) (node (lf 26940786663433) (lf 1522266157846519826) (lf 3211543) (lf 26940786663433)))) (node (node (node (lf 4630585349) (lf 129204361732267) (lf 6376104027) (lf 3293509)) (node (lf 221203) (lf 132503030849705) (lf 61029808365639) (lf 105564659515436)) (node (lf 120957017759898) (lf 35738356244535) (lf 132507057627309) (lf 120957017759898)) (node (lf 11476983971) (lf 8560262142083443753096) (lf 1941725) (lf 11476983971))) (node (node (lf 40134926016521) (lf 3984766960640735870988) (lf 14832853149) (lf 3244381)) (node (lf 30238650343447) (lf 417811) (lf 7047274537) (lf 126456320278586)) (node (lf 14966595743) (lf 1581121) (lf 132507192058031) (lf 14966595743)) (node (lf 368677) (lf 14027432133) (lf 17249067233) (lf 368677))) (node (node (lf 9887797112474236461060) (lf 4228243499) (lf 123710025195735) (lf 3187075)) (node (lf 1677910025) (lf 101167352037526) (lf 7047028777) (lf 126458199326806)) (node (lf 53328528744465) (lf 5167980613) (lf 132507191877809) (lf 53328528744465)) (node (lf 10847144907794660253730) (lf 62128917192721) (lf 3178761) (lf 10847144907794660253730))) (node (node (lf 2214731785) (lf 62126769446959) (lf 123710025212121) (lf 1277980)) (node (lf 102814874558611) (lf 4501284809600976371738) (lf 16040943787) (lf 102814874558611)) (node (lf 123708011454621) (lf 44535120453701) (lf 549504032302579762) (lf 123708011454621)) (node (lf 468400752277372936) (lf 531476438915366982) (lf 3211559) (lf 468400752277372936)))) (node (node (node (lf 565253) (lf 129205167055019) (lf 8255168603) (lf 3162443)) (node (lf 5570224147) (lf 132503030833321) (lf 4353900032388126785574) (lf 126455380754476)) (node (lf 2214846491) (lf 35738356211759) (lf 69826572574827) (lf 2214846491)) (node (lf 2751766563) (lf 1794253) (lf 69827243663423) (lf 2751766563))) (node (node (lf 84122371432581) (lf 95119232770189) (lf 14832738461) (lf 3277151)) (node (lf 10256632915856673923090) (lf 3959840803) (lf 7047274569) (lf 1572928)) (node (lf 1318945) (lf 35738289143856) (lf 1080995317913796782) (lf 1318945)) (node (lf 94569275629730) (lf 13758931085) (lf 17248952513) (lf 94569275629730))) (node (node (lf 112711552868493) (lf 7449600047) (lf 140202699612375) (lf 94568200896536)) (node (lf 119307817394327) (lf 101167352037526) (lf 132506789159081) (lf 131956831289446)) (node (lf 87046200935750735069642768) (lf 13691846853) (lf 9445818464107209818288) (lf 87046200935750735069642768)) (node (lf 100617059377319) (lf 132506252353741) (lf 3195149) (lf 100617059377319))) (node (node (lf 5436088337) (lf 62126769446957) (lf 9445746396616225063072) (lf 139648446742556)) (node (lf 120409073901723) (lf 12550750362) (lf 62129722712109) (lf 120409073901723)) (node (lf 123708011454609) (lf 44535120437257) (lf 974903) (lf 123708011454609)) (node (lf 128105521225897) (lf 122060287959238) (lf 3309867) (lf 128105521225897))))))
set_option maxRecDepth 524288 in
private def p2292856 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfec229480d8b7216dc2da86bf0d9e1b4c181880c8487090c1a7480d850a202e0ac834690130ccc19885e2900f068424647d78aa21f5c1eb85e2900b054c1a04803863a0a14181833e802b07cc00a81f6860b0c741824801807207d2320c5b90b821b72304c285068900160028608857f0afc32047ff8b9217da3fec1450ff70c6c1a047f984ea0c6419f47f7850605541a240c38896030a3f9c1570fe51cfe39f80c28feb048c09285a68fe700d414383d701050cbe2c8844f065d1f5e2a8854b079a1f5a3f8c591065a14942d247ef86aa00b23f6c51d094d1fae28186228fb30c743ec42438486046a3f4c5210b02168a3f3c4fd09061232235c54f08d616a23f2c51f09fa152a197c32f0b4d1f8e1b1851d09491f8619283270ba11f7e24084b709191f761ed85c70c551f6e2c8831d0e3d1f662c887d48f1b09ec282878c8faf147c318471f8b061c7a3eac5810a4216923e9c5d10c360da23e8c589039e12dc3e7c481093d1f3628a85988f97111c22787068f9300e426a81f8806300c40fa47c780d2194429447c5879a1c1a3e1c4f30bff00142ff820e860b09e418247c18656161415c8731059e1ef60e587bc8f7f110c2d747bd838e1dd20cec1c7033a07d23ddc5eb06d51ee613f85508f6f06b40fc47b58b0a0b3a3d9c4cd0d1d1ec614e829100dd1ebe17283490526032416d47ad85360ba41a447258f3a0e9232cc04907c6024a32bc0fb05f5195615a82b70b99191e02080928bcb111c22586290b9e17942e98641890a15da31ac2b105a118ce080800c8c1f08741d245d38c1e174a305c60f0c15181e307860687df19041f7439d8c820e72034c64100d1001632080048c2f190430b45e98caa17a22fcc6550bf1186e32a861a8c63196439245c98cb21722317c6590c8d189e32c86348c27196430945df8cb2177a2f0c6570bc10fbe31983ee8bd318bc1f745e58c620fba1cec627073901a62f480688bc3178403445d18bca01a2002c5d10009174e2e980048e370b9c38d46eb8b161baa37ac4b70de91d5e21f875683a716240e9470385d21c0a125c51104951d0625987408e630ae4398478b89b61e2a0eec26903b91eae29087a9890212723bbc36d0eed17c62f885e78bce01a239fc0050e7e17ba2e4c5c900091e9e02082028f4b110c2d946fd8ae6123235ec0cd05b517ce02686bc8433086417c45cb80921bf2078c0f1000a172c2f94621873a14a431086590c951e8e06782da8f43108c2d743c187820f0c124479f8a72157a3cec21d05f10ee61dc83c10abd17d62fa834e8f37040c17d45f58e021d121c7c38f00d10576034815d071f178432b85f4840308041c7464f8a7616b22f3c64f0bcd0fd61fa849e8f330ac43a747978afa15fc35546fd87c61bf23cac13f069d1e4e15886f88e370b6c16c80c90e351e4621183fe8f1f0eec1dc838c8e1f0a9c387478d87a215420eec4f7044506660dd81dd043206623c5c1e10a6e129a3c4c3eb088a0fda3c2c05b0f091e1e39687370f0b05b408d45c58cae171400246158caa18523c1c2510a95176e32a85da8e230b8c388478185360d2a314c62907391dfe0d884c903f11df60e282e08ef70ac4169477987a60e123bbc04d07251dd605b80b50de11dce1e883868ee302e42c582d085430d9424f429385420a4c037476f85161bb637680688bc7178c034476d8902126a3b5c279068d1da61ed80690c56195c2f047518a321d423b3c1e305b11d960a983468ec70f4423a46238c460e723b0c0cb08051d7e06582da8ebb032c3adc2e705b51d66031811a8eaf05bc2cc83c502351d5615485628ea7137c2b1462583b60b62182c305067d173e1ce85cf0c491d46031824c8dff0c2437f424b843a092a37fc2b30dfd1d3e2c481cf059d130e25b81cf03e5070e0e784c303e906fe0df8009038518360bc82a706a30ba41a8433580d20cd42f3864f0c1917b6046806e8163001405885c50cae17b23a6c50d0ab51d2e29784a4852f0a5c037474986da12923a3c53503c6129a3a2c2ad053201ba30fc08d04ca01ba2e3c5c70c3e0e723a1c2b306060b123a0c48109191cfe32c85c88e7b0dcc26e836e8b5713d42a0826905f104ee09d842708cd16a62d585650b511cee2c882f08e7315a42b785a68e6f016c39647358da61cce2de86ce8e63161419582d08e5f149c2d1472d8e421cae380806e8e5314842a4472786da1012392c62107391c8e22d85ae8e43085417c471f8896169a276c13305f508e629c85ac842708bc11c84ed04251c7618683030d29064e104819304151c6e0ef806e8d8b0a7c36247198a6a16b238bc5b90b591c5624084b3091d1c4e15882ce8e23077c16b470f852a01ba1dbc39507260edc1b046c58a2a158a350c36d09551a5e34b829b053e1b1234bc69705521a822fec6590bf91c361f083948e1704ec08147098656169a383c069073a178c32c86208e0b112c23747038552059c1a8470181ea0bea2f5c61d0bab01a42ea85ea8dff06a416246fd80b6024a37dc1b705891be60d882c4844b0934124819504491bde02d824c8deb1204379c1ad09191bc600280690b9219642f145cd800a172e2e685ca8ddf00141ce85cb0caa188a376c5e10cae18020e9c1d30a461272375c0bd089a0c84374c3f90aea0b42373c42d088a11ba36fc4c509661b7a372c27f067d) (q (ReplayFast.packedGroup 6 0x24162bc86d4907320e42d649038d9e10f433b49018256037216bc1c505ad1a060db81b10d0123fe27487c491fb190c22a4847836a211a47dc1150236109408248f98116013a1d4c46f075211ca442c31d110923de18b833e91eb069c41e48f385120ca2372c30d0dc923c6144834691df182c18a48ed82de1eb2475c2e305b123a605380ad0ba5239e1b283f68de3060c37848e5821e042c237486790ce0762471c56d0fd12386242819091bf02cc1fe48dd85ce189246dc43d0b31201618788048bb700f42ed85d091b306dc42448c582b6175245dc1bd11750ae615c88c491af0fcc24f48d5835a07ca469c25103e923460d881f48f6b0ac419187b4919f18c413888cd84fa178a465c279035208c2464c2bd016a0b4a463c4cd0d1511ae23583448ee30ac43b84779806e1de2462c32b0f69230e187834706820b1414187e1118302bc32a45458b1e111c2d1854508d922fe2fb81d8917b14342cc48bb80c2093245cc5a704be168a45bc157006a037245ac0690ca1087e10f82f89167085412245f58b7e22cc089c599022617d2459c5130a1a22c632b83a4915f14341d247b7835e067c2e6438f85ca0b6a0afc38f02bd133e26787b68fdb07143f648ad843a143c29784f8915713142a747d788961f5a454c30f0ec912c62c184b08dd3162c37448218b16208209cc2e30271229e171829480a307ac02847a7853a1e9a452c5bb0471215626c8854914716fc3e648a18236045c03080f70019227e0cb81e88227044c17d489d843a0bfa44dc3170c6918fe16280af0c7d12d61ac81b9091d090624084b5091908ee288859880470164003802b004608ec12082fb01260f1c08981028f4f06f43d3482d89f620b2350c1e309ba1a82406c44b088e203244cc7a300dd225e21f8598852b0d2c1a68295109d1f3e25a87ce912b0334202489387a6056c23a489187a611ca150c4b509020a82446c3d3070d12c6225871f0ada0fda180c505036e12c2051c0a30601034e0ef82d880830a7402081bd0415028e05180d282730b6c16c81df111a0a9c037813905f5223e1de836084ff1afc13f8698911b213c1a4488b8b0a20242f1844f0b4d12c624084b109191eae2c087aa91130134105488782b60cf41788185049e1bc2069c13901a50e262538389095900960128360910b0c0c1a041c1800e002c0e048838156199a440c5790646169a099c1330bd921fe18a82c490fb0ac443dc3130df521e6215847490ef078c16e4875818a0b72439c3d108d91d66241875885bf032416f48718216043c23a486f885a111c23646118a6216b22e2c5c50c220d6a436c5050d2921ae29e85ac90d3094c23a846f010204bc2e848678bf21742432c25504a21272431c1e310c30b9c16c485f8b6a1c622b9c5730df11b162de86c490bb069c0dc80a90b91216e1628573091d21660d385cc90af06c4249484f82e6213a42ac52f0e91214e29784a690a310dc426484f82c601ba03dc07900f61542426c43f074920e61a6834b1072187a425c07b00ee11ca424c2b10589211e0d1883c908b060c16248438396071c37841ed85620cfc16781ed0589210619f834710320c7c0ad8706888b11342228706907f0b140568654907b178c05385c890771bf41624839826a0b6a41bc285106b13240d881f290670c9419387069063149428f870689770f4425d8728817f025405f476d89621604290876c8f5712c43d5482f86d21e22416c355091520ae1e8847290530c3c1a047d7868a16a438f814902b6149428f858f0e0e1f5c3e283b108d917762f085dd00ad209e2c688268fd713f43f547d58a421f542d4858d0f95209e2c78706904b0d5c1c048238b1e168a3e2c3d70f89208605c87710aea0fe23efc1b10fbd207e1b183fc89ab0f4426a854e903b05641a2481b8ada1fda40cc321102f05241a048158c320d9a408c2671021204e07b82fa901f16144074811832e088a14bc2ab052d203e158832305a120361b388078c36188a2f5c49d093607342f58366900715bc2d247f38a021fca15dc2bb057a17223fbc5830896168a3f1c58307ee1f8c2d144ef89de15da3f9c4830de514ce299855e8fb30484096846e823f0c6c08f83408f93097412a81f2823f047c17940f3857202dc07947c183e6071416c47598c4612142e6474f84ea0c9419f463f833e1722302c2b90e9d179e19585a488a71814147432982aa0d1a17bc26d0a950b0628f85a481af035c0fa4243890a201a10bc4c50d21083e16787bd05a106860aa85d0830307e40c181f681f307640fb40f386520b42077c51d09f10146358866700a2166406c86bf05661bfc34c81b1058a0c2c121867681b306c43a14051899a1ac440686d500a21b4c39a85bf0d7e0c7418180a182b20d02028c6d50af21bfc34c87f10142200c35f85c10d9e0cbc05380ad0156036433b811b022e0144030805b0fe617442e681810382003407c80f3074a0a4c0378217048d036605587590ced028636a85790fe2150c37f869909f6146428883a50362028420a848d0d7e029c05684850b821734367832f0fae0a1c2e840a18af21fc42c88337063a0a143ec85c3068a1fdc2d385510fca11a40a285e10c5602843e48493074e0f62050c5e70c7e178c2fe85d10bf2186c2c881b303421f042e681d9041e0b040fb82f70072036407780a106d2) (ReplayFast.packedGroup 6 0x112c1a384d3068211cc1d486e70d391986040847280330bec17c80fb0032183c330872c8d1b06c40fc4659890212cc24f440d861a1daa013c0270da90b5e0dd87b104050a5e0ef8202804f009c36741e586820cfc03e827102bd01b62e5806c832717242fb81d481cf0fdc2b882d7093d038602185cb01ce01b60b0806e804f01b417381e50d1a02cc06580c50192037c070840d0d9a1b4422583f90ada1fa436984df052e082c0c9800d0e36009c32c469d864a0204413872f0e0d15a600e830305660c742c882f3110a15a419f45cb808e172a349c1610e451a363ad806c8b3b15ac2ce849c8cfb0f2c236467584ce227a327c33b08dd165e42581f880db01b435f40bf82c20452036c1e500da1b74347874f0d1e1b6c26080d5020e1e5c34f86b5014b20dc34e406d8daa1a2c163806d0196165c33a80c901aa0294390806f00e21b342258677061e134c05f459780da037c0f282c70b2e1a4c370877d0d46193c06c86ba8c9f086448488a08b2f1a2c03680cb0b2e20dc32745978032165c346406d83ca01b436e868f0cfa1d3e33c86c3861e02a4152874f0d8519f636e868f01aa041c3cb867d0d691a7e18682790f0a06a43b5874f064e07e403b815e8cfb19f434f869c8f2f16441598303110a1fe408f815f063a01f419f469f8d1e1b74182869f0d691df6260830d04f21bfc3c281a90ed607cc0a4815b039a0cd2036c06d0da91a7e34f877c8cfb08643be46758cee1a640a9813b861e1daa036c06d0276193e36687db0d61165e18286b082771a7c09d421b84fa0d1a09dc1e50ef9006600c869880db0b6c345806d02761a7c052413b80da038c0f2840906e21a7c33e8405088604ec08b864f0b2e086c27c851d0cea16a234fc2e1032e0be2036c06d0d3d029633b80a50ceb0c7435840a582a619d41a0406d83ca10241b880a501c601b438084050276119c38ec437022d01b6071806d0d2a19f638e867c80db23ec170806d03d11e161868279067d1df617082f904ce07a23b4c0950161079643181e4817f02a415280bf1172174231fc151112102fe054856f0ada18fc1fc85ef017d07960f286be8dc718ec3298431073614a20f2c1e50d9d1b0e2a0834706820a0c3f045418282053c2e842a58f6e1ab20f2c1e508120dd4152869b0daa134c345874f0d9a19dc2258153068e24341d4847305061da21c4c4eb09190a960f283890daa10241ba849509a61b3434583b308961d3c38080190d321c84037878500e20a942158437087e1f4c369846d074a1e2447f44d3864e205a1c4c1e506060c3426986930d761a8c3968721054a133437181b1050a07cc0e283890f3a1502269c68b061a0c0c20486b10d9a1a6422587010e4201bc15287850da610ac14284d308de0cec3eb46ad91820b120f2c1e50daa1a2c34fc67702a606c4461469b861e19da1d9c3b30d151a56030800c8cfb1a2c1d9867c8d1b1a6c3ed869483cb1b5434581e509ab24641d9c6b10566164418e88850e860bcc19f81af0ad1079634581e500330c34083874f04f206a41a3814902b60be410688cb045e0ecc00c85dc83cb1a2c0f280cb081907960f287010d8e01bc34c8785086e10fc1d2860f115a144427c84d50da519f635186ff0d7519ee0a4846e8cd3046c016843f06bd07960f282e08c9f214408b40a5819a029409d889488cb1194488456781ee0292232c69f0ace193c06584650d5a1a2a327c5670afa1194431868c8ad3025c36145678ace199a232c9050ad215fc23286a905ca2452232c669120a15a42dc886b0ace193c2d7867b08ca0e9403788830cb6213c02ec43f00ba046a334c9050ad216e42be85670f2e19a417288388cc310fc3c245698d7e19842b486f88cc321342bf86a90cc20c3c482830d06061df447a885f0cf91df633080cb050a1df441a48f5921624643c38698909b15f436648378f3a0bec3c380fb109900fe01f816d01d119862b3857f0cc207ac1768665120a217c16c88370cd523ae10c88a0910f016c47d4877855a158a1c7c0cb071d1cf60bc816700dd0c7e18f8277067d1c8e0b6806e89ab147426a45cb82da039a152c2a502da172a37bc0910ab91b0e0a488868093012403746b782da03b226ac28509a91ab617388768cf7117c2d744ad895a1cf42534567920a15f42b385b70e461b3233ac675061e0c0c33945678ace24142bd857f0cf61adc35682e312291ade2bf85670cf61aa40f188ea8cf71b3c2bd86d10cf61a7e2bf86a88cf7241442f867b0d7e1a7c35886d302b215942b48347015a0a2413b811f11ea0b1234fc159120a217c36985670afe15f42bc82ef0d3e1b1c1a3828904ee0d04415812f06691a7e35086cc8cf715ec2b386f70d860c3c18683030cf61a7c35b891b84321e7440982fb001a1cb407d81bd053a1d441d249198d7e245e18186b08def1bdc2b346758d5e0c2c33a46f78d7e0c3c18683030cee1a6435882f90332204c17d800d01f61cb40de860f053a146437b49158b7220e236bc57b0afa1b5a489c4c509961b2a2b3c68b120a159c487c0ab0ced159e487857b0da2217c36984d30ace06c424684fb0b72166444b85ad086e14ec1d2490f8d7e1a2c2bf890501aa0bb448789118af61b42487c6a910be0b643698837838a20da486c285068d242e33b86990d62242621f84370e49241e28983dd0ab5))) (q (q (ReplayFast.packedGroup 6 0xee419b866702be19dc0b8843d024a0c3412a412582be19dc1dc843d08d2079434c81250da61cd43e6412583ca1a64333815f0cee0ee421e832708d215e419f8277024a169c2c887870d6107960af8327077211a42bc81e484ab1a6448c8219023610d434a415f8cce0c9c1dc86c3061e1a2c2bc85410d320304369856504aa057c3544565895e132c36283e10d8d095634582e7018215e419f8341029e0504061825104aa16942d485650ae71d9c3684541836e0cfc1a086ad04e215020f2c1b703ca0d04162856f0fe90c9e1dc8469066e0c7433386b1064e240c33b82f90cae08343c38699061a06dc2b986d30e6a22f435a88da8ae71a6413f8588864f0c8c3548667064a0c9c1dc86c90da615cc2e386c30d1515ce18786670d121b1c2b9868b05ce1d7403687670d9a053c368834706ca17ba364c30f087601b21dcc579077115ce0d886c3096b15cc25a82c48d1312cc26684cb0d92218c34446c18896208235ac513074910a62c284288033119400c4283838a1eaa0d0c2830341171e20582e7009a1d743b385c682c300cc0b0469f8a2622ba347c1e305c119ee07a81188b13141411841cb82421fd42b782d0825314940e586c0824f04a4093873905a104961a0833f00fa0492063c2c3018d030618780c080470e7c01144b78b1212da334c4dd0cd1008e035802281cf1604073459d8b0e1a7a2b2c5650b3912de25b871c8cd310243bb464f88ca226a322c4650ef5029602580a48543161c150463588ca18d2310c4650e2517c60238202819f033c037443b851206860a783468297052c414418185760b420afc80f068217c442440c1867e0d04144827701810496092815e828b05140d040f9830203e221ac0f7022e10d421d87228be3048406345c786e6171a076c04701d917be04080790709171e26f870c88d720441d1879a88530ae43f685a48773166c19b8018807300e426b81f8844b0f041e183b904d2089219cc311068d0a3612d849c8033006435f427590960372123c511043a091a061c6ed05190066367801904ea134c3338159014215a41a386b104da030c48781b1036e1a2c19c869881870c8c0ac82c5107e0ad415b80ad0fc2172403c86610bde030c06e43b3908e20fa13ac30f0cee09d4186868b1232246c34c433984320bec40982f901f6003430781bd0ea109d61878677003209d435483230f6a203c333881d050602b43de4275885207ac1d9801903d60bb423581b1099a0ce413a84d58b1e111c2d34275803206c426684c7061e10c413a8639064e113c2e7858d0b4d131e1d686b484eb13340d8827488d70c3434c442988d610a426a446b8b1e111c32785a68853006418686990362133421484c709260eac23544c7874e11ae333815908e910a626681b101c600640f582ed04eb0c34214872d00e209d42c684eb0b4a0ce619c87c084eb171c383864504ea0c943e4846b0a1510a626681b10926123400f8759014e199a0f6c819119e2102063c01d0c6a02540634161806e210a00cc0190da903a6026835d0059031e19f83410e2601f412886f081830504036401980321b3a036c5e30ba22174356403f898e14141e887b8803307b400c806d0d7e030422583230c6a18842b480b3017a056c0a986b10cee1ed425885a90932097434786e50d32204c01f40c18d9a0c8c06a85690d62203c40280b30cee031c01f8699061a0254060403f8432003402181bd00c200fc074813f02c20d14037826d116506d607d84370851038e227867a81830cfc40c827d04e217c4060406d803207b40da86bf064615a4358880f100a02cc33b82191026003402181bd00c200b4125806d08121b341ae8621074a04fc34e406d837a010c030802d0cd2038c036835f05221d420dac01901aa1afc34c8323061a203c3ad8849012a068c0da80b08ebf0a44459475b82a60c441a0474f889621ca310c44b064622042b7856d0b1a163c16786eb07ee16a4239825d09320f3e3e285290c42194c1e785d481cf1484073472f838e1da2391c0f7113a0e9238ec1cf0f511b9e12882550d83200c16746bb82b609f41a243b7876e00ac1c946b783ee005401e41ed8d7e07b43454567829223120f6c56700320c8c34d81ec8033006435445678d9e1a2c35f86b700320c8c35440c7818e159a35bc6bf020e006406a86a90f0a0ecc34c82190c6a1c4c05981c7012a02c4007856700191ad61d884928d3b03ec38e466180fa1982334c0610cd11a3e44085a90b1a1f1a32cc5770b3e127225ac4b5056a0adc058401980321b5216ec1490ff5039e24e856b0fd1032e47183f880331b3c00c86be804f12fc1b280e680330064431801905ce009c347869d01961d8416e8363038a1962347c019004e1d74347844b06e60b9c35a804d05b602cc06483f90ada034c03786d10fd2029436946b588961b4417386bb0d3d1a3e173868f01a61c0403780470d6d1a7e1fe83650d8d029626f80a48d3b1b34368869d0ced196632c86d08d1f15a435946798ad61232073c8df01cd02961f1839480330064360868f01aa1b0c33c87970d6a0294360868f0f661a7a370c12b07f1006600c86be8dbb212c0fb401980321a2a2b4c5690e8500661d986c3003219da36dc75f0d9902fe07a80be854b02a415246bb81660b6a34ec30f0d391a8e1d785c4876724641d9469d82a6) (ReplayFast.packedGroup 6 0xbcc12b85e287eb06dc34c842b0566119411d859909f6146424583a5075a105421886370c720ee42e7809b0b2615da0bac17500dd009e225802686b709ec0d684c50a0a05e4094855103f21bcc24983d1079a0f5c00b856b06b6184c4454179898a14140d6827b03f2124c2a8807b002e0dfc0bc417f853e1d4a03cc16b02fe01ba033c6d300ce02ac33b84370345019e36986d50e321a6418182b308ca1b4c25984810f0a05641628347014e02b40d881a710ca0ee43fe83410186180c18b80790cc2064c06e83f500cd1e162198268834704942cc85150d3e1a643bd867703461e0e32b86b08efb19dc3bdc0ab02491d3607d873f85f6245a384c8bd0882087c395458b8a3a12da28bc4fb0a2a1bd434c450f82ee0d3a105c5170a1e0e92103c4df0b15022e17387090415012e025820680470854307806f011e022c011802d077a0932386c64d0a511b3e219868988720e921efc3df08fd17be2e085ee8c0b0f4429084bb0456153a0b3c1670e1917be21c85988b170f842b14581881605f423f40278b02009a2bec58b0bdd048e091857c8397048c0e541298b0a04a2093c585024d059e1728166826b0c1c09a45878b0e239a250c4bd0941160e2c1860481db0ba407646158b0a1a2224ac2e3069911a62dd8494803316fc00c441388d2104a207c469081d110623484408b8711a42e143e788d20f9a1f4c46907d1119e234846688fb11f4367447b88f61b3a23fc47f0d9d05ee0bd86ce82ff05fc367416582ca1b3a0b4c1690d9d05ae0b586ce88af115c367443388661b3a0bec17d0d9d101e20386ce8817102c367447988f21b3a1f2c3e50d9d0f861f086ce88bb1174367445988b21b3a22dc45b0d9d0f7e1ef86ce887310e4367417582ea1b3a21ec43d0d9d11de23b86ce8b6f16dc367417782ee1b3a2e0c5c10d9d16f6297874c803316d42de8018885316fc15486c485a30db4255427f84fe1b4a0afc32b085102860ac83470142094c26982d102bd006600c86d48767168423742d182b20c341a3827d0765019e06e873f00ce019429f8341051d070e38a81c306f21f42062c2e70189031e15884651092031c16840c5818a0b6a1ecc4df111105e61d3835b0c2a0f62076c17901d911ae23582f88eef097c295476b914a01ba0b3c34b02ce1d12099c2e302651da629784f88ecf136c2df82a90a1a14bc2ae4711866214943c186208df70ae439881d7016a1ffa364c2b30d911b462408465026a01b418c8865067d0c6e28e8183030e127209ac31b02820d02068c0d1026a0d3a099c2f905f60d341a58261026517b638781670e21179e21588a285070b6414185728bb711942f345cb85f603d43874523861a1bea102c1e310c1038607080c9819201ba090c2e70b96034c38d869300d6221a063c121018d078610281e100dd098e1a68263026a17b2261c1cf0562119416987990256130c468825300f2176a194c34d0696059c149430984c6079a0d1c309034609f419441a385660c2416281a30ffa148c18c8271067d16c622787f508dd125629c85b08437125410d43bf877e1b42077c49501dd171e2e386d0885310a4368474b8e961b42347c68f0da11b5e24a86d68cd319a436844ad895a1b42350c6a10da11c9e39386d083330664368476190d61b423a4c7490da11d7642a86d08e9f214c36847198e321b423a3c85f0da11cee3f186d08e6b1e2c36841e183c21b42251c4a30da10db61b686d08a6f14dc368453d8a7a1b4229dc53b0da114be29786d083c7078c36844db89b61b4226ec4dd0da1139624a84e489b3136436841e9892a07a2254c4a90da1129e25386d0895712ac36844a5894a1b4236fc4950dbd14d629a86d086e712541b944e3892a138a270c49509c10dc624a83708e3b0d3c1a6829b05d5048609083408e2707cc03c81f484eb055c13a471185d20d32386c2e50699025e18e80968c2f164430b46fd8f5e1c8439e40978b22025a37dc6fb036e141437e470b87ae0a1c2a84709808e1c6a378c30d04ab141412a414387a221bc3a7844b085e11cc31f814310620b5c2a740df8e7a037c38846ed809a0ba410546e583ae1882364c30b058919d61a68675109d1b16174834a8d2b132c41d42f585660bd2094c33102511a262c887088ceb0a641a545f18be21c6a2e5c2e7018a172c38d462585c618922ffc3d308d916960ab803508ea02040fc43bf89b214bc2ae402980520efc1b0425988ca0acc2c88576812f096400e873b05e616942798185012e17fa30bc259003a0cac39882b90e76169404a81830f850806100838c84ab131412a41d983b20d6c30b85fa8a47007441e40cb8b06032a250c523039a12822f3c5910bcd18b60cd81b70d2e082a077c1c50cea03bc24e46158c2a18b22b0c3e30ac1181622583fc86730acc0db830905890cb60a9833884b30cb417882590b49151e2a384c28bdf0fe41fb80bd0fa5084613d821085af168c2d48253104d076e0ed82d68b8f136c3a34589862e18122bec33b02b9159609686348a8315f41b284bf093d14fe091890089ef22d42954435836e09021dcc1b910b106360c6818309190c9e1e4854884d316d43e64255836e20ea118c54f08e614743d2421b89ee09a429f42118992235202bc4270e15006e11a82310036015a0f2c4f7102105c610888e082bf1f840a2821a824b)) (q (ReplayFast.packedGroup 6 0xba42df82a90e0618340f04053800201d400883230042112c257805302c201fc0c384c5099617cc316418788960004191802100ea0044029816100fe10a4262818706ea244a0c3c4af0d96013431641618d0e085c0aec5bf0d020a8c39081438e7a0d3a03fc2e90d7d014e332865d0066131433540338b7e0aa41a781b7027e197c2f3846e804301d4032800106620ccc191844b0afe00cc3fb856b0ada163c2c683f7004202ec26583690c32057431840218fa6209c1bd80208067112c03284af0afe00042cf83330662032c28e805305a601fc262844b095e14a4326864b0ca6186c31385d50286058401983f30e7500ce05d884b0f120e0c1d6803282c302ec1b483f70f1200cc2b8815d87620eb424841438ca61754326861b079e0f4c41740bb84ae11ba03fc0010afe112c065807506620ccc19180bb08de11b403f810d02b902ee000832306660cc42bf844b0a3e032c279806509d60e641958143021a02ea0a1c331066601cc2ea86e3021b239416240bb8dc6182c2ea8207046621fa008c4cd0021014e0e282cd103e12a2008c57f00ea0194000833106660c8c2258011002a082c14383d7059a153c236855107f213ac1d883eb0b9e18e40194015889600543e9857d0f12206c28f88310f8a00861d4846d085e057200ac44b028605744154011889601940008331066600540b0801100d2194401087f70ada209c2be83b10cf900862758528802b112c2bf807500ca000419880150416212c16681c707f20ff42b683ed0fee014c30c864b06d214a431f85ff111a0e6437180210ba5014e0d785c8806711b423981510861005622580cb06620ccc19188090bc21804029810d07f20fdc05d82cd006600540fb85c906fa061c23684730aee05742178826821b17441f687b680a70ccc19885e10c02175c404832308961f4c2be858307da0b3435b803383e20a3c0d5819d0b9100462bf844b0002032c03a806506620ccc19181611012178403486270bae1804315865100a60b4c0fa81f301760a3c01987d30afa00f43c4856d00221fdc294839909e6093c1ed810d046d00ce22580690ca200cc2e4827507ee15b42b887f7032213cc294427588960fcc1be846d08e60574437842f104e18c427782d680a700041988333089615fc0b080690ca201d403282cd07f20ff42b683ed07d61fdc3e98529073213cc02941618896081c2cb405380020cc41998323089605840fc82071012178442186270c020a3c127805311ca08da086c46d021a11ca127c15d017b10c4237407580020ccc225857f0172032c1fc827505a60fb403a80ad108501d622580b90afe0ff41b1800101960b4c0e2806507f215b43fb851d095212bc198833304ea01a432885fb0fa60fac2b881d7030601d441580db049d01d625783890a510196000844b0afe019405c80cb07f20ff4169856d09321fda032c001089615fc03281cf098201d405e80cb8aea0b2c1fc40bd817a0b4a03ac44b0ae201d41fb40bd91ae196203ac56b092e1fda032c0010646112c03280cb09720b3407340658d16199c35f803b88521b4a000c6c1089615fc374871f0b521ce405e80bb0ada163c2c6851d059e0fdc0e2825d06c6126425483cf095e11b403285e100d215f441385d70bf60eb41c38161007600040eb4065889615fc38f858f0b52163437480bd0e720b3c12e856d07ee12641e7846d08e6071428e8363095212bc032884b02a20e1c1d685cf0c7210c2039c07300ea11ca12bc07f08d90196032844b0e3e16a4103856d0b1e16341fb83cf06d211b430c861b0c6219341d885510a51093e1e8887310620eb41c3420b88961b74103c44b0cc106ce17185c1092a05ac387834a83470b8c2b941a185f603f40374031836600c20c2c0190b8504d62a7822b0a91031e39a884e81631b54354858b0b59025e3c986a880cf1ac403380b1012e199c0638317040a1aa2063c303067e1d0c136819b018e1aa40f182e70be1031e18180c6812f025c36983030ffa1d0c053813502ab0c640a2c3b9028a23c42e841358606029c3a1833f068209dc1dc814481e30c0c15982f1067e0d043a180a7049e06140a2801d0b99025e04b80f10ad21b52078c11f01e21aa208fc303026903c62e380b181b21a2a04bc7470daa068c04ac77b1205022e25f83650935019e35880d9023e02c435883030566119434584b309021d0c19c801d034e1a6403386c7012a022c04b86d4811712cc19c86990e860c0c3fe80a7003a12041fa82691206224c0ac80f10681019e35883390d320a7c26f80670116199a033c4df0d620ce434c829f0e86150c033820b0ac6081c1e4815907ea11d2045c3030e86066c04586a9026b0c5c063411f8d620c0c08f833f068201f4090c30309661b4208fc883026a0c0c18b83190d5201b403881a10e361a2a078c4650632178c2e4831b0b5902c636986b109720c0c3a1801d036e06c40d386990d16047c36880f112060b7404a883d04ee202a04ac6770d62199c0588121012a095a08fc6b1060610ec1448677068e23dc0aa86a90242199a078c6b10da61d0c0d8868b036e1a640d3848109720c0c00e86d10cee08ec2cc84fb0a32122c1d2841501e2164c08f80a7012a199c09082578c9e1aa208fc30301621bbc3fe883d074e09dc2a840f186060acc232811f0aee026c07885c905ea) (ReplayFast.packedGroup 6 0x15dc3e7818b01d5060e2bd84cb09021124071846f08e6106c20c83770aee062c3e741818c9a1f84295412d91260f4c039c41708e5006e01f818706ae006c05e80730c62173c325809f0c7214ac1a28431035101ce0c3809d0af6132c1ab801b017a0d6424085010a4e1d040d2822d00e617dc31e809f068a038c2f184550355038e097832108e60ddc075409f8292056c2f140738a4e189c2e48431112601cc19d81490ace174432185f908aa027c236407388de0d1409785d511f9006e01f818706ae038c280803f0af6132c240818706ae038c2798527013a0d643a081a500e6177c31384311126006c0c08149025a11ba0c0c8930b92149c2ea85d10c8617e422a846f08da0cf404fc37701d60aec0c0809f032101ce2fb863d030611542f1807304fa056c0d5c3d31096020a0c1c57b02922064075837708e604b6097834081c718c42e781ab0c9618e413e852b0862038c383409d8af6132c150848106ca126c12e8789030e0d5c01f81830fe615ec265803f0902061c1ab836509361e24150825d030614043a081a506b2027405e81ed089a076431385c908620fb44498191057a04b20ecc25d0bee178c0ea889302b610c41a28637059207642e641ed86ca15ec2c383fd07da17240c986eb059a1aec2f141838c62173c314864b0c72159c2958431076612c205ec22b04521d0204ec57b09960a842408365093609743c4818706b20d5c04e827d03c2060c3a085010b9e18a422286390ace02f20f0c57b06ca126c12e8789025a1bac0f685e30b920aec0ecc3ed032104b62bd83650936097407581930bf60fb403483fb025a239a04ec57b09960a842408365093609743c4818706b20d5c01f81ab0a0213cc3a08235034a07640c983ed032202741fd41d98dd60d1c0ad85dc835718c42e786290c9618e42b3852b08620d0c0d4c8931065061e24084cb036e123a0bcc25f051905d624087cf093609743e5852b09ee192c224863082cb05940ba41618dee0f9a00bc6bf0d32005c36983390bea1ac209ac427022d005e35f80390d3204d40db85050602005c0f588a70d5213140b087110926123400f8485052a0ba433380a70b9217142fb83a703ae154431082811011058626286990a0a1b543b0884f0b5a061c1a740178d321a2c00b86d5099209ec282854b0a3a16b200bc699099209ec282835b02f208443bf824310ae152c00b8550826b1afc18085b90daa170426285050d8e04d4345827b035a0d6c10882430a9615440fc8493002f14941e6801703b104d626e85b90daa17042628505036e078419c848d06aa1ac424281390d52007c00087110d9a1d2416886690a3a071433385490a9619140408774822714841b3861d0c36044c394854b01020f342ea83330fa9044e27f8507101a208c31140398d321afc09a81a90d16135c01c85bf0b821e3436940398d16135c37f86b103561b4c01c8517022500e634586ff0d6200e427d811280731a2c37f86b1035a135c0f0824306b207c406a8039014e0584175826f0b920b1c45f41f18cce05bc3ab869d074a087c1a782ad0e5506ae0d683750a8607c20d4c699026a1afc34581a906ea135c0d586d303e3139c13d85050dea07cc0e284a70efe078428e837f0a9906ae2df8674826b1afc09a86a90366229c17189150b7e1b5436984d104aa18140d14135820e04d42dc85bf0b821b5436984d107a211940db82550a0a1f9c0f0848d0cf21c442a8835706b21214140888b0f9617242d3882b014e048a09ac1f1026a10dc21f81ab074904d614a82e90cce166427d81b70672132c34a86b1015a090424685cb014e15ac24284830cae17342e4869f0c9a1b4c28783d1026a15441408273111614b20f8c3390d6107860db849282bf16440af41af87aa15420d5c5cb043e213c1a741478bda1b1205bc147066602da0cec5430d2e137c2ae41698b9205a20c8c4f109dd061e28e82f682e30a240ad83d7046104ae15886450c4204ac2f185d10bfa17241dc8170816f02dc093844f026101b618780c108760c7c190806c82f717042cc401d802600740fa410d8a9604342a441699012083a0b0c4d710010576131834a82a30ebc1d58386821b02043b740ed8b7611a403c847c81d7126c24f825d03a903860538193056a211206fc2c510b620ec15a82b7003e1a8a051c0a305b5034e2ca824c81970a7c1ec407588b210cc23e405785f20bec02b807481930b9c07040c785ce1b6a03fc291052d01d610d85b280cb019417380d30e7a0b9c07680c901d5019603282a70e35019606f82e70691014e02987ab0db1014e22580e70da500ee0bd816900dd00ce2158868804302cc322401591de18a2008c37708d90006032800106560c8c225857f00ea00440658015004200cc34386850d2216fc0ae810d0cde1d5c0b7834f0d3a0ab438483a48067000419186bf08960004191806500ea00442bf80cb002a00ec010c6650cba19ac2df82a9069e00cc08680c70cb500562bf802100ea0194000833106660cac191844b07e2166c2a1801500e2081c05d83d70856153c23985510a3a04fc0a884fb00fe058402986630cb60be4395826709590586008868a80ff170c2cc405385d2014c1a487ad0b96141433840538ce623b44364021802201d4032800106560c8c25780210336014c34286630d5e01fc26286b880ff)))) (q (q (ReplayFast.packedGroup 6 0x2c433b82390156199c0b3809902da025a11cc68b0e6602c433b82a9013f027c44140ed80f211e429940b18e6610f445e40a58906140424640a38d3e1ccc3678598813f05f41a8403b849200ec2898250811705b446c4075836e05b441d403b814a00ec051817d04921ccc03a86890e6600ec04580a301da027c22e874500de157c2b185350c1a1392052c03b07ca1ccc05240a380761ccc05183e5014b16bc22e876a8147028c01d82490e66022c03c86cf01da11fc22d8410814700ec124873307c2022c03c80750bde0e92045c2990f3d00ee399824f04a610e41ef824d048a08e409b845b0a3a14d401d806f06e6022c05282ed0d16166c12580a30161022e36384810dae022c3664253849209461d2873308b216ba127c249049a116435a8733049a11dc2cc424d8e6616ba125c0670d7d09263998610848f02c434542458e6616b2120c22902f204c211fc179043d072e45c870c833f119409981cb1055035e0cf81c701ae19120b6c30d02d906fe0f0885082db0c4c00b867680bb06fc32b816d00ba07da01ec5c9007908f60bb8676824f049c35841398272152c12882530c410406388876f0aa103f626f856080bf0be417d813b020203f403781f70452017c0c1423b8af21fc211bc50b073a1922116c1b1096e151c3a041ef85ca08b204ec4b30af614843d5809d003607344558729050e07bc27e85030faa14fc383423588fe11f422b8410846701840c5423183c222c2113c2b10d51039e073869881c7038c34c4085844e021200bc227002d00e6113803880ff01fc34c40cb81961a62011c0230d3108be475869882ff05fc34c422d86521a62115c22704fd08a63d886988333066434c42258dfa1a62111c71d0d3108863a8869883b7076c34c421f8ebe1a6210ec2690d31086e44e869884331f3434c421791761a620f2c22703c90856123869884271c8c34c421184761a62107c2190d31082e3d386988083010434c4207844e20420fcc60f0d3107de392869883eb1eb434c41f185261a620f6c8a30d3107a61e0869883bb089c0ee41e18f3a1a620efc7370d3107661258698839f1c8434c41bf8e5a1a6202dc05b0d31016602c8698837b08fc34c41bb847a1a620d9c21d0d3106ae28886988353089c28d406180c21a620d2c29b0d31064e11382ae8323089c111418f844e08820c5c2490d31018e031869880bf017c34c41898a321a620c3c227037d060e12686988303145434c4179837a1a620bac1bb0d31056e14e869882a30a7c34c4149880e11ea09dc2150d3104e612e825f0c4104ce0978564803b073c00e4131848a1a62096c3d70a9e01f423841138b1a0b02075c11301d6162435f412783621b22089c1cf05721b52075c4b70a3a1c5a073c293069d00760d8801d098501a60348452817b120429085850eda074c00d83670226187430d86070fd615242a583d7051500de1e880bd07a21de414380370aa1038e28c85bf0546089445140a385b216b4051826b032e07a201ec5d9007a178c469877e81a7112c2c887e8817b1eec2ea88250c5100462598011036e0c3406f409d897a14841e883d7079a006c05e80e70b52168c0e6856b0ada1634413849b0c62027440a40bd897a14841e883d7079a112c22785eb090e1f2c40684a0806f0dac3dd8619006e054431840bb889e0ccc3ec8127039604c204fc3e10b01027622686e0813722e405d85e281330a8c34c408583ba088413384a681071e0434c405385c6245436a403f826616fc17182d9038a24540d186df0366020c09c8053007d020e17182fb05b2077c09981390c4a22643d182a70d7a0d24081846b010a18cc0de80d2807f019433680ab0cfd0046008875b013a09c4008831102a615ec265813b030e0d641ab803f0902020c04f84d3103204bc23983770f9e126c04c87410a0218c43258776813306940ea81930bee026404d81910c61020e2bd84cb090201cc0758082813f1204265857b030e0d6404e827104fa17442fc85e30022054c09d809f02ea1754321831106ae1c1c2808741034a07542e681e10646115423983770936026c0c8409f8902132c2bd809d04fa09c42ea86430022054c09d81870f9e0a8424e8377025a11cc2d08454813b0cb4008408386ee126a008c57b09960044138848102f20c3419f4011830e0d5c24084cb0af6004424d849d06ee0de40c1809d0bee027c23a8073086218e42e785010e8206940ea8149017a08b41a2808301c6178a0a4c09f068e2064466409d8af6132c0c384810022126c1bb849d013a0d641ab814902b617ec0c0857703160adc2e4407380e611d20c0c18101360fba0adc57b099612040c38357013a004424d837702920de40c1849d06b205d42bb81810c62140421a41498c4e056c318858d086211d423681490ace23f20c1c279099d060620e841908d905d60c582bb03a9056e20f841b08d9006e22388228023061c1ac8357099615ec01f8011035a1fcc13c81f3099e12640e4803706fe05d42398149013e13dc38385dd0bfa0c142c785a70676084a008c03f0af6061c1ab835900360e6c096814902b6027c27b85dd0bfa111c2c785a706760cf418e81b70902084c117818f031215dc3e78419002104b60c3803f01d60d1405e834081d715ec265812d073612040c085f9030613dc2d0859f064611bc239841906ee) (q (ReplayFast.packedGroup 6 0x7c0098046818b100c09e80c481e3033407840f5818e086a031c063030503c605c83a4811b023406040e9820e1102071c1070205038608a867681bb045c33b40db82c619da02dc05b0ced0186030867681b305cc33b40cf82de19da031c0630ced033621f8676819703d433b40c9822219da063c0f70ced03162cd8466818716bc36a40c18b5a1b5205fc45d0da902ee29d86d48143118c36a409b88be1b5204ac53d0da9023629c86d4810314c436a407f8a6a1b52036c5bb0da9019e2dc86d480bf16c404d405d8b0a02ea02cc709002d015e19886e6808f13443b94043855603f2020c3a101c500ce17282de805f14343b44023801e1afa00cc4590da9004605780a90ddd003e00780110032008a008c011003200ae00b86d280331bc4007c00f0056006433b866700ba1a2c06c86b0803300ac3458337005e1b4c14280190daa00cc358824b060e1d942db4033850a006417781b1061e21241a3814f0282030419a825b106900be015868b005e19dc00c86d5061e0a9400b85b503021d940a9880500661662017c02b0d16006436a80d90d6206fc10e402b801e199c01584b3090200bc02086d302a2011c354811f0d62015c107800d008605e40308217105a00b202bc0190daa19dc1878849002e16d40c0819b0b32060c3d083c30881011e0a8848105ce031c46e800d008605e410180cb038a15043634041801e199c015802f0a86011c35488dd008219dc2a180190daa0c3c21d812100ae1ac2020c2e7001a010c0bc806100fe00b4064869302b60104323838b09c1011e01784810966047c03686b10cee083c006804302f2018405f802d105a0582017c02f0da6031402386a8805f00bc06286a8805f047c01786b10336204c34d8848805f047c358818100bd00ae0078667005e1aa40158047004500ae015802380461b4a015c00f0cce00bc354802b023e1ac403681990cee0034030804302f202fc0168161077a0d7a023c11f00da051c358402f85ce078c38d887500d6011c10581db001900ae02684dd00561aa417381e30e36056c104402b80461b4c08f806d0d6219dc0cc8813001a01840bc823f017e03a43498241022a03ec0fc402380321d1c36a400f80321b5400780170b6a06040ac859908561efc237400f8da6016400780190daa243c2db843d00560844458400f8da601640ac800f0682030430483450cee1a2c136820f004600340308179026208843a681f8804703dc39f400f80321b54262817102b2083c011800f04ee096c12f88a9106a152c33b87010d1613ec40981610019008e107815905de0474097846f01560be40e7842b0cee08c432b806f02ee204c031800d011a008a007c2ef0032019c18786771026003403082c3098a1f9c053800f066a174409585cd10860b34242868b01ba123c0bc802f0fdd019e47980a7066a0514424405980321b5419b86b1049616dc0ac89190682029c3a187fd02a9006602c830d0032005c12a86d280b31df407886b10032036c345843d019a01640318221043e08a40b2867a80b303c435881f701e21e0a015c189112d006607886b10efa036c00c812500ce1d3402c820f07921a2c17d82f9102603d40fc800d03be08a40c4843f044200ac1e3406780b205641a0834709a6029c1928323010202b417c80c30fc2038441e8655041a05144704059861a028200cc01900b2019c00c81250b360cdc0c2890f01e21ac406d868b012a033413681e1044222c2066c12502ea05e400680ab0cee03dc17f813b037a059408c4067824a033c03380ab1205019e0678019024a016407886b1019a1b4c26280db0d16166c2cc84fb035616ac0c48549074a148403381e3095a115c0da890e819f0064092805901e21ac40ac80ab08ea11cc33b842b088608442cc8189036a0e92066c0170302056443c859880b3049419b822b061a028400b401981b61a2c00c81250996131425986c70da6005c0ac834508e60c8c22586a90d421b3200cc059024a0564405834508ea11cc21585a10a9e1b4c00c816d0431016606d868b01e21ac400b86d30aa2153c27d851d0a42148c0cc81b30d9e0be409d821306461aa414181e30d1e12b425380cf019a00340fe81ff00b2060a109c0f101820d1433b813f02ed06ce0d984f883e70e9c1d5849281b7166c09280d503d603c4358833705da06c4361867701b606140ac840d041e07cc13682850da608640c08437087e084c0fc8233001907ce26681f3103a071411740db802e1b4c142877f106a071411780db068908be19182d90d5103c6092831d0b2203c20bbc22f0d6105861148216807302ac01c8676829705842ad4149908607ca0a3c8130ced046e08d8676826b16fc04c818101da073c03784ed069d03b61f18876817310dc33b403b88ae052200bc0170cce00ec48740978d9a02e4354403b812e1ccc219803b02ee03b41f0813508f903b63998097086600ec0bb8599002e08d42ac834e802f025c219803b03da0cdc00b86770e66025c219803b03da06dc18981470b3213ec463883a80cf049403386a90646052c3b886770d9a115c0da403b8e66025c01d86d50d7e049403380ab0163195c33b4075918e01d204bc03b0daa025c39980ed074a144c05840ed80761b54399850d01631afc09280ab0147240c2cc409781461ccc2868599012e03b41a740978e66) (ReplayFast.packedGroup 6 0x18d2005c00b110600ba005c02f00821334011807900ce07bc00581b10d520ac404280090da602bc0548019058a1cf408780548083008c03c868b05d2019c041402f80f2008c033802f018601c400c8041074a062407b404180ce0102017c00b00a613340f5802300ce01e4240857b03621d0427d80f700d616641d2842b01de00bc11686a901860b84221813d08de07c43ca402f805e1b4a02ac0c101860d3c28e844304da07c40968835023a210a029c02300f201a402a800901121a2c00486d300ce014c23286670d5201b405c80cd00e20e92036c067066e166427d8189035604e41d280b10d6203cc03a810c80ab002c034802300f21a2c259806700a601b42a1808d08860154215808e80ab0694033808d0886199c1a580530902166427d81890356122c1d2835500aa026c06c8373081e025c36683e904021672047c46f027e088a046c067018501b60d2806d0da501a601180690d15010602a80a1008101fe03f868a80f301e401180090da6021e0b6825480f3021c0118079066e00e633381ad096600e2043c02300f2220c2598337036e021c01cc16d0072037a043c3010da61974154806d80da02341a780c3026e010203cc30100f102160f5802300ce091a03cc079004501fe03286a880f31b4c0338167044e06dc0b682c480eb14740604069819e0ba4033834c80c70e5c0598390804b009407a800c804b01840bc81d880330254060400b8016008c320807f0181002e011800b05d2199c055864100f2009403a400b8046002c17280230c82199c06080190156005c481823d014613d40d483c5023500660118069015608f2005c2eb0046190406186a9004619040608019017e008c00b817d00d219041a782650326021c031808505f60be4071800b03b901a60118641069e01a40f84089898a1b4a042c6b10d160c2c3c94081834a01d203fc34d069605ac30f40798c82030a03ac23d069d01c605d80c080870b940214069817e030a031c9030235016e0c4806280b3016c08d403b886605f401d4057839e0be403c81bb069d015605080e6809f03ac027840b08f6110c30a8018809f139c1b7815f094a006428e832708f9012e02b8068808b0bec065806e80870d3406d81f10695010606c806e805f0204060402d87960152012c0bf0e1d00262df800700fe0302003c009004a0104003836d09b2005c3548001008900260048181008200b401782a9074616fc26c82fb01fe1cd4037804300960be2017c02d005e03fc17d402f8012060401683a3005e081c17c402f80821d1401284d90b7e00bc29b84a6804b00240c084fb004a0b8c03a40098082001c1b6802d0b7e005c03580e100110096020800706da005c2df800905b6022416c40098d9a00043544007805a0e7c02085bf09b212ac2528537010a001c02782e903ce00241b080250aae00ba012c02501ca0e42027c04109b2129429b80070e7a00a62df834c800f021402084d9094a12ac01685bf009e0aa400381fb0695001e00b804109b216fc016839f094a01642a98025081e12ac042804f0552119429b851d082a0dd42a18391111e00a400380d1080a110c230806f00e2024c09f85a308e60ea42c687dc80b3010426c84ab005a1294042804f0b7e005c035859901fa10ac1e4805908e9013e29b839f0b7e136400b81e705d6002c0048361011e03b42cc804f08460e4c1c8840f0aae0344393408f8aaa154c1a988f90721021602084d9094a14dc255802d073e16fc00b81670cce02142cc85550aa600942078089069e101409b806f01560362044c2d502b900961c68025072902162df8167005a220c05c4059829a199a017c34b069e1cf4175402d808213642df808f005a001c017874b074a0f74289890701da166407e853707760e44027816703ce12aa017c08f008213642df80890946241c1d2850d005e03b41df8059010a0262044c08f005a010426c874f074a16fc02083dd09b2144c2ad85630532026407680f7034202242b7887a811f01042df84d9002e023c1b680fb0e9e0e941ee851301ee158c2ad80990a3a03a443d856f05621fdc35540fb89b2065c251802f120e0e92047c04109b2129402084d9001216fc2978537074a0f7428980ed0b3203f41dd878f0722013c39e80e50699022628e804109b2005c1b680fa805b010426c800d0112023c3a7802d074903ee07487f70d5601160af86b2805b01041ee84d90b7e144c2b180990b320f0c07e835d01ee061c4418045005903a62df80e182ce220a047c4d90b7e023c1f183dd074a14bc286802f00b21574133818f0131023e26c80170b7e16f41d2851306ba03f42b1855b0612128c0b3840f0719022602085bf09b21d741b683a507ba144c07b835d0722011444140558a1210bc02a835707690106363804109f606040b681b70d29010602080890b7e01ac07d85bf0132220c34582e90e6a1cf41a940898d8e0104266810303da02e421282fb024d01ae05c859880831b1c2df80410a1a005c1d0852f029612bc3b3868b020607b40d9809901d2157c1f38089011e01ac070818303820412081c1b1066e05b401c80fb096903f626d8754808316fc1d2869f01ee03ec02081ed013207a409d80ab0286199a07dc5bf10fa02ac35481670ccd03de0668598816710241b9404b83ca06440ca804a803f110c05987268027))) (q (q (ReplayFast.packedGroup 5 0xce2c784470a1618bc02f40158fbe12040538017004e002c00a85b1046e149c24e81cd0392174405685cc802b15bc00a86f88053029c00b800b065e0acc15f8259015a172401a8052803f036c06c81f100de04ec020818a801b009c107800c8027004c33382c7019e0b9401486d3006601fa009c6670026009c06786a9003a007a009c0130012199c06782e500ca1a2c369803380660d22009c0270cce033c009801f83ea1a2a00cc01707a20e14023836b06ae201a009c6a9002e002c00486d3025200043668667011206c43c987e7003e1b1c1e8819f002600dc00c8073024601f403b868c803f033c0138017001610241b6801f0d62083c031800c807b016c10a80b1074900d62fb85e3006a0a1c07c403b838e005c42185cd0fd61c2a019c02704da07c40198834805b012c0a44017805a009c00b86b100ae008a00bc03d00a213340f5802d004608f401380170b82240c0bd86d3008613ec0c481ab0d520e9401d804e807b00b40118027007a015e2e0890300ae05ea01ec051005a00f4011405180a21a2a006c11b01ba0184063800c80a300b401180270b82020201ec23d12060142016c00b0af2009c0118067099a06c400b85c10da6049c44180ab015e02a40f786a90f2604a4087810900d2124c24682430ad617342e4802d03e60d5c01e8550805b15c42b5800b0b8a1d64016842108a21742034c02709f605ec0f086ce80cf008c013868b034a170404f402f834a00ba02ac00b0dde172408987e5050e2022024c0270016120429081d3021900f6143803d101204cc2d3402d850e06ba003c6d30016009c011868b03da16fc003842b005a01541b8841300c61b3400080490e09018e3c880c507fd015601185bf004e07b421581810016003c26f819d02fe04d428e83c90d6211d42ed8049827e12543544015804e002c2c68591002900b617485bf010500ae2f185d10b9217e40eb88c8804f021c013401f8c2a007c39840278056009c44186d3004e0124189800b036e15e4016800b0966001a024c00b004e0c4c0db8579009200b606f802d01520b1435680a50ade0ad405786230b92111c216805e809312cc2668054804f019c01580270da500e62bc82b101ae02b40b4402780460024013800f0071009e0db800b0e2a0d5437f81eb01aa007401180cf0d520b9401484e30d720e3c17c82fb0db20d24065802704c201bc36580490122018a019c1c50065019e0db802301161aa40b6868b058a00fc15986b080ab003c343808b040a1a9a014c0cf05ca00a2029c00b090612143ac85e50b9a072c00d404181920bf200ec1b1099a070c00e402f89ba1bb200cc6210e5e) (ReplayFast.packedGroup 4 0xcdc00b8027001615e400184cd000a027436981ed085603c40d887df0b4a13a438a83af00660052002c00b0af2004c00b8003099a003416380090da6007c121870b000a0cbc11d88670ba200c405385cc800b007c00184cd00260cdc002401f80121b4c0068003099a004c163802709f6009435881cf03c2007c02280f100b1000e00b800b0af200341638337004e00dc34584c5007e1ac4197823b005212043d5852101a6096400d810d0fd617e42f4800303a900a600681a30d15009627e8503001615e400b823b065e164401a86310a8a1064014401980f60062006c013002e002c2bc800d099a1aa405381b101ae00e447488b70b4a1c4c31d84c7059a1354218400583620012006c013002e002c19b8037098a1aa434580b7015a00340248139004a0ae40c686fa804b002c2bc8013002e00dc26286a90d16003409c8337016e01240568005007a069c0ab802a801b004c0058579002e0ac405684fb0a0613f400686b10b22185439880b50bc90036013820f001a0094078400d804e007c006403d8016004c00b8037098a0cdc0138005033600f405b8049008100f634181a5007a1a92020c1b9034e002c2bc8017098a009c05b81390056043405383d70b9211cc2fb85a10dc90016013883b091a02b418a80a7090a001201bc007002d)) (q (ReplayFast.packedGroup 3 0x148405e81d1003612ec27e85030021001600682b10016005c00086cd004615e4001802700121b4c0448013000a06c437c81290fce02bc054810b021e0054363840906da006423883cd07ae04ac0e3884300aa0ccc26a4019802e002c2218447089e100401d8020800b005c011800d00121b4c00580010d9a1a2c00c86c707a20224001819f10de00143f5861b06d60e04244887110910066011802708120134017836d09ba0eda00ac003021e042c0058579002e1334013876310e201741e9802c8027002c2bc82b10006009c18586170d9100364418002800b005c1e8800b0002009c2a481010a3e0062001c0230026) (ReplayFast.packedGroup 1 0x78003004e003401180010d5201fc11281268003003406a8017001615e40018001000a12cc00e80070f56)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292856 : (runProg 6 (evenMask 217) (s2292856,get4 s2292856 0) p2292856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h10 h26 h28 h42 h44 h50 h64 h94 h95 h122 h126 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u60 := (R (R (R Z4137 u42 42) u106 106) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292856 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1016,(R Z2218 u105 105),Z3545⟩,⟨(R u7 Z344 7),Z1198,(R u57 (R u50 Z2490 50) 57),Z3980⟩,⟨Z644,(R (R (R Z1499 u89 89) u95 95) u125 125),(R u50 Z2760 50),Z644⟩,⟨Z811,(R (R Z1839 u44 44) u164 164),(R u57 Z3010 57),Z811⟩⟩,⟨⟨(R u1 Z45 1),(R Z1070 u69 69),(R Z2299 u173 173),Z3663⟩,⟨(R u1 Z405 1),Z1222,(R Z2619 u179 179),Z4013⟩,⟨(R u7 Z710 7),Z1559,Z2811,(R u7 Z710 7)⟩,⟨(R u50 Z868 50),(R u101 Z1892 101),Z3231,(R u50 Z868 50)⟩⟩,⟨⟨Z179,Z1109,(R Z2377 u106 106),Z3756⟩,⟨(R Z515 u3 3),(R u57 Z1254 57),(R u60 Z2656 60),Z4072⟩,⟨Z761,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2856 u103 103),Z761⟩,⟨(R (R Z914 u90 90) u114 114),(R u101 Z1939 101),(R u126 Z3306 126),(R (R Z914 u90 90) u114 114)⟩⟩,⟨⟨Z290,(R u71 Z1158 71),Z2421,Z3943⟩,⟨Z581,(R (R (R Z1393 u89 89) u95 95) u123 123),(R (R Z2694 u114 114) u124 124),Z4161⟩,⟨Z785,(R (R (R Z1763 u97 97) u106 106) u114 114),Z2910,Z785⟩,⟨Z950,Z2054,Z3382,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1021,Z2258,Z3603⟩,⟨(R u71 Z364 71),Z1202,(R u50 Z2560 50),Z3987⟩,⟨(R u10 Z658 10),(R u26 Z1505 26),(R u50 Z2772 50),(R u10 Z658 10)⟩,⟨(R u1 Z823 1),Z1852,(R u57 Z3014 57),(R u1 Z823 1)⟩⟩,⟨⟨(R u65 Z68 65),Z1087,(R (R Z2325 u105 105) u125 125),Z3670⟩,⟨(R u26 (R u10 Z446 10) 26),Z1226,(R Z2643 u113 113),(R (R Z4041 u42 42) u106 106)⟩,⟨(R u7 Z720 7),Z1565,(R Z2829 u39 39),(R u7 Z720 7)⟩,⟨(R u26 Z875 26),(R u37 Z1907 37),(R (R Z3235 u64 64) u191 191),(R u26 Z875 26)⟩⟩,⟨⟨Z185,(R Z1126 u94 94),Z2386,Z3816⟩,⟨Z525,Z1352,(R u50 Z2660 50),Z4109⟩,⟨Z768,(R (R Z1653 u94 94) u95 95),(R (R Z2880 u64 64) u184 184),Z768⟩,⟨Z921,Z2011,Z3319,Z921⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u71 Z1171 71),Z2435,Z3952⟩,⟨(R Z594 u74 74),Z1437,Z2700,(R Z594 u74 74)⟩,⟨Z791,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z2922 57),Z791⟩,⟨(R Z966 u67 67),(R Z2061 u103 103),Z3388,(R Z966 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1047 u5 5),(R (R Z2273 u106 106) u124 124),Z3632⟩,⟨(R u71 Z370 71),Z1209,(R (R (R u50 Z2566 50) u58 58) u178 178),Z3995⟩,⟨Z680,Z1514,(R u126 Z2788 126),Z680⟩,⟨(R Z833 u145 145),Z1867,(R u57 Z3118 57),(R Z833 u145 145)⟩⟩,⟨⟨Z155,(R Z1098 u150 150),(R (R Z2354 u42 42) u62 62),Z3703⟩,⟨(R (R u10 Z462 10) u42 42),(R u57 (R u26 Z1239 26) 57),(R u50 Z2648 50),(R (R Z4056 u42 42) u106 106)⟩,⟨(R Z728 u143 143),Z1571,Z2834,(R Z728 u143 143)⟩,⟨(R u50 (R u26 Z879 26) 50),(R u37 Z1913 37),(R (R Z3262 u95 95) u123 123),(R u50 (R u26 Z879 26) 50)⟩⟩,⟨⟨Z247,(R u7 Z1135 7),Z2398,Z3824⟩,⟨(R Z540 u67 67),(R (R Z1364 u28 28) u155 155),(R u60 Z2664 60),(R (R Z4135 u42 42) u106 106)⟩,⟨Z773,(R Z1657 u95 95),(R (R Z2885 u64 64) u184 184),Z773⟩,⟨Z932,Z2028,Z3325,Z932⟩⟩,⟨⟨Z334,Z1184,(R (R Z2459 u64 64) u176 176),Z3961⟩,⟨(R Z621 u5 5),(R Z1469 u157 157),(R u37 Z2714 37),(R Z621 u5 5)⟩,⟨Z797,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2926 57),Z797⟩,⟨Z982,Z2170,Z3427,Z982⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z1054,(R u37 Z2281 37),Z3644⟩,⟨(R u10 (R u1 Z395 1) 10),Z1217,Z2613,(R (R Z4008 u42 42) u106 106)⟩,⟨(R Z702 u94 94),Z1555,(R u126 Z2799 126),(R Z702 u94 94)⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1876 37),(R u126 (R (R Z3208 u94 94) u125 125) 126),(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z161,(R Z1102 u150 150),(R u126 Z2369 126),Z3746⟩,⟨Z503,(R u57 Z1248 57),(R u60 Z2652 60),Z4061⟩,⟨(R u71 Z742 71),Z1608,Z2841,(R u71 Z742 71)⟩,⟨(R u50 (R u26 Z884 26) 50),(R u101 Z1933 101),(R u126 Z3294 126),(R u50 (R u26 Z884 26) 50)⟩⟩,⟨⟨Z285,(R u7 Z1145 7),Z2411,Z3868⟩,⟨Z551,(R (R (R Z1389 u89 89) u95 95) u123 123),Z2679,Z4143⟩,⟨Z777,(R u50 Z1728 50),Z2901,Z777⟩,⟨(R Z943 u3 3),(R Z2033 u39 39),Z3352,(R Z943 u3 3)⟩⟩,⟨⟨(R u7 Z340 7),Z1193,Z2476,Z3973⟩,⟨Z632,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R (R Z2748 u113 113) u125 125),Z632⟩,⟨Z801,Z1822,(R u60 (R u57 Z3000 57) 60),Z801⟩,⟨(R (R Z996 u28 28) u148 148),(R (R Z2193 u44 44) u171 171),Z3501,(R (R Z996 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1017,(R (R Z2220 u105 105) u123 123),Z3547⟩,⟨(R Z360 u136 136),Z1199,(R u57 (R u50 Z2493 50) 57),Z3982⟩,⟨(R Z647 u69 69),(R u26 Z1501 26),(R u50 Z2765 50),(R Z647 u69 69)⟩,⟨(R u1 Z814 1),(R (R Z1840 u44 44) u164 164),(R u57 Z3011 57),(R u1 Z814 1)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1072 u69 69),(R u101 Z2304 101),Z3665⟩,⟨(R u65 Z424 65),Z1223,Z2639,Z4016⟩,⟨(R u7 Z713 7),Z1560,Z2813,(R u7 Z713 7)⟩,⟨(R u26 Z869 26),(R u101 Z1901 101),(R (R Z3232 u64 64) u191 191),(R u26 Z869 26)⟩⟩,⟨⟨Z181,Z1118,Z2382,Z3757⟩,⟨(R Z519 u3 3),(R u26 (R u10 Z1305 10) 26),Z2657,Z4074⟩,⟨Z762,(R (R Z1630 u64 64) u160 160),Z2859,Z762⟩,⟨(R (R Z916 u90 90) u114 114),(R u101 Z1940 101),(R Z3315 u124 124),(R (R Z916 u90 90) u114 114)⟩⟩,⟨⟨Z293,(R u71 Z1161 71),Z2424,Z3944⟩,⟨Z591,Z1425,(R (R Z2695 u114 114) u124 124),Z4164⟩,⟨Z787,Z1765,Z2911,Z787⟩,⟨Z952,Z2056,Z3384,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1022,Z2267,Z3604⟩,⟨(R u71 Z365 71),Z1203,(R (R (R u50 Z2562 50) u58 58) u178 178),(R (R Z3990 u42 42) u106 106)⟩,⟨(R u10 Z664 10),(R u26 Z1506 26),(R Z2777 u62 62),(R u10 Z664 10)⟩,⟨(R u1 Z825 1),Z1856,(R u57 Z3015 57),(R u1 Z825 1)⟩⟩,⟨⟨(R u65 Z71 65),Z1091,Z2329,Z3689⟩,⟨(R u26 (R u10 Z452 10) 26),Z1227,(R (R Z2644 u113 113) u123 123),Z4042⟩,⟨(R u7 Z722 7),Z1566,(R Z2830 u39 39),(R u7 Z722 7)⟩,⟨Z876,(R u37 Z1908 37),(R (R Z3236 u64 64) u191 191),Z876⟩⟩,⟨⟨Z186,(R Z1127 u94 94),Z2388,Z3820⟩,⟨Z529,Z1353,(R u60 (R u50 Z2661 50) 60),Z4110⟩,⟨Z770,(R (R Z1654 u94 94) u95 95),(R (R Z2881 u64 64) u184 184),Z770⟩,⟨Z922,Z2022,Z3321,Z922⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1174 71),Z2444,Z3956⟩,⟨(R Z595 u74 74),(R (R Z1444 u90 90) u124 124),(R u37 Z2703 37),(R Z595 u74 74)⟩,⟨Z794,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z2923 57),Z794⟩,⟨Z970,(R u57 Z2076 57),Z3390,Z970⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z1049 u5 5),(R (R Z2275 u106 106) u124 124),Z3633⟩,⟨Z386,Z1210,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3998⟩,⟨Z682,(R u26 Z1517 26),(R u126 Z2793 126),Z682⟩,⟨(R u65 Z840 65),Z1868,(R u57 Z3123 57),(R u65 Z840 65)⟩⟩,⟨⟨Z157,(R Z1099 u150 150),(R u126 Z2358 126),Z3704⟩,⟨Z493,(R u57 (R u26 Z1242 26) 57),(R u60 (R u50 Z2649 50) 60),Z4057⟩,⟨(R u71 Z733 71),Z1572,Z2836,(R u71 Z733 71)⟩,⟨(R u50 Z880 50),(R u37 Z1915 37),(R (R (R Z3263 u95 95) u123 123) u125 125),(R u50 Z880 50)⟩⟩,⟨⟨Z264,(R u7 Z1137 7),(R Z2404 u39 39),Z3825⟩,⟨(R Z541 u67 67),(R (R Z1365 u28 28) u155 155),(R u60 Z2665 60),(R (R Z4136 u42 42) u106 106)⟩,⟨Z774,(R Z1658 u94 94),Z2888,Z774⟩,⟨Z935,Z2029,Z3327,Z935⟩⟩,⟨⟨(R u7 Z336 7),Z1186,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3964⟩,⟨Z626,(R Z1470 u157 157),(R u37 Z2716 37),Z626⟩,⟨Z798,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2927 57),Z798⟩,⟨(R (R Z992 u28 28) u148 148),Z2185,Z3445,(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1056,(R u37 Z2284 37),Z3645⟩,⟨(R u10 (R u1 Z396 1) 10),Z1219,(R Z2615 u179 179),Z4009⟩,⟨(R (R Z704 u74 74) u94 94),Z1556,(R Z2802 u114 114),(R (R Z704 u74 74) u94 94)⟩,⟨Z864,(R u37 Z1885 37),Z3211,Z864⟩⟩,⟨⟨(R Z162 u3 3),Z1103,Z2370,Z3749⟩,⟨Z509,(R u57 Z1250 57),Z2653,Z4064⟩,⟨(R u71 Z746 71),Z1609,Z2843,(R u71 Z746 71)⟩,⟨Z891,(R u101 Z1936 101),Z3299,Z891⟩⟩,⟨⟨Z287,(R u7 Z1146 7),Z2414,Z3939⟩,⟨(R u10 Z557 10),(R (R (R Z1390 u89 89) u95 95) u123 123),Z2680,Z4148⟩,⟨Z778,(R (R Z1734 u33 33) u42 42),Z2906,Z778⟩,⟨Z945,(R Z2034 u39 39),Z3353,Z945⟩⟩,⟨⟨(R u7 Z341 7),Z1195,Z2484,Z3975⟩,⟨Z635,(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),Z2753,Z635⟩,⟨Z802,Z1824,(R u60 (R u57 Z3001 57) 60),Z802⟩,⟨Z1004,(R (R Z2194 u44 44) u171 171),Z3505,Z1004⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1018,(R (R Z2222 u105 105) u123 123),Z3550⟩,⟨(R u71 Z362 71),Z1200,(R u57 (R u50 Z2497 50) 57),Z3983⟩,⟨(R Z651 u69 69),Z1502,(R u50 Z2766 50),(R Z651 u69 69)⟩,⟨(R u1 Z817 1),(R (R Z1843 u44 44) u164 164),(R u57 Z3012 57),(R u1 Z817 1)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1075 u69 69),(R u101 Z2311 101),Z3666⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1224,(R (R Z2641 u113 113) u123 123),Z4034⟩,⟨(R u7 Z714 7),Z1562,Z2815,(R u7 Z714 7)⟩,⟨(R u50 Z871 50),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z3233 u64 64) u191 191),(R u50 Z871 50)⟩⟩,⟨⟨Z182,(R Z1123 u94 94),Z2383,Z3810⟩,⟨Z522,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u60 (R u50 Z2658 50) 60),Z4075⟩,⟨Z764,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2862,Z764⟩,⟨Z917,(R u101 Z1941 101),Z3317,Z917⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1165 71),Z2427,Z3945⟩,⟨Z592,Z1426,(R (R Z2697 u114 114) u124 124),Z592⟩,⟨Z788,Z1773,(R u57 Z2919 57),Z788⟩,⟨Z961,Z2057,Z3385,Z961⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1023,(R (R Z2270 u106 106) u124 124),Z3610⟩,⟨(R u71 Z368 71),Z1205,(R (R (R u50 Z2563 50) u58 58) u178 178),Z3991⟩,⟨Z668,(R u26 Z1511 26),(R u126 Z2781 126),Z668⟩,⟨(R u1 Z827 1),Z1865,(R u57 Z3116 57),(R u1 Z827 1)⟩⟩,⟨⟨(R Z87 u74 74),Z1093,Z2333,Z3691⟩,⟨(R u26 (R u10 Z454 10) 26),Z1228,(R (R Z2646 u113 113) u123 123),Z4045⟩,⟨(R u7 Z723 7),Z1568,(R Z2832 u39 39),(R u7 Z723 7)⟩,⟨(R u50 Z877 50),(R u37 Z1910 37),(R (R (R Z3259 u95 95) u123 123) u125 125),(R u50 Z877 50)⟩⟩,⟨⟨Z187,(R Z1128 u94 94),Z2389,Z3821⟩,⟨Z535,Z1358,(R u60 (R u50 Z2662 50) 60),(R (R Z4132 u42 42) u106 106)⟩,⟨Z771,(R (R Z1655 u94 94) u95 95),(R Z2882 u184 184),Z771⟩,⟨Z924,Z2025,Z3322,Z924⟩⟩,⟨⟨(R u71 Z330 71),Z1182,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3959⟩,⟨(R Z598 u74 74),(R (R Z1446 u90 90) u124 124),(R u37 Z2710 37),(R Z598 u74 74)⟩,⟨Z795,Z1799,(R u57 Z2924 57),Z795⟩,⟨Z971,(R u57 Z2080 57),Z3412,Z971⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1051,Z2276,Z3635⟩,⟨(R u10 (R u1 Z389 1) 10),Z1213,Z2594,Z4001⟩,⟨(R (R Z699 u74 74) u94 94),(R Z1524 u62 62),(R u126 Z2794 126),(R (R Z699 u74 74) u94 94)⟩,⟨(R u65 Z843 65),Z1869,(R u126 (R u122 Z3195 122) 126),(R u65 Z843 65)⟩⟩,⟨⟨Z158,(R Z1100 u150 150),Z2359,Z3743⟩,⟨Z496,(R u57 (R u26 Z1244 26) 57),(R u50 Z2650 50),Z4058⟩,⟨(R u71 Z736 71),Z1579,Z2837,(R u71 Z736 71)⟩,⟨(R u26 Z881 26),(R Z1931 u166 166),(R u126 Z3292 126),(R u26 Z881 26)⟩⟩,⟨⟨Z267,(R u7 Z1139 7),(R Z2408 u39 39),Z3854⟩,⟨Z546,Z1375,Z2666,(R (R Z4139 u42 42) u106 106)⟩,⟨Z775,Z1712,Z2889,Z775⟩,⟨(R Z938 u3 3),Z2030,Z3328,(R Z938 u3 3)⟩⟩,⟨⟨(R u7 Z338 7),Z1187,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3965⟩,⟨Z628,(R Z1472 u157 157),(R u101 Z2729 101),Z628⟩,⟨Z799,Z1818,(R u57 Z2928 57),Z799⟩,⟨(R (R Z994 u28 28) u148 148),Z2188,Z3469,(R (R Z994 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1058,(R u37 Z2287 37),Z3651⟩,⟨(R u1 Z401 1),Z1220,(R Z2616 u179 179),Z4010⟩,⟨Z705,Z1557,Z2806,Z705⟩,⟨Z865,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3225,Z865⟩⟩,⟨⟨(R Z163 u3 3),Z1106,(R u126 Z2371 126),Z3752⟩,⟨Z512,(R u57 Z1251 57),Z2654,Z4067⟩,⟨(R u71 Z749 71),Z1614,Z2850,(R u71 Z749 71)⟩,⟨Z902,(R u101 Z1937 101),(R u126 Z3304 126),Z902⟩⟩,⟨⟨Z288,(R u7 Z1148 7),Z2418,Z3940⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1391 u89 89) u123 123),Z2683,Z4152⟩,⟨Z779,Z1751,Z2907,Z779⟩,⟨Z947,Z2049,Z3372,Z947⟩⟩,⟨⟨(R u7 Z342 7),Z1196,Z2485,Z3976⟩,⟨Z637,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u50 Z2754 50),Z637⟩,⟨Z803,Z1825,(R u60 (R u57 Z3002 57) 60),Z803⟩,⟨Z1011,(R (R Z2195 u44 44) u171 171),Z3519,Z1011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1019,Z2256,Z3551⟩,⟨(R u71 Z363 71),Z1201,(R u57 Z2499 57),Z3984⟩,⟨Z652,Z1503,Z2769,Z652⟩,⟨(R u1 Z821 1),(R (R Z1844 u44 44) u164 164),(R u57 Z3013 57),(R u1 Z821 1)⟩⟩,⟨⟨(R u65 Z67 65),Z1076,(R u101 Z2317 101),Z3668⟩,⟨(R u26 (R u10 Z443 10) 26),Z1225,(R (R Z2642 u113 113) u123 123),Z4035⟩,⟨(R u7 Z716 7),Z1563,Z2817,(R u7 Z716 7)⟩,⟨(R u50 (R u26 Z873 26) 50),(R u37 Z1906 37),(R (R Z3234 u64 64) u191 191),(R u50 (R u26 Z873 26) 50)⟩⟩,⟨⟨Z184,(R Z1124 u94 94),Z2385,Z3811⟩,⟨Z523,Z1341,(R u50 Z2659 50),(R (R Z4105 u42 42) u106 106)⟩,⟨Z765,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2863,Z765⟩,⟨Z919,Z1957,Z3318,Z919⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z1167 71),(R Z2432 u103 103),(R (R Z3951 u42 42) u106 106)⟩,⟨(R Z593 u74 74),Z1428,(R (R Z2699 u114 114) u124 124),(R Z593 u74 74)⟩,⟨Z790,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z2920 57),Z790⟩,⟨(R Z964 u67 67),(R Z2059 u103 103),Z3386,(R Z964 u67 67)⟩⟩⟩,⟨⟨⟨Z35,(R Z1046 u5 5),(R (R Z2272 u106 106) u124 124),Z3613⟩,⟨(R u71 Z369 71),Z1206,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3992⟩,⟨(R u10 Z671 10),(R u26 Z1512 26),Z2783,(R u10 Z671 10)⟩,⟨(R u1 Z828 1),Z1866,(R u57 Z3117 57),(R u1 Z828 1)⟩⟩,⟨⟨Z141,(R Z1097 u150 150),Z2344,Z3701⟩,⟨(R u26 (R u10 Z457 10) 26),Z1231,Z2647,Z4050⟩,⟨(R u7 Z725 7),Z1569,Z2833,(R u7 Z725 7)⟩,⟨(R u26 Z878 26),(R u37 Z1911 37),(R (R (R Z3260 u95 95) u123 123) u125 125),(R u26 Z878 26)⟩⟩,⟨⟨(R Z188 u67 67),(R u7 Z1132 7),Z2392,Z3823⟩,⟨Z538,(R (R Z1363 u28 28) u155 155),(R u50 Z2663 50),(R (R Z4133 u42 42) u106 106)⟩,⟨Z772,(R (R Z1656 u94 94) u95 95),(R (R Z2884 u64 64) u184 184),Z772⟩,⟨Z926,Z2026,Z3324,Z926⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1183,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3960⟩,⟨Z618,Z1447,(R u37 Z2712 37),Z618⟩,⟨Z796,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2925 57),Z796⟩,⟨Z976,(R (R Z2086 u33 33) u42 42),Z3424,Z976⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1053,(R u37 Z2278 37),Z3639⟩,⟨(R u10 (R u1 Z392 1) 10),Z1215,Z2606,Z4002⟩,⟨(R (R Z701 u74 74) u94 94),Z1554,Z2795,(R (R Z701 u74 74) u94 94)⟩,⟨(R u65 Z849 65),Z1870,(R u126 (R u122 Z3201 122) 126),(R u65 Z849 65)⟩⟩,⟨⟨Z160,(R Z1101 u150 150),(R u126 Z2365 126),Z3745⟩,⟨Z499,(R u57 (R u26 Z1245 26) 57),(R u50 Z2651 50),Z4060⟩,⟨(R u71 Z740 71),Z1606,Z2839,(R u71 Z740 71)⟩,⟨(R u50 (R u26 Z882 26) 50),(R u101 Z1932 101),(R u126 Z3293 126),(R u50 (R u26 Z882 26) 50)⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1143 7),Z2409,Z3866⟩,⟨(R u10 Z548 10),(R (R Z1388 u89 89) u95 95),(R u60 Z2667 60),Z4142⟩,⟨Z776,(R u50 Z1724 50),Z2895,Z776⟩,⟨(R Z940 u3 3),Z2031,Z3351,(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z339 7),Z1191,Z2462,(R (R Z3971 u42 42) u106 106)⟩,⟨Z631,(R Z1473 u157 157),(R u101 Z2742 101),Z631⟩,⟨Z800,Z1819,(R (R (R u57 Z2929 57) u58 58) u185 185),Z800⟩,⟨(R (R Z995 u28 28) u148 148),(R (R Z2191 u44 44) u171 171),Z3500,(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z1064,(R u37 Z2290 37),Z3661⟩,⟨(R u1 Z402 1),Z1221,(R Z2618 u179 179),Z4012⟩,⟨(R u7 Z707 7),Z1558,Z2808,(R u7 Z707 7)⟩,⟨(R u26 Z866 26),(R u101 Z1891 101),Z3226,(R u26 Z866 26)⟩⟩,⟨⟨Z178,Z1108,(R u126 Z2375 126),Z3754⟩,⟨(R Z514 u3 3),(R u57 Z1253 57),(R u60 Z2655 60),(R (R Z4070 u42 42) u106 106)⟩,⟨Z758,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2855 u103 103),Z758⟩,⟨(R (R Z912 u90 90) u114 114),(R u101 Z1938 101),(R u126 Z3305 126),(R (R Z912 u90 90) u114 114)⟩⟩,⟨⟨Z289,(R u7 Z1149 7),Z2420,Z3941⟩,⟨Z579,(R (R Z1392 u95 95) u123 123),Z2692,Z4158⟩,⟨Z780,(R (R (R Z1759 u97 97) u106 106) u114 114),Z2909,Z780⟩,⟨Z948,Z2051,Z3373,Z948⟩⟩,⟨⟨(R u7 Z343 7),Z1197,Z2487,Z3979⟩,⟨Z641,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2757,Z641⟩,⟨Z804,Z1831,(R u60 (R u57 Z3003 57) 60),Z804⟩,⟨Z1014,(R (R Z2217 u105 105) u123 123),Z3524,Z1014⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292856 ok2292856)
