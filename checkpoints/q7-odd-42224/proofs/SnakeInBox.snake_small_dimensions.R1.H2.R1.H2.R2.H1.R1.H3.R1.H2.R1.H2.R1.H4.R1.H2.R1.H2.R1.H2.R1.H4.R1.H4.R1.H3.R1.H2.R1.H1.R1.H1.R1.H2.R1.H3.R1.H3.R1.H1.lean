import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2479010 : Store4 := (node (node (node (node (node (lf 1204357) (lf 97318390292621) (lf 6510288921) (lf 16443547861)) (node (lf 5704458261) (lf 101717107859607) (lf 123710025113761) (lf 3326229)) (node (lf 981871590655615122) (lf 125908377215173) (lf 62129454227529) (lf 116558702215196)) (node (lf 95119098552453) (lf 132505178546321) (lf 1957999) (lf 117661166649416))) (node (node (lf 110510650499205) (lf 16040452263) (lf 1794139) (lf 16577781943)) (node (lf 118207768879251) (lf 1531963) (lf 15772442787) (lf 3178833)) (node (lf 846764701413179532) (lf 1646665) (lf 132506789388457) (lf 125355600674856)) (node (lf 127005875298467) (lf 1744981) (lf 62129856946225) (lf 126458199326806))) (node (node (lf 112711552868493) (lf 132503030833321) (lf 68725718556749) (lf 17114816699)) (node (lf 88520954929301) (lf 139100906021021) (lf 9003074085041038983332) (lf 1523770)) (node (lf 123705863954589) (lf 7969930299079227113608) (lf 16040943787) (lf 139649520484396)) (node (lf 101716168335497) (lf 1761367) (lf 1085498367919390896) (lf 138554572243056))) (node (node (lf 11879456905) (lf 12550824099) (lf 122610245099679) (lf 1139548161054703804)) (node (lf 7969822190145161576596) (lf 106115557171361) (lf 9076870068535266394278) (lf 105563317338136)) (node (lf 11208532131) (lf 15906513101) (lf 139104396091627) (lf 123157785346106)) (node (lf 102815948431523) (lf 48934106603593) (lf 2007267) (lf 102815948431523)))) (node (node (node (lf 10000343173) (lf 130304812884109) (lf 119311441764505) (lf 974935)) (node (lf 117108257235091) (lf 1107986675685277846) (lf 123709958062240) (lf 3227941)) (node (lf 18143888236565) (lf 117111747289221) (lf 57731139051561) (lf 126454307012636)) (node (lf 774711505958748292) (lf 1080987069898653840) (lf 132507192090855) (lf 131954818023496))) (node (node (lf 92919001391241) (lf 62125695672361) (lf 16846151899) (lf 8389615723)) (node (lf 100615985488019) (lf 102816351084699) (lf 59930162274341) (lf 3277151)) (node (lf 10671579287) (lf 468422745127460932) (lf 1080992019110461608) (lf 139649252048936)) (node (lf 1035927981531652258) (lf 414379549934632980) (lf 508967238012370992) (lf 125359358771296))) (node (node (lf 774704907479523460) (lf 106114751733905) (lf 105181121531399715726917660) (lf 2072701)) (node (lf 101715631349911) (lf 139100905906333) (lf 64878166204514) (lf 1753174)) (node (lf 88521223381137) (lf 8560262142083443753096) (lf 68726792478821) (lf 116560447045686)) (node (lf 128105521225897) (lf 64877494992983) (lf 974947) (lf 128105521225897))) (node (node (lf 14027202705) (lf 3355738132) (lf 1144037465621479582) (lf 572024230805094494)) (node (lf 1269787) (lf 106115490054320) (lf 9076870067985174806694) (lf 123155503644696)) (node (lf 12013854883) (lf 15906480269) (lf 139104127639725) (lf 138550948364346)) (node (lf 129204361715875) (lf 53332287348761) (lf 2023651) (lf 129204361715875)))) (node (node (node (lf 11074117765) (lf 8707709976289488486540) (lf 123709622493385) (lf 8523800631)) (node (lf 117108257235077) (lf 106115288719529) (lf 1859683) (lf 3350935)) (node (lf 86322065875085) (lf 954875284611965060) (lf 7047028777) (lf 94569274638376)) (node (lf 96218610196643) (lf 6107619411) (lf 140203907735727) (lf 123159530176596))) (node (node (lf 756688309946753156) (lf 97318524526761) (lf 1126021967331868826) (lf 8523833435)) (node (lf 963857191877664914) (lf 1126003273486385306) (lf 486444291670442020) (lf 3285391)) (node (lf 1318945) (lf 110514274869385) (lf 1925227) (lf 109962706092076)) (node (lf 6979657764) (lf 119311307530389) (lf 132507192107185) (lf 139653010145376))) (node (node (lf 918828892453707908) (lf 8855234388183685070992) (lf 1576312652513886294) (lf 68727664902236)) (node (lf 101715631349909) (lf 69823350956091) (lf 128108608413863) (lf 1966192)) (node (lf 123705863938193) (lf 1925339) (lf 68727060930637) (lf 126456051843126)) (node (lf 8560081976655523119240) (lf 9076798002144061571270) (lf 1007699) (lf 8560081976655523119240))) (node (node (lf 12013707411) (lf 3355738132) (lf 53332690051105) (lf 140204511772910)) (node (lf 102814874558611) (lf 869298094524989600) (lf 57731273498697) (lf 138548666662936)) (node (lf 3020234789) (lf 1513271052884082760) (lf 139104396091597) (lf 117660629778496)) (node (lf 1053937981860438178) (lf 53332287332425) (lf 2056403) (lf 1053937981860438178)))) (node (node (node (lf 13221798021) (lf 11879702695) (lf 1008925627905638600) (lf 17114783975)) (node (lf 954846693886673028) (lf 105565532897448) (lf 15772459235) (lf 3244363)) (node (lf 720662262378037388) (lf 127008023060679) (lf 132506789404873) (lf 109962437656616)) (node (lf 127005338443943) (lf 14698602707) (lf 1080995317913796782) (lf 138552693194836))) (node (node (lf 1155085) (lf 132503030849705) (lf 68725987057749) (lf 16980599003)) (node (lf 48380659310612) (lf 106115557187741) (lf 9003074085041039229092) (lf 1277980)) (node (lf 53330676293657) (lf 128106595147913) (lf 16040960235) (lf 125355869110316)) (node (lf 92919941079177) (lf 1098997070630109332) (lf 132507057660081) (lf 139653278580836))) (node (node (lf 11678236816) (lf 3959873587) (lf 140202833862871) (lf 139105000128748)) (node (lf 119309428072601) (lf 4362584112) (lf 135805726941383) (lf 92369177608216)) (node (lf 123708011454617) (lf 6241755205) (lf 68726792429613) (lf 105565599039546)) (node (lf 1400875) (lf 9076798002144061472918) (lf 679987) (lf 1400875))) (node (node (lf 7748434236364146507923) (lf 7919296562) (lf 436900846807679008) (lf 1148555360443678942)) (node (lf 120407194820755) (lf 1459221260487196741) (lf 62129454243881) (lf 100066027552796)) (node (lf 1315106069726691365) (lf 132506252353741) (lf 139104127590573) (lf 131954281152576)) (node (lf 26941055131685) (lf 48933972287513) (lf 1728691) (lf 26941055131685))))) (node (node (node (node (lf 1335429) (lf 130303739125901) (lf 5973286937) (lf 2023543)) (node (lf 5704491029) (lf 100617327796375) (lf 123709622460577) (lf 3211553)) (node (lf 981886983818403986) (lf 117111478853765) (lf 62129454227497) (lf 117658213859356)) (node (lf 125905692598437) (lf 132506252353681) (lf 62129856929895) (lf 123158724870216))) (node (node (lf 92919001325701) (lf 1071953480082866342) (lf 6376104027) (lf 16577650871)) (node (lf 100615985504407) (lf 549473243359494186) (lf 1876069) (lf 3195229)) (node (lf 10805829787) (lf 468422745127460932) (lf 128108474212521) (lf 126455112319016)) (node (lf 127005875364007) (lf 46734814781461) (lf 508967238281003088) (lf 131955757547606))) (node (node (lf 95118293049477) (lf 106114751766673) (lf 68725718556701) (lf 16846250171)) (node (lf 84122774184073) (lf 106115557073053) (lf 1892455) (lf 1572928)) (node (lf 106113677910169) (lf 8560226109437932765320) (lf 9224444023324234498218) (lf 102266795671606)) (node (lf 97318121808009) (lf 531476438982516818) (lf 1085498367650955440) (lf 139654083887216))) (node (node (lf 14026940553) (lf 12550824083) (lf 140202699612319) (lf 139104597409980)) (node (lf 7969822186296669536392) (lf 106115557105825) (lf 8781695141208057757862) (lf 109961363914776)) (node (lf 11476967587) (lf 14027432077) (lf 132507057873069) (lf 125356808634426)) (node (lf 129204227498147) (lf 5973401685) (lf 2007251) (lf 129204227498147)))) (node (node (node (lf 11074084997) (lf 6936768500368374268044) (lf 123709622509769) (lf 974903)) (node (lf 117108525670547) (lf 9076626847213796245654) (lf 123709957996704) (lf 3244331)) (node (lf 88521223397525) (lf 125907840311429) (lf 7584161865) (lf 131951865233436)) (node (lf 1026915284316102818) (lf 1728595) (lf 140203907735787) (lf 138551887888456))) (node (node (lf 110511187435657) (lf 62126769446957) (lf 14967070875) (lf 8389615707)) (node (lf 118209782145171) (lf 846779546229620890) (lf 486445941139456068) (lf 3318163)) (node (lf 14966579355) (lf 114912455614661) (lf 1049465172316979368) (lf 100067101294636)) (node (lf 1384489) (lf 396363501956268052) (lf 508966138500743216) (lf 126458870415456))) (node (node (lf 918820095555379332) (lf 132504104607913) (lf 1826911) (lf 68727664902236)) (node (lf 119307817394327) (lf 864795044787617948) (lf 64878568865895) (lf 1835104)) (node (lf 106113677893785) (lf 181426532859980) (lf 68726792478765) (lf 117659958689846)) (node (lf 128105521160329) (lf 122610110881991) (lf 974931) (lf 128105521160329))) (node (node (lf 7674638256168252833928) (lf 409636) (lf 1144037465621446814) (lf 572024230805094462)) (node (lf 87421711769747) (lf 106115490054304) (lf 1908841) (lf 125354526933016)) (node (lf 15235080355) (lf 1062963875027648652) (lf 139104396091621) (lf 139650460008506)) (node (lf 129205167055019) (lf 5973401673) (lf 2023635) (lf 129205167055019)))) (node (node (node (lf 13221601413) (lf 8707709974640019669132) (lf 123709622493337) (lf 7986798679)) (node (lf 117108525670533) (lf 106115288719513) (lf 6913040483) (lf 3178821)) (node (lf 103914654638229) (lf 1026932878649892996) (lf 132506789404901) (lf 100066832859176)) (node (lf 100616656707747) (lf 14430150867) (lf 140203773485287) (lf 125358553464916))) (node (node (lf 900803498022609028) (lf 106114751783085) (lf 68725987057755) (lf 8523833403)) (node (lf 963870386419851410) (lf 9224218816401005428890) (lf 486445941139210276) (lf 3252619)) (node (lf 35736342732825) (lf 119311039013063) (lf 7449976939) (lf 116559775957036)) (node (lf 6979715113) (lf 119311307415701) (lf 132507192074449) (lf 126459138850916))) (node (node (lf 1302673) (lf 1466419) (lf 123710025195735) (lf 8389492828)) (node (lf 101715094446217) (lf 69823350956087) (lf 131407143526599) (lf 2064508)) (node (lf 123708011454621) (lf 15705260236) (lf 68727060930605) (lf 131953610063926)) (node (lf 8560118005452542083208) (lf 8191327264458147414166) (lf 1007667) (lf 8560118005452542083208))) (node (node (lf 10403111059) (lf 294932) (lf 53332555735073) (lf 140204511772894)) (node (lf 120407060603027) (lf 1613893) (lf 57731273498665) (lf 139648178307096)) (node (lf 55528357437477) (lf 123709085556937) (lf 139104396091565) (lf 123158187999296)) (node (lf 1053944579064430763) (lf 6510288981) (lf 2056371) (lf 1053944579064430763)))) (node (node (node (lf 7231862348606289805445) (lf 16040468655) (lf 1008925627905638552) (lf 17114783959)) (node (lf 954848892909928580) (lf 105565532897432) (lf 15369789603) (lf 3260747)) (node (lf 846764701413228692) (lf 14362935495) (lf 132506789404841) (lf 116559507521576)) (node (lf 127005875314855) (lf 14430134419) (lf 1144046262788374702) (lf 139652204838996))) (node (node (lf 86321394720901) (lf 132504104607919) (lf 53332555767837) (lf 16980598971)) (node (lf 5905784852) (lf 139101174472891) (lf 8707908163813707907236) (lf 1376296)) (node (lf 1297089471455658008) (lf 128107132035269) (lf 15906726115) (lf 126455380754476)) (node (lf 128104447402149) (lf 9002984002601856041108) (lf 1085498367919587536) (lf 131956831289446))) (node (node (lf 10805715085) (lf 12550856883) (lf 123710025162911) (lf 1139548161054703804)) (node (lf 119309428007049) (lf 4362584096) (lf 131407143297191) (lf 94568200896536)) (node (lf 123708011454609) (lf 7315497029) (lf 68726792233005) (lf 109963645616186)) (node (lf 163834346553387) (lf 9076798001593970114710) (lf 549504032302579762) (lf 163834346553387))) (node (node (lf 1220629) (lf 7919353911) (lf 436899747296051232) (lf 3187075)) (node (lf 120409073901723) (lf 117111747322053) (lf 7047274569) (lf 102265050841116)) (node (lf 95119098552483) (lf 123709085556881) (lf 130307497500845) (lf 138551351017536)) (node (lf 59926672416805) (lf 5973385241) (lf 9224480056518695862450) (lf 59926672416805))))) (node (node (node (node (lf 1335443) (lf 130304007577765) (lf 123709622509781) (lf 1040503)) (node (lf 1243039678521868309) (lf 828762948696850582) (lf 123709958062288) (lf 3277089)) (node (lf 981886983952621714) (lf 125907571875973) (lf 7047258185) (lf 123155772080156)) (node (lf 125905424130181) (lf 1008921229187940496) (lf 69826572574823) (lf 125357748158536))) (node (node (lf 110511187370117) (lf 1450033) (lf 6241869907) (lf 2056315)) (node (lf 118208171548823) (lf 549473243359494170) (lf 59930162520101) (lf 3277149)) (node (lf 10805829783) (lf 57180510822468) (lf 132506789159081) (lf 131952670539816)) (node (lf 819750800968704162) (lf 51132995510293) (lf 508967238281003056) (lf 138552827412566))) (node (node (lf 112710479093893) (lf 132504104607917) (lf 68725718491165) (lf 16846119099)) (node (lf 101715094462613) (lf 139101174472877) (lf 531485236149411938) (lf 1638472)) (node (lf 123705863954585) (lf 8560262138234951729288) (lf 1941613) (lf 105565330604086)) (node (lf 128104984289445) (lf 531476438982516818) (lf 1085497268139327664) (lf 139654889193596))) (node (node (lf 11879587985) (lf 837769598262853778) (lf 140202699579551) (lf 2089087)) (node (lf 7969822190145161576584) (lf 106115288670369) (lf 9076843046387410583718) (lf 116558433779736)) (node (lf 12013838499) (lf 15906480325) (lf 139104127639781) (lf 126456320278586)) (node (lf 129205167038635) (lf 48934106603545) (lf 2007219) (lf 129205167038635)))) (node (node (node (lf 13221568645) (lf 8707709976289488486564) (lf 123709622509721) (lf 8523800679)) (node (lf 86321931657349) (lf 1107986675685179542) (lf 1013431976446263456) (lf 3260721)) (node (lf 88521223397517) (lf 125908377182341) (lf 7584161833) (lf 138548935098396)) (node (lf 1026915284114751620) (lf 5839167571) (lf 140203907735783) (lf 139651399532616))) (node (node (lf 110512261177481) (lf 62126769446953) (lf 14698569883) (lf 8389615675)) (node (lf 118209782210711) (lf 1126003273486450858) (lf 486445941139456036) (lf 3309933)) (node (lf 14966579351) (lf 119310502125765) (lf 1080992019110232232) (lf 102266124582956)) (node (lf 3221561380) (lf 414379549934518292) (lf 132507192107241) (lf 131956428636256))) (node (node (lf 918828891648401540) (lf 132503030800529) (lf 69825498701911) (lf 8389607532)) (node (lf 119309428007063) (lf 1135011022429847708) (lf 131407277777095) (lf 1867876)) (node (lf 123705863938201) (lf 1794253) (lf 68727060930661) (lf 123157516910646)) (node (lf 6789194545579406164104) (lf 119311441649815) (lf 974899) (lf 6789194545579406164104))) (node (node (lf 10134659219) (lf 409620) (lf 1144036915530088606) (lf 572024230804963390)) (node (lf 102815008792731) (lf 106115489988768) (lf 62129454243941) (lf 126454038577176)) (node (lf 8338730055520019054755) (lf 1712209) (lf 132507057823949) (lf 109964048269376)) (node (lf 129205167022243) (lf 48934106505241) (lf 2023603) (lf 129205167022243)))) (node (node (node (lf 11074183301) (lf 8707709976289488437388) (lf 119311307448473) (lf 7986798647)) (node (lf 702645114753925252) (lf 101717107875993) (lf 7181492323) (lf 3162443)) (node (lf 103914654638221) (lf 1026937276696404100) (lf 128108608659657) (lf 102265856147496)) (node (lf 127004935774371) (lf 14698586323) (lf 140203773452463) (lf 126458065109076))) (node (node (lf 900812294115631236) (lf 132503030849709) (lf 68725718605909) (lf 17114833147)) (node (lf 1253401) (lf 1126002723126591642) (lf 130307766132933) (lf 3219847)) (node (lf 53328528777241) (lf 128107132035271) (lf 7315742819) (lf 117659287601196)) (node (lf 57177826205732) (lf 1098997070630109380) (lf 132507191877809) (lf 131956697071716))) (node (node (lf 1433745) (lf 450611) (lf 140202833862875) (lf 139105067180221)) (node (lf 119309428007061) (lf 69823216705591) (lf 131407143526567) (lf 2080894)) (node (lf 106113677861009) (lf 5436448837) (lf 62129722466349) (lf 138550679928886)) (node (lf 8560118009301034123400) (lf 9076798002144061571222) (lf 811091) (lf 8560118009301034123400))) (node (node (lf 12013723795) (lf 1499191) (lf 436900847076180048) (lf 140204511707358)) (node (lf 120409073885339) (lf 55531042054213) (lf 7584161895) (lf 92369446043676)) (node (lf 6778331173) (lf 132505178579145) (lf 132507057627309) (lf 125357211287616)) (node (lf 1053944578930204834) (lf 53332287332377) (lf 1859795) (lf 1053944578930204834)))) (node (node (node (lf 84122371432581) (lf 11745452199) (lf 977398781112287384) (lf 17114783927)) (node (lf 954848893111279748) (lf 101717040758936) (lf 15772475619) (lf 3293515)) (node (lf 846764701413228684) (lf 15436677319) (lf 128108608430249) (lf 117659019165736)) (node (lf 100617059360931) (lf 14698569875) (lf 1144045712696983726) (lf 123159664394326))) (node (node (lf 95118293082253) (lf 106114751766697) (lf 68725987057741) (lf 17114816747)) (node (lf 5905842201) (lf 103916399599773) (lf 9003056068993060733092) (lf 1409068)) (node (lf 88521357631641) (lf 128107668906181) (lf 15906726059) (lf 131952938975276)) (node (lf 97318121824393) (lf 1098995421161226388) (lf 1085498367919587504) (lf 138553901154406))) (node (node (lf 14026940557) (lf 12282388643) (lf 140202833862815) (lf 139105000128700)) (node (lf 6789122479188201341064) (lf 4362469408) (lf 135805189808295) (lf 100065759117336)) (node (lf 7084274890716363292816) (lf 7315628109) (lf 110016382146554406048989228) (lf 116560715481146)) (node (lf 96218878664867) (lf 1777753) (lf 2023669) (lf 96218878664867))) (node (node (lf 1946361877) (lf 101717107957927) (lf 123710025179345) (lf 3285391)) (node (lf 120409073868947) (lf 125907840344261) (lf 7047274537) (lf 105563585773596)) (node (lf 125905424130211) (lf 132506252353737) (lf 139104127393965) (lf 139650862661696)) (node (lf 216197523944275980) (lf 6510288969) (lf 16980549861) (lf 216197523944275980))))) (node (node (node (node (lf 10872832132) (lf 130304812884133) (lf 119311441764553) (lf 974951)) (node (lf 86321931657363) (lf 1107986675685277862) (lf 1013431976446263456) (lf 3326241)) (node (lf 1286173) (lf 125908377247941) (lf 7047258153) (lf 125354795368476)) (node (lf 125905692565637) (lf 1080978823225868432) (lf 1648379043718709350) (lf 126457259802696))) (node (node (lf 110512261111941) (lf 35737416605737) (lf 14967070931) (lf 8523849851)) (node (lf 118209782161559) (lf 549471593488007194) (lf 59930430971941) (lf 3211615)) (node (lf 14966595743) (lf 57180510879817) (lf 1080992019110461640) (lf 138549740404776)) (node (lf 1035923583082487970) (lf 414379549934633028) (lf 508967238280806448) (lf 139652339056726))) (node (node (lf 112711552966797) (lf 132503030833297) (lf 105180088500219139439820828) (lf 9372081034554964132026)) (node (lf 88520954929289) (lf 139101174472861) (lf 531485236149411938) (lf 1736788)) (node (lf 123708011454623) (lf 8560262142083443769480) (lf 68727060930667) (lf 109963377180726)) (node (lf 128104447385737) (lf 64877092331602) (lf 1007735) (lf 128104447385737))) (node (node (lf 14027071633) (lf 3422855189) (lf 1008928926708973726) (lf 69826438225983)) (node (lf 7969822190145161560200) (lf 869298094524989600) (lf 9076870068535266164902) (lf 117657945423896)) (node (lf 11476983971) (lf 13758931085) (lf 130307900350637) (lf 131953878499386)) (node (lf 102816082649251) (lf 6510288983) (lf 2056439) (lf 102816082649251)))) (node (node (node (lf 10000375941) (lf 8707655931444491223180) (lf 119311441666201) (lf 8523800663)) (node (lf 117108525703317) (lf 1107986125593821334) (lf 123709555343520) (lf 3326257)) (node (lf 103914654638235) (lf 1026937276964864197) (lf 62129453998121) (lf 139648446742556)) (node (lf 1026915284316102788) (lf 6107603027) (lf 132507192058031) (lf 117661971955796))) (node (node (lf 110512261243017) (lf 1369155862660481064) (lf 16846119067) (lf 8523833451)) (node (lf 819742003801809042) (lf 1126003273486450842) (lf 468429893160960036) (lf 3211631)) (node (lf 999887088878043286) (lf 128106595147973) (lf 1080992018976014504) (lf 105564659515436)) (node (lf 57177826205732) (lf 119311307530437) (lf 132507192107217) (lf 138553498501216))) (node (node (lf 918828892453732493) (lf 132504104607889) (lf 69825364451415) (lf 8389607516)) (node (lf 88520954912905) (lf 35738356244535) (lf 131407277777063) (lf 1884262)) (node (lf 106113677893777) (lf 1925325) (lf 62129722662957) (lf 125356540198966)) (node (lf 8560118009301034123428) (lf 122609976533143) (lf 1007715) (lf 8560118009301034123428))) (node (node (lf 10403094675) (lf 3355738132) (lf 1843297) (lf 1148555360443678942)) (node (lf 120407194837147) (lf 106115221553312) (lf 7047274597) (lf 131951596797976)) (node (lf 1351717) (lf 62128917192777) (lf 132507057823917) (lf 116561118134336)) (node (lf 837765199746654370) (lf 5973401625) (lf 2056419) (lf 837765199746654370)))) (node (node (node (lf 13221666949) (lf 11879702699) (lf 123709622395033) (lf 7986667575)) (node (lf 954848893111279762) (lf 106115288604825) (lf 15504023779) (lf 3195211)) (node (lf 6936696433977169445004) (lf 1026937276964839556) (lf 128108608659625) (lf 105564391079976)) (node (lf 100617059377319) (lf 14295916691) (lf 1144046262788374758) (lf 131955623329876))) (node (node (lf 900812294652559497) (lf 106114751783081) (lf 68725718605853) (lf 16980599019)) (node (lf 2147688468) (lf 106115557187757) (lf 9003074085041039229124) (lf 1245208)) (node (lf 53330676293661) (lf 119310502125705) (lf 7315742763) (lf 123156845821996)) (node (lf 97318121824421) (lf 972894631594852500) (lf 132507057856721) (lf 138553766936676))) (node (node (lf 1433759) (lf 483379) (lf 123710025195679) (lf 139104664527037)) (node (lf 101715631349897) (lf 1581121) (lf 127008828350631) (lf 85772107743256)) (node (lf 123705863905425) (lf 6241787981) (lf 68726792429645) (lf 139650191573046)) (node (lf 8560118009301034107016) (lf 9076770979996205891734) (lf 811059) (lf 8560118009301034107016))) (node (node (lf 14161240211) (lf 64875347238962) (lf 436900847076180000) (lf 140204243271902)) (node (lf 102815008776339) (lf 1459212463857270853) (lf 62129454243913) (lf 94568469331996)) (node (lf 6778363941) (lf 114912724066449) (lf 139104127590605) (lf 126456722931776)) (node (lf 1417261) (lf 5973385289) (lf 1859763) (lf 1417261)))) (node (node (node (lf 92918464454789) (lf 16040452267) (lf 1008925627905540248) (lf 16577781975)) (node (lf 100615582834835) (lf 105565532782744) (lf 15504007331) (lf 3342667)) (node (lf 846763051944411276) (lf 15436792007) (lf 132506789388489) (lf 123156577386536)) (node (lf 127005338427555) (lf 981902380739747986) (lf 1974385) (lf 125358687682646))) (node (node (lf 112710479126669) (lf 97318390276241) (lf 68725987057693) (lf 17114816731)) (node (lf 48380659310612) (lf 139100906021037) (lf 9003074083391570215076) (lf 1490998)) (node (lf 106113677910173) (lf 8560262142083443769540) (lf 16846282987) (lf 138550008840236)) (node (lf 128104984289447) (lf 1098997070629994644) (lf 8892402629997261095088) (lf 139653412798566))) (node (node (lf 10805715081) (lf 12282388627) (lf 140202699612375) (lf 139105000063164)) (node (lf 7969714099905612644488) (lf 106115557171377) (lf 9076870068535266394310) (lf 102264782405656)) (node (lf 8265006124671624773776) (lf 14027432133) (lf 132507057873125) (lf 117660227125306)) (node (lf 102816082665643) (lf 53332287348821) (lf 2056437) (lf 102816082665643))) (node (node (lf 46731190542357) (lf 101717107957911) (lf 123710025179297) (lf 3227925)) (node (lf 837756402579759250) (lf 112713432342661) (lf 7584161893) (lf 109961632350236)) (node (lf 125905692565667) (lf 123709085524113) (lf 8855504637150434525356) (lf 116561655005256)) (node (lf 486415151055273996) (lf 53332287234073) (lf 16980549845) (lf 486415151055273996))))))
set_option maxRecDepth 524288 in
private def p2479010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25a631d86350ed6095c4a5879b1126177c1b2830712d21ee4387899b82ea266603e826e932f18d431d876b1126252c3cd899503560a7a4c6c5f10bbe26324cac991060e1ee44c9c1750fdd26462f885df076a03541de498f8be2177c209898d891e0d7c1da498b825604124c4c047042520060ca81930f7e1d5c30a82591001261e0cd8286930b04dc16e4983871a0ea24c0c367097d25fe11381b492fb144c25c497b81560a2a4bcc60b0ead1a6634c834a92ef04cc16d4975892612aa4b9c5f10bce25c605383d6854f1d04153870e92df0fd409c80b8926301cc498496d810610ec4b5c3f105ea0eb24b4c2c70cc5259e053828892cb04d405f49638e8225860bb87ee92bf181c3df495d8bde177c29184b892b7029c14a828892b3201c3a0494f8c7618d43b58257112618942f785df0fde09b40b7807b129e0a9c3a0880b02ee1ca43dc89578a2e12e2153c2c9054d25560b787ee92a7020c3fb4951810209ba153c047023e084c07481d9054d252e31d86350ed6095c44986390be617bc2f385df128a01ec04180810e1e1bcc4a5877d129e198c164874112a625443e1822b101609ac16c872902de05dc16787b90eae12fc14a83670512046404f893092a317bc2ef880b04d6254439449538bde177c09882dd044e08ac39487c304d625460b781770f72148425c494f8c6a224c2b8865506d215f43e181210e8208ac4a6c13105b9252e163814b1293197c1b48120928f05dc13849458c6a18ec3fb876a9287092c2e24941818e073249fc09f000d236644985f10bbe236249ec2ff001e0daa49dc193050d24e612b87e2926f0c1c25f469b8d4a19f61a5867d0d3524d60238214926717c42ef82fb080e0ed2498c129020924be20180ba925b17f42f7865892570c1425e49298b9e12b2493c2bf03ca084a492c2571015248e47d818503a612e425e8365001a0c4240ac1451029248607080e50012207a48fc50f123b0dbc193491b814e0a2a48cc4970c3e0c6428a84e4922f154c3ee49158c42188c3ca83e30f41244e25685cf0c9924460408272831f096c157418b8316000c0c7490f82aa0924486c29705dd242e2a6864c921306140e94907824e241603280589207061c0bf800692030c1c1da48ff872a0ef247ec4970602145425e48fb8c02061418684bc91f3162c47bc5610b7523d62c4849d09bd23ce1cc83d091e3028c02c48ef82620b6a13dc2d304f523b612a880691d70e541da48e985a619b2473c23900b1239616982da91c7189c32548e18abe126425b48df8336139246ec0910775236e0128303068921ae31a886a91b30bec1da48d7849e08ec02c469580ca086c02c467b8cf61a541a548d5814e0c641eb48d3892612b2468c31f0a3a0c6a467c6270c99233629c859b043e0ab2448c65f0cba15842b8889091970c6443485f509c92326095842b08d1231e1c683c487f302041fc88c584da17641d548c38b9a174c33648c18bca177c01e88b8917f184416a82768cbf197c2ef8662917b174c32748bb88ca016245cc8b3116f016445ac0ed055d22ce0ef82ac91630c0425b48af81e220d2456c697069522ae076812e9153095c13848a788b2186c33948a585aa1df240fc25d103d228e0f082b29143023c44fc5ff113b0e4c1dc489b81ea0d4a44cc63b0c821f1244bc44d0cd908c611880588a6f0b0432e41ff8bba19720edc1fd03fe14dc0ed48958bea0ee2449c637112318e41a9488f8bfe2236163865c91170534444c37d082e123a443c1d502c2075a442c19700b1220e131888184c2001a43fc17d03a521f6162866290f7125c25b48798af212e243bc6070c121c8c18c871c90eb15ac25c48738c3a0a22438c3650cb121be0cd81d290db18d432c486b8b1a19c2434c3190c3e0f5a433c6270ab21932432c193000d218e316864e90c3136c33c485f8bce0aba42ec601060212f242dc19304ba0a2a42cc61d0ce1215e3f487488feb182c3fa4855832e0a1614285ed0519214e0c9825d0509214611b819703a9213e11b8058909b075c0ea81610319212e1ca83b890930d1c1a2835f062d211e30085f5093620dc1dd48458c360f52421c31909c92106420823d04821de2420c72f04961cf241fc5fd0af2196a41ec4150112038a41dc37d068d20e624984ef095d20de0448006906b0e5c03c48338496170a418c2d50cd90ebe2fa83af097920be16982d8905b0e4c1eb482b887604dc23b4829872e17ea413c4970a2e1382412c12900e602ba411c13305b920862258668903f097c003481d87260f5240dc3ef0f0120661c983d0902f02241cb83b8902b055c02c481389fa1e1a408c24b02860bba407c615098e175c13c480d82de09aa405c17104d5202601e806a900f05dc135480582ce06a2401c5cf098d200616782768fff051c0ad80588ffb124c26347fb85e60eaa3fcc17504d51fde12b826c8feb095413b47f3826e0b6a3f8c49302e612b23f7c25704d51fb61cc83da8fd7095413647e984aa09ba3f3c17709591f9606e87e380f609b23f0c5450c991f7e11282d88fbb18b432647db810609b23ecc151028201623ebc51b033607523eac2f5074d1f4e3e983e707fa1e023e9c79d07d61e0a3e8c3e708021b9a3e7c78f07ce1e423e6c30107691f2e3e587b309ea1ed23e5c4ff09de1eea3e4c74f09fe1d4a3e3c22b05b1) (ReplayFast.packedGroup 6 0x1a4434346818d221a021a5c6ab06951a2635986888cff1acc33f46a38d6a22b234ec6b50d450d2e34e834a91830af44604885852a221245cc25b11711fc627987f0957b0f9446348cb8c3e232a408c297102127f630c89fc95770e5421848db882a236a493c569124d234e27788d29493096c45948bf84b222fa428c29110a123f630088fc91ff17fc47f4805843a20123e7ca490f9d27a610f89e895730db42d44ab78b0a1ff255ac4590911292e1d38a4b0d712ace12a8a649563187c18c84de93570c644d54aaf8872193a556c44313952aae04089f2803f007c0e64aa98b0a19aa525ca4b0d852a9e283850d0f692a960f1820c94ab10e452a4aa38872192a550c2f509652a7e3fb86c0953b1fdc3b04a9b853e0a1a54cc49b02d92a5e2f784e0952b175c2564a9381560a22548c081088627aa547c861051d2a362568a8b8bae09ba1d3c443074d28b621c8a2d13512a262a28212950f10e44f84a85848e08d402c4a8383c20ab2540c64305592026015880894ff078c0b646b18872218a357c57b0ace0d4a34bc44b0cd9161e1a585870d2e1ad4357468d882e0df424346858d1a1ac43424a7d87c60fec3734a7b8c4602b41444a7990e617cc3394a7785260adc1754a19943219cc0cb8a758be60a1a539c5910b8129c605383d294df00bc0734a6b84b60af45354a6d84b629ae32181e5055929a636c81750dd5299e12b8a65810209b2531c1750f6929862b784ba874f020c4f543a387460e9a52fc6790b02168a52ec56f030612ea1ecc58509950f4e1e985eb07b1296e30f831907b1296604083a894af08f414e82ea8d2719ec3494a5590c61b02158c1df05570ac42f982aa92f318144bc4a5387e60fec3744a5182ea1ce2527c2451495293630589be94970b0c1764a4987e60f8c3ce4a478c12182c3a5480987022022522c16f13f1290e01e811694830adc1764a3f8a3216342e14a3d87c6272a51dc17511a528e604187ea946f164433a4a35852e0bc2519c2550ff128c62a68652945f190c1a94a2d8ba2192a1d1c5d5074612ba442c289050e028c4424a2b832e0a1a514c0150135256615c8958944f13d42858786944b066c48c86ea92bf18144af4a2382ee05c439048139026144427d87229027204c38c4a2182e2268250fc0831305287649286de94370bbc427c249109d286630e86750ce617cc29f82870336166250bc0a701c928562c98352942700a4035467782ee1baa33ac6770bce19d2508c9f70d75283e14b8a0d84960bba505c25b05720aba504c653140f154c3684a058c9e13062e883a6897713042f084ba94070e341e34a018ab2154c3da49ff86de16aa4fec1990b2a13824fdc185000d27e645e826a93ef22f440549f58a3e12da484c027121127ce2e6826c93e3189c32749ef892e27624f6c08112c527ae45e826c93d315040f849e78bfa061425c49e582f6078410549e383c205b246fc5dd0bc2237a4f0c6270cd9277e01e89de9183177c2f288b91182277e0a4812093bb066c4edc02f03a9276630c858d09bd275e30c849f0bf527562f385dd13a715c432c49d1852221524e7c3d707b20e6423449cd847a0ba24e5c08312c7258c13649c98bfe271e1de83b70726107a4e2c62d138710fc327469f8d3e0d2a4e0c5450cc126fe12a8278937b17ac1da49bb8512070414749b98726101c1dc49b78bba178c1ea833707b526d62fc83ba877f01f405f43b7876e178c1df49b38bce0a1a4d8c08d135f021c00346518ba619424d6c38d07c20bd41d549ab805e0d124d4c4390751269e2e883a893430954135499582ea1fa24bac2f512e9263e2a284be92d309bc4b1c5d9075109de30b827692b303b41554945848608cc02c493f87fe259243ec22b05b909a60ba82688eaf08ac4c242a78c6a20043dc87570de6224c31d876b0c4a26841b2894500f60a9a400c63512961e6c449863b10021daa3abc63512961e6c449863b0ed61d5c3dc8801860e267a3abc6350bbe224c3ab877d10021d0431d89610ed520062be887c8f6305644c747578c6a0b5c3d887570f711ec631a894b0f36224c31d85f10bde177c2bb83070cc60ef425f808f0112240c16547578c6a1d5c394863b13261daa3abc6350c761dac44987b112961e6c12b87e30be617c42f385df077a0c2416d82cf0eae0a541438289100224fa3dfc22705b91ec631a863b0ed624e431a894b0f361efc37985df0c761dac44982570262263c3d889630e1e04dc3be85f1077a0d9418386630f720b144ac49638c6a224c4a5879b0f7e1bcc31d876b0be2177c04783bd06ca0c1c33187b90592258a3dfc63512961e6c44981310bbe18ec3df89690f622634208878d132a0f743b585f104ae09b403d83bd134b0bcc19249958c6a252c3cd88930a0a265418387b8934701f43fb4969826204d409c870f0efa0b1c175494f80de04123dfc6351126252c3cd89a1060e1ee41b2863b0ed6189449c87bf0de60a9e12b826d04d601f40b78177054d1efe2ef863512961e6c44989690e52268418387b906ca198c1798131052e263c3be87b1026e1c3c4a782c90f7e1d040bb8838934318d44a5879b0c761dac4cfc5f10bbe265e49c83bc932b18d444985ef0bbe13ac28585050f861ee42b884b692d318d44a5879b112618ec3b585f10bbe2654379899704ae25a44cec7e30779)) (q (ReplayFast.packedGroup 6 0x313e01a80e4989b038400480e489a3134418e4c4b8006069a624c00d062d260e2218982971b09740034b6596ca1ba43c8871f0f5214245c64c47839e01840e94c45810601f43724c438c4e270a4bdc25f12f531060c285a982fa001a280c5010b5130fe3dc878d12da1e6a19bc337063530f6307844d098a173c33448e98c0a23a261dc12312090ffe1ff80be987319141a9498186d226021cec39d00de10c261bc72b02e21c4a61ac6290a921932619c559186305dc5e64c2f8ab230b60bb84ff17990eae1d585d5095530ae03e8135080202fa146c297049208dc02c80a3051930a604f883c984f029c31184091059309621f807d13d5306630c8c1897b710dc5ed4c2382ee1564610c26b183f174c3264b818c422e02545c3b507720bcc03d8a8b095d27e621f89f8983b15344674c1b980a12b258acb15076d30662ca8670982f0fcc21d89ca90df0a544374b7b86322dea60ac091000d304e14a80a301c9304614a87d6981f039c09280e2918b0bd41fb88c4981b17fc32c4c0b8336188414a828698130fdc1d54c07851617e4422486b8c3221aa602c5d70ff1300e0178346980309ac2eb84ae97ff144c5fe49ad810626b25fec49717f717f425b4bf5829e2fd25fcc589093a2ac25fbc589093a1382448c5ff11212fd609f805897e717f44484bf18bfa197251ac14b146929e630e82eb05d229e434a49ef8a2627ba5eacbd50c992dfe18c8b7e97df116433748b18c0222c25f6c58d0c3219c25f5cb6307852fa612a8b5097cf09042de4be58c52152c326427784aa09da5f1cbd104d92f8604783b697bf17ac1dd4bdd88662f6e315864e97b3193c326835d08661a625ebc47113c12f562e784aa97a701f41394bd180f60ee25e7c0b1051d2f3654a826a9477153451d4a79824a049c53c4b8d85ea2e325e5c16f04e52f2603d82728a8f151c314864c978f002400a81d2978b240c3964bc380f602e255bc4ed0c1a2ada5e0c4ed156d2efe12e862103420a3a5dec36f08f12eee4018aa8977305c40da4bb7889611e25dac3d7139e17e453d4ba5974a12da5d9c39307692ec62ea84c4975f12742fd4bad81220eec00680e297570c0c46e4ba98b8a16ec10d859c974f01f449f467b82ea19ea5d2c019062102761b7850f0b51025e04b800101392c061148b00971b02045c64ba3824e11b25d0c6390cb92e7e2b28b48973b125c2724b9b8bf20ee25ccc2a7169521d62908874972f10541dd4b95856a0ab415c8100972308745c84a8384c22a0a5c9c26301e20aba13dc61104f52e460b381f091cf09344734b8f84b60a225c6c175151605d42574b8b86fa0d225c4c08f07712e1e1da83b9170b005c1894b8386f2123a0b4c16903492e0614982870512068c4784b7f8c46029c4164b7d8c020c045bc84bc96f7116440c4b798bc217d41dd4b778c1e11343344b75886a193a5b9c5530c992dc639b82c30e092dbe055839b10d1260e1f2898293530fd44d44b6d8ada2dae2af835296d3178c25b4b67888627c25b2c78306321e725b1c5d509912d861228a4a8d5b14642aec621093e0684270434b8aba0d2c3564b5f88061dfa34dc2e714f62512223c69b088d2d7622085510c952d6e13c86be96b3125c28a84b896af249439f4b55893612fa5a9c04706d52ce659c86c696a301f41364b4f8ff21e4a534ca6904d52d3628681ae969717f42b58658968f2d1c5a4c57706a52d1e57d87b4966f15cc59b4b458c12231a5a1c73d0ad61ce25a0c22505d92bbe577872e967f08a4116872e96732ce43604b3d81022cee0ba82729673299c35b4b358fee01ec08d80e904ae0a92352c22d05b10eb659a86a486ab0d5c1aa83ac966f15e43da4b3587520d641d546a58cfa1a942244b33871e1142598c225035d0e3e1c7842307512cbe168866c965b0b4458b4b2b858a0baa594c2c70de92c9e2c2860d0cd127d617e89f4964b0bf428a84b6964703a42258430964318dc2b28660963f16043384a5182e22942350c17104e519ee24984f309590dc61b8867b0d41225e31982d1112d2c7603680b0963718cc44b4b198f3e05cc39a4b178c662aa258ac2f3095d2c4e10d859896230bd42574b0f8b021692586c4970b56151425b8b0b85e60c8a44bc60f112d2aa63068aa89613124c2644b0786da16aa582c2c5160715cc32f4b018a1e06d257fc43b08ed2bf639e8afb8ae20d4a57cc57d0ad20d4a57bc3d507320d4a57ac5f507a12bce11382d895e30ffc48f4aef8cba197c31b86390afa0d4a354c6a908a12bb625e84b906ca0c42575c05304a12ba630c859309bd2b9e301881d148d2b9615e803d04152b8e2ef85f107712b8606f81c101c122562f0889495bf00a402c4add847a28d256dc1e115020d4a56cc5df055d2b5e322843095ab1bcc201878c90372b5440d86e295ab0fac20186e695a72b4437484030f052b4620083fd0dc52b3e1e983d50c3e0c72566c02b070201aa3e6c6010f99282e07a864514152b2e32280fb031d2b26563821106ce0ef2563c36507792b1632280fd055d2b0e12d8ac18c820ab255fc2b70466090c45c485f8bda217a55ec601097d2aee390854d0e4922e602c88ad81da0aaa35ac5e50bf20ef2273c6f502ea1c1a271c4e30bd2139a07ec0fd000d1ace2b183528d570af445c46178c2e2af2348c63915751a3e348868e8d0f) (ReplayFast.packedGroup 6 0x1c7c3c8874d0dd202044ca4d0f950618943264b0f8a0615343218b0f0a8524a6281854d1251343603080309593086c2cd45098006228c2848ac915f21acc3e04ac98a120af40f089e304222b243e08cfd915a2a12564c63b19fd142615e8003114607844f18ac90a120842564ccfd0a1a08945648d0982de06d267ecac902f61aea564c2bd0006228c0f089e30426142657c86d2867b14240ca89e31a1233f415e8003114607846808a831246177c2f88625067a05840d082130a8a2b1c03d864d0f6e26543aa433d84c20af400188a303c2278c6808509093e05b40b78923150617c42ef8195067a2f24564433d857a0aac0768a85067a342e5e48120867b179c2f885df0d2a042c2708ae3077a0cf429749e38006228c15e8047124506560ca89e29a130af400188a303c2340467e82610e4e34244568aba9a1333f439382bd03c20844105854502de342446787289a132b0c6844abb857a2a1433dcabb119e2b04394450999fa078400188a3057a2a0c49182ab0bde177c3208047126e03b428482310e421ca4685867b0e4d342e15e80031146248c02381e1055603b411885091506177c2f7893719fa082c67689e582de318a33dca85183a1c92118c9e5047e08c2284c261057a2a0c2ef85ef0006228c491893719fa011c0f082ab01da142403d808f0356042c685867b053e190431285e71a1a1ee4287828702c22a26544864c9a1b0af454185df0bde000c4518923126e33f40f082ab01da142403d8b3a8fd30844105854502de12b233dca830bce078413087b70f7a05d40d5829f0fd21d54143867b02c22a22284c0470be2177c15e8121158e0ef4564813104260bcc17d8225157e2a140b785091a1a1edc41c87bc9a1b343441c8ae50f75343616e87749a17078415e82ab01da25141764cfd8bfe33f2531ca630e4928ee51d87789a1326843894d078c7634162ff865c98c71c84393872518c61c8a51dca3b0eed340e3e18d030ef128ee51d87749a0709ec3a94c738e4a1ca463987229a0305fc357821299ff09840f082bd055924de0bf857b126d33f600188a3057a18ec67dcaf90cc1143e3a7827b0ee9142628485030a1e1e12284c7b50a121e22572c54d0965067e0b08167033e2b9445c4cf98606024c1dd4cf78b8e1932594c71f0e4e10ec59448a3857a03d43228883114533d61af83b699e717cc6324cf1861a1ad2677c5c306c216f2676c6b3042133ae2a288ce99d31fdc3a143ab8a0a0bd41fb83aa99cf10e44f54ce582ee09ca671c44d078533862b0865e99bf1c4c66ec9250e85336e021821483d7190c0f582ac99b3157c25c4a818c8a03d4157453d8a7a2a0266bc56106a533563dc82d30e9d334e2ab843d0ca5334630c84e309be17bc24f885918320692667c2930511333622c840d0911278e130849f02f6278a655c4f302ea19ec2a28b310b891ace2ba86b283cb07942b185890a852b5e07a8ad696d317d45b44ca58c022de425b4adb8bc22b6a46ac62311a9315e1c98c569763184c5d84c7d830a31f2421c29110852b6e2fa8ca4947713e451d48b9857222e2491c26115b52426484892291ab103c46a4c818c0232025bac29119552a963158b7492eb159c552401f847e007a141c5ed050513c6278897498f3148c63c4c578bfe315a665c61d14552fbe30d8bee92e3188c4b8497d892e25f243ac5fd10e92c9624b8b2493eb15b44fa4b4587c62d1257ecaf915f925ee311897a9937188c64d4bf98a322fe25ffc56b17fd2c862fe8b2096872cdc5a14ae9893a2ba261cc64318712a960bf8aa49717105c5c54cc982ce069a663c22d035d331624984f116212bb62ee85e915d9330e60780b29983017c01a42b383ca0aca65fc063006132f618083ba92cb15a432d43e987d2259265dc36f064532e61af8386972b0ad40948b94958b098c0028001158932de27b8bb197620f1a65ac5e90bba12e263ec523060a31f463a84ba9967066c3108b9c9963096c143401f8302007a657c62300e5210e310819b0a3a32bc42149098a462422657c5f70bd2261a5cec517173932b615d82ea8ff712442ea87fb09790a0e2fc828307b532ae4288197046e32ac00581ce99570154019885094f729ec02c4ca9988e00cc0e94ca784b628aa652c3b50772005c0368006994701cc1444ca1858e197a4e6c2c51399327e27b8c3d8b0a30f264ec3130779326e1cd80ab07b5326615e80f1023d325e2788b0897b330d45ec4c958ba20f0a649c5450b7932463138668991f19043384c8d85921cba645c00d039913b62a7817709d9322612f80b0990f1c0c161873499030c346404c85839e002c0ea4c838302075a49dc25d1275320647d809318ff17d41de4b6396c60f1a63ec027060a0d0a62dc553119d01ce0398c5a98f715342d24c79804e31de0c281d698eb0d841c44c738c4e2aa22d3c5810b4d31c61b2831698df1dc4115873498db1ddc115873a8d1f1a3c34f4c6b86320d12634c2e704462fd258bc2d5162d319e1b6847498cb16443384c638a9a13b624984ed09590fd63138b770b42192a1f2c25f18c601621efc3df07ca1e441f4878e87cb0fd41f2879c87bf1b9437483df0dcd318e054828898c300bc0eb4c5f805a075a62ec08d008a046262dc129016131660478415076d315e20283b898ab1154629c63f0ce5314612e81a10515))) (q (q (ReplayFast.packedGroup 6 0x35be22c86071ade35943ca4d6f872610146b6c6011a4935ae30486070b9a358469c4d678c1217343d1879707261014692826b0c02298a686c6090c0e180c6b3837d1a1a116420584849a1b18242e68d0d1a71359e3d187971ace1eea6b4c97f0e69359e2088b7a9ac717fc6b14d658b1a19d26b1c63508b20e4c2028c57108a33b432e848900da044c04a4d6186361e844f787a29a1b1e3c3d184111a19357e116850d03653436180837d0a3e0d2419f8d0d1a260c7a6aec06d0129343647e8a3f001634326adc58d0a2616ec1b683269ab31fe43d44d578b9a1fe43db4d55880e34926a9c303076d35163658d4f0d8533e63208d44997f0e4c30083010a2a101c18c8345067e33e465f4d51827202f26a7c139080202f26a6c3bd1a970c1c1a94d498c021d1c37f8d4784ba097c003830d01260ef26a2c25b0bf5350e2e38515092e1f84458419f833e09aa4e0c2c9138135063f7875a93ff198441f854513fe1cc269fc5110a1a1e2269ec57106ea16ea69dc0b900f6227a69cc7f90f3d34de532879a9a6b181436a4d338ce619c4232859100b134c62e68d1a94f329e442c4d2f95561dba696c5cd0ff134ae153865c9a532aac3bf4d1982de34624bfc17112fd349e164883e9a4705d468f84e71a461eda692c5cd17c5348e31a8d218592197268fca2314a21c4268ec30d000d346e53287989a33151425c4d178bde060c25c854519ed34562e389c29a270e4c63d4829903e20a2635c4970ade22c23eac5cb08721f52013c02705fe31aa688c1750a9a12b2685c8c907a90dde2bd8d0a8043008417f83770691343e18483b69a17061c18584ba896312c4681c2f3076d25be040896e9a0306040e8800d00120eda67fc517195133f61608d0699db0ed400b83b8970b0ed41dc8871170932a624b8c41121232a266dc9c109552206038888099ab1fdc38a4caf885217ea0f2c49d0c86079263dc4070f9909a62e6826898e705d42e6895098d3017c0184c6387722d9600b881e969b2d0c39f856f0f812c3e2e3890a95930c041db4ac18f3e15e439a4abb88ee0d5c23c4a9b85a20b6a544c2bf0cc1256e311825b12b528ee316890a945b08f452549838102260a4f2c551088a194a4f1c287195e0a124b3c29302960b9a463c44d118d2566021808d024124a609a83be9247188c4b348cd8582197a45cc5d904d522b60c08cda9147156446948578bba196a417c17512251bce0ba81b08cf7188c40c450f82ee234a19ac4390ca506560ca80d284632a9c39240d38a120af40f0850f1586278c19a88ad0cf60d3c2cb80d30de6000c4518d01046220bc0f082bd13c614245418625057a05bc544482f844a19246318a3b05ba04c468547df8f26020437546f3857a278c28481e104221514687467b950a15d4108450f866a0d3c15e81e113c609842878abf158208442ba859701a7078415e89e3157e082c0b0833504220d8419e8003000a31a411188b917ea01ac09080d30131143e28783350a12192415e8003114607844f18d0115060aac32080ed04621c5c389872905a619ec108820b0aea279233dca8518e5143e0f082bd0a1e19ec54182ab0c8203b45428d028cf70cd428482bd0006228c0f089e31a020844105857502de1bca287c2bd0006228c0f089e31a02098433d81750a1e2b043dc467b8a120af44f1800311460784680859f0de50cd615e80031146248a0cfc1750f650656064819f057a000c45181e113c634040ca867b02de05d43ba833519aa1904541467b857a078400188a313c6340428480c9032a19ec379c9a10ea61d3c2a689290c9919ee4f181e10006228c15e8cfd19d906560cf819501920af400188a303c2278c68085090e2e1c4c33d8cff19da1904112882f0e5119ee0ca81e104c219ea19ac7df041503260ca8509057a000c45181e113c6340413088ad01922aec15e81e1115a032454282250006228c4f18d0104c2127c0d0816d02de0cd45a687b4866b0af40f088ad01922a14130849f034205b419e80031146278c680816f1586142419a87970f86189c5538c0504e612bc1d2864e866b142415e8003114607844f18261093e06840b686210192081437988ad150a08945618b0f06a62b242ae84e9065e0cd41b546f3857a078445680c9150a000c45189e31a022b0c0ca852f0aba29b456440c984c20684310819f032a0324379831b177e0a1c053829e8de703240f089e3057a000c451849f034206546768d010c4214bc27240c9857a000c45181e104c2127c0d0819513c633b410886211586067c064831909d223342f888d515350326379826103c20af44568621034200145df8287019202c2379c2bd000609844f1833d000a048404c83df8c4206845df80c5050d067e19e89e300060af4002819f07be29dc04c812087bf1bcc0f089e3057a0cf42848abf0416067c0b782d707bd1bce4f1819f057a01ec09043f58e36141c3c943df9496215a0cfc2bd0006228c0f08abf032a278c6768d01067a08442a2819f04c2256456085090262054c0a58bf508d2088c54182ab0b0217c42f3862507ea01cc14783de87eb0f041fa87910dd22d9404083d107ba02e21fac2110a8a2a8c36343df87be344437983f515461e4a379caa30e350fd651686ef0de61b9c372850308720fd463d4a2d945a1e6c5bb878e945b02045164d118f52) (ReplayFast.packedGroup 6 0x145c47d881f0bf620043e284e10a7e02ac68b8007188205b425e821f1a9619140f941698c0a17343018b7b02d21ca430386090c161c8c38e871304de116462a88a7142a19d41a985950ffe263413680810e3509be30281690e522dec30587130c121c74303872304de1d8438d85cb0e422c3c392858d1516285433a86410c7e119438a835311ae267c1b2835f0b811d860b4871f0ec209ba2e5c16916f6181439486070e46182438e860b0e262964392871f04de309437a80b50c0232fc2e54a598b1a144c5458a150cea18fc232835311ae33ba2e5c1690e321c7c20080b50b9a0dbc28583b184da01ec58589c684df05a438f84010c0a1ca45bd860b0e26182438e86070e46172c2e686030e4e18d450a867308be0d4c1d88c630e36020452c826f1652347c2be865e98c718d42ff888d0cba1bd454ec2bb1417268c36043b182d21814394860b0e26181c3918727142a182438e86030c6a19cc22f83531aea34320b4c0b516f605a41d88a0b153a318c45386411671318e304879f18e61e3a54ec60318aa2c5422c88a70cea18f454e8352962b18243644a9d8be21164202898d153a16543ff4a158c7a35ba505c3b102d218143dc8a0b0c0a0ec43dc8c730f35282e30286090f4e101428381750b9a09bc2e4807b16290ec60b48a0b142a0ec431f863d0c82177c05a8b3916af10146a58bb2942b182450583b10c7e18f42f885df0b9a2854561caab0f1d28566a5899c87632dec0b48a0b155618243038603114e315433986710f4228543c7845d0b2a0c1c3008ac308fe27cc03d807d077a0ec43814ac38ffe0dea54ec3d1090a0dcc18e43b1872e0ec402c803f0242046415c810486f7123c1bd8058941705a43028a9d1416181430487a7080a177c2f88d24954f01ec4f94a9d82d218142e68d371353181430487a712be125c4bc86030c0226a24c6c4051319285630486070c06291c3d0885918aa2852531c5fd1ae5282e555879a93530e4c20285fb18c62eca0b4caab02d11d8604085cb1351139e0b88b0082d302d469a81690c822ce469a81690c8218d430385cd14160ffc5318a9d09ce30943b044e789ce09aa54ecd3502d218d450586410ed2268c38643ff87fe1ef2531cd3502d2282c320863514c62a9c382876193461d82531c7af18561c32505c6071416298c69687b294c7282c69a81690b9a2b0c6ac85f10bbe2dec2008a631a5a2a745a786410b8e1d8c3da8785133e24942c6864d05e61ce42a28329048a0db42e04b4f8a22141c3c24a6396ae2d3c5314b578c12173469c4b4f8c1214346888d550f3d2b0e5058d3502d218d46ab4a0b9a6a05a431f863d0c82181c6a58a0b133e1d92505cd3502d218f431f8d4b0c8218d42f885df0bde282c553899f0ec12a9e6a184010c7a18fc6a586410bbe17bc54e8aa7133e1d9c3ad8b6d1ab52a9e2758d3f096e15b41a94a9d8802247c3624a0b9a961da41a983bd0126022c003893716ad05a669a85cd02d21e445058b510e01282e2e68b4f16f6181c3ca860b0e922a2c3cb84010c121e3c05a8a0b123e1dfa505c4970a2a246418c8ab103422ba459c82b91726282c561800706a60ddc4f44a4f8632145424b83990736001c1a98305164a0d8425e800b06850ffe3d58c250e11067e48587a882d305a430385cd033e05a469a860b07fe1afc2e68a8b149d298e2e68cd1149f298c135493f8c12291c54587a287ff24fc0b4850d1a221b320b4c93f1a6a182c30486070c0618040b483ff0f561e743a68705092e0e4c03e8cf915390ffe3058607184a1c2437c849715162a9c38541698c02182c3048607016a180c0b487ab0f3a1d3424b8393197e34ec2fd41698c0224fc69a860b0c12181c5bd80b50c06348c0b487510f421eec42c86730b16117c689878707fe01ec6a589c687ff173413783ff02e204c4527873a82d3180430586090c0e02d430184971a8635841c981690bf61d4c69dc25f04ba3512691c4010c0218243038d230f420e4c48f8d550f0d348e49f8107092e2a9e6a184010c02182c3048603154e0e4c48f8d490bf52a9e48f8780927f34d46a3893f1aad2a2e2c6885893371734135493f96f617342ff888d127e1c144cd87a8927f2dec2ff888d15162a9c03e8269127e1e12553cd2d0e0d2a2e5bd85ff111a181c54587b31ada1c22545cb7b0bfe22346bb840719a22a9c5bd85ff111a35dc1c984011a7604d46918a8b0e0d35de30487030f3e35b603e82689a8f34d45bd85cd1a8e35b45a8870c9aeb18046b9c57710d935b63008d6c9adf164c42c4d6d8b9a21b42bc826d101601f437b4d6b86022ffc68987a29acf23fc1a94d478c02182c30486070c0622343aa87bd0f4a125c1c98d470bf53516003830d0126271a688c5c91a2134be67680069a07126c2fd416998ca125c2c685130bf6138442c816899a30c642c6851919a12dee5bd8d031a1b2aac38d4d039a8a34d43048b7b0e3a116430387231a0635943924d0396f6351469a86090e3a101405a8d630e4e0e4c2e3890b1ada1c825bdc6090c0e351469a86031a060f741fd84031a1a1ddc3b8876f16f61db2681cd451a6a343469786090ee2116430387770c06101440c83190eda1444497807b1a060c92686caab1a8a34d405a85cd1abe34346b38d6b1ade2d3c22c86030726101440c831d0b1a35c65f785df1a49)) (q (ReplayFast.packedGroup 6 0x145c48440758a66161a013c60302d204e401386070c16123403a89c90ea2116414886730be61eaa03ac027027212343058169016a1734301870508b201d4266860b0c0605a4013848d027202d4382845900ea173439d89c08e0b180c3d48a46891b1824013813902d2181405a85c70c0625e44af87a70336210c3d987b915561e6c20283930e0a1f1448587c30a362fdc5ba87ff091a2e0c2298352891b210c28d8b750ffe0a440cd8acf015a213c3eb8c850066018c24647b38522066c4bd88430a2e33fc6208b75188e179453d47ab999629ec3ff824905dd1ea60cd829100ea0a14143845d19111cee2028153156901d60cd829114ea19ca013c5cd004e181c39d80270272257c4e484590c06101440c831d00ea0df42424075804e04e44af89c90c0e02d46b187bd00ea1ecc58787ba80eb009c303813912be272422c85cd0c0601d439dca650f2901d62028393103231ec18e40278b9a009c03a860b099b29943a4426f8c6a19ba03ac02712f202d414d813902d2171c301860b148e11646b1840515ce1d5440c831904de01d43a7890b0ea60ffe2c684cc80eb145c24b86011952001403a426f948e1164301840510320e4c26d8d7080eb0e4c30088fb000e01d40368ae30bf5009e3d4826f004e05a40cd81390b9a180c3d58459111a1cec2c68d1b07fe17345008a650f2d28060b4851711961734694850b04d633dc0b78545134a12ea39dc60302d204e43d585cd104e133469883ff8e760ffa465c3fb16bd1cee2e385cd04da242c0408796899b146c46543ff816a1f7c13640278e7618042f185df0bc209bc3d48169033604e42e68603144e11642028027108a206405580ad14b216344e38a9707fe2c3c26643ff8b1a04e40b485cd04da01f43838cf707fe280439c4a97827205a42e687b704da01f4386826b07fe05dc39f44cd986609b439e807d099a1c2a52cc7a904de1cec2ef8169033617843008a2717de04e2513c60902d2171c30187a50f3e23442c689a992161e8a468c4e911a2138239dc26f0f5205a40cd89a90e750f361c983cd049926a609c85cd04da0e4c2028bd08e7718242e387a50e761e7c4d4831b12161e8c28d858d09c526a6304873b0f3e26a42c68b0f0f4526a628e86090e761e7c30184e10bde2c3c5f687a291972a5c5f743cd8c7e2d5a137c7a90c0a17343e28d370c0a18243d38169033604e405a8603080a0e4c465878d15aa0f3428b84971352180413784e10a7e2b3c2298b56879b17343dc850504d60f3467b48cb880a147418c8a5911951ea63d48704911b102c28e831915ea13923d5c60915851ea630481390c6a1734301886b114e19c462a87a30b02164c1a98a630f3e13fc3d48c0d14ca1e3a3d4c5450afa31bc2d247378b26127427447058c0a173469b86050c121e9c09c8aa718ad133622c840510320e4c013819b159e02ac056867907ff165426680590fb208fc2438d0100c6001c0bd81d0876318d453c41398b9a29943638d3502d2171c2e681390f52181c305875105220ec43d987370f7a0ffc48587bb04960ba416187048e6f181c2e686350bfe1cda1d8c7a90c0e05a409c860b0ea20a444e48d35016a22341ff8d1307621eec12582ef0a422dd45fa43b18f52181c3d584011392344c3c38601016a1734513836f0761223630085cd0c6a1cde44687369393181c30487a08f53182c3d4813913921afa4f9c5c70b9a09ac68c864c939305a42e6860303360a441428287015a213c136826b00f605bc0e686b5001a207a4e0cb510df11ebe0cd8c85103d1eb622f86728f5304e469a8169016a180c523819b05220a1c14285f304be02c40968672827304e4361419f9a96267a09cc6070d9e182c35f8d35027216340b4851b0f5e180c0cd84e109c617842fb819e879b12a4192419f8726180c1e641398c161afc09c87af1a6a05a405a85c70c06009c56987a90c0235440cf87ac8f5302d430181691a6a1ebc0138ad303360e4c09c85c71aa21eb448587a9173a09342f983cd9a4a0f34147402783360e4c2038b6f063214741e884e515d2117c24f8007004e0d4a3d7c1390c1234d40b485c70c06291c0cd873b0f3e242c3d189f30a36163403d84e309c20c6c2f085f50f070ee419683bc8e77180c6a1831b173904e609c86c2849b145c24b88fb165104e63038d350c0a173409c824d0f7a17fc5cc886d0f6615cc382473796a21c22382c8070e75093669a860b049a21ac3aa424d82d234d4382851b0b1a180c0cd8bf709c217bc699866f049a117c67783528e0b182443587a48273181c09c87051a9e1eaa382c3930c1634d40b480b50b9217343018d4f0e9a1ebc3d6819b0c6a17fc56d87830a1609b403d807d0e0a09ac4e482f316f61ea40bb84ab13821cda5bdc517092e3204594c81f0bf52b6e1c98407063214744348a5989ca127c56d49c7938e1ed42828788938f142c27f8784827318243038d3502d202d42e485cd0c06291c3ce87a10f4a1e8c0cd81390c6a17fc52c831b0f022e74285879f04da0b7403d807d18de271c38182c905e6336a52cc5ff0272182430387a102d2172428e89f300f601f43818a590f3e13fc43e8735059219842a2857d0ad212ac1a982f311fd296624b8301116223fc5cf47619a9612f22e5c2c1055d09be30286090f4e0e4c301895f092e18044bc81690336) (ReplayFast.packedGroup 6 0x1a04ec5e50bee066c09c881e80d300fc35d402195a62c54053803f1a6a05a443587170e4a1c7c010872109fe01a438c83fd06de0c8c17982f50e3610244eb4069814e2efc0b4803f1a6a180c43b840f11aa309c5b78a5b0bf21c6c003844b08ca0a3c1f980250346016404e882b0de9008601f8d3510d6029c0b487250c6a173430184970bfa20dc38d83f300421c64285836f04da09ac191816f05e60e9425f84750a8a112c52f4021881e008200fc609007e1c740cd82951a6a17243018169050e24ec04f80a30bee179400388090272007c3cf873509fe153c3f3403f86f601a469a803f0c16009c52386dd081a056455a437b80d234d401f8609004e180c62a873705260dec053887f114d0dee0348d35004e182401f860318aa1cdc149815905d628542e6835306f61e3c3ed880b190d0dee0ac84130f623064339845d06f51cde50a86e706a6116445386750c8216543ff898d167100fe01f860b0b9a293c39b874d0eaa24243a4891f148e10244cd4737949e00fc0348d350b8e180c1498737014e333c5df8ac30bee17942f985f904be248454588d51a7e20a43cc87970f3a242c3c948298b8e17341368083101606cc11282e716e22abc39f82c30e191e762e385cd0f32001c3cb826d16e601ec39980dd030e1934006898e8e6f34d40348a4f0526182430187370be6190431e863f199e2e041438353013e24c40aa81a1000e20a43c783090f3920a630485cd0fb63174381479d8c1234d4320899f0ebd1cde304803f0f4a1e742e38737155e1e3a39bc609007e1e942e385cd00d234d449f890b0f3e125c3ce8a4f0c06350c18d826d00f62dcc39a826b0c9e05bc21f87370e06321c414814b12ce046c07789449243029c2048920906f102441b4a4f807e06ac01385cd0de22964534819f804e1ba42e38a4f004e34d432086df0c7e18f40cf4a59804e34d430586dd007e1bc437485c715161bbc48586eb0fca293e55786e48fcb125c013860b0dba182437385cd0c060e4c30085fb04be0974136800700f60c341de47c5802e12f201fc60b0b9a1f1401f87e5123e34d431a80690356182c2e6826b186e2466162883e8fcb34d403486351832173430180a70526270452c87e4807f01a401385cd007e0b1440586da84d30a4c1d8403f8f8a34d403486351832182c01386030dba285433987ad08ca0d4c32e85ff0bfa1bac02c826900f6311436b8bf5007e04823e2cd3500d218d430480270b9a291c373829314f20b14405873480d3009c0348b150f8a103435b47c58f8a1b0a422c9090e911f1636580690f8a2b4c58a840912321b1a3e2ca750bfa125c2518d350c6a192458a806907ba173430188450812103c3e2826d04d6202c0b78a4f169a25f43cb873d0106349c3854a4f8b9a09ac0b786cb0bfa1b141b78a4f161612fa422c5fd1a6a18d401385cd0dd209ac405816f0db615e44be86ef107e08b416489850dad01a63058ad300d2211435f4a8f88620d4a422c6031a6a2c5422c80a7108a0f4c2fc85f1151d20a66a583530af62af239bc601092e1cdc2b381a1157a0c34414800693af18d41c985ff077602440448007103e275a04ec08d013901a60348a758b9a27fe13581750d99247e3fc874e80d3171c03489ff0ee6247c557877a923f01a458a89ff0ee634d4569860b0e8a00843b6891f0b9a09b404186fd1016323248fc91f17e61de248fc3f3123d293e2a28579167e16aa4ffc0690d9627fc48cc9090da50086053831911aa2dbc28a891914b62ba41cc81a303421194003805900420d4a4ffc5fd1a6a18d432484a30b9a357c136808304d6202c0b78b4d12fa1c2c693873c8f8b1f1469f4791811a007404ec14901bd01a6569860b0c1201a43b88745106e1dba034cad31a6a182c2e385cd0c0602744cd87490f22029c034879913fe178c46a83d50efe119428883fd149e1e5c2c6851304d6202c326816f0e6615145308a8505e625e42df49ff8c161d2424b8d3513fe1dfc52789f30a261e5a034c7910c6a17f44ff877f149e01a43cb4a4f87fa247a4ffc31911aa145448c8ae90342293a4cdc60107263492034c58d0ad601a241bc39311ba029c53a8bbf106d237630088dc813b34d430486070f1e02746b08d6b1a861e9204ec6030c1234d43ce860115a608b44cd87a51a861e0469285f1163e02724cdc50d045a18243ce86011a6a18d456a898513361c0c0b88735059227fa56ac60906022f844c2870295a7009c35b4ac3852627040d18284848f091c3554aab87ee09b432783a50649237618688dc954f066c1464a978a2a0c6417e83448f5b18fc3d64a758c020ee252cc2ef0ce6018445d4a27849e1712500c19b051a07524e4c30d030e2af24e0c155028601624bcc36d065121c60538b8e90c3146c5f34069892e144c5ff8ab10b7616f44388069070908fe047823f19ea0e1211fc029029208fc1e78ae0847f08fc43081d090f317f40c18878814b038407380a515bd257e0a480589213171c557487f8be60a223ebc8e70fad20260cd888500b217dc3eac59511a1091e123814910111f1631a858d0a2615ac69985bb0f7b01a42de47bb811a001a3d9c1a109c91eae0c9887e8f53061401d801a8ea30fc43ea473b803a039a266c02b09991c160158058899b0524073448d8e9e1d54587875282d30a540cd82848273)))) (q (q (q (ReplayFast.packedGroup 6 0xb04435c28f02ce0ab23f6c0d50072103c204886b0fda1fce44687f305a200ec3ae488d80761c023f6c31d04d2188c31d828f034e015c10e82b511921fb408048798fe61ae2435c0d50072103c18e826910d6036406a8737024207e443bc043000d21ae311863b058220a614782ad043a069a3ffc44d16891f9e21d8a1e8efb1dc42268773992a1ffa01cc8290ee61df401c8295033e1dc43f387590c661ffa3f3c7e7007121660cd88458c4232c2414c8290d95042612b863305a22a6c3fb8109054920a601c88290da920de2ff82c91a5520a60cf87e7104f1b24404c8970d811ffe226819b0c4219a42c082870bee23423f3c62103360a5465847e5852a066c310802f0a3a21bc0b7826b04a60a1a3ebc0dd0046001a01cc6c300721b2a3e4c6c7182e231c38147b18d8e2a1c46387a4807300e420a87b10d8d1ece463871c8f630f743d6c40f008b280c36440398072011436a879d8d721d4662186d28e53305c345ca870e19011602280390d160afc35d86bd044e0b7409b86b8808b00e4022868b80761b54363840903b7076c0fec13715361b020edc703112e1bea022c0390c7600ec68286c68077305c35c40398076011434580390daa0af42618729081207f4393871d0e22189c4f888cf17ca1134219843d03b507f615e84c30d7a089c40582dd0ba61b4c4f881fd119d1ca638d87990e66189c4f888cf0f7e07f65f28553086610f40fe468b8daa1b1c204833d867a27c42e4c6c107ff0b445eb8a9a867b1e9444b87688073011401d84c300721ca438d87270812189c4f888cf0e3a0a8c5bb8433087a1134388853303b7154c24640398542041c05a86c7011e0a8c35e822702e20b741398131024200e40ed868b061319fc04242a3811e0ffc19e89df11821aac2f886430c8a0ef4003830906a507f6238848c808b00ec02282c905820a8c0fe872885470a8c36384090b921d3639a88970e5907f638d87150812033644b871c808b033401d86c7011e01140fe8d048b93249436041fd8c4217cc31c84750b9224c408d404581b2341404781210c6e18e402289911a960d9c18940cd8076096c3a680cd03b318ec113817105ba09cc098807b055a07640fe803902411d36683871a819b03343a680a71a0e10623a6c25b0b91033612d863b116a035406683cd1a0e01644ef8732807700ec39b86e90da91cde16482c103f21ca4151c741124a1daa0fcc03f0e2a1c4412b863305a21fbc15181f905b100fe36082d115e61af201dc6d50dd200fc01d85fd0e3e1aea01dc3a10832029c39b80a7177e029c2ef8b93000e177c2f2803a807f0e8420c80a7007e1cde06a8087011a001c2e6c62118a100fe37483a10832029c5df85cd01b20e8420c80a70c421cdc12f839b007e01e4079894906a51cde2e680d90cba0114003471f969e27fc2eb82570eb61d8c0ba8b108dd7125c2fd8399173e196a022c6390c6e0d4c022812087470bd41d1896a879f14440d8403b80760f3a2e6c5cd0dd32a1c3694603803a001a2e6c3a10832029c2e485f30cb9172631082888b8f18ec32d4587852a066c310851b09ca17dc1434501950e1c6a246c5870cd111d6065828887ff096c04f88ae8077052401d43cf879a22da01dc03b02410f3631081a3051d09be319825705a20a92134c39b015601e44648c9a80c3097c1cd80ab1a1601e201fc637175d009e24f87b28043273c1e9812b024e045a00fc01f0c0e1b3a00fc60b1a6a008400f8a47007e009c3a9403f88b23592013c60b003e180c69a8a47004e1b7401084590b3e00fc246826f0b2a0182034c5ff170900fe305801f1a6a291c01386dd007e1c4c01084970a2e27f4030c8151999007e0108d350c0601a40cd801f08b201840538295081a301a030c6031a6a0084034801f03360ffc01386ef004e01843758269161e1bc2134c021003e34d431a88a680c3009c30180690336008400f8d3508b22234371850b0b8e173403086f104d22aac37242698336209c2c986010799018622c86350ce50086305806100420f3c3a7423f81e201e2010c60b00c200843a686031a6a291c01386dd007e1c4c13487470eaa171c2e685050ea2242c61987490ea61cac20483930b1a146c1208d2504d6345432685e10bbe05bc37c854513b2138411f85be879f182c03080210e9a00fc3898755092e145c30589f30c022112030c069003e01840cfc0a702d10186034819b003e008469a80270b8e180c37880610dd6242c377858d0a36138c27085ef0bee19e41e7828e80c3008401386f10dd2067c3f289090dc9007e01386090dce00fc38e82951a6a180c00f81690f46028c40480290fad008630580210c0634d452380270dba00fc389863500c21d1460c837b921e22ec33940618042182c3a6860b0c0634d452380270dba00fc38982690e8e0ff42e6886b00c21d4c3a787c906de0dec3a482f506450dee20483930bfe2f8a134c40f063200bc28e89ab15d20d1c1af835308be23ca030c86b0ea6125c28b85fd10f21cac11580610e8e0ff4285836f1619018628b840f063200bc54b8ae90f5a0d4a010cd350c6a00fc304860315a600845458859052609a460c8581058a27041778225154e0944030871d0e3e1c940538ccf177e0a1407280dd0bee179412f8007099e103c00b80150e3212f41b785010e4104e60538409175a) (ReplayFast.packedGroup 6 0x2e463800b0d91016e09881490f7e2a6c39a875f0c761aaa005c0a70c46130c06b8a87182e11c40b5800b0e1a1bd412d80570c760a3c0d384c910d6175c15f880b0ded002e0058331014e188c01c8061150e305c238816b0e1a1bd41ec870b0672037c098815f0f7e019402d86f7057e263219cc4c3014e188c01c89cf10ca0c72198c4c3014e188c01c89cf063a018443280df02be015403383490032207c198416b982e13f437a400b814e188c26180390016015c0b5831d0672037c093812307aa17e42f8828f19920ad4238c3a10fe505ae0538623074200e44b8897307a617e4464828f19920ad43f9400b8016188c01c8061014e130c4e7831d065e0ce406f813102be019402d801b000e13ac1d08a87182e1c3437a83d90fe61c2c3df851f0dee1c1c0f082bf09261fa2005c6230072018405384c308e2015c005831d0672037c09383d50bf205aa005c62300c2029c1e988f3024e002c06f44718c4600e403080a70986273c18e833901be04c40af8a9b00aa0cc412d84708663188c0b5c8ef0c46130c00181a7051d035e294803909861ea439e8025103e263c06b87ad0986188c0538a871322015c01c87a90056009414781a702d619b419884f3133626ac36649b789de13224cdc4bb097a1abc23089b689e7266c4eb8d1f09e5275e2fe84bc93371cfc45bc727124a1da2336c4c30f52029c311897112e60f4c2f18399119219b42798d1f116e1c9c0ba87b6916f0b2445b499180ae096c14781a70a1207e439f8727035b089c0b881ac931f00e426187a90e7a188c03088648e7b1eb401c84c30f52188c03080a701be04f40a480590e7a188c02c8131150e2a6c4c7828f043208744c887150ed213f43df83d909921cb4249804305922cdc10a4991826226444cd8043057a082a4cdc99b0e4226ae2778b08933713f43df8b090e71264618284bb0692006c1b08115021a30e4157498f9536096c374871509fa1efc1ec872d0ece010c1648a85131b15cc10a47ad8072130c3d4862300c2029c3d68025103e23ba479c0a70c4625c42fc88ef800e05841474865804a029c311873d0e091eb626187a90c46018405380df026204f40a480591536188c543873d0c460064008834906da11e422583d50bea178c2f883990f5a062c3558769020a0b2408f47ad896e0d845b58c7489e71fbc3d6871509e61d8a336c4bd09720bf4357804d023114a601c84c30f52188c0538529067225c44b989cf07a617e402b844b11920a3c66482b509d60f6426485cf092619b416887670a3e1d8a3d6c7ef03621c52294c03909861ea43118061014e037c09e814900b214a439ec81f000e0674147452980b204c42758b090c46273c19785290036010c39e87210f7e1ce239ec4eb0a3e0f6439e4529898600443d6818b0a522a1c0fb8a850b3e1edc5a182c9153608440ef87628f5b05bc275851f030e1eb439ec7250f7e1cf23d6c585098a175c13547a9814e188c18e8971139e17e402b8053027a037c1478c4b006900e601c86d48e8313b43a0403980721b2a1d4c3050f5231f44738c78807300e436142698046023443280dd027a016201cc8f3007100ee01d844d0d9100ee01d866d05a20f243af403b8ba218cc1e2875e80730ea401c84150d8d00e61d4803b0f5a00e422688ef0d9100e63d6844d089600e418e803b0d920a5431183db10b617e44d882688f5b0ea401d87ad11de0f744a4495f89f62faa4a4c3c90d9123be2048701026e2a6c4ad875c8f5b00e418e83a900760a543d68419011e2194477825f106a03ac42a48ef852a023c43288ef12920372477c2950046230e429800690cb00a40a480dc8f5b0a54311840910b626c4134825b0fae1d7234bc13d12bd0ea61ee87ad075111d63ff87a087530e8420c80a70c4600e401d83dd10ca11d403d898d04b60ea41688471982e1bea1d4c31d0d2e0ea413682db08e2230a34bc38b0ba21a5c1ed4475807200ec43283a10832029c311831d052a0f744c685f904be097412d83db089611d421d80070df6008c16888ee931b00ec14a83a112461062477c8ef01b925ae60b870890cb0e8420c80a7052a25ac043808d171a188c432828a92d70e8420c80a7063a09a412f825d000e0a5401180dd12cf05244a4c13d10ab215402c47d78c662cba23ac47702621f5a134c0a70c460a54145847504d2064c3eb493f8c762a22498c25b055a0a1c490c21d199120a631d825b105100ee01d86ca915f1c04621879880771b5401d88ae923f2234364403b88121b1c36a86e900761b0a484c43b1479045e09e811680771b2c36a803b11e7029c457403b80761b2a414c1f9105100ee01d86d4917721ac414403b807622be36483dd111b11341e44877808a1b1a3f6c703182e1e3a29bc63b0a6d033606687148e6f0b4436041f9858218ec0ff886a81b30b0406c41d981e2290c02c40d983b21cca01dc409007617942f9825b03f234843f9403b8076188c144403b8072103c18e84090c46035406c803b0bf2097c12e825b07b607e43f988c9059221dc08b403b8d7610243f687370fe618ec44682bf0d7204dc3df803b0e652236311886a8e6f1fb406c80d50072103c18e8623111a1cdc0fc88bb0bc622ba45dc62311760a3c0b588b6917717c445748b78bf60e6467d48af87b6232408d48a78af22d52446c6230c76)) (q (ReplayFast.packedGroup 6 0x303c3cf8117135100ee01c803b0bba17ac5c480d300b61ec201dc0d300b6002c14a80390f6203240518339005200ea19cc0c90146023c14a80e7029200ee02c8ca700750326047829501c6008c1ff405b80160a5401c8623014e016c06481f910b60c7401784cd0e5222ba069c00b052a034c19c819f833e1dc41f3877c8673002c14a80390eee0ce418f8771089a0f9c4af876d08ea1bf429485dd0bd624243b78bab0b9200bc14a883d118514a614a844d07ce257c3b687e70ede14a42e4c09f01460f1408b85d10a6f2c9c3bc4529805e0a54279c85b01c6133641e8c1488eb11341f38474895f0a5422683e712be1db4017896701c911d65a283c50ede0e2c19ec5ff17110ce63bb82950072188c064831d0c4600e419c89ab0ee9034e19e80d287bf145c620886e867b002c06cc19f0d920f9c226800b052a067c3b940d381b217f42ff833d01a60ea63c98c170e0d0cf606c85ff0bba002c01c81f90f9e247a0fcc29500b6021c0fc4117805e045a06cc3d901b1045e29288e711b60cf206cc11701b10d1601782a38602148c1a241178c461b2206cc0d9022e1b3c15184ef0d9211345f5433d910e001a08bc00b052a0ea40538117005e036442d833d01a726ac06943a98016045c01780d9052a00e40ed81f90752023c26683b90bf222121d4c31f0d92113444b83a9168a1d721d4c295005e076c251825b194e18ec16088b500b213340468849004214945a287970f2a0e7e276873281b3002c01c80d9022e0e7c18f86cd005e0a5429187ab068a0c14003881f013e0a221cfc02f052a00e4053885b06721c1c19e8c170f250cf60538393107a04e219cc295005e029c0728289050a17e440f819707aa241c63c411780160a5401c831d01921b2422687d312910366005803901b2045c36641f9852a029c02d885b0f75045e14a802f03b6148c3d58007022e023418f8c0f0751076e04f808701c5045e4d8805a81b300e40058295063a032429b8826819b0e2c1e140c9814e2ed2010c195000d002e365800b0d850076216839e8017007400587510dd21ae404786c68017002c19c801c8017008400e800b0072033404783d901921c0a066c021003a002c06687cf0f91034e4b58794819b033412d83df1361033623a87948043007400580390782188c010808f012202241c9881f000e033443c82d107be1d92066c735093e03243844021814e007400580210fe602340438007007f2efc3674021801600841e0803901921ae2010c25b014e07e400ec6bb003a07f400e86b900420cf400e8021007200fc0d6874c807f1f3c43b4021803a00e401086e9007e1b1a030c3fd0d8900fe1c9803f077218042e487ac807f27c4369402180722284363801d0fe600e400580210be617e44b886cf06321c7c693803e804300743f9862300720184053800b035a1b3c35e82c901a6036418c80210086033206cc71f0bfa1baa069c5f10c720f544648469027a046a00ec00b003a00e43a883d90193305c36786c70d92188412d80a7051e20b41c984d70e6900761ec86b9001600e400e86c904b600e431180a700c21b3c1e681ad01a62a1c06483b7105a0e4c17983190772180446087391a3e2d3c06bcc05095d032639980c9057a277c0038059008604f409040d384b60f3439f80c9057a001c021879100b203b408b401d8d920b0412d863b116a188c053806101ae0f3402c814901be0074066cbbf000d002e00586ca80b7188c0538bb51246038c06c831c80171b0c069805b0016076c03d809108e213cc06645098fee1d7a238c623014e0ffe40f828883b7034c02d800b0072076c19e889d0bca248a0edc0d300b60e8401c85ff113a076a1ecc3e711190cbe180851f067d05ae48f83e70ea21c0a069c00b04b6248c151800b04b6248c48f405b81a60cbc02d40d380b605ac38d84fd09860314069870082d7002c0b587cf008905ae311887080b7002c02d816b04b6248c3e787b080b7002c02d816b8d8e130c01c83f308e205ac46386c882d7029c3d4892301c60366012881e80b7016c062cc170d8d016e01c800b04b618ec324805b0e361c0416080d9116a2924284805902920314073405b8072002c12d892307e61ecc1f9825b124618ec32484fd118e1fb402d80e101ce027c6b486ab0a12180a005c6c302d6002c197c07b0a523352005c16b00161e7435d80390d8e0cf405384fd0986188c416889d063a18041ec87ad13e20ffc1db87630ece0cbc1958caa8f5b1da44c987b683b7033427e86c703b625fc3a6479d82d6002c01c879d0e3617fc44e80cc8f3b05ac005803909fa25fc36385ff0e9a22740ed474d8bfe22843a68ae31a4105ae0b586ba8e7b10fc4f547358c7617fc2fd466d8c0232f2294c07b09e713f40ecc26d0bae1322069c08f1362034c4bf873282d705ac05384f282d707643ce84fd12fe05ac279c91f05470f9c364416b8986188c0b586bc83b3002c0ec86c7057a0a8a0ecc4fd12fe1af206bc62301ad03160ec86028017002c062833980f62a7a062c00b018a096c19c8a87182e1c9c0fc86f486730fcc00580c500f6130c60b88c706721c0c345862302d61a8437b4339950e096c00580c509860ce40fcc1f913610ce603d89b101a61a8439f400b80161b0a198c7ff0ee1002e1f9800a82d718ec15f815f84b622ea06bc2c11051) (ReplayFast.packedGroup 6 0xb6c117868502751cfe57987230e1a1cfc0a682bd032a26c43f4800700860482391c5070fce27c238fcb670da5091e36382d30d7e0b4436086cd04b61c4412386b70e3e1e1c3ec87c90e46222c37a850704d62a542a288cd0d711f6608b86d08f0f096c08b80830da21f2413987239a3e0afc581471f8e3e1e1c12d81170e461f640bb88148fb309ac60087d9152920564648ce10cbe15cc57e8a810ded12b60ba8c0501ae12b43ecc2f50a8a233437f47238f0e045c4e783f705ea035c392895b12361e8a38fc083118a1b12123c2470e23181433282d700161c7c37242478d9a20543ec86c705a61814318824701a61d54433872b16ce1be40a68195057a2194321864512e5091e302863111e61b4c16886c10cca096c3e48b67135e13bc28387230e221bd40f2814d057a2a04123868d06a617c402388d5023a03b423649af96ce096c3e489f113fa1af453687e70dea05340ca8a8112e70d4c023897302420bfc4d747e782ea1f9c06b49fd8d7a0af435c48f390ce1b4a424c25b0f911f6630286e50c621bc416986dd05a21b7c43386db16ce1b5c4798195057a011c4b982ff000e03c43ec48158d9a0b4c35f86c705a21adc40a86c081af05d406b48158da6181408b846f0c4e30d44f88815086a1a8c35389fd109212324fec60516121e1e12d84ef0a0e14143c38c0b0e3127ce299834a93bf10d44eec441069527661da82fb85f60d4a4ebc397000d273e3bf81170f1101d646789f106ba108c03a49c7919e27c45f289a986ba111a4d3c55b0a961a7a4cdc56d096d264632285fa931f19146a5498d8a66261e24a84c487870ee4676808b000d0e462118391078525ce1bc857516a525c624c8cd88c070c04291885d0c062df24b7c52511ce221a4b5c145182525a60ce828492cf02446a94959861a02441db4949892e144c4be84b7004e24de00c80068f93105c14a802f12b61e743e4491f8a3e00941828b8a9157028c455491b803e280a48ac5f10c8619146a583b4920f05ac08c473b81221cea479c25b057a29ac540835291df022c049800691b713ec27787848f9718840cd828e822f20a408b46ed810202ea00ec0770039045e30281168b931c141a04117822e1fd42e486be8d4b0b2435e45c98b3e045c37685c905b604c43e386310d7a1ae416486c10c662cd22e4c59f0c62045c3e386b70d4a0a5416b82d90f96172442cc8590d9d172608b85c891930b0415f86f68d4b045c35246ed8dda231e0418a9e8c2b254c38a419f8c2a067a1d1c3f1074522d631088b491871414550424d8c020932460c61d110900e60bf803890e3188c438486f8c0221ba45dc3610cbd0eb631383ac90cb0af4432437b8c360dea45ac2911401172630685c8849b18841264139872604e2457c613196d1fa615e87e8914f188455348a185921ca21f0c61307c1227620a8baa9137184c64b41f9857a07e244bc40716fd0ebe30083ae90e30a4c43848798a2631aa437c49b126d1e4631187908e1311bc38443cd84b60f32435c61d171d009e310802682d70d9c0b547cb8a1613d4275863b044a21ac15f883f052a13ac3e589dd138d21ae112829518da277439846ed90760a84376486597262a0c3d0c959000d1bb637686b68e9b17f43a645cb8b960b042fe874d1642226a08bc11705a21b0435b82d110761bb64ad86ed07c61b223b2c0ad00b118c636986d10f4220a4169883d0d7e0b44467854d10ca18c436f87650ec60a5404e879c8c630b44467854d10ca18c4376486593e210d42a3862716ba1c7c2378b270d461a9c424c4510fdb0f041f180448f43189c33587ed0c991bb635b804512b61b02318c3e30742096c48a8631052a256c143819b0f4118c61fb86ed14fa289437143ad8c5e18c42e883ac907b20ec36846a58d4a1aea41dcd5f0d7520a6040882787f602ea40ac4410aae192a3fec62312351fce2a284f08fdb168416c47d98556077c3ec811c8fd303c408d41f9945e07e23f3c3a504e51f4e2e185c50ac216723e7c52511ce1f3c0cb81ce8f9f14944738c5f00b11ea620b802f0f52038c053831e8f930c7c3d447b38052039a3d8c0e5032e20523d6c5fd0a4215ac49684b68f53149441d4667881a29c21f0c38d07c20f0a265c3e312be13ec33384ca8f3b18844c3471f8cca0b5c1d0871e8f2b15bc2e24791873602ac1ea477d8a2206d21d6c3ad134d1dce21d89688e9b15dc330471f8e3e1b0a39cc17502e20d2a39ac49909711ca62be86608e3f1b2c00586c712de1ada384c40114a61b92375c5f10c8a190c6a646038122211a2e4c585177514de2b88cd68a5317fc42544cd91da1e7a257c50518610086064802088eb13bc3fe43ff87e614141d1400b937e002a06cc2c101b10ce60c18cb48567022460a42a3860a12ea11fc2c9160507e613180f105660d4a0cfc4fd0995002e00586be8193021c064416b80260c4a064c2630191045e16986be8193028406440d981ea046a069c2d305a21d0a064c39b047d016e0bb8c00807733143dc400b80161b5201cc5fd114d002e365800b052a034c01d819f0ef600e462186fc80731ddc313800b052a00e402d831f0ee211341f384af12be027c051876d150e1dbc08b853680b7188c0fc403b80160364069805b02d6034c02d831f00160a5401c803b07ce1f3c3e987a5011e00bc151862703b6))) (q (q (ReplayFast.packedGroup 6 0x28d60c384be945f096c1564965858a2592512c2c91315287e0bb8a8c942f10e45184a15887e194a500c9c1019627421a2c415068927fe017829703ad279e15d85fd0f41278621d896293bf103c50b497384c225cc0c749dd8bfe24fa4ccc2551331273e14b82e8937b0b1c51a49af8522092c177861d121e270467988c0934f0aec174499b804631da341c1930d050ac65fa82b103be0434108498f872610241dc498d810610ec1f88962931717fc33049878a3e22c2325c62b0866192a418c6331061238e2a288e292af141c4ab49738522064c4f145ab857a0ac408e4473860231621abc5530a8e193432985ab0c5611cc1ab496b8d5e2d524abc55902e6244a496c5190b1216f2375c6010dd5247e0b885531841074e017851d03a5176e12b8a650c5a095c00f8863186a1096326835d088e129421285da9237125c4ab44f3805e102414a8623014e13ca151c52305450f5e215898a8027004c1b383168737146c3d7879c81430e6c05083d691e7313462748cd91ae0bba464c2c50cb523162ee89bc9167172c13545a98c06148c47d85a891570c045e584be9117172c136488995f21cba3bbc7170eee1fc43ba48658bae09b2424c52906a520562f886390c6e2b1c1a9480f84d609cc12b807d0eb20b0437e47f38b1a323a1f4c07d07d10f2e1e5831a8fd3096413c47e78c86263a36dc3810b8501d616880748b43065436d44b184e609ac03d85d7096101d6313860513c219ac16c88cf0b4201d23f2c50517991f66326864f06ba26341a547d58bbe179445947bf95720d0a2e3c2bb0b8d160e2c1898685630af41588bf48f6331fc55e47ad919e1bc23d5c4ff15c907b60f682ac8f53153427f89128f4318ec32e44f98b0a13e440747958a421e5239fccc301c51cd60cc87d48e6301cc08c471f872a1c7a396c12501611cae41c87628e3f18fc218400b82ae27040054711949a1afa37bc56d0b891bd615f865c8d1f0e541a9468d8ace1cd2343c25f15251a166a5899a8d0705f40e7435786ae111a214c42908d9199e0bb89108c630db42d146178eaa17f43a745cb84aa095c3a14541973e2d1c2b087b4892b2a942e78493092a193c4ee864c8a63020446244d18fe61e7a256c56d0a3e16ea220c4f5098d10d6129826c879b0a7c14443118fd61d5210fc541043e166216dcab30d7d08be30e893a83f315045c8413b8896185a08bc68f045d032664c804703f1008608b86d10192231c123813b004108fe5d284b88193045c368802101921ae40edc23f0d7903260ed80c9044e0b6c37f851117710b6e06482270042091c2b588cd0e6e0b620edc1170da21adc388888b0d71032601086b7022e091c38880c903b61b4416c8225048e18142b58b4b0c4a19ac2c086bb0a4216f20edc66505a20b4c0ed87530276034a0edc5fd0946076c38587670c76096c1608b2115022d1c33041db8ad624b409d87150f5a148414a89e716960c442f9863706f21e745d4413b8c762d2a064c0210d6e045c1238711082e04ec16c87f5044a0b6c064870b0e4a148c01782950f56076c63c800682770b4416982db019204ec3b342db8ea6222c37c413b8c76096c06485cb0e150326445871f0de900863698b67027614c409d80210d6e1c4416880c907c60fdc16d875a81930b4c09d80210c0a18c435b82470e2227c421a8441119e12b41e680d30e561be4064874a879b1514302862705a2045c25183cd0e5a1d7c1a5840d014e188c299866908961e4453883d512060c742f1897c879b181431381170946096c36480a70c460a3c1e684d10d06199a1e6c25b014e188c147840d0a8a128c341879114e22b3c1e6831d07322da437b81e50342001c18583528d07112c4f98668879b0534053840d115629c4243831d07060f3402c42db8e621bfc3c080c9857a06540a680c90f41008638886050d6e18c401082da8a6327c422084350c4e181408b8247094619ac4f988ce85b718144f082db089604c4346402196ce0b4409d86b70e22091c30286310a3e105c313811709461a0c1f1802101a61d7c05386230c9a14c44ef89f08043247c28f88cf13e210d422080208d070b4409d86b70e22091c3028631123e147c20b8627022e128c4f884350882233c256802101a61a0c3af402185a6105c31381170d921a1439580210df11a1630284a30d07029c311834b0a63151429885330cd2112c1ea8af705fa2da2256c605140504ee46789f1086a2d9c256871108de269c35d868702761efa256c6d30d0612b40d5871108de045c5b386848d071b4c256871108de2d9c4f8843508820b6c5f2813b0d461a0a38fc2950a42105c48f802f12d61eac473800703aa027c3d844cb8046207a256c6050c621c4435b82d105a6181435f86c104b60a544ad88490f3a1b2436284cb0d9d091e36384ad048e1fd2256c6bf0d9a1adc38f82470e221f6425687e9102a1ea439f87e68f5305dc139807b0d761b1414a87e50f51205628282f5102a08fc35c4815980205dc35e47e98106231439f86c4895b264c0ba87870f9212b23f3c6ff047e1cc2256c5070e7e12b43ad47c98a0e0bd406b4787810609ca39fc2db02622222391c5250b851c7e366871f048e1c44237873f0e461e1c369472393261c8c3b4473f8e3e1adc123871108de1cfc3c3872712b61e941f1891a8f0f045c433868585b2) (ReplayFast.packedGroup 6 0x12fc4ae891b06161db455483f715aa24ec3b88687000d0fe62f78875132e200431c86370c7618942fe8b2d06a61dbc2bb84bf12ba246c179876d15520a541fc86e0965b17bc43a8997100218e431b863b0bfa00841a9875d0f2e15dc596891a95531d643bc874505aa2aa204ac1070129265e31d86c10c6e18e46a585f10bfa265a5a4c6370c722d225a1cb4314e92f461bf83408d47109c657442d885a10bc2fd45838d4e160c3514a71881a29c206bc50701ad2f2e1be841108a60c6455382fb067d2efe0ac80e09777109c1da4bb586f21212458c515092e22c25d7c48900ce12125d5c48506fa15ac2d780690bd619ba5d4c37d0b892e9622c866e973b1214247812702b62e6602c88d70b1e170a5c0c41716c30564247495f8c1a257a5a2c2d716c128b616b8a2c878b184c1e24685869a1a124a0c29712810d1620a834496870a4c5a2460f8c1e223252ec52517011ece14b87b29063103c5a1424982aa0922308c6111061296e1498a5a92cf0a4417544ad86ea12b246cc41111b1002e02a800a8d97148452e446f882a259a20cc46f0831106e237841a883f11bc20f438588de0e121c4c46f071111a6237846888cf11bc233446b88de11aa243c4870d95122e24586ca891312243654485890a1b2a247c48f0d95055e0ab86ca82b7056c365414182821b2a0a2c1450d95051e0a386ca88a7114c365415982b21b2a23fc47f0d95101620286ca881b1034365440b88161b2a20bc4170d9511f623e86ca8907120c365438387061b2a240c4810d950dfe1bf86ca86fb0df4365445b88b61b2a22ec45d0d95115e22b86ca88ab1154365445988b21b2a1bcc3790d950dce1b986ca829b0534365415182a21b2a209c4130d95054e0a986ca8823104436548f78b1223da5c5c50702ea2e2a5c9c56511612e2e32c854518352e262fe8577152d273e15d824b139d2e1612582ec9707187c18c84e496ff14445bf417982f209aa5c0c24b13b52dfe201832695eb0adc57a4b7d860210544234b7b800a000c04a4b7182ea2f4a417c5dd17bd140e2a68503105d2dbe225812e928327040cb894113a121ae14a809f10d52dae2928c608bb7176c3f74b5f834e0a1a495c52312551ece0aa87b296bb055454f48b58a3a00bc45a4b598ab205dc277891296af17cc667439b8522092c1cd4603852e052c177434586021804301834502fa061418f8007072602241dd4b538936001a5a6cc6500b1276e14b89da875f18041808b7d075e0ef255fc4970bf516ae55f8945040203b42d54b47814623ca5a2c2e90286235a5a1c31901412cfe2fa84be966f16343374b358a36138a434c40710d12cbe03d83dd0a51269e148863b0576269c0c782eb046e30ea594c637093a16242a14b258a36092c2b085890b792c7e2f585f902aa22122d4c4150b512c564e080e49627127c310825d0bf52c4603d88fe89e713cc18e8c26961f0b044c54b0d8a9e30b2057c0af024a0bb210bc21718752c2e15d89ce960717f42b2886c95fb08a45dc47fb81460a12138c5d704e205bc3fd4af7852a1e720e9c2950336074a482c2eb043204944824af585d60ba40a18944849309245094af38c420a3a21ac07b08692ba610c81a495cf28e43a94ae582e6230a570c81f014e0a4c6264adf880e0f4256dc2290b492b562c288ae908b146c310819b09c9194622180830ca209c2261c4c31625087e261821e8d9f2114367492d925a1b3a3f9c7f30d9d1cd639a86ce9237246c367477789861dda0e9c1d30d9d0e6e1cd86ce95a7304436748f591ea1b3a3e9c4c30fa51f2e3e586ce92932524367479d8f3a1b3a561ccb30d9d161e2c386ce9263130c49843df87be1b3a0afc4c302bd225e44b86ce8b9b173436748a7914e1b3a04ec09d0d9d1ebe3d786ce90c321843674ab595861b3a43dc87b0d9d093612686ce804f009c36748b5916a1b3a0b4c1690d9d234646886ce9243130c490487990f21b3a421c8430d9d07960f286ce91ab23543674ab389862ea2558cab10d9d2aae5fe86ce954f2fe43674aa597ee1b3a4bec97d0d9d2a865f686ce93df27bc3674a9f97021b3a54dcb6f0d9d2a5e59286ce95272d6436746ad8d5a1b3a2aec55d0d9d2a2e57486ce9027130c4094a3f947e1b3a46fc8df0d9d23f647e86ce90d321a436741a383461b3a0ccc1990d9d136e26d86ce83430684367431986321b3a2c7c58f0d9d133e26786ce8b2b165436745938b261b3a2c4c5890d9d134e26986ce893f127c367419b83361b3a26ec4dd0d9d186630c86ce8c3f187c367451b8a361b3a28bc5170d9d147628e86ce8a57130c29546218c421b3a28ac5150d9d146628c86ce900b130c40241a78986069a2ccc4c30b3106a626181a889d313a436744e389c61b3a270c4e10d9d139627286ce89bf137c36745978986165a2c6c58d0d9d136626c86ce89af135c36744d589aa1b3a24ec49d0d9d125e24b86ce863f130c18f459d89861672293c4c30a4d0c76261831c8a27144c367452d898614b2544c55f0b7529f612585210b89295e52b82ec86c70d8c1c34021905200821e2c3eb078929e614b8cac94eb0a4c1754a3d888628f2535c0911a1d29a60bb88c294bf05c45e94a5b805e029c4ef89d1138129661f38ce294a70a4c1738a4f844a06ca523c2c50c7629dc52489c09487201c0bb854f1529)) (q (ReplayFast.packedGroup 6 0x1054478472b91521caa0bdc1c701be132c2928523073e06ec3cb879301be05bc0e3829511a6153c399817b0e82001a1cfc18108de1e5c1cf87928997037c0dd81c5038e0a5436284cb0ed61ff40c280150a4e09c44d780a70f361ed43c747fd81be06ec0e281c7052a001c0b2817d0ffa149c3c789af0f361ed64af8bee8ed70a543a0c09f0509132e26587410f6a1dac00347c38c3a26bc14a8a1905de119c0ac476b838e037c0b7817d0a4e26bc3b580df0376071414a8cb110a60bbc2ee85eb140203041dc47b5838e0c7461386c50d921ed406f81c5052a2fba3dac95f038d1d0606f8015003206ec14a8741163e28041dc882f0bca0a1a3a0c0df038a1c2e14a82ee8bab257c36444cb813e022413844c790b61cd4138435f93a22c52138c29513a2270406e41bd81be0a540dcc1b90509037e14a80df124617540e3860715da132c4a08c11052a06f406e807b01ca0f741af8193128e037c3d182b309ea16143c782ef051206fc2ee870b04e2131a2eac9470da9132e4a08c11052a06f406e80e507ba0d7c4a380df038e17543a0841305de0a2412581bf0f761ed4265878515aa1ee2265c89b09951ed63c4889b0f691eee2ee85e90f7506f61af8941052a06f41774741805e105c07245d598220d7c0c98941052a1d043e1802f01ca037420a82ef04961e5c4d885d498230d7c0cb8b6486bf0a541af8bc18ff6213a5b2c0a3121e01623e1c7410f8625040e3829512be28343c447c3928e1f0c576c24b06bd1d061af8941128e071c14a884f0146214c14281bd01ba0acc27a8c3d0e8125065fb894091e30a5447882ee928f037c48788c091e3304c42748b587d6229e27d87c58c0e2d8a3dfc9c1052a1ecc47880e08f771f1457647418f3626c43a0470b8f461c2c3d3474192121c3a385cab70f3d1756484870a89971e243c28ab70f190a362ea83c681bf0a5414680de86f730543cc428d8996097412f85f30bda179412985f7038e0a54427828d0286028c0df8c1301ba1d045b284bd0f760acc03d809b002e08dc427824b044a0b5c45a84f506f619cc338831f08ba16043df84188e83213c0a184cb052a028c06e807b0bda0a340df823d049617942fb81c7103e005c25e87410c1a229a3a0c7c30e821ee2453c24b04a60b5c45388b59082251c3da48a78d9a2f040e344f789ee0fac5d841c7852a066c45381c7039a008c0148603903e2a7a0e3c8a7052a180c01481c70f5e2a7a301c90f0c051cd600a80068c07188454f85f70bca17e412f825d02d224dc05180a700b21cd40b480a707be229c45a829505de180c0ac80c114020eec6088c3f0e1d304636387ff0e061e044b6879e86bf0a5406fc94105dd018e1db835f19720c4c02980630c02039c06f8817131e0a4c05942c98592302e31c8d0496232c4413943af8a460eba1e1c9d7078530260ab814500b1252e41483a1129607cc1234c0787420082165c1f7059530162ee86729803122c244837d08392ffe236848a97fb10445fcc37d091d29be209881691df105c53746d7852e2fe2066c0cd0f05168636f86d70b4223ba5fcc24b05cd2fde11b89c0801f046c007811c9257061449547258a2e144c3924bf585761e825f7c15905dd29ee1488967028e213c17446a98522092c174467d8cfa1aa242cc29110b103de13182af01ee016242ec37d029a105c247476b8fde1daa29ac52310b914ce29a853317d928ae3118a2b14f5086610c81a8869314941be8348976316145d843df82d2027c1ef4bed89f613125f5c15100b12f9e25b835f0b752f7e22a880092bf0fac226895e97af102c2424bd387ce1e3a5e5ca850b812ea60a3815b00b12e660f98b4a9693091c5a3c17717a52cde15d8ce0965b0df41a34aeb89060bba56fc52517511aae32086aa805b00b40e84aa9856e0ba24f9c35d13e52a261f7878e83cb125c2c4897111c2157c321854303ca0fe40b189369313014c5a3498185260564570892292bb056c0a38b988ec318044b88760926b0e543e648cd8726187c18c8adf0a322f2a442c589151121fe0ad824f05d9200630c8b3685ef1a4c17b4249950a117433a41f38492257431d875912aa07ca397c9a10e911be60b081a688530de424743f9800200140c4424984920b1c0f9816f132e18ec185c26b04ae24d413942499692197a10bc50b0e3107ce31c863706a617bc2fe8577097e0bf417989970c7607cc13685d904ae1d74604875a83e715dc10b89970c7607cc12b8ca1126907ce2f785fd0aee12fc1af8981042e265c400863b03e6328449a872f04921be4171c5e70be622120f9c3f90bfa17bc2bb84bf06160bf425c8217132e200431a86370c762624163872f126a0d7c30285e70be607cc00582e105c6270445f8429153e0a1c29682210b8107ce49a807b06be07cc37cc8bf08531be4041874883e717cc2f7829310fe028c053809f0852001c245841901ce233401a816d00aa07ca466c1a1119a14b243fc2930bce21fa4c4c5770cbd24d63ae80830df51cbe622870114ca1b5a37ec05715d50fe62bb8217058a197a10bc9970c7218dc31d85ef0bfa0fe44ae83530e2e1dbc3ac85771302095c492872f04da01ec04186fd059224d44c4811f042e04824aec9971002246e01086c687f32cb41fc85ef10ea265c40086390c6e18ec31285e70bfa0d4c3b787790aee) (ReplayFast.packedGroup 6 0x1c0a19cc5210671060e291818313fd0ac655185ab0a8a0ac452549358df60fd2122c245148116fe12785be92570df45c049078cb61774552490592ba1714245845711ad23c620b848882ff05fc35e48c1893e001a454c6e710521e3a41fc1f3107d227e0c186bc9127221c0d4487583460162439c5530b49200e3038802813b02743ce486b86fa121242dc0a70bba1794667485594c21af2429ca350d79214659586bc905f091435e42b7856e1af2415c93f0d791f5615b87d4903327a40f7821d09c10b1616286bc902b1834584480f94161ae21d8c29107621b52349c2b7058a1da217cc69305f11ff64498c0c8f9f101440c47c38e3a1b64613871a8f7f1b9420286e68f7b008c613871c8f7705045f547b99812123a2d1c7bd0709038e0708cc101c511ce35e87350d8e168c163876d058e0b043ac89390f7211cc4b087748f73095c40587170dc22584407877502de0eba2d1c6c70b46224c68247b592c21c523d9c5ff0be218dc31c82fb07791ec60be82e28b471b1c36185a30d791d062c287408b4717fc4478cfd0a6a197c2f885450ae22b1c03d87f70ec61b4427f8a1e89db13b436845558aaa168a39ac7350d8d1e9e492875c8ed712bc3c941cd811e17fc0e6814d082629bc1eb890717c11cd63b587348f37101444f476b858e1b0a395c3bd0e560eda39ac6c30e6a1daa1f6c62307d91e3640586ba8ed717fc32f8815111d1cd635e87351272341431d81f30ec51cd603d81770a0a2a34399c5450cbd12ce282817709650eae04083aa8e570e4c20f41ed8c8609840f642d597ee29e2152c19913b5096612c82d50c660a94591861081670e5c1c980b28e1f10ac09584668e1b167c42085250b791c2e3008b3f13391c1e2a684ff17a91c0e60484868e030e4c20283b88dff104449a41058002041237dc829048d1ac624d82610bf51a5e4128ace8d1717945cd45e98c5218ac34c45978b06114229ac1f317e109c60f982708a4f270438289de89e7056417544cb920a0ba2263c8e106a511ee20183be87db0974681439f8c5a18043268545073d0ea651b8ba909150e7e3f787f702de01ec3d843898bfa21b21a0c40517650cee3218565161d0b8e24d853484e317f455f426987da0f1a034c639072a01a2117c22505dd0766053840907262eb423841d788262efa0e6c14d082612220e3cba905dd0716202882c831b33b46ae83b882b7278c42f412585220a14177872d02b604940008005031a07343e7803283870bbc1748153059906f609484308377115c24541b98032322a0b1c52502c506de1208b6a83271154245417b882629bc49b83b682d30d943304163805e105c59640238d92188c0538295124617e4011840d103e0f54626845b02ae2152011c0230d92029c0b281688047058c36283fd0045058e36480a702d213cc14a8285032e248c2f285f7005e277c34b881f12560ea2011c1630d92029c0b484f3052a0a140cb892304a617dc4ad86230d0e216c362831d0506112c011800704d203143804023804609a4003402390561bec00387070d62008c0c2826d0e1a01ec43a80dd0da204c45de4165803e26aa0b1c03b0d8505863c781771989037e30381d88053008c641400b80760a5427584f509f613bc3c4876d0f0a031c014800b000e06144cd822511ce08e405182690dfe037c4a680dc81bf02443dd80170efe008425d8c170f1a2db422b8c52801713ec14a803b0eda097c04f800b004221cc3c6400b89f613bc3c2809f04be13ac27a87890052181c14a8089106a037409188e703ae07540b781970fde01643ad886b001500a606382950046001c04f81b90052008c063800704be23043c6803b0eda008404f825f00520a540448835137621542f480f90ec10086010877e818f0a540c986830ff6239a01dc295007606f406f81c3018e0bba01dc0df052a06dc01d80a70c4625ec263403b81be08bc0e2809f02c61cd40b1822f038a027c06f89fb045e0a54073814b02c209c40db81c701be05bc0b28a5d135e00ec3d387030f3e1e04041817b05ea273c3954165845e1ecc171829501ce052c09887bf01be071404f8163126e058413881c7063e06dc3fd884f03aa149c1a0836d07120d341a78007020206043e183f30b2e088c0fa825b055e11ec15d843b0375058e138822f038e0c7c0db82950ff6213c0ea81610742037c001816302ca05f419d8525073e1efc3d98ccb0446165c1a7831707120d021cfc1b7052a1fec427822f038a0304177435f8ffe1e8a19dc1b7052a1fec42781d501be05f40e38527135e0584138822f038a027c0b7833b01ce052c01d87a70e061e7c3c0808302f60bd44d3872a80770d7c4af803a86bf1ffc3c6433b82fa0e840b7807b1452339c4de87b7198a1e2a138c1b7052a1fec4278bee845f28040db82950ff6286a0ddc68b0e1d06de14a80df032e27040db82ee82f710ec4f889090f49058614a817b10a227040b081bb000e027c14280df036e1c2a0ddc17b10a2037c00a8b6504e1058606f829502c22f04443417b838e037c14a84cb0a4a148c1cf817b082a30a40dd8007118a24ea0e2c29506bd06ee14a8c29082a148c29280df037607141798937103e0cec0b18b61045e0a546148a5b038e037c0b7873302aa270417189d1044616042cb8351172a20e43dc879f0ec61d063198b768e67))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18d450c81b50f022efc26841b58c6a28641d0837d1152158447c85c109d6147c29282250e3a19d422e8a83149606d2454c63514322ee4454886a977318d422a8bb906a522a620b88a8977f115422e863514322ef41a98b4b0ae20de43cf85c11506141411288e702ee06bc38e4bbd8c6a158443685dd0ce1134631a8a19100219bc2ee8635169613444364bb993aa19c242ec78710ba1ae25daca4d0ea508de14b823705cd2ece3aa819f0e4d2eb635d8ba582e22e8e4d086be97371d24510871a972323b43664b7d97721c9a5b2ca4d0ea92d8636a82470d852d7e3a288ed0ee92d7638988ed0e410bde17b84aa96ab027c07149358726101c336433786021bfc4b540dd81c20cdc06e47f391ae2fba258c4ff09de1b445aa862109621b543f987b4896312c44338726896313fc36885050e3213bc2518b3f126a05dc2ff88d9082219642a284b096ab23b43894b3f8daa0a9c5504a3f86fa28fa328cbdf0da908c6328872702ee0e842518b3f0e2e1bec4a58bcd161a1b5411884ef15412cfe0bb8b3f12221b6259fcb3f168b2c343684b3f8ca21c9c041826d04ae0954360871305762d0a328c1770ca12cb625186d507421bec3614b2b98461b4a591c08319c92c7e0a686b895cb1c6464f871c95331e2c64f87a491f708f416282f08b5310fc28bc3b7011f023c35c43c387861ae2161c2c30d710b8e30083010b5202241cb8b9683a308840e8424d9586145c24b824d11f60b8a0eec07d0d7106760ce81dd15311a6e34d8ca2816715645724035806a014c0594b1982a61ae258ac4ef09fe16343684b0f93261b023f3c4eb09de13fc36883830b1a170a130cba90489078615b860116aa078413087e705592c2e4e4800686530dbc1fe8328960b15bc4be4869872621a20c1c23d03052be62c781c695eb056451a45a78a8a11542d34aed85260b1442889c104660ba256cc5e515b12b9e51a825b16b92b7609880bc92d705fc4b54ad7880a0d04247897985e625e2563c48f0916114c20e4ac181de04ba37bc3790ded2a5e125852105222dd40e348e183be0832197c41106fa180428f8301065e1bfc68988e106a60c7c2b68a96915b22b40034abf876a33b4189834d06f22ed45d1848e90ab2f6466985e8908f15bc42a84b7194a005442346518ab219422bac57506a52aa6011874a9127034424741d591260752552c00504be2d7a546c6b70a871afc361803b0d75128635b86bf00461aea0f1c4a103c6150a4b8c52112e10cc618c8330950b15a41a9496593ae0ee240cc63712c91af635784b88323064435e433986721af20c1c1830d790ac615886bc848b091435e402980521af20fbc1f7103111ce0fb8472838707dc0e1473583ee1cd2349c6930d7906de0db86bc824b07dc0924a8397961af2394c7290d7929fe55486bc9393272435e42c985921af2064c0c90d79092612486bc8d571aac35e46fd83ee1bf253ccaf50d79289651286bc87f307dc1fc496592ca1af2523ca470d7929de5a286bc90f321e435e486190c21af252bca570d7927764ee86bc8fab1f5435e4a6d99f61af248cc9190d791e563ca86bc8deb1bd435e468d8d1a1af2365c6cb0d7922b645686bc83f307dc0fc48a191421af241bc8370d7900e601c86bc832b065435e437786ee1af2359c6b30d79298657c86bc8d5f1abc35e497592ea1af252dca830d7921be43786bc939b273435e4a5183ee2e42481c9030d791a6e34d86bc949707dc58c4a4983ee2942520cadd0d7925164a286bc946f2c1435e4a3594ee1af2516ca4b0d7927a60fb89e894532a1435e4a1f94da1af2493c9270d79286e52486bc909b07dc426403d807a1af2101c2030d7907760ee86bc8403080435e4235846a1af2119c2330d7901460fb805083c7078c35e420984121af2102c2050d7915a62b486bc8acf159c35e457f83ee15fa021c0430d7907860f086bc847b08f435e418983ee0622027c1f7009d01260fb8048809b07dc026425183ee09420f8c1f703e107be0fb81ee8427084c35e420f841e1af2108c2110d79011e02386bc8083010435e457b8af61af22bec57d0d79062e0fb818a83eb07dc0fa420d841a1af210ac2150d790b360fb82cc8ac7158c35e45758aea1af22b9c5730d7915e62bc86bc840f081c35e42bf857e1af20c0c1810d79061e0c386bc8483090435e424384861af2161c2c30d790af615e86bc9433186c5d24a0195ce1e5a4ffc40d091124662508a7e907f28b435e41e9907e1af20c8c1f3123105b6250819103d205b2452c4091149077e0ef86bc914b0e4c40b8d2e85ab0b5458546818d020212105c20b0d790766011871b0e3a216c0ec47e98e8a008c38b460b8c161fa2167c2cf11490396072806d01cd232635e87a50f3e1dc456085fd03e623224fdc37d0a3e171244ec6010bea22745be49e3981210a24efc57113b711541a9496b92d61af24ddc5450af226ec2d249cf853a0bba4deca330d9926ee11486bc9363275c4d7c25f0bf525ee229848892bb115456b495b88a60e643c884310912051c07f45a7845621f4098848b0cea0db42d348eb8bfe23aa4a6c9610dbd251e290823e9283144c49fc56d17cd24ee22c880084df10443e640e981d209ba171c393072e275c18d8c4105c515be2b786bc80ef17fc2088c9c80df01dc03783bc88eb181c23a45ab86fa) (ReplayFast.packedGroup 6 0x1ff42b984131a0a2e642fb825b04be21141658007053e024c1de816b02ba1cb4398415d850a068c02c87bb08ae2b02069c10f07ba010436a84130d6e016c5cc802108220c6c31c834d0ffa15cc2a283950bfe1814029838302ba122c22587d7031a01dc08985f704b62114069407788262c74058800100ed063605e81330d7233f4287876282bb0f7456e41138c421f2c1e6410f80b62e6431c8351069a043c05a814d0bfe0e543fe8d0500d2212c676857306fa2ff440f84850226115c21582cb16f6057402a81f1056905365cc818c824706d437d83ab0ed9043e020805b17321adc0918427021e0cf45b0410f80b6048c21386b7004201045cc86b9021e0df42478c0916c217fc40b884b19da03040688969000d043e36a8b99021d048e35b802100821b5402d8b99091212140a6837d0d72043e03481b5048e1dbc3b889ad0ed9008602d84530732188c01086b7014e10341ea402180822e64010810f080a0732087c05b08a618e41cc84310c46122424283d10f76043c1be831d0b1e068c32f865d0b6e17842704021816a016c2298639073210c40108489024606fa010c0410daa2e6401085ff036a102c0e441cd88161b540da81c98d8e1bec298876c804302d402d84530c720e6421880411732196432e85450ae60b2c07d81bf081600820dfc489175e0572010c6d5080a06d40bb87e500421db20b0c3f51861045637d86c681a71c545c5876280b7058429b81150742034c0df822500b604c40e486b7039a076c16e8472839b04c411286b905ba11ec3b641c980b606fc0b08537022a303431d865f01a62e640e68c09059608d202dc04102c214dc08a8c0d0c7618942f787fd13aa0de40c980d300b6123c2458413080a112c1e5846d025a072442283cc83931b540e488e90d7d07263ac87710e8a0b3c13b41bf80821b5429b8115181a18ec31287fd06f2016c30285c10b02163c0df86b70392208424541c98b1e1eec40741bf8826278a08ac04102c22e6408a405b9732016c2b08161069e1ff40c6c041022b0634363405b80b60df402086d502c20d4c2b8865f1566149406981b5022a0afc16086b9031a2d243b7418d8daa2cb40da411580821b540da86c70df61d644c9871681a72364606405b80821b540b0831d11b613c41a9857106f2275432f8193156614ac1d486c70bfe30342f886250c7606342d681db08e6016c2ce85c1044a07240df82d9050e034a02dc0410daa076c2b8865f06f2181402b823908da17042458581022a19ac1b582d105e6016c3b145ad863a058402084f106a627542b8865f07521b1c2ff8c0d0be2063431d8379156614ac16582410b82167402a80570b5906362028701105a10a408980c1031916b62ff816100822afc209815d17fd0ea60b080410daa0e841d444f1869e15843fe86c700821b542b0834f0ffa0ea61d481b4814b302420680a48753010459641b58eea1bec3c9416182c20ea435c8ce1057606d402f44d18d421c5223fc5cb083b288c13541b582c2338416282bb0ac218dc60681b5007611fc3d3816107521ae40da8ce105760b1401d841d08ff0ea435c85610c6e303430a871a836b338415d83a90d72158431b8c0d036a07560ea8748836b0ea435c8ce105760b1423f81b503ab020c44541b58ac218dc606871b036a0754476879288ff288466e441d81061a821f0c9110d6d0ea61638ce083ab15841a784990bfa251a0dac24b15bd05860b0853706a6197c650819305761ae402f8b99146e27541bc804102b210a4245840d08da04b46678a491165064e2f285f30cb105865cc853719421ae432f82bb146e058438a8a230fdd0586125805f052e2fba02fca0b0d6d0106268805f13be01040ea83a880bf06d4020805f02c218d45a583a91256117446b80590b8217142c6890f0a5505860208635181a1adc0b081b500be2ea41d4865f0326117415d82c711ae1ae456f829b93461c520dac3830c6a06d20b0c63502c20e0c0dac86d03aa177422e8b4c82c305840208635181a017c5d481938752123c22c841c82c301040d58635181a13441be805f1752064c1a98a630cbe328451b8a2305760c2a02fc23b14e5010631a804100be30340b089d50852319460488f882c313441a9805f0c6a1154602886c80bf05842b9817700be151446981618ae215ac02084d10c6a0d4c22a8bab10d61e4c3c2829b0ce5017e2b884d10c6a276c400404189a2017c22a8afb0c6a303447c86351542105c02f865f0c6a30345a584590896010415f8161036a1e4c1f08784836b017c22c86351696303420b865f00820afc0b0844b036a1dfc0bb88b9078906d632f8041057e0b0459186b882c31e7c0b087808083017c31a8c0d169611f423f845508ba116426886c709e21e7c1a981b50ebe164412b826b00b205d40bb80410e3a28a450944f18c6a3034363841700be2d2c225838d09e20f143c244f18c6a3034363805f082e197c22583e10eb6095c13581770d4a254c35c405f83aa017a14dc635169620042ee886d0a8a13c436641d58c6a19cc33a85dd0b5e21b2032c61d0ce5017e26886350ce619d42f5859100be0164245812313aa2a3a02fc48b0c6a19cc33a85910c3a177440087bb1812019402f8b4b10da1ae435b85730b5a0a6c0ea8a5f16b9286662287ea91f31b1c454c8290d6d13462c58bbc836b)) (q (ReplayFast.packedGroup 6 0x301c36a42799076280c0114267803e1b1c21c83f31052193c5ee8335140a174c314835b04f21adc5ad8a0304d6008c250883b0e71083e402820e8493309437241958b9a001a092c2410a3600a207dc57d0cbd03a636880b5065e013440d80e9003e1b2436283c7116a17644068b0481d302d4368832f009a206c18d807d105203a44f786d5138e27c421180fa81d302d4197804d1036007c07484fb16c61b22074c32f0d890326414801f1a9e03241f784030d8a03a42a686d113560652074cd4f0192100c36283ef10520924368890b119e174c36386c90daa03a4092424982ca1934312862703bb2a8436a41958d8e233436440c9819209b412481dc819330d441485d304ae22f4326855704ce09cc03e84470842193448580c90a0e06c2064c27300fa1ae403d85450da2308c35d86c10482065415e80c91159099e13380ba8493007c61a8c23020e176c414826b061e18942e785d10c4e18ac36a838d0ca6111c1ac84ab0e0e14142778b150da2092451f87e7149a1d6c3558746871b007c2a684a70da2132449d8379878e1b22187cc35084a193a169c665106d016e315882917ba242c366805b0c9e108c07d862b12161b3402d80ba81f7007c36383c90c020134364405b9abe100c36283ef07ba2f743158421105219342a2855300b61c6c3c78523113e12ec17e83530d1a03ec18783190fea0b4c54586d4867b116436a430f8e361e3c3a4831915850c2e62d86d485b326a43ee42cf8be626ca165c07d01021cd435c42b185ae189c62182b10d710a7e2d185ba84ef0e5420983b882af2a0435c402b882e00aa090c1210d7100ae015815701cd09661c08a26848f159c4e4423981560e4c21686a300f20ecc3c840a98c0221ec18684970b1e16245d48d4b072a24141c185b500b2115c2448413080a0ecc18d82390c42207c4a480a9085a01e211cc29d038d08c62a08b6d0f81088e3f0897c83eb24943b341f1870216fa0e6c25b132107263138b76837f003c3c541bb8602178c4fa8395098d06d63108319106223542f1839916da25220c6c015031105565cf8c0c801b188401d800d138205540d18a9f0bee17e427484e511ba163c297400d81220a4c39d80e7153e00342f289b48317116c02c416188a61a5c218415d852228aa0a9c601120105360d184e08277268c3ad4125809a09b207ec1df1752295a07dc5e30bba0fbc20083dd01fa1b5409280fb08b20c741e8412587de1b2207ec4f50c0e189c4678b2713e21544211859681f70fec36380e9880211641ee85e30bba0f4418c860109ea025c30385df0bba173c26285810cf1025e48586cc80ef0c14429405b8c021f3419b85f5072e2c2a026c07b0e0101063a4874b13061b7201bc005016200fa00dc45313fd003e00786b700b618e40108077009a1ae403e80411196006c01b82bb0cba2b642158c01026202fa027c1f5044500de00786b7009a203a00dc041009a1ae400786b700b618e40108453073210c407481250b72006c4128acf0906282c15d82ec8037013402d834d004228dc0748383009e0e6431c845308622e6403b8041061e003c04b813b057603ec51789a700b2079c0c58037003603f209dc0e9004204942dc805b0c7201dc00786b7009a1ae451b8b9912b62bac14880b8824b003c02680210cbe0aec087c05f0d7103a6020805b00ee003c5638131009a1ae435b88cb077d02e603e80e90d421c6a020c05b06fa01042298bd68083008400786b7009a1ae40208a9d0cbd010603b800f0d6e04ec08780b906fa003c0108a3717320104125852507361f4c0cb812482770fec54440b980ee003c35b804d0d7201f405c81138fd61d2205cc02106fa003c35b804d0d7201f451b8b99029a044c05c81310276122a0a6c021146e2e64266874a82272c8c3a7410f8a8a003c35b8077004228dc5cc80d301d3288c48840d382c21e4a026c05b00420b1c0a9804d06fa122c22b80d281ab2a544a840cf94ce1c52026c05b00420b1c0a9865f001e01dc56385b905d9003e02d802102b2003c02682c7019e035408d80ef01a7235c176404d809a1ae2067c02100b6197c17888d70b7206ea026c021125601dc51b8b99009a05dc06780d18fde1b02067c17705760b5432f8545179a0fd45a78230809b016c0108a370c7201dc5cc86490f26254c3b182bb05aa19745a187211442185a007c05b00420564244845711ae0bb402d8b99004228dc03b8159125625ec2448457069a123c1c1842b001e0164225831b057601343c987850ec61e7c12b838d10160f14390858f03322cd2026c1770615003e163811d001e013203bc02100b62e6403b892b082601a203bc05b0c72008435b8d050576223c407402180b605341a687fd0ae60e542ff8021173201dc35b8413102e01a44258ced000e2ff403d80d1019e0514350896f0fd61c4a03bc0410daa01dc02d814d00421afc31c839504aa0b4c4bb827704da1ae403d8cfd0f3609643af407780b605341a687fd0ae600845cc8b5e80430534087805b17320d343fe84110a8a15cc0108775095e1db2010c0410daa043c20986b700b618e41a687fd0ae615141ca83dd17321814010818d0fae112c07484308043034c02d8b990042043c03b841302ba044a03bc413072a0d34039807708ae1a420aec05b072a18e42ff8b130042043c208831b069a) (ReplayFast.packedGroup 6 0x2a9c18c835306ea15c430b82ff06860cfc01283dd074724a435b405f8746017c162889080bf2e641d185ff00be2d3c0b8892507e22fd43b143f18bfe2f342a285c70d81017e1d183f100be1b121f8cb990d99017e1f8817700be0aec068405f8d7617fc1ff805f0cb615143f2405f8c76017a1ffc2d5007622ca1f8c2c711210e8e5cc83f10d8a0e8c30c85450ae61dac0078639131a0b1c32e8a690bca1c8412583ff0c361f7c3fb87628c3703d41574619801e1b141fe86170d8e18644e543a38d8a2e645a7861b001e1b340ba86c70c320e8a30dc1ab0a8a15cc51186cd11861b1a1ffc29702960bc21f8c6c50d8e2e64366800f07e2158430c8b2507fe1aec0b98a368a83146c4a143f1801e0fc41a9877f07e615c430e43f18d8e003c2cf83f10c36150430ec6191396185a30dc353001e15c44b686168c3310ec30bc2c70cbd185628c86da88ab096c15d82ae862b01cc348812d08d505a61c9840508da0cf422a8ace802f05ac08f8017062a0c4c2ff81688c271bb43634201823a080415545db8826023c1dc45d18a26261c14f45bf811e263a2dcc09313ad16de0458093000d16b64fe8a5a8b57115c29345a78b220b042d1c9610eb116760788006803b17ec00e82ae8b37009404680e68b2f03b4097459591ce1c8a2c9c563150511f625884f0859b104423e85c1059a1712295c58108ea1282166c52b0941041e08382cc8137041c04d4051820e0142025c1070095012608380488203041c08040ff820e03fa081c1070205047608e86b88233046435c411f823e1ae208dc11b0d71164635286b88283050435c415182a21ae209ec13d0d7104fe09f86b8807b00f435c404380861ae2046c08d0d71024e04986b88217042c35c414f829e1ae20a4c1490d71052e0a586b885830b0435c42b985721ae2163c2c70d71021e04386b88117022c35c4047808e1ae207ac0f50d71044608886b881df03bc35c40ed81da1ae2075c0eb0d71043608686b881e703cc35c40f181e21ae22c6c6650c8d11a6332846888d71994235458b8cca1672299c6650b35149e33786d489e719cc36a44f18ce21b52266c6750da9117622e86d4898f164c36a446388c61b5222fc45f0da9119623286d4898b165436a44b18b221b52257c58b0da912862c686d48907186436a447b8c7e1b52239c63d0da911b630d86d488b3187436a44578c821b5222ac407103909a6309826882f309540bc44478c0222aa11cc25f0471076614981d888831814334405b8002016a0ddc5f50375109e3008846884b00ec54b440b8a1a2b6a201c6090a650fd63098bec83cb144c0f243ef8c0e11020aac1f302a90ca6285832883c305fc0f043d18a0e12c21e6c49712810f2e20b85aa879305fc35e43c7858a34120bdc5ff02f50efe149852687570a4c27943a98c12296205fc403017d0e6601d8972871b17fc37a43378c020cda1c4c5ff13a506760bf819c813b0a4404e400b8016204a063c521018d0d8e20b898086b7144c442435789322e4a1a7c2b705d50cee12087948673180448a430f80762dd2123c499048d08c6251823085c715bc19c42d985261fea169c5ff14dd0af630f8830854715845944133830a0a8a087c6230d0d03a620186c480bb01741b140d98bd6177423e8b868193227417140bd80462b0c1e0831a80b702245aa402180b61b4c05e86d11732008205ec0bd00b600843e380c8817b20a401080bd026204cc074810f01b20af439b86d4857b353c41486c7004235d41c48b030b4e0d4a06cc6c7132e1ae4160833b0e9a0d4c06c8a8101262202087c05b0da503a6010805b019303a436940bd819202f2074c8290d8e02d44cb80b680b703246a880c910521b1c010860101d20324414810f061e016c1ad826b02de0084363850b057a0b4c35789a50e150b4e4148356857b0c3c35c88290d8e108416c8003069e151c16982bd0d810d5e115835710f90d6e2a385d3117a19342a88446869f008406488290d8e1804074c0e901750c3e064830b80fa02ea16cc8290d8e1084087801f0042180408382d90da203a44f5826d04e6174c0b7864d04460d74299844685b3041c1ca84210c02151c1858551088e27c445e82d90da90c2e1ca8601119e193436a85d305b3115438f899d01e63472169c2d910c50af61ca88831502257418582bc821f043c36242c988aa1b52087c8290d8e008430084110f9a2b242fa807b115603ee1368545183d0326010882908060fbc36286c71a261b22010c0fb0d9a032416b8b0d0da2353c01040fb85921ae441486c7016a1b3408786a5016e0c3c31c80fb06a50b26366807d19ca0b22010c0210da50b2603e87f70d82043c41486c7016a18ec05b410f81921b4a05bc6b70592043c16980bd165e02da169c13305a61ae2164c10f0d6e0d3c2b986d1072a17fc36a835b0e222adc589838d017a04cc16486b8871b0e542ff83dd08060fbc3628ced0d922a6c003435b8d6e0d3c2bc86cc869f28944ee880e821f0d6c1a7810e86b70afc1ac83530ad227721acc5ff0e510d3e2ff8a2511422a12187c5690cbd09e6300834f0d09076e28984990b121382032c71104ce1b1c60b86b900ca0c3c41486b7003e0fcc0ed82790da10c3e36388290d6e0fcc00f83c9004606b60d686ba84cf099c369406584ce1b4c22586c712960c3c0328710861f))) (q (q (ReplayFast.packedGroup 6 0x17fc15f812882bb008435b8115001e1b443668b0d02ba05ec084863b03ed05ee20985ff037a17c42ed415d822a008435b82d30826001c0488a6b076e05ec424816b02ba249c0e0c1090b21059e08a8167001e236436881c100421adc169846f000e07540fbc2bf14b5070600786d10382075658686cc8383045446c8411016e06f4084c1090d8106f62ff808f0b2214a4536416782ce066601086b682cf04540b386cd033204dc30281bd11ca1afc1c989ab11a906f636481a58c0a0f620ccc63b032717fc160865c82cf1b3408a81670d820b442ff8109011e2c6c4c989b90e39059e38888090045057631b812d8ad2262a094c63b06b220ac6058a8481f305ac09040dd84a6057206dc33d08da149a069c00f0da502be19e846d0f9d01c622c84f080bf232c1fb86e280a7120c27840518a4a0df4419404f806219441a9404988b213ca018c47b08e60d4a012c009167d004e50e86d88013017c28c802505760b1416380091a7a00c400985190c421ab41a9849d03ee0a8a009c53706a618dc32c85ff002500c60048b99004a0b1c16282bb00be14641a8803111ae18542e180590092004c06d84e3033211fa024c1a30d5a013a018c6391732009416382c50576003c024812d025200c434885e30cb201442a28013014602ba024c053072a0122029c05f009217fc069807100a61e0a06dc32b066623aa069c811038101c602480d30012017c28c8b99004a0b1415d847f0c42137c2fb807100a601e2069c05f0a3217fc01282bb01f2034c2378415000e0ee401383fe81a701c45cc8025058e0b1415d8621034901c6004805f0a32137c460830311fe014e03d8b99004a0b1451182728093002401282c70576017c28c80530026188426f85f70091014e012805700122e6416382c50576017c28c800f06320144009862100a617dc129819309c2151413e80af13821f8c06e4053801e0aec1638013058a333c14480af05be324a028c025058e0aec06d40098b1e017c004838100b20dd42c483530c7216bc32c85e3006217fc2ee8193004a0b1c15d80130093333c59c4031825a06f2004c5891732009416382c50576017c28c800f009215c432a86570b62034c0b3805100e2101c0ea800900620694310802713ae0ef417d881f062a17ec26a828e8063101c1d9809506860d4c1ce803100a611aa004c30306a60d0c00488fe83ab017c069800f0a3200941638589009215c432a86570b62059c028807106a61364269832d072a23fc21a85fa80e30d4c29488eb060602541ce806d00e221a42358053024e00c41778347053a136426d828e80a3059c06980490b6200942b8858f17320b1c16282bb00be11bc4e08051159a180c23f416781a6009402486570caa15c416382bb00be14640b381c1082a300a0e0c39b1732009416382c5057606962e5826d116601f433b4167873616241a984d909b6134c1ca8a5d0f0617ec038809501ef000c13240d3804a0b1c15d80d301b70e6c00940d3804a012432b865517320b1c15d86cd0d822e2c12b87db0e3502be35b807d0e12278406940498b12009416382c50576017c28c82590326012459c8a9f002501262ff86590c721ecc17d835306d624f402440258e22000632f85730a8a02bc02f80010632009431c835111222fcc007862116860a4435b80db145e2b2c5628a510162096c14740db81a61ffc533875e815f197c10e85dd0bca17842b9805f004a0d444488519015e138452882e90c72235c15684cb05d60a24009813e815f16c41744001804a18e40ff8000802729340ea4001804a0d34448805f17e6146410e85e102ce137c2c782810002004c14b81a500060c5c05785b501ed02be17f80db0685004e02f8519043a178426f858f0002270417540018502017c28c821d0bc2137c0b3802511220bc4125800103820ba2000c891001e017c28c8bf3004a0d3410e85e109be197c2d782ff08360f740b385e305020bc4125801f0b1e160421083210b3e0d0c6388013000202bc1ed844b08c2016403581310cd211e455d862f06e10bc62c7834d17e614640d2829d00060c5c32f85b10b5e0bc463483428503017c28c821d0bc2137c2c781670bc6009431c8351069a2fcc448800f16861adc51b865f14a216c42d78a2f05fe106c14082ed07b6049c02c8a0b029d0a0614084ca85ff0cfc6248346843b2e8401241ef87e62f4a07bc2e905da270414e402580be146401280f70c31059e2f085dd09c903de31b856110ae23d2012c16700be146401284db09ba135c69e83530ac20a8c4968b3703ee20ba012c167004a017c28c821d06a60dd42b886170b7603dc312863b03dd03de02f83750a3215c42dd85c5047620bc2a082590c2e2fcc07b81ef0ba610720b3c05f17e61464007849f0632059c10e835306ea15c430b85410b8a16ec417858105fe10742e9825516ee1d2a0b3c51902ce136c1518d3d06a5127e30e849f00be146430f81ff09bd187e2c486188c3b18dc30c41ef8b02017c00783190c390096448805f0a32001c01281ef043a186630c83528c3b0bfc5bb874b117e1d7a30cc5710cbd0ffe03d888a85ff003c5a18c2b0d6d087631b8561120d07be28c82ff06ea0d4c2c4856105462cdc2de821d03de20ba17fc519001e23dc1a9857105fe15042e285bb15d2136c5a1841b067d009602f8519001e) (ReplayFast.packedGroup 6 0x1b443f9832b08ba16d424541d583aa04160b9805d020a089c36941a781460b640d3825d199d041638986d908b20a4c0ac8104844f05cc11386b685472c64147c2c305d9089e02e86cd044e140c0ac8175051e104c244815908ba251417682ef056e0a4c459428f8f0e1d243cb882f07fd08ae54f845d0be60122113c05d05860a9414986be83ab255c36641c1890611cc26384f083330dfc5c041738d9a28cc35d411982b20a4c17782eb08b2101c08386fd08ae096c5c781190666027c080415188ba04ba082c2ef128a11740518b57009103fe239859881ab0a4c168405d8d9a1b0c0a8805d054e003c60686d10a8a041406a822b01fe208c35b40ff801e1b44209822b09fe21f40988b07091d035615380b7054e30342be856901aa03fa082c00f0da20a9c6828b0d0b21017636180210d6e01743668a4d02e62c3436881050eaa14ac21a89610d81041658686d102ee30cc4518505020905ce00f86d302a2104c02e86cd03321b4412089ab01a205cc1b08563009d0666383890b05e6174c3f183b681ff0d4c16480ff0d21041625086c506fa04120b9c4a10a36170a0a8c8f900ba05441e0816980461c420a8c6c710521adc363871100460f8c3048044828327f414781c100b10416082859481ff104c16980fe81b30b2427940d18942218202ec6bb0d86066436686c300ba20ec368800f02ea26f43aa852b086a034206ac4570719017602e86cd0a061b443668b0f082628cc35f845902d210d416f84a118120c7c1ec80d880bb1b3402e80d50d8d046622c8457086a0a8c15a410580ae0f2a06ac083167502ce20b8bf880bb0174059871700421b62059c05d03321b3428380d501661dec0078a430ef102ce366850701aa05cc2ac841d016604641be8bfd0282054402c84b10eee041208cc55902e60462059c5590a0e05cc36387f1094202cc3b6837d020b146459885c281ab01740cc86cd0a0e01743708105054e164432f8d050a8a1b1c0ba80d4820b1dec082805d0dc21b340ba89110d8e07543b681190a8a1fbc3be8759044a27f4113814102a2006600c8058844f0364166848b06da2dfa06cc429091e12241c1845d01b20b7c02c41d597fa0df4208814102a2121402c82c9035f12c42c98575150504663f2876c820b1de406bc5030d99017636680d700ba0414393800f1689041602e80d70d9a0414007877b044e05cc28381ae820b017407cc1d50da1017606b8b1f01f21c9c153800f0b22197c32e85690afa178c1a982c9086203d4244848b0e2a105c02e837081f31b3406b81050a0e05d466386d1001e03e43cc87c910ba1e2a082cb1f0ef60a9c2c8865f1a0a151444486c7059205d424488c3082e1db206bc6cd0d86035c1e88c3281af1b3406b86c70826145c17980f90e0e1b4207cc4130a2e023c58f8bfd0852122407c816b0626117416489fd020a046206bc6bb0d9a05d4135827301ae0e9445e443588ae01c2210c4570b59083614781c1041a048220ec91f0ef10b7e22b847c859f146416f4287852200ec15b837502b62ea2058c291007611640a38ba9032e274414382cf04be012419e80b08837002c3e2440785262d0c3f9810701462e3a1ffc29317dd08d611a8a29079711741e543d986fa105c22c845700e213cc25884af08ba0b2417d85c882d3029c0b443b387ee2ab21cec45916320a44177824b109e117427984cd0be611cc261879c8737092c28d82f087032c6415c8b8484172c6415c82ea821716a4329401988ae296c0ef81c10556098c086810b000e1ad400c820a86eb08f414882e6840303b410040f98826023c07c436589e60bb422e894485830a9c160865d0bca197c58f800f082e123c45d853d0afd05161b2836111260eda07fc489028a03fa1b8c93902410d3629d85391561080e07a811d04060aaa065c0cb1569006e0ac801a868f118c4a282ec868714bc18d88bf09be0b242c0863109150cfe31c8c0c86670b24024432d82960482195c4cd08ba1fca190c2ed0902170210fc457099a0ab4279821f09050c6622b84cd09e211b43874317808e048218ac4f50b0a21ca181c14f05cd0bfe15780ed00b10bc625082df99de0a02168c2eb027e251417442a9829e0162152c2e905d608cc5d442a383f20a1a147c457051d070622b81c0851f27f407682ae841b00f402c401184220834008804a851312640bf89c91362240a140c48304fb00c40fe426588ba213a12cc33d09e5060602180930302090410582a9023d036e26f80db0635087604981208433093c17741fd894213c2046c043011a04820fbc03b0e4e05ec57e41c183be0ab20dec03b12521bc2001c003178e08644cd4129825209aa0bdc50b0f16143439384ff0f6e13d40bd86f100421dec04e8b6482f700bc1ef8b6482cf0a944e0415b84b6065c0ad8ca682bb2b8c090811b0b5a010c2ce412984ae09543b488590ea901a603486d28213096c57b406982ce01a207cc0f90a2d01a6366815d022a0424368817b022a04a40bb863b00421adc2ff81a50cb2151429b806908122f34282878082f705740fe811502121b440bd817700421adc2ff808f131e0c6c0de8b8b0cb2151428788b30b0e1ed20dec0210d6e04542f883bd05e622cc41c85870fde035c38a417b8ae607042ff8662821317fc58681290212164432e865f181618dc2be83528253)) (q (ReplayFast.packedGroup 6 0x92c3da41938e3600ec3a4416b8d9a047c00b80251689059e2f9847b1246119a0b2c46703f216aa09ecc0f109e059a09bc13f00b904b615c845708b20a44653818f04b603b417f884f0605049e22b82b901fa0bb42f6885f029e0ab418c82ff03ce27a208fc1650d99045e22b82b909e213cc17582e9024e1a5207ec45705720b7c17684f3024e0aa207cc23b05dd03de15380710da2034625880b7852611644e08219034e016202ec2c705d5005e361805d002e0014366875716561b443668017054e007c40385d7136e077202ec0b701a2017400b86cd054e03dc36381930b4503de33386e081a3001405b86cd00ba005c03282a7032600844a640b78d86005c3668b4500ba001403285ff011e1b3415380170cb215142b885611ace0bcc05b84b30d8902de047841510960bea02ec01716561b3200bc05d0d9a045c00b86d10ae6059406840178d86045c02e80050d9a293400b80f7054e02dc03240f7826e019416e822501ee0afc36087f700f603e435f829515ee066c35a81b9103d03e600f84ff161103de27f801f00ca17fc153835901ee03e43fb807b06a614a447f8661131e0f74179854515520a3425540f9854e17fc27f86c114b6229455483e70e22096c3e28af681ef0194153812c802f1b0c08b805d0d9a13fc00b82a701f1005e3668591054e001403285ff06b2023c2df86610a8a15a45e6816f1ace0bcc25584910926120c07b82950336074c4688017062605ac262821d187606e207cc0b711f103de2ff8591054e19842b4854506b21b3404780f906a60e5429488ff05e612ac07e8415002e0c4c07980f681f3023c07c835281df04f4077811a81f303d407c811f0086220a0c0c2f50651045e36180210da61b0c02e80050d9a071c13381170d6e060421f8a15117a129c13541818da214141208181094e268413587ef117a070c14a81af0d89070e3a381c30e8506060478a4d0fba19342e9826b02de08244fe8180838710540e1411784ce1adc0e581ff0aae1524106813705ba06ac08b420d83fe0e84042c01f10aa19fc042816f094a1c4436284c903a50216042827284131d0c3ad8295036d07fe1d086530c9a10f421985cf0c520bda0e5c1ab039615242ab81ff130a045e5ee811683ff072c1d081d587fa215433f8325010a12a413941cb942a0e843298c350c9a174c136843d0c960c2434c41c7800a1b342a68a171462193421e843f0ba617a4184826c838727f4047868b01f106be20a802f0a4a2dac61485a9033f221c49b418181f20604441405d80ba1aea0a4c5910cb9017636686c300ba0a9c00280650bfe2e2a0a3c3f301061dca07cc0f90419017602e814580421b0a02ec6bb0da6017400286cd074204062838175122615242ab87f904e62f7445e869f087e1a0207ec4910926120c2fd40f98292050205cc0a7189a11c202ec6c300ca0012029c04904ca0bba028c4c500a5001602e8051000a0aec36080b905890016002805100ba0a9c0d781ff09e100160028051001e03e206cc19f04ca05ca002c05d000a0a5c35b829101ae0364505403794c2197a002c05100ba001414986b7020200dc15d86c101732584366403780a2017435b82a71a0a0ccc03880fd0092117408080370172040201bc00f1632185c32e82ed0a721794261857f006e0da44f48121023a0ab44a7410180ba014415382c503862c645d48a1b1415001614e805100ba05640e182a70d9a040400284f28203051c24140058592117402e8051001e05640e182a70d9a13c40a281010e26337c3a9874902ea0aec002854f11860b043a34145801e104c60681450a7215fa080c6cd00ba056447681c2800b19742f28ad9055a040400289e883870144153805d058a0bb44a2845d03fe13ca0a3c00f09d9041636684ff0da103f6236825881af08f4151406b92c21da2028c6d301ae01743668051052202c4177823d0496051c368405181ae017436680fd0da2092c0828051038e0bbc02b84b1099a12040e1824b0b82133416481d480a31b3402e80d701fa1b44113805d049601445d482e10962133419082c90d65014602e86cd020a0e6c028833d099a160423a405180a2072c266405180ba0e6c366824b052e295c151806b00a2282c373889b0dc501ae22e805d049601641c1806b039714ac366406b9506170c10481cb00d504161cd826316b20412131c24b02e60a5c06c82278ab2089a07ec0d700ba1b3413184ff01fa30cc082414789fe089415a4105847a29fa07ec2a509fe0a5c61980d988ae0adc07e8a57055a051c2f680d902090a9627f82a5044a08f415ac84f08ba13342c08872854b30bc151426394761b02113c50f0735087e47686be835f0bac17481470d29067e22b82b9070213cc2f6821e82e72c6415c82ec80a312c4028410588ae0adc07e82ad0556098c08040d78da6017436680d70ab205dc3d486d1020a133446984a0820b117446b8bcd09d613bc17840d78d76041406b819f02e601243668457161d067e366805d020a11744a28b71054505ce36680b500ba05cc266819f1752273c4178a330ea5067e2c084b1098a067c3a94173816a11741648945139e2ea42408173035e1d4a0eac5930ae905ce22e8945054605d44cc41058da60414366817312ae1b620b9c6cd020a05cc02e815903aa1c4c14982ef0232082c38a862d1216) (ReplayFast.packedGroup 6 0x1aea03ac6cd006e00040108101000a01d435d81090d81059e07586c2829319242c885ff00d22bba09bc14902530014034877a8247247436241158e3a269c3af40eb8d9a03ac38886bb00120b0c14882d081fb0b0c09f814f128a01640ef80fd042101161b783fd064d000600283a1022a1b0c01b83a102520114091813702ce001430286cd006e0e8409480450246141c00482c30da61b44584800082cf1afc01b86cd074204a40228a330245011600283a102ce1c440b580050c0a1b3401b83f30d76011455b884303021b1209bc6cd026e00da0b5c6cd09fe1bca094c129006d047e16185e50bbe1f5417f4097858608044a24037812e1b1c01b816a80ff003c368403780fe00dc0bb86b7001203b606a8710806f05ac01b807f163200240768a770da103b6002803700fe2c6400482c3012e045436680ed145a28ec4a282010e2903b601b807f1632002441f403781da01fc58c800905861b3404b80050b3e13fc0cd87270cbe047c2a28a610bc217741018b390e2a05d40b98037162e18441a1844b11e1066e03f8b19001222a414b88fb0da501fe04b807f0d8d05de59e86cc80ff05dc35b807f104d05de0bb86cd02d605640048083161e265451a86be82ef05ac00481c714f2231a0bac15900760a4c428872682e705643898755052e23ea01bc727003600da0b5c005012e059e08a86c2824b190c0924097812e1b34075c5070de5034657980eb10e9030e0df8788812f001436680c301a2025c38b8c1d00d10516044809f03ad04962ef85f10c8a276204bc0d1018600140048125012e1c9a092c2c5181600da04bc627012d034606181450d9a0494068414581861b3409281448293233c002414580121b4c1628a7b0e21049660e800481871aec0618125000a09ec35f412582921b0a061c145082600243688241052a030c292802f036e30a40cf83488187051401183c1052a002420986d104820c6c0b3851b0c422b4c0cd812511be009c3d7828b018625920b3c0230d9a226c36241458292051435b41498da2052414b800904822fba0a4c6d10d6e00240b381490d7d059e0028605137d0526354828714160b0a094ca870009048e36386bb000a045452681230a8604a20a0c44b088104a636685310d6d048e5268009000a045442083f30da2048c37686b6824700240918297007627343aa4123800a1b34004877b0eda1d143f48573005e11343868ad30b0213bc4018440823f20640a4863903a5043602c81df0555039e37e82ee80131b34586800880bb2ac41a68b83044214ca004c6cd000a219c076805d0012310c0024009800a01a402e86cd02ee305c36880090d861b4c01284ef168e1fbc08640098da201740688005182e1b340bb8009100e1fbc2ec82550d82039c43883a90d91039e3aa83f10e91002600286cd09d613bc282850700121e2c3938799005e1054125829701ce213400a8b6a80bb001402e88670d9903b606986d080bb017436880d1023e03b4002411f8d9a141c40a8004821b0fc4372406b858e2d0a02ec00500d21b340bb86d1023e017400781290ef5017608f805d0da200143668b91021a002435f872710b201aa086c00500d21b343bd87170d6e1d1428d89610b4e1d6432f8d070f42151436388df0662048a082c9a704ae1d72076c0090da5017636680d1043e052c01d829300ba1c9a068c00500d21b0a028c22502e500660458006802f0bb415780ed11ad0016068801700a23094002401781a21b34028816b002e001400c8167020a04340ba89110fde1ea40ba81670ece1e5c59881f8821b059c16180b50da21c4422c810d08ae096c0c78141029e1a6a086ca3b08020b0c38a8add06e90066002805101a21b340b580170032140c0e1801681fb04341554019816a070c0d58175053a1fbc48881cb041204fc0a7805901fa1d9c00c879681fb116407e84b10eba1334038847b08e60f3c233835312661d6a104c28f0397090c417876704b605020e1c6bb05221c4209ec2c305a10346028816b002e001436681c301a205d44fc81750fde04f436f81670dde285c3d586e505e607e42d086b5048605020b3c2c3105e0ba209ec2c30279034635b86cd0386005c14981751745015e05b80d100ae01c40b384cc8387070c0e586b700a205ac00b800514f207fe4e286c0838705ac00b81cb038507e6161801905cd072e0e586b680330b0c09f814f0031079e0a7814083bb01ec3fb85a08397005c0e3c2970d75070e161813d05d208f436c413d82960baa028c051027a1b4a0a3c04706d504f60b58017054e0f1a028c0510da504de0ba814680a3014409b86c7000a10ec3848c4512c504de02886cd026e005c0b58aed000a05d40a3872e826f005c0b58137000a305c38d4137852e2732028c0510da5035616180d480a305ac00b82a7038606ac0e381cb026e0a7402481c100a204f40e9c3530afa185a09ec2c3027904de16182e9026e25120e5c6cd0386005c0b582c302ea1ccc46941c7802e05ac57687108387005c0b586bb05860ec4388413d868e118c15440e7805e147409e80e683730ae422b848309e201442c08873044a0bb40d3c13f055105ae0b586cd034e141c61986d2834f05ac366811f002e2d140bb81a7186604a60948726834f1284275850503ba115c01881a719de092c38c41af8be62a7a0d3c4a1059e)))) (q (q (q (ReplayFast.packedGroup 6 0x5c4310830116020792106c02101161b0a0bdc62102560c0419d81c702f60c6a045cceb0c4e316c368833b025601a418082e10152088c01fc1c70aba0fe449b40278da6008400187110d8633ac01380e906160c04095802701d20d64034803f00f6022c3fb800703c205fc3ad8715036e0bcc192402786760bd419b81d7044a0f2a001c6b700421b0c0018ad10e22188409583a1060201a401381cd0e4e1e2c27381e5924a1f043b482e104f201d40f28352839b233c35d86c50a96156c5ee82f90649009e01386d2824b097c1c982390156326c0928078804f04ac3888069000630940e6817703ae0894368809304c6107c18d835310960e5404583b5000e0834013426381261c44310812b06020e4c13182390581024e0e580930085098e2a287dd0c420b041a282eb0d89073661280030e2204ac1808359039a107c18d8263053e0e5c04583b8853f207c14f80d18c420c04003819d03420342131c62102560c04170827911ea0b341a9808b10950736180871106b2207c612806900062b441c981cd04c605bc3f7829f011602ac03c80f10eb61d9c175caf10e290a7e0bf8006847304ac003808b0472010a131c12b00d2085c18081b705e61b4465d86c4839b1884095830105c209e41cf829f038e05fc2c4893702f708e414740cd879e1d6a01bc95504c5000e19d85450f5a1c44001833b0a8a008418486210602233c39389250ed201d4004c23102f60022001c40105ea0bdc19d801f0e2218840958301006e0bac0eb822502fe061c4eb83cd0f4a0d4c003844d039a097c3b485fb1346000c2db80cc861301a4467877a8607052417b82f506060c241f8441d89060c043e084a105c20d5c018829f0a4e137c118845f063500261148008880f087c1a943f182de2c441a943258a220c920b9c1730da10fb648f86ba87bf08ec112835280c7104c04782f100c50f6650388ce842f085c368418b85c22e74244838303150d163228344842f34fc10b43d799d608ea1e8c5b700850f3619d82f503ae08940bf83cb830e275c0a4812b06a6001c1958c4301160ef2001c6210602139426f81a30a7e14ca000c00300010f265a9800085130a2400043c78ba20002111c223000109e613c800082a7054c000415582aa0002123c24700010cbe1978000837706ec00043b187da0002054c0a9000101de03b8000846308c400043af99e200020edc1db000106d60da8000817b02f400041e183c200021d4ca7d00010e964b88000873f2c14000424d849a0002064c0c900010e6e2138000871b1bdc0004381926a000219bc33700010dfe2128000833b06740004187830e00021bbc89f0001060e0c18000800b00144644371913a00021b7c90300010dae4dd800086d315e400042e385c600021adc9fb00010d664e4800086af0f34000434d879200020bfc17f000109be13780008323064400041e983d200021a5c66d00010d2629a8000868f2e6400043458d620002063c0c700010d0e3d8800084e309c4000433b9162000217cc00505f10ce61cf800083e707cc0004333927e0002198c72500010cae37f8000864f00144f943218ec2000218cc35b00010c4e1d7800083cb0794000430d87be0002184c35700010c1e1a2800082f300140bc430597e60002181cb8900010c0624b800085fb2aac00042fb9526000217bc51500010bd647e800085e32b2400042eb90f20002174c68300010b86289800085bf25ac00042dd97f60002169c9e700010b3e4be8000859b252400042c58dd60002099c13300010b063578000857f00143ec42b586760002157c44700010ab6256800085531b2c000423f847e0002153c95900010a9619c8000807300e4000429591ba0002147cd4b00010a36689800085170ddc000427b92ea0002133c86f000109965b4800084c72f1400042599642000212ac9f500010906002834a84772af400042278abe0002112c5670001087e2b28000843b12f4000420d896a00020bec17d000106160c280008413147c0004201860a00020fcc56d0001075e2bd800083ab15dc00041d3860e00020e5c30d0001071e25b8000837f12e400041b7897e00020cfc4bb0001066e24d80008303126400041778ade00020b9c521000105ae2b5800082cf17f4000415d85fa00020a4c301000104de2918000825718040004129800210545644125825611a2084c5a911c504064c4894481a3246429984e8813b000431084970c02144c13c88790ade0c6c4e48949103e23d4044809f106a10b41a9408588f60cca021c0010c021caa01fc0010c021c041618b19023604840398043007a00fc003825f01a101d60008601072a0732034c09d0001018e00081590826180404782c30236023440b815d07ae018c24340378002125c458851510f20172004c0011a1223f2002c4a30003000401b800500ea310c034400180021b1c3618711010a00240808aed02121b3401d8037000a01d400486c912be310c393878b161e105415b8a351382049450d410980021b341e08871161e0762080c0850e2209d405a86cd00122b9c5878a8c80b700ec1498409112e029c02d85cd027103ae62187a4810b00dc04284010d6d021635b8037125201d600080eb0d8e0024002814901d604dc07581290e221b340b380210d6e02142778074810b1b3401b80010042040435b81d5010a) (ReplayFast.packedGroup 6 0xc0c9880b029a095c438875c80bb0574388805d0da60bdc09080cb02960a4c01d809f05de03540cc8250813f032c149814b013e02cc36880a9011b052c161808d031902ce01d8003029e030204fc40f01710176369815d02961c44149805d082e166c059809f0da2316c0c6c29305ae1884516823304862a7c1f28b8c8167052c059405d82ba2a1c38882930076000c180814d036a216c05382bd00ba053c03b8194829b000c0d2878e828f0a2c1a941218c420c04262814c823b305c0c640f585ae096c0f380da81e3051c59c40998fee1d7204bcb67013d011e15c8b190efe1c6c023817116821df2023c15705722c6407a8a1f06a6011c04b8121023a085400a80f1013106863fb876882bb000c47c414782ae0ae407a8a1f06a605741b98146833f2954369418d84921e620abc25b0572055a0c5cba9081a062a072c1f302ce075432c404f81ca026a018c4a105c200c41be82ad0632013a0c4c3a70d8d05ee14b824b17dd059648f86d0829f1c6c48f8796827f2c64244845d128a0a8a094c40d08b6122206dc097145900c601880da82372dcc36840318bbe0c0425083330061036e24183010942036a086c9170d8104263ee875c8203000c48d86c281eb075c1128353057201d2077c21d037e0bcc2a283f30872130455140e383e6059c163865c819b05740cf40cb89420ab414040c182960b0c001808d018201ec04387f7000e10843ae40c182960b0c08d81210e1e011c01e80c1098e13141a980ef00b1030624180310a4d02a62a98334813f000c363408b80ca1b0a03ac0f50406053c09f810c80bb0c0417b805c80131d44161400380121c44001815480b724943af40038c4207cc001812b072a2c4c138825f00b6001a034c83d0d85016e04883ae806b0a9c09583b90e7e00d40714037819a0552006ca4d0e2500260048711001a00dc04586c3107a022c241800306021284170855d09be016c18d82f5031a04a202dc0030812062201bc00d00121c4402d86d1011600da02dc48302560c0425082e104f205dc1cf855d09be00c41ac828902f6001a013c24706b2075c1a9400d8e22022c004800305260034209808502b20704177828f0a2e0464001829301160304080400d80121c44045800d004e22dc0048711001a009c02d808b01a1016e241830105c209e413e40278256000c02d829309060c0412d807508ae1b3c5c7809f014605945ca400d8da61c4400480c1000604ac02d8ae70636009c00686c104ae2f8c2fc80a8804f0304034808b042e000c57380cb004e07fc1618a528183000c149841506760bd40bf8187040a081c4eb82e70696030455a40d18da2247c48b8714819b0b24244409d88ae0adc1b240098e220024369809d07b2000c209808b0c4204ac18082e1065e062418d84e509be03340d185af0f7102761ec808b0256027408480d103130b84180827901161884001812b014e0e4c1ea8295103e1a8c1908353031206840ed41098116000c095840901a3233c18d8545019902760018149082a042419d408b8006032405e40098da6000c3888009013a1b440458ceb06750276001812b013a0e7c0bf88a4811702f401bc83b0d85002636987110012022c67586270c0a04ac001805b0076188419d831b006e247c06687a3119e11342a5855b17ba1232066c2cf07f20b3201bc3010e3a07242c08c5b0662137a004cceb0e22000c095805b013a0cec18d830106b22b9c149881f0012051401b80d08013310c06a40038d6e008436187110006002435b81f3049a18841808025032207042788581019a15140ea81b70da2102c0f241b78006002438881c1032207cc126814905ea0fe41a98c0b11fe0b1c00a8094819b07cc606406982560c04250817706ae0f1a004c6b700421b0c06680030e2201a410f8085038206dc3938009038e08c40dcc4e70f1500260348727067600243c584e70f8106de3888069000602140e08353036e071c0dc891f03f21b420dcc54506a607e410b86d1122e193438a85d316a206e20e3c2f508220fe41a982f106c2005404a8b19091d06de3888003010a0704147812b00d2188418081c7036e05bc1fc826b04a60d04139807b077a17c4024807108ba133c5e7421f8e2201a4066801f8802007c35d817104d60f3c2ec86c5051a0de2066c0210d86000c38880cd010a0704160862106020a3c09581b702de0b7c1ac89d70fde207c2fd84570d8103360958711000603340eb82250446087c20e878b06a62e9c194839508f60bcc58983d0843f000c612821f0d1e1c44310812b06022c4c2fd825f0126001a111c22503ae1884095830105ea05fc0c389d706a6001c23d89ae843f11ec1a940cd80d2009c180835906761884095881f015217ec239847b08ae0a3c0db899f02de0332013c62102560c04393802706b2207c05485fb08e611ec22b828f133e1c52054c39513ae099c0d0817f12320d4a013c54503ae08943ee835300ea1c52001c71100061adc0548026841b297c14d40a9804207cc12686c30152087c0ea80250c420c04181821703ca06c60b881b083cb008438c8353059601d466a40a9867603a4185803f83e604ac1638660804f07cc1b48c0c80130cec095830105c202a401f82ce80071adc00187110042009c106877b00d21c9c0f2878b06760cac00441e5825600843bd80690e4e)) (q (ReplayFast.packedGroup 6 0x4d4046804908961c2423b843b05a60262046c01501c601a403e8c17022501a635b8069002a0fa40714069802a003407181f300d20124146870f00fa11542844069880204d40348be90e9501a65e18380809f174c532400d8d6e00343848612807f0c1400a400d802a05240278031001a0a34368803f0fa20e8a01fc00309ea1614163803f04b207541b58d6706a601ec0ab8cd4801b00c40278bb50006003427c86be8063052400a82090061013e00a828d0e22269c02780030fa2183444680538dce268c3af404f868616dc034403183e605ac1c482dd067e027a00ac0150da500be058829100a5009e00184f507f6181c593838f0b062cca00ac015005e009a012c15900760a4c08c8459010a0bbc51a8233048625141f28024804f009c0624001826e0a5c000402780060234013830706561c440ac8293028a04641778a35006100be00a802701820622000c02f11de000402740c186e20524060808d18b60cdc1eb818713ae09ba060c08d004e036406d80c1011a24aa06dc08d004e0d8c4958a0081b30cbc36840cf97520b944704015802a03160c4802681831e5c51e87a281770a1c3ae4015811a009c208814904de0bc42fa839700f6025400a80fb0475023604686d2814710540a480a2811b023401380c506e2052421f86530a8a291411d40a384120e6a046c08d004e028c37887d11251028e0138c250d6d0236046802718561bc2046c08d023a009a046c027070200b603d873c804f1b4c013808d005a028c4958164816708a418a402d8006009c04680a309fa2c6416b802d0d8e293c51640a3814624ac36880b3021a036435d40b3814624ac1ec40a3800624ac368841716320b5c0c182c3005a1c6c51680db0466251438a813f0c5a2c5c46787130a8a0a4c16c80a312421be40708213164e04445b7408d811a1b4a04bc2a30466251422e804901fe1332046c027016606ac05d891f02e202343778911029e10445e482f0811b05c41f0808c803b115c00e408d865e2e9458c87a70412055c12d808d003a025c1a940bd85ae030205dc0bb01e206ac14e813c8167009c38880bd0d762c641ce86270166046a05ec71116320b5c05e80bb019b1b6438d80db019d030606d8b38817704ac0a48411066e0edc2dc83b481670a445064027804e052c06080cd016602ec01d8727124a1da415c8a748177009c06080cd16ca02ce1d0814b087202ec4fb803b0a0202cc05bc003052600ec07c80b681db188c053840f15c2333a066c71101aa009a060c0c101961e62016c14b058600b2060c0c1019a03b415c80cb0f4d03b607680cd03562d0c065814e81db2e94066c0ed05720334368855301fa03ba066c0cd0296283a076c0ed01ea1b4207ec0c9021103d607780c90d8d03be2a9871b0292105408540ed82961b5c066c71b0197105404782f08183052c16186c7005b04ac0a48415011e0dc41a5831710960e5c1b783de802f0b9400b4027805a067c01340bd858604dc11e83770522073c0cb81a706e902ee0018607155e174c5ad402d805a009c388807500e61b4a04bc5ef0bbe0952046c25b057207b432181eb0a7a28bc17f89e903e101d615c829102b6069c4b3407388722842016c027005a1b4c15c82b101e900b63698027005a0a7416b80db00e60b0407e4073857201d407e834e805b0ddc039808d0bbe16b4016408d826e0ae407785ef0bee186c04f4027804e1b1a016c00306ee08f409b87d5005a047a039c377026e075c066402d835200b2013c0970e221b4c013819b01760524146808d00e601ec07d82ae8177052409582df02ae0ce436040278292009c146808d0b6e01ce09583bd058a17ac039408d803e004a039c0030572063c039815e804f023401380b980f602ec0ee40278292009a04fc18106a5009e09583bd0bea0e5401389d6812f1c4436981490672025c09686c0812f0d0c09b81490256233c2a2813304ca00641de4069868605240958068811b1f442db838080d30c4c1de818513ad017629c823e80632514012c1030146054200ec2b9002d000e001871102ba0174018834700d1000e388815d00ba000c0188275004a00740c880a9011a095c3c6408d81061342043cc17015100760f981670c42000c180825b10e20aec00e402580620094388815d00ba021c046821703621aea046c031058e07a2043c025010e1b4402a805d0d75021e17b82c702ce0c041b482fd05f601dc301817f126e00f4043832c8117297c38d40558a1a2bf2018c08d0e2205740018055011600c436886c300ba20ea046c0550201017605e802f061901560ae871100aa0174369803b000602340628118811b0a4c00186c70106339c0ac82ef048608ac4a2405d80aa0574388803b0006025c3cc872701061a8457381a080ab1c440ae82930076052c02a808d00ba082c06a80d1017101760ae8711007601740a58055011a000c04f80b3017307dc3e040b3829e10e4504409f8e22052c149803b0c42000c16182e70486251454f82d9131217cc20c84650a4e136c141408d852618840fe8219035d015602e815d0e22027c369808d07b2052c149862106020b8402a831b09be2be417086210602139426f82210526093c2d88a9f07ca17941664055852600ec053840d0316015447940a98f4e064a046c003011a1b1a04fc6d302ba03b4543871104ea) (ReplayFast.packedGroup 6 0x2041d6809913da1104211845108921a74353403f81c604ac2028393077233b403d803f18b61fdc3b482b9054a1fac1cc87548057000c00a800900020c740c8802b008a1c9c36c8a9100861b1a022c02b0012064402286d30c4e012202ac0e900be1b92024cc450fd6193c22186e50e92268c05d40458056064400a86d300060024000831d0087000c3138393080a04ac2c2844108960f4c3808ced00da0252015c0030012064400a85850b3e0b5c58c80d70e4e189c220844b019a009e1618b19000210141c9801f02a6121c1218386803f000c18e812b080a0e4c0a98ced007e09ec1a984530f9e19ec2f38160802b0024368800f003e0054015840d02b21b440008027175a123c14980a7070623ca013c1730496009c0694015803e0024368800f002a00ae3d2871d02e6092c0134015803e1b4400a86bb001205cc125803d0012003c0158009004d00f6000837e802b007c00486d10d762c640b98015049605cc00780270de21e6404087f70ed20ae435482da804f189c32788cf17ca0d742a285bd0b021104211867c803f002400f800302b202d4368882f001e000418e82d7004e1c9c51687c30e21009e417890c803f000c368882f0012000418e801f01d2206c37186d907ee05cc17183770dca0e3409587cf074a114c1a9401f80061b44000801f0f02009c38e403980061b4400780010f161c9c013c4fb004d007e001801700121b440078001063a007c27d80270e4e1b6431383b313e2233c5f48bdb0e361c4c1938405028219ea013c2a912f20ad200fc0010dc61c6403e82b50fd609b41c180dd0e8d005e00480d70d7500560958405072633b4244803f08a6066c006c17d064100260048059000613d40224009802a002400687110da2000c149803b00ad0036004800115a2009c38880170da2007c3788a5f037a003200fc43f138627dc3298625001a151402483a90896319a00bc0090e22009c00f87c1002e00e445b401f8da2002400b80390026007c03986c6802f116422b81270572096c00b811680730004148817304960bbc18781a680571bc45f48754804f0004013802b174e1ada015c78b184a1b8a013c00900022b4436882c302ee20bc1768131034e12c42e084cd06da2eda006c727184a1b62004c009001a305c071400d8dd2002636380090e2200340018001063a309c01d802715ca015452385d500061e043a0875a804f000c000831d184e059c013895f0f7a1e8c0b58aed0b8e016a013c03b02ce00043c4871902d62bb42e381711a81003600180090e220004568800d1026009c00a400d8006003427a8027923a0162006c29103e60004368817302d6092c1c485c5070a019c17740098d8e009c388800d0012000c000831d184e2a64572891f008500260068711007a1b4c001858503921b24001860d0b0a32442258001188600ac004831d0726188c1ed827f015a251417681a7033a00e2006c711001a010c0018001063a309c02c895f01d6000c000831d184e257c3de87a3124a1d7c15c8b4280b3000436240438006000418e8c2701aa310c3c5895f0f490036006803d8006009c000881315a207340d88726801b1b44000800d0e2200f4000841f00122b44417812b012600fc133827b06a602e4425403f82560f0a01ec0090072188c1c98177105e04ac0cd825d03c200f201cc0010126006401c403d82fe0ec413d819d042a16340d3803d085e1a8c02c8765025d00e6001862307260c740498043000e074c40f81250156326c04f842b00f1009e01c80270d8d00e600180010e2200ec568803189ea048a015c00905a1009e3a880030e22000401d82910da205cc12586c512be0ba403a86c90d8204ac12b87f704d601ec0b783a5072604ac049899d03a6207c00380ab06a603cc03c4015868e1b42006cc430f162e9c3784001804e01a40068159082e00540718191000209d401d829307560aec03f802b0152020c3508715045e00c2015c003001a009c1b1831f052600ec0ac841700d200540718191001e07cc22c807105de00fc10d8aa504a21c140158bd10402026a018c00309ea18cc2c28b2708962ae42434001804e01a400a80e3032200041698b9b1472337a000c003001a009c0ac841700d2005400080e2804f000c006801503e6059c388803b0526009c2cf8031032201c40248581089600fc01c806b03de119c1a883490cb2130c163854505de102c0988aff0e3501ae14980a7077e08841424039802a059c0a48415177600e4233403f8286039a01cc29303e6059c1c9810f076204e2018c027001a1c4401d8275002a00c401c803f00aa021c38d82a110e2242408a403f8322005201cc0030062181c0a580ed03de21da018c0150742052420a803100720154001803b03b21d0438a403980060a4c01d81f3057623144984031802a0dc40a4816706d200e403b89d705662e5a013c003001a1c4401d801501ee009c01d80150062064460b80150f2e1c6c3d382bb007d00c600a806b02961e5c076835e804f00c4368400d802a003435b808d004e07cc01780e30322013e169820c804f003435b808d000600540c880e300d201f403f84f50b0a022c1fd8099009e2ec4013409986aa1552045c07d04da0414045408d802a1adc071807d05a6222a034c01501ca07cc19584071819003635b8069002a003407181f300fa))) (q (q (ReplayFast.packedGroup 6 0x3418380610012000c1838030801b1b441a386d30012004c0068011035620ec00240118022003400184f50032000c0048015063a1ef4388401580120e04064871c801b00240068013805a023a006c00d07ba1b44030834b041206ea006c00d0026000400184fd12fe1b0a006c00d00230f9c1fe80110e320e0438e4011800600241fe83070d8900360028013001a270c4c285d304d607ec50a400d80221aec00480030da2032c0b9800d0d8a13ec00f400d80060024065831d025611b41c98409052a028442583c9001a001a009c01100061b4400986c9114e002436880a30d89004e001800901460c740bb812b08da0e4c20482950142212c1dd8007051e12bc23981e2802300240958c430b7e183c36440098d6e0084002c6c30003000c0048001000a00440ac8711007602dc29680150006056414982ef016e0214000816703e603940098071013e01742614015802a0a4c01d8459004a035408b88b6802b056414980b700761164324802501aa045c0684013882600da008c0050012000400886b7003a004c2cf8015002e006c02780e2803706e4393401788b200040c8801b0f1601f44d180bf002e1da200ac02f073a02c44b3801503e62264083401d80221adc00e807d13461fac3a182d30ea9007600880e30da50046001801309ea000400480050022007418e83a70d8e02bc00fc0190d91007638880130b3e0014004839d07da006e04b8002802b08f4058829105dd004e0048005002a004a00bc13101390056000801106161ada009c0050012006c36880031632000400881ab002a249440582530bb20074009875b04d2005a00ac82f05450046001831d103602bc02a40058006002400a84fd0022007c0138afd0006009c2c281ab0c0e000418e82d703221e2c5d98af50ed218cc27b8669000a112c5384027804e00a43e082d303e900a6001800f02e213f4510875516620ffa013c1910f8220bc0c88159004e0ffc3aa40278c161a4c176401f8006004400a8009003e02cc001801f09fa009c02c804307d60062013c00302b213f41618a530e21007e00184fd03621b4441783ff0e210046001801509fa0004008801f0b0a009c11485a50a8a06e40b381f30cb1009e0c886d2803f002435b801f14be000c004801f035613f407189250ed201445be401f8002030c0c887c1105e0a8c0c886b700fa268c05f876902620912008c003002a13f400080110782206c00cc7c5000500460018001002a06ac31380090022167c593852d0e22010c62d844b0b3e2c6400f802700321d7c43187dd0a8e108c2a8867c80330b0c0ab8a1f06a6051c1338019062d007e58c81ab000202f40238b388023000c00a84fd0362004200bc75b002e1d7a008c0030012000418e871100220f74074881b00aa1bbc311812b072619ec0e2882f02a6114c05582a306a6091c04a87008023000c38880150012000418e805900221e8c31180291632007c1198243128a1d9422d81c50b2e2ce2014c6ef00fa24ba00fc00105ae2c641618a2d003e1e5a008c0030002189c303831d105e00441518b6717b6014c467802913e20c9c3df86e50cd2112c33d402980fa02fc0988016802320bc0bb825b056e29fc1228261033a0a8c43f80cf0faa077c0b78187002208441558273000e0d9c0378c44802f000c27e8b3902562b5a00ac0030012000400a80170066161401480390066000401d802b07d60f8c3c5803d0efe0aec683402b800600ec2c2800100560b54457803d80061d1c58b875a805700ac00140298012005400b803318b600a2019c6d102f61aea014c00302b20644014804500061614000803300731c641f588ae8067000401983eb0d8900ce001803b0c4e16140008b27089e2904161854713ca1a643448179115e1d1a014c1910da200a4393800300021b44014871907d6204c0ac86070c4e091438a886307220afa014c003105e05dc0b982b501ae00ec14b837700520e341c181cf0096083a00bc0150036005c00180010782206c35b803301c60b4c4d18ad50eb500ce001800100572b543c540178036316c00b401b8da21aec004803d0e21005e35d8003000200541e0881b002e06442c2801b115e1e2a00dc003002a005c00080090b0a189c593844f0036151c4f286990d1205e4015800300020f0440d828715aa04ec371402b80061b743a3807d10ca0fd200dc23d16320b0c0e182e6802f000c0048001002a0f0440d86d1002e00e400d871913e2233c2018437088a090200dc82f02ee0024000817305520ad41bb803d0b7a0e0c00d8a190081006e001812b03960e9401981d10b1500560018009002a167c015815900361c745548b170ebe00fc1ec82d50f4900fe15b8a40803700fc35d82970076006c62d804902b201340c9875501060b4c674404d80062c5c51c875d195a1e6200dc00318b6000418e8c27003601343aa401b80360552026c12b009a1faa024c00302b2038c393803b052e1d5458b87690fd60ae411b807b014900fe0018159032200fc022c1750e4e1d5458b8693148100fe01f80438006189c5938bdb0a8e279433e403f83220564161803f14821c9a01fc59f00c60b0c0ac82d714821c6c5168129128900ae3648003002a1614004802b007e1adc03e826d0bae0fba01fc00101c6010c01f8c5b0e4d010e00184f50b0a015462d86f10f32) (ReplayFast.packedGroup 3 0x2441e4807b025609b42e9864d04e615140b781be800300440d5800510760024001800d0da20cbc00884fd035604ac13b80050826205c1538ae3076e1a2c44a8007051e00044bf8009044e0034209812b033a0d340f18c090b66123a000c0010532004a008c6bb0006004427a8a4d0006002418386c5001a04ac13b8413102e0a9c38083b707721a2c0038aa905e60a3c1c5817d07d60c8c1e2816d06da112c38140118d760024006812b082600440be818512c9004e004800d082604ac40b870100690046368817300120034095827708260e94190828f16f10036001800d002213f4002822d0365004635d80030012)) (q (ReplayFast.packedGroup 2 0xdf420b8163090a0cf418f400b801600240bb823506b5002e3698009000e000c0058607092a1322003c6c70003000403d8007000613f406f40078006000403d800d000e003c00886d0800f000c003800100f6004627a80de800f1aec00486d10002022403d83a1000e0dec0638310800f00240b980010112) (q (ReplayFast.packedGroup 1 0x1fb40b4800880031b441a380010da2001403287110016246c0d680090006001c011800d07c6106a005c0010e22001403286d11236002a006c0090006) (ReplayFast.packedGroup 0 0x5000220ec00380030c0e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479010 : (runProg 6 (evenMask 217) (s2479010,get4 s2479010 0) p2479010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h26 h28 h30 h58 h60 h64 h90 h95 h110 h128 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u37 := Z1871
  have u101 := Z1872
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
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479010 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1105,(R u60 Z2242 60),(R u121 Z2980 121)⟩,⟨(R u26 Z456 26),Z1375,Z2470,Z3420⟩,⟨(R Z647 u69 69),Z1752,Z2659,Z3971⟩,⟨Z902,Z2056,Z2806,Z4106⟩⟩,⟨⟨Z180,(R u71 Z1174 71),Z2276,(R u121 Z3040 121)⟩,⟨Z523,Z1447,(R u121 Z2532 121),Z3689⟩,⟨(R Z704 u110 110),Z1818,Z2686,Z3993⟩,⟨Z958,Z2117,Z2863,Z4142⟩⟩,⟨⟨Z289,Z1221,Z2346,(R u121 Z3144 121)⟩,⟨Z573,Z1536,Z2593,(R u3 Z3907 3)⟩,⟨Z788,Z1866,(R u101 Z2742 101),Z4016⟩,⟨Z1004,Z2170,(R Z2909 u128 128),Z4163⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z1279 121),Z2421,(R Z3209 u110 110)⟩,⟨Z595,Z1644,Z2642,Z3945⟩,⟨(R u65 Z840 65),(R u101 Z1934 101),Z2781,Z4058⟩,⟨Z1054,Z2225,(R u121 Z2932 121),Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1122,Z2253,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z470,(R Z1390 u95 95),(R (R Z2484 u110 110) u128 128),Z3491⟩,⟨Z653,Z1756,Z2663,Z3975⟩,⟨(R Z911 u90 90),(R Z2061 u103 103),Z2833,Z4110⟩⟩,⟨⟨Z184,Z1195,(R u101 Z2316 101),(R u57 Z3110 57)⟩,⟨Z531,Z1490,Z2560,Z3754⟩,⟨(R u71 Z742 71),(R (R Z1844 u4 4) u164 164),(R Z2695 u124 124),Z3998⟩,⟨(R Z969 u67 67),(R (R Z2140 u58 58) u170 170),(R (R Z2884 u64 64) u184 184),Z4147⟩⟩,⟨⟨(R Z294 u69 69),Z1225,Z2353,Z3158⟩,⟨Z578,Z1546,(R (R (R Z2618 u19 19) u35 35) u179 179),(R u3 Z3923 3)⟩,⟨Z795,Z1870,Z2758,Z4041⟩,⟨Z1014,(R (R (R Z2195 u11 11) u35 35) u171 171),(R u57 Z2920 57),Z1014⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),(R Z2432 u103 103),(R (R Z3232 u64 64) u191 191)⟩,⟨Z599,(R (R Z1654 u95 95) u128 128),Z2646,Z3953⟩,⟨(R u65 Z851 65),(R u101 Z1941 101),Z2788,Z4063⟩,⟨Z1062,Z2230,(R u121 Z2936 121),Z1062⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1126,Z2260,(R u57 Z3012 57)⟩,⟨Z481,Z1425,Z2488,Z3613⟩,⟨Z683,(R Z1760 u97 97),(R u60 Z2667 60),Z3980⟩,⟨Z944,(R u57 Z2076 57),Z2841,Z4133⟩⟩,⟨⟨(R Z188 u67 67),Z1209,(R Z2325 u110 110),(R u57 Z3117 57)⟩,⟨(R Z541 u67 67),(R Z1497 u95 95),(R (R Z2566 u58 58) u178 178),Z3823⟩,⟨Z758,Z1848,Z2700,Z4005⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),Z2147,Z2889,Z4152⟩⟩,⟨⟨(R Z298 u69 69),Z1231,(R (R Z2404 u15 15) u39 39),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z584,Z1557,Z2630,(R u3 Z3931 3)⟩,⟨Z799,(R u101 Z1901 101),Z2767,Z4045⟩,⟨Z1019,Z2217,(R u57 Z2924 57),Z1019⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2439,(R (R Z3259 u95 95) u128 128)⟩,⟨Z631,(R Z1658 u128 128),Z2650,Z3958⟩,⟨(R u26 Z875 26),(R (R Z2034 u8 8) u39 39),Z2793,Z4071⟩,⟨(R Z1072 u69 69),Z2234,(R u121 Z2940 121),(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u71 Z1161 71),(R Z2270 u124 124),(R u121 Z3036 121)⟩,⟨(R Z490 u90 90),(R (R Z1442 u90 90) u124 124),(R u121 Z2519 121),Z3665⟩,⟨(R Z700 u110 110),Z1799,Z2679,Z3987⟩,⟨Z950,(R u121 Z2102 121),(R Z2855 u103 103),Z4138⟩⟩,⟨⟨Z247,Z1215,Z2341,(R u121 Z3137 121)⟩,⟨(R (R (R Z569 u11 11) u28 28) u140 140),Z1529,Z2589,(R u3 Z3897 3)⟩,⟨Z777,Z1854,(R u101 Z2729 101),Z4011⟩,⟨Z999,(R Z2166 u110 110),Z2901,Z4157⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z1248 57),Z2414,(R (R Z3205 u110 110) u128 128)⟩,⟨Z591,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2637,Z3940⟩,⟨Z803,(R u37 Z1910 37),Z2771,Z4050⟩,⟨Z1023,Z2221,(R u57 Z2928 57),Z1023⟩⟩,⟨⟨Z436,(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),(R (R Z2460 u64 64) u176 176),(R Z3263 u95 95)⟩,⟨Z638,(R (R Z1737 u2 2) u33 33),Z2654,Z3963⟩,⟨(R (R Z887 u2 2) u17 17),Z2051,Z2797,Z4075⟩,⟨Z1077,Z2238,(R u121 Z2944 121),Z1077⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1112,(R u60 Z2243 60),Z2999⟩,⟨(R u26 Z459 26),Z1381,Z2479,Z3470⟩,⟨(R Z650 u69 69),Z1753,Z2660,Z3972⟩,⟨Z903,Z2057,Z2807,Z4107⟩⟩,⟨⟨Z181,(R Z1177 u95 95),(R u37 Z2278 37),(R u121 Z3041 121)⟩,⟨Z525,(R (R Z1469 u30 30) u157 157),Z2541,Z3743⟩,⟨(R u71 Z733 71),(R (R Z1839 u35 35) u164 164),Z2689,Z3994⟩,⟨Z961,Z2126,(R (R Z2880 u64 64) u184 184),Z4143⟩⟩,⟨⟨Z290,Z1222,Z2348,(R u121 Z3149 121)⟩,⟨Z574,Z1540,Z2594,(R u3 Z3909 3)⟩,⟨Z790,Z1867,Z2748,Z4034⟩,⟨Z1008,(R (R Z2191 u35 35) u171 171),(R Z2910 u128 128),Z4164⟩⟩,⟨⟨(R u71 Z367 71),(R u121 Z1280 121),Z2424,(R (R Z3210 u110 110) u128 128)⟩,⟨Z596,Z1646,Z2643,Z3948⟩,⟨(R u65 Z843 65),(R u101 Z1935 101),Z2783,Z4059⟩,⟨Z1056,(R u60 Z2226 60),(R u121 Z2933 121),Z1056⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1123,Z2254,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z473,Z1391,(R (R Z2485 u110 110) u128 128),Z3521⟩,⟨Z679,Z1757,(R u60 Z2664 60),Z3976⟩,⟨(R Z912 u90 90),Z2064,Z2834,Z4112⟩⟩,⟨⟨Z185,Z1197,(R u101 Z2317 101),(R u57 Z3111 57)⟩,⟨Z535,(R Z1494 u95 95),(R (R Z2562 u58 58) u178 178),Z3756⟩,⟨(R u71 Z746 71),Z1845,(R Z2697 u124 124),Z4000⟩,⟨Z970,(R (R Z2141 u58 58) u170 170),(R (R Z2885 u64 64) u184 184),Z4148⟩⟩,⟨⟨(R Z295 u69 69),Z1226,Z2382,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z579,(R Z1547 u90 90),(R (R (R Z2619 u19 19) u35 35) u179 179),(R u3 Z3925 3)⟩,⟨Z796,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2762,Z4042⟩,⟨Z1016,Z2201,(R u57 Z2921 57),Z1016⟩⟩,⟨⟨Z386,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z2433 u103 103),(R (R Z3233 u64 64) u191 191)⟩,⟨Z626,(R (R Z1655 u95 95) u128 128),Z2647,Z3954⟩,⟨(R u65 Z853 65),(R Z1957 u110 110),Z2790,Z4064⟩,⟨Z1064,(R u60 Z2231 60),(R u121 Z2937 121),Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1127,Z2262,(R u57 Z3013 57)⟩,⟨Z484,Z1426,(R u57 Z2490 57),Z3632⟩,⟨Z690,(R Z1761 u97 97),Z2674,Z3982⟩,⟨Z945,(R u121 Z2093 121),Z2843,Z4134⟩⟩,⟨⟨(R Z189 u67 67),Z1210,Z2332,(R u57 Z3118 57)⟩,⟨(R Z545 u67 67),Z1498,(R (R Z2567 u58 58) u178 178),Z3854⟩,⟨Z770,Z1849,(R u37 Z2703 37),Z4008⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),Z2158,Z2891,Z4153⟩⟩,⟨⟨(R u71 Z320 71),Z1235,Z2409,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z586,Z1560,Z2632,(R u3 Z3935 3)⟩,⟨Z800,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2768,Z4046⟩,⟨Z1020,Z2218,(R u57 Z2925 57),Z1020⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2450,(R (R Z3260 u95 95) u128 128)⟩,⟨Z632,Z1712,Z2651,Z3959⟩,⟨Z877,Z2048,Z2794,Z4072⟩,⟨(R Z1073 u69 69),(R u60 Z2235 60),(R u121 Z2941 121),(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨Z87,(R u71 Z1165 71),(R Z2272 u124 124),(R u121 Z3037 121)⟩,⟨(R Z491 u90 90),(R (R Z1443 u90 90) u124 124),(R u121 Z2523 121),Z3666⟩,⟨(R Z701 u110 110),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2680,Z3990⟩,⟨Z952,(R u121 Z2106 121),(R Z2856 u103 103),Z4139⟩⟩,⟨⟨Z284,Z1217,Z2342,(R u121 Z3138 121)⟩,⟨(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140),Z1530,Z2590,(R u3 Z3899 3)⟩,⟨(R (R Z780 u8 8) u15 15),Z1856,(R u101 Z2732 101),Z4012⟩,⟨Z1000,Z2167,(R Z2906 u128 128),Z4158⟩⟩,⟨⟨(R u71 Z362 71),(R u121 Z1274 121),Z2415,(R Z3206 u128 128)⟩,⟨Z592,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2639,Z3941⟩,⟨Z804,(R u37 Z1911 37),Z2773,Z4053⟩,⟨(R (R (R Z1049 u5 5) u17 17) u23 23),Z2222,(R (R (R u57 Z2929 57) u58 58) u185 185),(R (R (R Z1049 u5 5) u17 17) u23 23)⟩⟩,⟨⟨Z440,(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),(R (R Z2461 u64 64) u176 176),Z3318⟩,⟨Z641,Z1749,(R u60 Z2655 60),Z3964⟩,⟨Z891,Z2052,Z2798,Z4077⟩,⟨Z1089,(R u60 Z2239 60),(R u121 Z2945 121),Z1089⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1115,Z2250,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R Z462 u2 2) u9 9),(R Z1388 u95 95),(R (R Z2482 u110 110) u128 128),Z3472⟩,⟨(R Z651 u69 69),Z1754,(R u60 Z2661 60),Z3973⟩,⟨Z906,(R Z2059 u103 103),Z2811,Z4108⟩⟩,⟨⟨Z182,Z1182,(R u37 Z2281 37),Z3105⟩,⟨Z526,(R (R Z1470 u30 30) u157 157),Z2548,Z3746⟩,⟨(R u71 Z736 71),(R (R (R Z1842 u4 4) u35 35) u164 164),Z2692,Z3995⟩,⟨(R Z964 u67 67),Z2135,(R (R Z2881 u64 64) u184 184),Z4145⟩⟩,⟨⟨Z291,Z1223,Z2349,(R u121 Z3150 121)⟩,⟨Z575,Z1541,(R (R Z2615 u35 35) u179 179),(R u3 Z3915 3)⟩,⟨Z791,Z1868,Z2753,Z4035⟩,⟨Z1009,(R (R Z2193 u11 11) u171 171),(R Z2911 u128 128),Z4167⟩⟩,⟨⟨(R u71 Z368 71),(R Z1282 u90 90),Z2427,Z3211⟩,⟨Z597,Z1649,Z2644,Z3951⟩,⟨(R u65 Z845 65),(R u101 Z1937 101),Z2784,Z4060⟩,⟨Z1058,Z2227,(R u121 Z2934 121),Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1124,Z2256,(R u57 Z3010 57)⟩,⟨Z477,(R Z1392 u95 95),(R Z2486 u128 128),Z3548⟩,⟨Z680,Z1758,(R u60 Z2665 60),Z3978⟩,⟨(R Z915 u90 90),(R u57 Z2067 57),Z2837,Z4113⟩⟩,⟨⟨Z186,Z1200,(R u101 Z2320 101),(R u57 Z3112 57)⟩,⟨Z538,(R Z1495 u95 95),(R (R Z2563 u58 58) u178 178),Z3816⟩,⟨(R u71 Z749 71),Z1846,(R Z2698 u124 124),Z4001⟩,⟨(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148),(R (R Z2143 u58 58) u170 170),Z2886,Z4149⟩⟩,⟨⟨(R Z296 u69 69),Z1227,Z2388,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z582,(R Z1551 u90 90),Z2626,(R u3 Z3927 3)⟩,⟨Z797,(R u101 Z1891 101),Z2764,Z4043⟩,⟨Z1017,Z2205,(R u57 Z2922 57),Z1017⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R Z2434 u103 103),(R (R Z3234 u64 64) u191 191)⟩,⟨Z628,(R (R Z1656 u95 95) u128 128),Z2648,Z3955⟩,⟨Z859,Z2011,Z2791,Z4067⟩,⟨Z1067,Z2232,(R u121 Z2938 121),Z1067⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1128,Z2264,(R u57 Z3014 57)⟩,⟨(R Z487 u90 90),Z1428,(R u57 Z2499 57),Z3661⟩,⟨Z692,(R Z1762 u97 97),Z2676,Z3983⟩,⟨Z947,(R u121 Z2096 121),Z2850,Z4135⟩⟩,⟨⟨(R Z190 u67 67),Z1212,Z2335,(R u121 Z3132 121)⟩,⟨Z546,(R Z1499 u95 95),Z2579,Z3868⟩,⟨Z771,Z1850,(R u37 Z2706 37),Z4009⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),(R Z2164 u110 110),Z2895,Z4154⟩⟩,⟨⟨(R u71 Z321 71),(R u57 (R u26 Z1239 26) 57),Z2411,Z3193⟩,⟨Z588,Z1566,Z2633,(R u3 Z3937 3)⟩,⟨Z801,(R u37 Z1906 37),Z2769,Z4048⟩,⟨Z1021,Z2219,(R u57 Z2926 57),Z1021⟩⟩,⟨⟨(R u65 Z427 65),Z1341,(R (R Z2456 u64 64) u176 176),(R (R Z3261 u95 95) u128 128)⟩,⟨Z635,Z1726,(R u60 Z2652 60),Z3960⟩,⟨(R u26 Z879 26),Z2049,Z2795,Z4073⟩,⟨(R Z1074 u69 69),Z2236,(R u121 Z2942 121),(R Z1074 u69 69)⟩⟩⟩,⟨⟨⟨Z178,(R u71 Z1167 71),(R Z2273 u124 124),(R u121 Z3038 121)⟩,⟨(R Z492 u90 90),(R (R Z1444 u90 90) u124 124),(R u121 Z2525 121),Z3668⟩,⟨(R Z702 u110 110),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2683,Z3991⟩,⟨Z954,(R u121 Z2109 121),(R Z2858 u103 103),Z4140⟩⟩,⟨⟨Z287,Z1219,Z2343,(R u121 Z3142 121)⟩,⟨(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140),Z1534,Z2591,(R u3 Z3901 3)⟩,⟨Z785,Z1858,(R u101 Z2736 101),Z4013⟩,⟨Z1002,(R Z2168 u110 110),(R Z2907 u128 128),Z4160⟩⟩,⟨⟨(R u71 Z364 71),(R u121 Z1276 121),Z2418,(R (R Z3207 u110 110) u128 128)⟩,⟨Z593,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2640,Z3943⟩,⟨Z805,(R u37 Z1913 37),Z2776,Z4056⟩,⟨Z1050,Z2223,(R u121 Z2930 121),Z1050⟩⟩,⟨⟨(R u26 Z452 26),Z1369,Z2466,Z3324⟩,⟨Z644,Z1750,(R u60 Z2656 60),Z3965⟩,⟨Z894,Z2054,Z2799,Z4078⟩,⟨(R (R Z1097 u30 30) u150 150),(R u60 Z2240 60),(R u121 Z2977 121),(R (R Z1097 u30 30) u150 150)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1120,Z2251,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z467,(R Z1389 u95 95),(R Z2483 u110 110),Z3475⟩,⟨Z652,Z1755,(R u60 Z2662 60),Z3974⟩,⟨Z909,(R Z2060 u103 103),(R (R Z2829 u23 23) u39 39),Z4109⟩⟩,⟨⟨Z183,Z1193,(R u101 Z2313 101),(R u57 Z3106 57)⟩,⟨Z529,(R (R Z1472 u30 30) u157 157),Z2554,Z3752⟩,⟨(R u71 Z740 71),(R (R (R Z1843 u4 4) u35 35) u164 164),(R Z2694 u124 124),Z3997⟩,⟨(R Z966 u67 67),(R (R Z2138 u58 58) u170 170),(R (R Z2883 u64 64) u184 184),Z4146⟩⟩,⟨⟨Z293,Z1224,Z2351,Z3155⟩,⟨Z577,Z1542,(R (R Z2616 u19 19) u179 179),(R u3 Z3921 3)⟩,⟨Z794,Z1869,Z2755,Z4038⟩,⟨Z1012,(R (R (R Z2194 u11 11) u35 35) u171 171),(R u57 Z2919 57),Z1012⟩⟩,⟨⟨(R u71 Z369 71),(R u26 Z1296 26),(R Z2430 u103 103),Z3231⟩,⟨Z598,(R Z1653 u95 95),Z2645,Z3952⟩,⟨(R u65 Z849 65),(R u101 Z1938 101),Z2786,Z4061⟩,⟨Z1060,(R u60 Z2229 60),(R u121 Z2935 121),Z1060⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1125,Z2258,(R u57 Z3011 57)⟩,⟨Z479,(R Z1393 u95 95),(R (R Z2487 u110 110) u128 128),Z3551⟩,⟨Z681,(R Z1759 u97 97),Z2666,Z3979⟩,⟨(R Z916 u90 90),(R u57 Z2070 57),Z2839,Z4132⟩⟩,⟨⟨Z187,(R (R Z1205 u8 8) u23 23),(R u101 Z2322 101),(R u57 Z3116 57)⟩,⟨(R Z540 u67 67),(R Z1496 u95 95),(R (R Z2565 u58 58) u178 178),Z3820⟩,⟨(R Z754 u95 95),Z1847,(R Z2699 u124 124),Z4002⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),Z2145,Z2888,Z4151⟩⟩,⟨⟨(R Z297 u69 69),Z1228,Z2394,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z583,Z1554,Z2627,(R u3 Z3929 3)⟩,⟨Z798,(R u101 Z1892 101),Z2766,Z4044⟩,⟨Z1018,Z2214,(R u57 Z2923 57),Z1018⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2435,(R Z3258 u128 128)⟩,⟨Z629,(R (R Z1657 u95 95) u128 128),(R u60 Z2649 60),Z3956⟩,⟨Z864,Z2028,Z2792,Z4070⟩,⟨(R Z1070 u69 69),(R u60 Z2233 60),(R u121 Z2939 121),(R Z1070 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u71 Z1158 71),Z2267,(R u57 Z3015 57)⟩,⟨(R Z489 u90 90),Z1437,(R u121 Z2516 121),Z3663⟩,⟨Z699,(R Z1763 u97 97),Z2677,Z3984⟩,⟨Z948,(R u121 Z2100 121),(R Z2853 u103 103),Z4136⟩⟩,⟨⟨(R Z192 u67 67),Z1213,Z2339,(R u121 Z3136 121)⟩,⟨(R (R (R (R Z567 u4 4) u11 11) u28 28) u140 140),Z1528,Z2588,(R u3 Z3895 3)⟩,⟨Z774,Z1853,(R u37 Z2710 37),Z4010⟩,⟨Z997,(R Z2165 u110 110),Z2897,Z4156⟩⟩,⟨⟨(R u71 Z330 71),(R u57 (R u26 Z1242 26) 57),Z2412,Z3202⟩,⟨Z589,Z1606,Z2636,Z3939⟩,⟨Z802,(R u37 Z1907 37),Z2770,Z4049⟩,⟨Z1022,Z2220,(R u57 Z2927 57),Z1022⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z1364 u11 11) u28 28) u155 155),(R (R Z2458 u64 64) u176 176),(R (R Z3262 u95 95) u128 128)⟩,⟨Z637,(R (R Z1734 u2 2) u33 33),Z2653,Z3961⟩,⟨(R u26 Z882 26),Z2050,Z2796,Z4074⟩,⟨Z1076,(R u60 Z2237 60),(R u121 Z2943 121),Z1076⟩⟩⟩,⟨⟨⟨Z179,(R u71 Z1171 71),(R Z2274 u124 124),(R u121 Z3039 121)⟩,⟨Z522,(R (R Z1446 u90 90) u124 124),(R u121 Z2529 121),Z3670⟩,⟨(R Z703 u110 110),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2685,Z3992⟩,⟨Z956,(R Z2112 u97 97),Z2859,Z4141⟩⟩,⟨⟨Z288,Z1220,Z2345,(R u121 Z3143 121)⟩,⟨(R (R (R Z572 u4 4) u28 28) u140 140),Z1535,Z2592,(R u3 Z3905 3)⟩,⟨Z787,Z1865,(R u101 Z2740 101),Z4015⟩,⟨Z1003,(R Z2169 u110 110),Z2908,Z4161⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1277 121),Z2420,(R (R Z3208 u110 110) u128 128)⟩,⟨Z594,Z1643,Z2641,Z3944⟩,⟨Z808,(R u101 Z1932 101),Z2780,Z4057⟩,⟨Z1051,Z2224,(R u121 Z2931 121),Z1051⟩⟩,⟨⟨Z453,Z1370,Z2468,Z3415⟩,⟨(R Z646 u69 69),Z1751,(R u60 Z2658 60),Z3968⟩,⟨Z897,Z2055,Z2802,Z4105⟩,⟨(R (R Z1102 u30 30) u150 150),Z2241,(R u121 Z2978 121),(R (R Z1102 u30 30) u150 150)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479010 ok2479010)
