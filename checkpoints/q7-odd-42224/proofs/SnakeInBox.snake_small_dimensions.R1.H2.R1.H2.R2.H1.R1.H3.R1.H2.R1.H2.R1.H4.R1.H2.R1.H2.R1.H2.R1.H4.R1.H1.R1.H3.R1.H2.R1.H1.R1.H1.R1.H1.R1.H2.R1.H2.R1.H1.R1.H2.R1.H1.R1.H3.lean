import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2292802 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126455380754476) (lf 286725) (lf 286725)) (lf 10773096719422698307588) (lf 15906480325) (lf 62129856897071)) (node (node (lf 1433745) (lf 139652204838996) (lf 1433745) (lf 1433745)) (lf 3984712917445207425036) (lf 122060287959238) (lf 16980476124)) (node (lf 18143619768341) (lf 483379) (lf 123709890863261) (lf 3211583)) (node (lf 778271) (lf 5704884293) (lf 557092) (lf 14362001415))) (node (node (node (lf 73735) (lf 105565599039546) (lf 73735) (lf 73735)) (lf 127004935774371) (lf 53331750395977) (lf 8855513644349823500462)) (node (lf 5436088337) (lf 3288719399) (lf 1008925627905638552) (lf 3252619)) (node (lf 7969822186296669536392) (lf 106115288703145) (lf 69825498701855) (lf 3342667)) (node (lf 53328528777241) (lf 44535120453701) (lf 128108541313192) (lf 102264782405656))) (node (node (node (lf 79791760533807327459983364) (lf 123158187999296) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560081976655523119240) (lf 8265082710607389065360) (lf 132507191877809)) (node (lf 3025491222364862709779) (lf 62125695688745) (lf 122060556427418) (lf 3244303)) (node (lf 119857371906203) (lf 4362559535) (lf 9371954918371161129118) (lf 3342687)) (node (lf 123708011454623) (lf 7969930299079227113608) (lf 68727060930667) (lf 109961632350236))) (node (node (node (lf 112711552966797) (lf 14362001487) (lf 112711552966797) (lf 112711552966797)) (lf 129204227498147) (lf 50583239688212) (lf 8523833451)) (node (lf 116560313385109) (lf 106114751783085) (lf 68725718556701) (lf 3211553)) (node (lf 88521223348365) (lf 1581121) (lf 123709890961569) (lf 11275395112)) (node (lf 3422855203) (lf 1679437) (lf 139104396091627) (lf 116559507521576)))) (node (node (node (node (lf 1327238) (lf 12483723322) (lf 1327238) (lf 1327238)) (lf 94569275629730) (lf 15906480269) (lf 110620845065368920025317422)) (node (node (lf 1433759) (lf 138552827412566) (lf 1433759) (lf 1433759)) (lf 97318390292621) (lf 122060220711062) (lf 8523735135)) (node (lf 17593863946260) (lf 3959840787) (lf 139103053717661) (lf 3178821)) (node (lf 10671579287) (lf 13691846853) (lf 61029808136231) (lf 15435874311))) (node (node (node (lf 1122439) (lf 116560715481146) (lf 1122439) (lf 1122439)) (lf 1035923583015338118) (lf 53331750363153) (lf 62129856946257)) (node (lf 14026940553) (lf 385063) (lf 1794139) (lf 3326211)) (node (lf 17044376608787) (lf 105565532881064) (lf 105785658228184424664121374) (lf 3293521)) (node (lf 35736342700049) (lf 43985364631620) (lf 7315742763) (lf 116558433779736))) (node (node (node (lf 110512261177481) (lf 139650862661696) (lf 110512261177481) (lf 110512261177481)) (lf 1400875) (lf 6107619411) (lf 8892402629997261095088)) (node (lf 46731190509587) (lf 62125695672361) (lf 53332555816989) (lf 3178773)) (node (lf 51129505521691) (lf 532511) (lf 53332690051105) (lf 3260783)) (node (lf 106113677893777) (lf 8560262142083443753096) (lf 68726792478765) (lf 117658213859356))) (node (node (node (lf 112161730035853) (lf 15435874383) (lf 112161730035853) (lf 112161730035853)) (lf 129205167022243) (lf 118761551593620) (lf 8255135803)) (node (lf 47830433718291) (lf 132504104607919) (lf 105181121517887267174711324) (lf 3211559)) (node (lf 990879889489084564) (lf 106115221553312) (lf 1013431976714764448) (lf 1474695)) (node (lf 11208532131) (lf 5436448781) (lf 139104396091565) (lf 131952670539816)))) (node (node (node (node (lf 4630585349) (lf 1695924) (lf 4630585349) (lf 4630585349)) (lf 56627600613411) (lf 647239) (lf 140203907735787)) (node (node (lf 1187857) (lf 138553498501216) (lf 1187857) (lf 1187857)) (lf 130303739076749) (lf 123709622509769) (lf 2089182)) (node (lf 88520954929301) (lf 12349513876) (lf 9298167940976811278492) (lf 3211591)) (node (lf 18144022470681) (lf 12027664488512367419398) (lf 131407143297191) (lf 16912449543))) (node (node (node (lf 1122313) (lf 131953878499386) (lf 1122313) (lf 1122313)) (lf 26940786647049) (lf 101553901350691461298487312) (lf 62129789829200)) (node (lf 7674638256168252833928) (lf 16040452267) (lf 6241869851) (lf 3227913)) (node (lf 10404224882845128286226) (lf 549471593488007194) (lf 140202833862871) (lf 3195229)) (node (lf 87045020344130017658339344) (lf 114912455614661) (lf 16040960235) (lf 131951596797976))) (node (node (node (lf 24740957921293) (lf 117661166649416) (lf 24740957921293) (lf 24740957921293)) (lf 32438747488291) (lf 1744981) (lf 1007699)) (node (lf 46731190509573) (lf 35737416572945) (lf 53332555767885) (lf 3211543)) (node (lf 414348759850500116) (lf 483375) (lf 53332622934048) (lf 3252619)) (node (lf 123705863905425) (lf 1486246157188972620) (lf 68727060930637) (lf 138548935098396))) (node (node (node (lf 647185) (lf 16913129596) (lf 647185) (lf 647185)) (lf 26941055131685) (lf 52232641470535) (lf 8389607532)) (node (lf 2080563219) (lf 106114751766673) (lf 123709890977949) (lf 3195179)) (node (lf 1302559) (lf 106115221553312) (lf 1925351) (lf 12886007872)) (node (lf 1351717) (lf 6241755149) (lf 1080994218401956012) (lf 102266124582956)))) (node (node (node (node (lf 4630683653) (lf 15436513382) (lf 4630683653) (lf 4630683653)) (lf 6912532515) (lf 1695943) (lf 140203907735727)) (node (node (lf 2214731785) (lf 139653412798566) (lf 2214731785) (lf 2214731785)) (lf 1062944631225090188) (lf 123709622493337) (lf 3187075)) (node (lf 119309428072601) (lf 417815) (lf 69825498701915) (lf 3195211)) (node (lf 53328528793625) (lf 963883583378350214) (lf 128108608430249) (lf 85772107743256))) (node (node (node (lf 22541666230281) (lf 12885549120) (lf 22541666230281) (lf 22541666230281)) (lf 26391030841352) (lf 132506252353737) (lf 62129655382064)) (node (lf 5570207763) (lf 26941189365801) (lf 4501428942933745877018) (lf 3244301)) (node (lf 102815008792731) (lf 12550750362) (lf 122610245099679) (lf 3211615)) (node (lf 106113677910173) (lf 128106595131529) (lf 16040943787) (lf 94568469331996))) (node (node (node (lf 9887797121270329483268) (lf 138551887888456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10994736881380318601250) (lf 51132995510293) (lf 8523849851)) (node (lf 117108525703317) (lf 91880723694654925561987088) (lf 53332555702301) (lf 3195163)) (node (lf 88521223397525) (lf 8523309087) (lf 123710025212113) (lf 10201653272)) (node (lf 8265006124671624773776) (lf 1794255) (lf 8389500973) (lf 102265856147496))) (node (node (node (lf 647215) (lf 123159530176596) (lf 647215) (lf 647215)) (lf 59926672416781) (lf 47834259308566) (lf 16980476124)) (node (lf 118208171548823) (lf 132504104607913) (lf 123709890928845) (lf 3178801)) (node (lf 253979) (lf 5167980613) (lf 7315431461) (lf 1105999)) (node (lf 24741763391493) (lf 14832771277) (lf 62129856929895) (lf 13892943916))))) (node (node (node (node (node (lf 286739) (lf 131952938975276) (lf 286739) (lf 286739)) (lf 99517145063587) (lf 13758931085) (lf 69826572574767)) (node (node (lf 1695889) (lf 123159664394326) (lf 1695889) (lf 1695889)) (lf 486415151055323148) (lf 999917878962077846) (lf 16980476124)) (node (lf 13745439023113) (lf 417827) (lf 139103322218653) (lf 3277119)) (node (lf 10805829787) (lf 5704818693) (lf 7248314404) (lf 14362402902))) (node (node (node (lf 188423) (lf 109963645616186) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 62128917192781) (lf 9372026984762365821102)) (node (lf 5436219409) (lf 401455) (lf 977398781112287384) (lf 3260675)) (node (lf 7969822190145161576584) (lf 106115288703129) (lf 69825364451415) (lf 3178833)) (node (lf 35736342732817) (lf 40136939708425) (lf 131957033337000) (lf 105563317338136))) (node (node (node (lf 79791760605864921497911300) (lf 126456722931776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118005452542083208) (lf 5839167571) (lf 132506789224625)) (node (lf 1220629) (lf 62126769446959) (lf 1810525) (lf 3260687)) (node (lf 119859250970779) (lf 4362559519) (lf 9371950412022486253726) (lf 3309933)) (node (lf 88521223381137) (lf 8560226109437932765320) (lf 62129722712109) (lf 10469629980))) (node (node (node (lf 94568470151309) (lf 14362992726) (lf 94568470151309) (lf 94568470151309)) (lf 129205167038635) (lf 120960776315076) (lf 8523833435)) (node (lf 1237015) (lf 132503030849709) (lf 68725718491165) (lf 3227941)) (node (lf 121506840682645) (lf 4362477601) (lf 123709622460577) (lf 11543085063)) (node (lf 2886000675) (lf 5436448837) (lf 132507057873069) (lf 117659019165736)))) (node (node (node (node (lf 872488965) (lf 12886376512) (lf 872488965) (lf 872488965)) (lf 1368103) (lf 8707854109071898083468) (lf 110621361578709332567638062)) (node (node (lf 1695903) (lf 139652339056726) (lf 1695903) (lf 1695903)) (lf 130304007577771) (lf 123709622509781) (lf 69827176546398)) (node (lf 13745371906056) (lf 101716973625493) (lf 139103053652125) (lf 3195205)) (node (lf 14966579355) (lf 14228750533) (lf 7382818886) (lf 15436144742))) (node (node (node (lf 1237127) (lf 117660227125306) (lf 1237127) (lf 1237127)) (lf 1384489) (lf 62128917192721) (lf 62129856946225)) (node (lf 11879587985) (lf 7449468967) (lf 6376104027) (lf 3350935)) (node (lf 32437673631771) (lf 101716906541208) (lf 105785658223678075989245982) (lf 3342673)) (node (lf 53328528744465) (lf 40136872591368) (lf 8255299691) (lf 117657945423896))) (node (node (node (lf 110512261243017) (lf 13422420040) (lf 110512261243017) (lf 110512261243017)) (lf 58827026571307) (lf 5839151123) (lf 1085498367919390896)) (node (lf 15944596496389) (lf 35737416605713) (lf 68725718605909) (lf 3227925)) (node (lf 18143888187405) (lf 1040449) (lf 53332555735073) (lf 3285391)) (node (lf 123705863938193) (lf 745549) (lf 8389533805) (lf 123155772080156))) (node (node (node (lf 139271) (lf 16107044943) (lf 139271) (lf 139271)) (lf 1053937981860438178) (lf 120960574849172) (lf 2072701)) (node (lf 2080579607) (lf 106114751766697) (lf 105181121531399715324264476) (lf 3227943)) (node (lf 990879889489084556) (lf 12953518256) (lf 1013431976714698912) (lf 12482723847)) (node (lf 11476967587) (lf 6241755205) (lf 132507057627309) (lf 138549740404776)))) (node (node (node (node (lf 1409392645) (lf 14228553812) (lf 1409392645) (lf 1409392645)) (lf 3154452519) (lf 778319) (lf 132507192090799)) (node (node (lf 1140957193) (lf 139653010145376) (lf 1140957193) (lf 1140957193)) (lf 792728653582860428) (lf 123709622509721) (lf 17114710238)) (node (lf 88520954912905) (lf 101167217803412) (lf 9298154428528259072156) (lf 3227975)) (node (lf 35736342749213) (lf 12027736546106405347334) (lf 1071984270166769830) (lf 16912539772))) (node (node (node (lf 22541666164741) (lf 138550948364346) (lf 22541666164741) (lf 22541666164741)) (lf 216195324652584968) (lf 123709085556937) (lf 62129789829168)) (node (lf 1543675923) (lf 16040452263) (lf 6376087635) (lf 3326217)) (node (lf 10404368998033204142098) (lf 12550750362) (lf 123710025162911) (lf 3244381)) (node (lf 87046200935750735069642768) (lf 128107132035269) (lf 1941739) (lf 138548666662936))) (node (node (node (lf 24740957888517) (lf 123158724870216) (lf 24740957888517) (lf 24740957888517)) (lf 10994520702001000833058) (lf 51132995625029) (lf 1007667)) (node (lf 10182728842672787832836) (lf 62126769446953) (lf 68725987057749) (lf 3227927)) (node (lf 414348759850500108) (lf 483359) (lf 53332622835744) (lf 3187075)) (node (lf 123708011454617) (lf 1695949) (lf 68727060930605) (lf 139648446742556))) (node (node (node (lf 253959) (lf 17046683727) (lf 253959) (lf 253959)) (lf 59926403964965) (lf 47834326425623) (lf 8389607516)) (node (lf 5838659603) (lf 132504104607917) (lf 139103053766869) (lf 3244331)) (node (lf 2214846487) (lf 106115221553312) (lf 1892515) (lf 13422362631)) (node (lf 24741763391523) (lf 7315496973) (lf 1135037413930401964) (lf 105564659515436)))) (node (node (node (node (lf 4630814725) (lf 16107602032) (lf 4630814725) (lf 4630814725)) (lf 6912598055) (lf 1827023) (lf 140203773485287)) (node (node (lf 3288473609) (lf 138554572243056) (lf 3288473609) (lf 3288473609)) (lf 1062946280693858444) (lf 119311307448473) (lf 3195139)) (node (lf 6789122479188201341064) (lf 3422871575) (lf 53332690034719) (lf 3244363)) (node (lf 53330676293663) (lf 1035941177416278150) (lf 132506789159081) (lf 92369177608216))) (node (node (node (lf 40133852274697) (lf 13893107776) (lf 40133852274697) (lf 40133852274697)) (lf 26391030824968) (lf 123709085524113) (lf 132507192107241)) (node (lf 3422740499) (lf 35737416622125) (lf 14967087323) (lf 3326221)) (node (lf 120407194837147) (lf 12550750362) (lf 140202699612319) (lf 3244383)) (node (lf 123705863954589) (lf 128107668971721) (lf 1925291) (lf 12080873500))) (node (node (node (lf 95118293082253) (lf 139651399532616) (lf 95118293082253) (lf 95118293082253)) (lf 96218878664867) (lf 50583239802948) (lf 8389615723)) (node (lf 117110136316053) (lf 91882494582086001678942224) (lf 68725987057693) (lf 3277083)) (node (lf 121506840682651) (lf 1040431) (lf 123710025212065) (lf 10469212167)) (node (lf 8265006124671624741008) (lf 1925327) (lf 7315497005) (lf 105564391079976))) (node (node (node (lf 9961593105864873607174) (lf 126458065109076) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 59926403915789) (lf 51682885550102) (lf 2072812)) (node (lf 86871620378758) (lf 132503030800529) (lf 139103322218709) (lf 3211569)) (node (lf 6375596059) (lf 5704851525) (lf 884804) (lf 1695879)) (node (lf 3020234789) (lf 15906513101) (lf 69826572574827) (lf 116559775957036))))) (node (node (node (node (node (lf 1161947396767268868) (lf 138550008840236) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 99517413499043) (lf 15906611405) (lf 69826438324327)) (node (node (lf 1302663) (lf 126458199326806) (lf 1302663) (lf 1302663)) (lf 486413501586505740) (lf 122060287959190) (lf 2089087)) (node (lf 18143619768329) (lf 417811) (lf 139103053717709) (lf 3326271)) (node (lf 10805829783) (lf 11953868503918762827780) (lf 7248314404) (lf 15033171975))) (node (node (node (lf 319495) (lf 12482895930) (lf 319495) (lf 319495)) (lf 127005338427555) (lf 53331750395921) (lf 9372022478413690945710)) (node (lf 2951695242168969035784) (lf 7449485359) (lf 1008925627905540248) (lf 3285391)) (node (lf 7969822190145161560200) (lf 101716973658265) (lf 69825364418591) (lf 3211601)) (node (lf 53328528777233) (lf 44535120453641) (lf 1925227) (lf 109961363914776))) (node (node (node (lf 92919001391241) (lf 131954281152576) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 6107603027) (lf 1085498367919587536)) (node (lf 15944596496403) (lf 35737416605737) (lf 53332555817045) (lf 3293455)) (node (lf 1286173) (lf 8523358267) (lf 1843297) (lf 3211631)) (node (lf 106113677893785) (lf 8560262138234951729288) (lf 8389501035) (lf 13892812828))) (node (node (node (lf 112160656195725) (lf 15033172047) (lf 112160656195725) (lf 112160656195725)) (lf 102816082649251) (lf 990910679573102740) (lf 8523833403)) (node (lf 17044108140563) (lf 106114751783081) (lf 105180088500219139439820828) (lf 3309861)) (node (lf 121506572181645) (lf 4362469408) (lf 1013431976714764496) (lf 11543830572)) (node (lf 3422904355) (lf 6241787981) (lf 139104127639725) (lf 123156577386536)))) (node (node (node (node (lf 1409359877) (lf 13423247432) (lf 1409359877) (lf 1409359877)) (lf 25841275035683) (lf 1695823) (lf 110621361574202983892762670)) (node (node (lf 1695919) (lf 126458870415456) (lf 1695919) (lf 1695919)) (lf 95119232770189) (lf 119311441764553) (lf 17114710238)) (node (lf 17593863946248) (lf 101167217803412) (lf 9298167940976811344076) (lf 3227973)) (node (lf 14966579351) (lf 1630279) (lf 7382818854) (lf 16107044871))) (node (node (node (lf 1368199) (lf 123157785346106) (lf 1368199) (lf 1368199)) (lf 26940786663461) (lf 101553310987325458780586000) (lf 62129856716849)) (node (lf 14027071633) (lf 909359) (lf 6241869907) (lf 3178761)) (node (lf 32437539397651) (lf 105565532782744) (lf 123710025195735) (lf 3227987)) (node (lf 53330676293657) (lf 43985364631560) (lf 7449960491) (lf 123155503644696))) (node (node (node (lf 900812294115631238) (lf 13893173320) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438613270563) (lf 6107586579) (lf 1085498367650955440)) (node (lf 46731190542357) (lf 62126769446957) (lf 51133398294557) (lf 3277077)) (node (lf 51129505521685) (lf 8523358255) (lf 53332622934096) (lf 3309935)) (node (lf 123708011454621) (lf 876621) (lf 7584194637) (lf 126454307012636))) (node (node (node (lf 253969) (lf 16107823216) (lf 253969) (lf 253969)) (lf 1053944579064422562) (lf 990910679573102740) (lf 68727732019293)) (node (lf 47830836387863) (lf 97318390276241) (lf 123709890978005) (lf 3309863)) (node (lf 990878240020267148) (lf 12953518240) (lf 1013431976446263456) (lf 12483354682)) (node (lf 1351843) (lf 7315497029) (lf 139104127393965) (lf 139649252048936)))) (node (node (node (node (lf 2483134469) (lf 14362771542) (lf 2483134469) (lf 2483134469)) (lf 56628003282983) (lf 909391) (lf 140203907735783)) (node (node (lf 2214731789) (lf 131956831289446) (lf 2214731789) (lf 2214731789)) (lf 1062946280693907620) (lf 119311441666201) (lf 17114710238)) (node (lf 119307280490633) (lf 12148048020) (lf 1826911) (lf 3342663)) (node (lf 53328528793629) (lf 12027736550504854511622) (lf 132506789404873) (lf 17046683655))) (node (node (node (lf 40133852209157) (lf 139650460008506) (lf 40133852209157) (lf 40133852209157)) (lf 26391030841380) (lf 132506252353741) (lf 508967238280806448)) (node (lf 1812111379) (lf 1071953480082866342) (lf 8255168603) (lf 3178765)) (node (lf 10404369013426501156891) (lf 1532074) (lf 140202833862815) (lf 3277149)) (node (lf 87046201075363972919820304) (lf 114912455598217) (lf 15906726059) (lf 139648178307096))) (node (node (node (lf 42334217805837) (lf 126457259802696) (lf 42334217805837) (lf 42334217805837)) (lf 10994736874783114616866) (lf 51132995624981) (lf 679987)) (node (lf 10182981046450943836164) (lf 62125695639569) (lf 53332555767837) (lf 3277079)) (node (lf 414347110381682700) (lf 1040443) (lf 53332488618016) (lf 3219847)) (node (lf 123708011454609) (lf 1794253) (lf 62129722466349) (lf 94569274638376))) (node (node (node (lf 385055) (lf 17047347326) (lf 385055) (lf 385055)) (lf 26941055082509) (lf 51682885648454) (lf 68727664902236)) (node (lf 5838725143) (lf 132503030833297) (lf 121510733455517) (lf 3309867)) (node (lf 270367) (lf 1613893) (lf 1925283) (lf 13422878792)) (node (lf 2751766563) (lf 3984911095072614285324) (lf 1135039063399170220) (lf 109962706092076)))) (node (node (node (node (lf 2508919334607006007301) (lf 16912908412) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 88859811084653856798556166) (lf 1958095) (lf 140203773485231)) (node (node (lf 5435957257) (lf 139654083887216) (lf 5435957257) (lf 5435957257)) (lf 1433647) (lf 123709622395033) (lf 3219847)) (node (lf 7969714099905612644488) (lf 319511) (lf 69825498701911) (lf 3260747)) (node (lf 18143888220177) (lf 1035945575865442438) (lf 131957033582792) (lf 94568200896536))) (node (node (node (lf 40134926016521) (lf 116561118134336) (lf 40134926016521) (lf 40134926016521)) (lf 6789194545579406164104) (lf 132505178546321) (lf 132507192107217)) (node (lf 5570224147) (lf 62125695688749) (lf 14832853147) (lf 3162383)) (node (lf 120409073885339) (lf 12550750362) (lf 140202699579551) (lf 3277151)) (node (lf 106113677910169) (lf 119311039013001) (lf 1941613) (lf 102265050841116))) (node (node (node (lf 112710479126669) (lf 14227767375) (lf 112710479126669) (lf 112710479126669)) (lf 102816082665643) (lf 50583239802900) (lf 8389615707)) (node (lf 117110136348821) (lf 91882494649641645491191824) (lf 68725718556749) (lf 3326235)) (node (lf 86322065875085) (lf 1040415) (lf 123710025179297) (lf 10470088732)) (node (lf 1335331) (lf 1925339) (lf 68726792233005) (lf 109962437656616))) (node (node (node (lf 1187975) (lf 131955623329876) (lf 1187975) (lf 1187975)) (lf 216197523944275980) (lf 122610110881943) (lf 2072796)) (node (lf 117658348609670) (lf 132504104607889) (lf 123709890928797) (lf 3309873)) (node (lf 253975) (lf 46734143692805) (lf 884772) (lf 14227767303)) (node (lf 2751766533) (lf 14027432077) (lf 62129856929839) (lf 117659287601196))))) (node (node (node (node (node (lf 1335431) (lf 139649520484396) (lf 1335431) (lf 1335431)) (lf 99517413531813) (lf 14832738445) (lf 61030076833839)) (node (node (lf 1433735) (lf 131955757547606) (lf 1433735) (lf 1433735)) (lf 486415151055273996) (lf 118761685827734) (lf 8523833455)) (node (lf 18143619751945) (lf 3959840803) (lf 121510330736797) (lf 3350935)) (node (lf 14966595743) (lf 117111747322053) (lf 1892455) (lf 15033491552))) (node (node (node (lf 581639) (lf 13893058618) (lf 581639) (lf 581639)) (lf 1035923583082487942) (lf 62128917192777) (lf 1974385)) (node (lf 10805715085) (lf 385067) (lf 1008925627771322520) (lf 3293443)) (node (lf 1269787) (lf 106115288604825) (lf 105784551419033653416149022) (lf 3244369)) (node (lf 53330676293661) (lf 44535120437257) (lf 7449976939) (lf 13892780056))) (node (node (node (lf 110511187435657) (lf 138551351017536) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034107016) (lf 5704933395) (lf 1085498367919587504)) (node (lf 46730922074131) (lf 26941055115281) (lf 68725987057755) (lf 3326223)) (node (lf 18143888236565) (lf 532527) (lf 53332690051153) (lf 3244399)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 7315742765) (lf 116558702215196))) (node (node (node (lf 112161729937549) (lf 15034081376) (lf 112161729937549) (lf 112161729937549)) (lf 129205167055019) (lf 120960776315028) (lf 8255266875)) (node (lf 1677910035) (lf 132503030849705) (lf 105181121531399715726917660) (lf 3326245)) (node (lf 720662262378037388) (lf 106115288670369) (lf 8302034753247350751392) (lf 1474567)) (node (lf 225203073663139875) (lf 7315529805) (lf 139104396091597) (lf 126455112319016)))) (node (node (node (node (lf 2483101701) (lf 1474639) (lf 2483101701) (lf 2483101701)) (lf 2751782947) (lf 663631) (lf 132507192090855)) (node (node (lf 927837191354318982) (lf 131956428636256) (lf 927837191354318982) (lf 927837191354318982)) (lf 130304007577765) (lf 119311441764505) (lf 2089198)) (node (lf 17593863929864) (lf 12349513892) (lf 8265136760400524181660) (lf 3293509)) (node (lf 1318945) (lf 56630687899719) (lf 6912786470) (lf 16107233392))) (node (node (node (lf 1630343) (lf 126456320278586) (lf 1630343) (lf 1630343)) (lf 22542605918217) (lf 101553901283135817486237712) (lf 62129722499121)) (node (lf 14027202705) (lf 16040468655) (lf 8255152219) (lf 3211529)) (node (lf 50031738724379) (lf 1531963) (lf 140202833862875) (lf 3277139)) (node (lf 53330676293649) (lf 43985364615176) (lf 549499634927362090) (lf 126454038577176))) (node (node (node (lf 1155085) (lf 116561655005256) (lf 1155085) (lf 1155085)) (lf 58827831877675) (lf 12470404365078758055954) (lf 1085497268139327664)) (node (lf 46730922074117) (lf 62125695672337) (lf 68725718605853) (lf 3326229)) (node (lf 144131132739452940) (lf 8523358239) (lf 436900847076114464) (lf 3342703)) (node (lf 106113677861009) (lf 876635) (lf 7584194605) (lf 131951865233436))) (node (node (node (lf 385041) (lf 16912449615) (lf 385041) (lf 385041)) (lf 1417261) (lf 1761367) (lf 68727664902236)) (node (lf 5838675991) (lf 132503030833321) (lf 139103322218715) (lf 3326247)) (node (lf 990879889489035404) (lf 12953452704) (lf 1013430876934635680) (lf 12885426183)) (node (lf 1400995) (lf 7315628109) (lf 1135039063399415980) (lf 12081004588)))) (node (node (node (node (lf 2483200005) (lf 15033860192) (lf 2483200005) (lf 2483200005)) (lf 6912548903) (lf 1712335) (lf 132507192058031)) (node (node (lf 5435957261) (lf 138553901154406) (lf 5435957261) (lf 5435957261)) (lf 1062946280693907596) (lf 123709622493385) (lf 3162371)) (node (lf 119309428007061) (lf 417831) (lf 53332690034775) (lf 3162443)) (node (lf 35736342749209) (lf 127008023060679) (lf 132506789404841) (lf 17046757502))) (node (node (node (lf 40134925950981) (lf 109964048269376) (lf 40134925950981) (lf 40134925950981)) (lf 22542538801160) (lf 132505178579089) (lf 62129789599792)) (node (lf 3422724115) (lf 1450033) (lf 6107586587) (lf 3195149)) (node (lf 10404369013426501148690) (lf 1532058) (lf 140202699612375) (lf 3342685)) (node (lf 88521357631641) (lf 128107668906181) (lf 1958123) (lf 92369446043676))) (node (node (node (lf 9887797112474236461060) (lf 131954818023496) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994736881380318609451) (lf 46734814781461) (lf 8187953202)) (node (lf 99516339658901) (lf 62126769446929) (lf 68725987057741) (lf 3326231)) (node (lf 414348759850450956) (lf 8523309103) (lf 123710025212121) (lf 10200743943)) (node (lf 7084274890716363292816) (lf 1925325) (lf 8389501005) (lf 12080971816))) (node (node (node (lf 647199) (lf 117661971955796) (lf 647199) (lf 647199)) (lf 59926672416805) (lf 51682885648406) (lf 8389492828)) (node (lf 84023517438318590189256710) (lf 106114751733905) (lf 139103053766813) (lf 3326251)) (node (lf 6375612447) (lf 46734412161093) (lf 15705358498) (lf 1695751)) (node (lf 3020202019) (lf 14027432133) (lf 1957999) (lf 11543371820)))) (node (node (node (node (lf 1105927) (lf 17047126142) (lf 1105927) (lf 1105927)) (lf 96218610196643) (lf 1712209) (lf 140203773452463)) (node (node (lf 3288604689) (lf 139654889193596) (lf 3288604689) (lf 3288604689)) (lf 3288719403) (lf 1008925627905638600) (lf 3227907)) (node (lf 7969822190145161576596) (lf 3355754518) (lf 53332690001951) (lf 3293515)) (node (lf 35736342732825) (lf 1646665) (lf 131957033582760) (lf 12080840728))) (node (node (node (lf 40134926082057) (lf 117660629778496) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123428) (lf 132506252353681) (lf 132507192107185)) (node (lf 5570256915) (lf 35737416622121) (lf 14967070875) (lf 3211535)) (node (lf 102265185861787) (lf 532539) (lf 8265145767599913156766) (lf 3318163)) (node (lf 123705863954585) (lf 8560262142083443769540) (lf 7584194667) (lf 105563585773596))) (node (node (node (lf 112711552868493) (lf 14228774996) (lf 112711552868493) (lf 112711552868493)) (lf 102815948431523) (lf 46734747664404) (lf 8389615675)) (node (lf 116558702772373) (lf 97318524526761) (lf 51132995575837) (lf 3178785)) (node (lf 121506572230805) (lf 11732696719620588290078) (lf 123710025113761) (lf 11274616839)) (node (lf 2617548835) (lf 128657491869900) (lf 110016824881924623630434348) (lf 13892911144))) (node (node (node (lf 1302673) (lf 138552693194836) (lf 1302673) (lf 1302673)) (lf 486415151055323172) (lf 122609976533143) (lf 16980476124)) (node (lf 1253401) (lf 8855234388183685070992) (lf 139103322218701) (lf 3326257)) (node (lf 6375596055) (lf 4899512325) (lf 7248314404) (lf 14228185172)) (node (lf 3020201989) (lf 14832738501) (lf 69826572574823) (lf 123156845821996))))))
set_option maxRecDepth 524288 in
private def p2292802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac4764a5b8a6a1a4c52d856a9553106c20c848910c52a9e4fd8672954b110c551c0ef08ed1b0e361807a9543134c3394a9f81de0c7a111c22305692a76077882a8d371a6c0024a9b86f60eaa54cc6310c7217ec16a88fc952f098414a4a958bee1632549c4d30ce9190629a856b0c821a4a171c2f505c6023a548c13306612a3e3b881ed00112a3626989349517111432b471987a2182438c87550e892a265128806950f0f5c1354a8589761a42541c405080e0a5a510c82714412a06025812494ff197c4ca4a7d8c221a3a53dc6590ce929e62d8868e94ef050419b4a7586560dca539c0e3091129c60f8857c94df149429188fc94db16f44fb4a6b88ae116a534c51514cf17dc34a4a658c2a191a36fc6df00f5298e2a683a108e929863c18515090506c603d81b10dbf1af43a986de94bf11743288a5694bb186c3474a5b883e17dc31b4a598bfe163252bc5cb0cdd265e1af899700f51b0e3a586c294ab0c7423c4a5382ce101c0334a51897a0cda527c5eb0c9529362ca86150c99292e0c7836e8a2705142894a498c22178c3254a47864e0dca522c08f05c20dba521c263066929062e5867688af115c2c04a3f8986289251ec78b001128ee1bd8a2a9473193432784050b620f7a51bc4bb090128d61ff83f9077d28ce016802f0b2528c619b836f02722632496c2f7125928be02280b0945b107420b864c945719cc328845a9453110c23c4a27884e18e2119c0310465289632c8672944700ac017848894431db40474a1f81c614542424a1d8b7209aa50dc4490a2e11d234bc7530d2e0012386c7510e192866077810a942f012c1224a1581ce042a358c7510d61284e2f3867894230bac1b54a0f8cbe283626d867294170c8418647218e420f42504c5b10c99281e2468466940b13cc2604a0388520eb2500c0c3021d27fe19f883493fb134c22e49fb8ca211724fcc0eb01ce1a824fbc37b0af527d601f89f3884e0eba4f8c51509110cce09c833293df0e3c2c749ed85e20b8404748b585b222d403d49eb834215524f4c0dd0fa5279e16683648d7f1afc03d49e5859a275a4f1c38f0b152786162836493bf037418849dd88d60dd41d549db8316050a4ecc0610531275e0d3836493ab043c08480390d39274e221845c93a30c8418749cf819a26da4e6c4270aa91c6e38d83d09397110c22d49c98a9204224e3c37b0b0927160d68108938713544dc49c18b9e15f24dfc2d306c926f628a854e93770dec49449b986f611824dbc1a1136b00fc08749b3818605ba4d8c06102dd26be2cd864e935b07e411d471d8e6a1a961e886a50e3926ae030829a8d3b039c07580050d361a7435f835100f526a610b858e934f00fc08549a5884e0eb24d1c5d3117126860118025063d267e10b8234933b085c11b499b89e611aa4ccc4bd0281265e361874b0e0526562e5867093271784322499185ce023a4c7c5730011263617e82e9011d262e2f383de93130e5c240471781560abc04746998d321c5c1e8498785ae261621586389307196433849818bfe22b24bfc5a70af525f60c584bf0a8125ee221847692f30eac04e83a892ef1864173864c92eb074c1b9495d893a25724b9c25f066925c6329867292630c84498496f8bfe18c24b6c397091125ae2e5858492d31c641e849678b7a19e24b2c3250621258e298869092c30d54424495f84be0cea4a5c0d9129525760e3811c91af235c19a495b83060cda4acc32512af035c18849558bb219da2d4c27d050e16a412c49538a0619f24a8c4d308c123063e888c10f7107a612281e9048d253e2698554929b097c14a494b8a12119a4a4c2050629251e102830e8d0717a43414945898619e24a1c20705de091a4a0c40107fe19e249fc6150d1d24f61cb84869277196449cc5d90ce124de27089358cbe19ca499c207061d24c61758207048d24be149829508120192496c2e5011d24ae101830e9253110c22f49278bd219ea36cc7550db124963c7800892471dc445849218986119a48fc2eb040e0c8411e491d923a0bac1778844923b1fcc17c880292371da40044919801e00442c049178eca002248ac4d508c11bc63aa86f092270c94193880a92230c8c187490f8d062072486c77f10be023a485c771001124263b6800888db036c236490786460c943ed490585f21932481c18b028124061ff838891ff18042fc88fd80f60f4435f87550e3123ee1ba846891f313f423348c18cf619f42f288c091ef142433e48f58a2a1a42479c0db062123c624c846691df13540d3855091db062407d48eb827a1302474c51d0aa1239e16288e5833e0d92471c5090d0123862de867a91bf16f433848dd80f6010c35e87530d59236e09c833691b3037418a48d784be002246ac4c30ced1b1e38a86ab80f61aac36348d389b61542468c2f306dd233e0e081d5011d23361ba845e9197030c18848c98bb215f2463c4430cad23160fd857c918707b42bb412b82ae0544029812d02561a86002807b0d361d5435f469f800a1a8434f48c189e614141ef48bf81860c5245ec00507a21a7c3a8871a91770c9418948b98cbe19c2354c0050d561aa245bc07b05b622d635e87530df122ce30c868e9163080c00448af86f6116a456c2170b1922ae0778478915313dc28583de914f086c300858c914b108c451c4d90aa9228626485170aa1) (ReplayFast.packedGroup 6 0x19f443f88331752013c1aa88470f661e4c438869d02e226341b7469d913e211c3c9887110de1e4434e80c7019e2c9c4488b31007206ac086836f01de0adc4c68889047214f410b86930c2a225a598c35106de1a9c15b8b770d3d1a7634e889e9657296c34f89ad806626b234ec847164e22445c0869c964f1e4c438864186de19044c6469d8f2221bc574869c94b707cc10782348d3b0c045d283510d4e1afc3558ba1164e08d41078b30809f0d5442387b310fe227c52d8b8106a603343e880c302de013c06780c711361e4c438886f0f222ddc34f869d01222cac448836f148a0bfc157868e94b71ecc52d8b2381d605d40844a5b94b60adc1b7884694b721fc3d9889b113e2c8c448889b108e1e4c4388ac7100a2914178836e948b296c5224b23962a2c8a5d6c71317570e442c74ba98cfa2e9a1f9c3f300ad2e9e19f8832974b00cc5d1c1fd04752e8632886670cd22d043904b9f83222dca5cec23b03be08e25cdc36106591a7618086a70d3a084c18f4b99818e03940844b978e8a1832591c86f0f222e5c58b8235047600e459185cd0e3e084c35f4b9790de1e440fe81f5172a18e4215886f0f2218cc31c84230bfa111c063845d0a9627525cac5cd0b7e15e439086a9088e2e4e063845e972315d45554b238c662c8c15586be971f21c41ef4b8d90be0f7a5c5c2c704752e2658685e710892cfe35f8b3f11892e1e01c819d021d2e162f485ed10da0f7a5c1c4390ad52e0615b836e96ff06b41b24b7d954a20525bdc7ef0bda17945814b7986ba0d6c35f4b77841e0c0c18f810304712dd60fa857c96e705f40844b7183ba24225b7c14501bd2db60d2855495f318e457c842b0d7d139e5a084e696d708d4007823896d3077451c45fd8d361a7c35f85fd0e352d9e180865696cb00fc11b4b63898a15425b0c02300420432148c29102dd2d7e11d8b5d83e20c525adc51b0aa12d66217855496af103c20a863696ab0f941f1846096a71d343064b51835a2d225a7c2c105520ab411a85790c652d3639086a916970c1c32b4b49881e104c2a94b4787da11825a2c21304712d0e019801b04752d0622e83eb08bd139e352873509cd2cfe2e3871e966f111409784cd166e12e259ec2b704692cee0d689be8a4f1ce42934b3982fe042259bc4450956117259ac30916492cae0d58b2a96671114262851909712cc6592869e965f1b7c0da4b2d882a104c3454b2b80720b5421580a496530c1c0fa84570cad2be631c863308462be2590cb1716421602593c1f503fa1a6c592c4470cad2c8e58b858516430e0438f4b1f8fbe0f7a58ec5cd0e352c6e1bd845e963320141028aaa962f16fc2be4b15888a131422e4b138bf616fc3194b118bee1a3a587c12d06612c3641d83de9617008c010810a943f287c0844b09885e1a643914b0788621aa43954b058b7a2312581c81107bd2c060d6819f0f952bfe06684d508b92bf6157862095f71314268872095f317ec38f4af78d4e2bd6389839295e70c7411b4af195da2162577c53d0d212bb61bd858095d7146429088fc95d300e40d5810e95cf00fc11d4ae5821e042401c89f8849b09340f34ae3806608da570c44701ce0302143c2c700a20a1a4c5c7f91316200a56fc44708b92b76552882a95b7251c4924ad9928e1e1a56bc94712d12b5621188fc95a707c41874ad183e222fa50fca1f0aa1269601f89a4959b084c5664acf91ea2a92566c20f13f12b2e4fc8213057208e2564c20f03e608da363c4110d8e0e52563c1fb13812b161668638958716f42be4ac183f608ea55fc2c30b8223f255ec73f0d412aee1758a469573011c21e80b0956f100c2354333880a100423542e185c20bc41994ab58a32147435286c10cad2ace2e587e886670ccc0474ab18cee19c426784e30cb61c6a557c25d04be1c1c0474aad8d3e175c38d469d80461a72460c7c511811e1e3c3800895571e4c0044a398eb200224b4c77f00111d763c180088eab1d7400447538f2e00223a8c76100111d2e3ba80088e931dec1ef473f8ef20022398c01f00111cbe0178008873b10641ce439988320e621cdc41907351c1e3bd8008872b10441ca439388220e4a1c8c41107211c1638387048dff1c1c37f46f78e0e1bda377c7070ddd1b9e38386e68dbb1c1c36e46d78e0e1b5a367c7070d9d1aee38386ba8d671c1c35943d18e7e0f4203dc73f00f5001639f80048e1f1cfc38747298e7e1ca2351c74b0d451cb63a58748889f1d4422746eb8ea21baa371c7510dc51b4e3a886d28d971d4436547138ea21c4a38fc75512d11a6e3aa869a8e171d5439846c58eaa1c2a35bc7550d6d1af63a986bc889f1cb422746c18e5e113a1e8c71f07a101ee362807a8d7b1af403d46a78d8201ea002c6a700091a8e3518004945b28b451c49f9804627e238cc4150e31237601088dc843b009410e460b882a182a217c40f085d182620a86088c1b1054306452b882614aa293c4130a4d14a62098528808700840214041804201021cac02707290e4e01383928723009c1c8442d881e10b2218c40f086103de01180f68e2f107438b404d80520132220c417088103f601580fc81f700ac07d4227805a089a310c41d0c4108a601682288a83106c2a04623883a188a2a1c41b0a8514fe20d853e8c4b10743124a1d856228720afc15f133125f620d897c91db)) (q (ReplayFast.packedGroup 6 0x321e107831e9157110c4554c858b9615ea641c1ad1903134c2a84c7f949e1afa63ec4bb145931ee2e281f5117931e6077838f145131de0858c75818e033c34d4c73818e042a638cbd7021931be062869e91f3037447c4c6d949e0c7a635c3e311f931a6263867698cf172c632c4d30ced318e2638c618cba19ca62fc4d718bb174433b4c5b8ce619c41f784c70e35316610b899d0746163a62bc18f06d131561b28349068e06bc47e4c2785a2309a629c51f0a2e23f2628c38f08f1313e2e58638989b174c33b4bd3869a2f4a625c37508d531262e08c4885870b0c55f88fd1893196c3384c478c0617ec47e4c45884e25ba621c1a111a531060618a1e987f0e3c1d64c3d8bfe278a61dc0c308cd30e62d58656986f036c1894c3586ea15ea619c4270aa530c6061846881f7121c07d8480985f17b434040fb831a03ea616c5ff0b151ad635e86b500ad30ae06d8466984b19846124c29888611d258ec5bf1639309e0d78364984b198c47e4c238b0200c45f84c2181c6120a60fc4f308cd2b56331868a8c4b10ac56a42af8c9e19141578624983b0e3423d4c1b884e18da60cc5cf0c65305e279867c982b17c4609c4050cf93046261867c981f23842be4c0d8ca22e62605c0cd1385302610b8a9e980f17941ef4c05914e27e2601c1a1021130061c789a897ff16dc34749019202119a4a0c94107112ff601f83ae97f7126c2344bf9802601625fbc443088e163c5fac69b0e220e425f9c9731555264617d899097e30dd41e04bef87221c4c38d4bed830a03ea5f5c38908c52fa601980cb021d2f962e388c497c7112422588bc97b307ec164899e949f0c0c182869a8d8b0e1436286ae886f0bd421b8a4e9783036c18a4ba98c3a1a3a5ccc51d0d152dc6179837296cf17644624b4d840a1e1a579c2d311c9253e21581ab129d23fe31c86330856108c47f4add840a242a53ac56b077615a2526c35306a21a9a522c4e114491db64328bc08d33224c42d888b00e710e4248856e80e301c440480710f422e8434c80728dbb1384553469990521b7442e88290dba20943b5876d0ca2196c32e866d145611742eb80190d311db64ca88d110611b764c18677106a134c416876d0dba20c42b5841f1097299c318407380e21dac4148ba10f42212c32880730cda11745158019104a197432d83ed0d331c840638b7080e701c45d0884b0cba196c3d0882910422efc412876b0cee138426e86990e421ad403987f1058a0d944d6819700ae23f41538282909701c45d08671109621762ec87f0909701c45d088290ce6138426e84cb0ce220942e280730e411db6413876d0c811b7628a853115b90bc6182865680e71b7403888210f4220a43b58909040a0c54061807303ba2f3c3544073860a2e6409a8ae080e301c43cf8ba100e201cc53f881b0efe0bc43f7477f8cbe24e2178c2f314e901ce409865f0ce619c43b3880f1016132c26e8bbf06820d0c2e288fc80e32e8403880730f52197c17887b10ce6134c3d687a70eb20d5432087b485e3197c33885d30f3a19cc26982f10f591b3e0b9817f0aa10bc63d3875906aa0dbc3da82b705e22912039c33f0f4501c65d0807100e629fc32f867310fa1b3c43c877f10be0d5432088808d9f21f445c8a4d07de212c42e8b4d09b6131c01c81ab0e42043436780e701aa005c579484b91722d9c43e865f0ce60d841f78a4d109600e4085810f013e2f5a425c35106a621e442e877d109623f42678b2e96cf2ba45a6c8b910fa197c1a983510ce621743be83ef098e23f4526c5c911a21fea425c10901de0d5443b8963110112c6019810a80e701c45d0883d06862efc1a0865f0ce219cc3be885d00f61bd435386cb07de197c2e285d911fa133c25684b11696095403983310612035403cc019002e1602039c25506620c2434f803317b22e92038cba116ce22e42e5893700e2197c45c80730ce501de15582a5046901ce2ec85d70b8a197c26984cb00e621ac46887f680e7033c06383610e3e1c6c3708b290d3e01ac03981b516c101c645c85d70b8a176432f807108ba11845f2844506f62934208841500ee01e45da8b2d0b16212a526c45d088a2f94585871b17c60d4c5d74071917217642eb85c50cbe132c5a6807114992d365e78b0b0e362d34526869f007228525a6c00303ea16042298b4c949b0d4c1a88baf17522344435484b975e2ea4432886b10e6212c43482f3087229325b3cba10cbe2d9c3394be78c221a325f2c03908c2043c2bc809f04752f8e5f180c7019e1a7c128c30703ea09425f1c45d08c22f3c32a84470af21a7c128c20d04a2079a5b3cb6717412f860f8858096cf197c5b34bdf8eb623f25eecb5d0b012d9e5b384530b0207c45edc32d061d2f661b1810e97af0c7411c4bd58e3e2de25e9c34f11f92dc65b886a89733065c5cc4bd185a618cc5df86710cee0d9432d865d09ba065c15688fc979f0e0c0fe8580979b134c5124bcb8b8a19c25e4c6fd05b92f1e1e88742978b111422d4bc38f2a23f25e0c78511f92efe16881a906c92ef60cc80eb02192eee01f83aa968b0b045a2471d8e3a13925dcc4dd176f17443374bb5881e104c2a64bb3881e10543184bb194e20c525d7cb0b11f92ea63fb876311f9233606188cc9743013c33e87ea96ef00ec0874b3183de0a4a593c5f90b151a7616b8364809f) (ReplayFast.packedGroup 6 0x1a8418f440d881a204220cc5d30ce110363d383d901160504206833504da08ac313877b011a022c0418417062a056455782ff06dd105e04683db082d10362068334882f07ac6be826a881b20ec13682d304920a2c3bb840d07b2022c0a081451aca1fe42e98c99050618e433b867116fe2f441f4865d0e390a2e40883db07b20f4c6af8d291b1220ec045833705161e9c191895702810a2e1ed83d907a6357c694833701fe23b420b828b08320c7a145c3db07b20f4c6af8d29066e03fc476841d08361a4c43a835b06ba09b414588670eee103410b831d15c2333435388630e26147423b847b0726112c213803f134e0ebc00c86a0883303bc5544417883a106c34988750516219c18b83191b050a2e664887505160d54413428b90e220446c4883b109a217c33e84c307a60f641ed841b082e358c3e2822b08320a2c4ba818f0ac21e9c06689d302123084431428b90e220446c4883b0cfa19ec6c5836f05160cd24bac26d0c4e02340418323061e25d46be82fe909b21c420b841b09f6159424b8d571099366e19188f29b3307141b44d97828a05026cac6b10081364e06b830c9b2312ac3394d8f81ae0c526c6c4590b01362e046808b07b60cd419b826b02be07ac18a426d84da3626664834b10e9361e0d786aa9b0b134c51d4d7b83e2282a436c207141509b641d826d10da105c20e864b1b0a0bcc3fc85d91af5361633d88709b071ddc206831f15c20d6c1ae8b7918a6293c11b801702153606239858e9abf0d546af4d7f8c0a1c7a6bec2050e0d315e28e8c570aa109b61368d7d160a1fe26becd7d10d9355e27d8417083615942b5848b0932063c4318d570f4d09b6436826d1afb0f645c28d310b7a35ee3388d798cb2357a6bbc0b3063d09b613687de9aeb0b2c55f4d73859623f26b7c5bd130509b613683db07a617ca6b5c71f05760b2c35f426d84da35ac6b7883b1ae30cfc4134d6f902235b66b087069ad7204419d8d6b04061c1a6b5c08b062a057c33e426d811a0f6c1368d6983de09aa136cd6504d9359e18280e7063d359612f870684db02341ed81ef04d9358e0e685030ad53586190892a9abf107420d868d10e9357606b881a9ab714545524d5983fa0e0c4b54d5781de34d2603c5ed180d355610288d89aa70e1c28384629827304c33d416d82d205b4053806695bf031c56f4d5185aa0b045754d4f8cc6146434586290a99353632683fb0c8d352e09e816a9a93178433f4d4789761a326a2c3230621350e156868a9a8300e40864d3f80f61d32133c267066934f609e83369a7716d419a4d3981ba11aa69bc5d709ae19da69ac03f02191b7e02086b30e2906ce36f81b29a672b442c04d318bd6178c5c74caf89e619e2570c039191d17d60638ae08bdf17bc1eb85f4956b104c55a42c385ae0b0a5abcb2d17a92a665d98a988c5f103c31748ff96ae23fa2fec4150bf931fe5a48cae98a7008463f4c47882a311a312c40f0c492fbe2098c528d4300943504a6f882629ba59bc669166d2af63988abc95d7104c5754bdf88262fba5e1c87317850c1e3e18bde809f08ac027424d860e0932570c30515c12cce3318b328d8f009c363498b970a262a697c0dd12d134b606b8a38970b17945c24d2b8ff20f7a694c82707bd0e76017839c873700bc1cd4d27888a111c35487150e4234961c88b269a470b4c11a4c7f807200cc63f4d21830a03f268fc263067534762f2867a980703bc6014d1b840a1d4a68cc6510ce1345e35587410a51335e43a83de8c5f18bc66b4d1592561d4a23fc5e50cfd11f623f847d078118d6050809f0c692fbe28e851917dd0af62e782bd0c65344e015802f090d0e6601783989a23142c33f4d0f86d60db41728ca69a1b080c51e4d0b885206bc2aa4d098852154a683cbcb18b5341621483ae9a070de41bf88bc9a0319643454cf187ae33c267fc92b15552406480846899fb136c33b4cfb83e20c4a67cc0c3062533de1018a3899eb248c1874cf392561e1a678c3dd0a1d33be50e869499db0c3c101875c99d70c3c674c203122d339e101875299cb080c4924ce384061e1a670c6ff0e41337e1018aaa99bb172c2be458387c6160a316c62d0b19336e1c583be99b3012c1234cd78c4a18b42d74cd581b2126c2324cd389c2274a668c65914191f163e283de999f16641cb8592999b106420d84888e5f00243ae872f00561222665c2171911332620e841b0d192a5e2f18a969917322c18f4cc793f619ba5e5c65b1795331626485190aa1330e213854c998316f42bd4cbf986a118a625cc4b0b0132f61bd84e1145531862678c609977132428c854c91f723ec2c04cb98d2e32de3848384996b172c4c14cb384160902658c6150d2906160928185024132be15185550aa2028c0c086a6995b0a94150858c9957142c5094ca78392329a654c2f9064208fa653c1b9011d3296246848094a7294c0b44ca38bc219ea650c09b013a18e20a4c1490211327e04e80990aa5327606689d299370bbc3234abf868e0d2435586bd0df22afc26384d705861c8416d8c998cb617243384abf8d7a1be433986770cb6197455f88fd0bba0b6a64bc6a50e7a14aa54eca9d02192afe2e88abe992b03ac0ba810c99270e3c23d4c918e7214a2647c1ab02191a86109820f0d4132362618c4a991708bc0854c8981de0e3c23c8655063d))) (q (q (ReplayFast.packedGroup 6 0xf43504e3785960d9271ac711072533ce40b832519e538ce24789009c63123c458c325116138be06d89649c5b0d2c41e4e2b8fa2035c66f830c9c53173c2138ac49c4f077c10e4e25864a24ac4ac87549c47028c2aa4e219026387e1928e1d925625a208bc1170696386e4898cf51015382e2f083de822f045c7054e1992921e1a4c4c51d1985045e4c4834b022e202c70bc0db1c2b11a45eec37517b9384e2018066884b189430487190e9e10943554def8fae036c6f74bc787ce2f1a708c443088e03da707c2050ea937264018973124936ce3f78dab92e6246a6c3ccab0cfa19ec27b85e11605262608b834b0fb637241ae835b1b56145428e8689107e22b44218d87131220da6c3c1451b0e20f26d5c35510420d6c1ae883d09aa1dbc41c85510a9a069435e86ab0d4e1c8c38a8dab1b660cdc4be8e0e9b6736cc4e58393070226042174e0f906e20fc1c889a91c2137261a5883d0fb61dbc41c811701fe0d741ad8e0f1b92145428e8689107e034c41b88ad1c2326244214e0f8986134c33e8846929b08144a64e0d84722dac0204d7f929228f25e3cbc70bbd045e08b8e0a9acb13cc6b241179afe123c24d811706961f6c3df883f106e1474684835d06b6383466888469c1b20fc600867d0ede20e4355874f0a3a130c27985050a9a330c58684210b4a30943048b989b97251c0044d7f9c16045c1a587db107a1efc26a876f10720d741ad8dcb106e125441f851d0886272c6d985510a9a11741f181a5028e30945bc8af7166635fc3454dcb86b60d7441e87bf1b0f1dbc41c8dcb034a361a6e5c83d0f7e13543b788390aaa10a46c3cdab0d4d2cfe0cd8d86822f382c08b848f028a03fc1a588390ede1f6c41f851d1c1a211c32c8d431b960d7426b84c7101623640f8890b1aaa1fcc6ef8b3e9c1b23dc08b48a991521f5208bc1170696255c4054dc98aa237242a640d386f61b244dc845b03ea07f422386a30d9a034a08bc1171c170d2c4204e07814206ca6fcc5e1163d045e1948df90b0e0d2c3b787db107a045c24f883f073e14744bd8db301ea0d6c18e8af7193e08e46ecc09f1bb1045e08b84951c0e20da704c681108d381e41e8dff15bb1fcc56e83149c0b07ec2c04e0387061602700c8591bff07ec5764dfb86f61fd26fccdfb1bf214741a587db107a085c221897b063237f632b86870b1937ee1a588429bf337e41a58837092a20fa6fcc329022e0d2c41e8df786f62f726fac69f18fd22c64588df3809637aa458c0db02420c4c01588b09be319f427983de9bdf24845124ded805204826f4c59b1bd12b6656c87fe9bd7036c4804de9887a0f1a4a0c4f31281379e64f82389bcb110c53189ca9bc720046f0c973147936ee6dd88189bbf0b1c6e24ddd866e376e4cc84669bb3028c2a94dd7868a20226eac7450c15374e22580b308f137464f888ee9b9f0e3c1d54d89836e36226e6c4210a99372e6a185510a9a05d46e4c0a10361371e668887e9b8b327c11d4dc38a16335a6e0c38f0f8136fe011802708f535f60148d7c9b7b318464c89e10e42064c0d186aa9b7715cc48d4d09834a342239bc7370e9e13a41e786089b73064c0d186a69b6f25cc3c34db58aa21074262871e9b6714746144af788222bda6d8c797106a235c4034daf8046009c51487809b5b0b144eb4dab89aa270c36480c901a207d434f4da992e625a2364c37b14d626e234bc0d316521a5c3644da79a861c643454da58a1601740b74da38ae20f7a6d0c4c30aa1367e0e781bd011d367620f83ae9937165c64d4d8b8a6e1a324a5c48f129536260e1808e92eb1edc4ba87d4815f191405786469b0717941ef4d7d808e023a6bcc2d3183535c64218573121534462f68d108eef1ddc4464d6d8bda09aa6b4c53707bd359628283de9ac70fac1d44d5f88a2022c1364d57877e354e1c383de9a8f12346a94d0f8d0233ee2828ccd89e6335a664c9b510b5329e0f88236984310bc2a64c0791a220025e8c61107bd2e2621e8a2c96db14c42444aaf8ff22082554c8450bc22e22518c8790a061f1a4f6c8930a061f4a4c8c67d0bca13dc5c6498d8c4e19ec33e863b0bc2351c4c5497589ee179458f47f98ff21fca4afc4f707bd25062828b0c925b1d0429548cf8aaa12ac29548a992e61d42041c083115121d60418d0e90e3020c49648678106301a431c083194d217e04189908c83020c320484d810627b2170c08305c10f7e04183de9077020c51842e381060b8a413c0831319204604188ce811f020c04747f992e6242a2b0c56107291f7e4b987528f4f2504231477b8ae624921e2c37507891dde2b987868e0f15c444b441d8aa20f942a9426d90fe1f4428384f5171d022e28484f30a0a1f12041c08304da19f443840839022107441d8d711b16020c0458207062a1c1c0af895e8dcb06b44f345d1835e1a722c2c42b16d915863548714883b20446b6808287b7012c480428b8b962a4a136cd7904d9001600286e50401020e04187de828333ec2be408d871e11d2041c3db010602346b4814081070a2c3bd808b01062abc0a0c28b02820cea145c8270516197c136c99504d9105e1c0857a881b0dd42c243d98ba20f4e271867682870aa411a414187b2022c0a08811081a035c1ed83d907a6050c6948315082e0cd20a1c3d901160cbc0a1440d87b2022c20681428837) (ReplayFast.packedGroup 6 0x1a4428a8b7c901f268440788fc8f0321843c0406b80d60d2c43989fe98d7026c5004873867e21cc035876b104a20b41a38349035a134c2aa8b7f08aa19cc51580a30cb631aa439c33f12c601ac567882a8e7f217c787406b80d60d2c39f88729a2f0334669473f8e7e3c925a8cb5110c91cfe4b9873e93670cdc3488903897e240a3aec0c313a61d723b6c6c30d7e1cf452785290cba195a035c34b0eda1f7c3b6806b035a06a40cb834b068e11544d9846f154a36bc68b49b3835a3c9c1a58e6e8edb01ac0d6876d08aa326450e8f1e8edb09bc03581ad0352065c0cf818f06960d1c22a8c99143a1db41838bc30f0234f419b8335027226ca3c0c78111f9287626e8f1a936714c434a82b10b7228741ef800707c214040478baf00ba26ca793c9730eba25cc4b187869e4b1a3c19a81ef1439015e141827f002a015a791c2ad0c653c860f389f89e3f0d2c1a48aa50a521c7c39c4f1d8bb2319278dc5dd0ced01ae1b2806b06922d8478cc4551e3228ac33b83ed1ae53c6626e8d7280d70d1c0354c5d83e233725b9c45517963c4c47e44b98cba132c25c406b80d62dcc62e806b065e0d941688b610212043c725807b063a0c6411889f90dea2f2c12b81e698bb01ac1b28b61021e115404d8c5c9e2f11544b881e711793c562eb867680d70d240354f1389ba3c461c08a2a9cdf201c3ff89630ff901ae03580c306c203fc1b28b611cde08ac72a4e6f88aa317645b82c30def137462e406b86ca026c086806b08ab1974737406b97961154515867707da01aa22acbcb09ba01ae03580cf018e0cbc39086f70d52095c18e830308aa28ac33b857903cd115622c84550af63386336865685b7338416d4f0f809202c2786cd2b0aea245a785ccdf06293c26730831498f72f142c08c7b0af53c1e2ba83de965b0c942cd8b2c9e0b0f8c2bd4e85864a3a1273dc3251cf53c0e672830e9e030e042ed857a8e0f1c1c5c74bc589962f1277fc37b137605344e54efd8b36193277dc9f704ee2bb2341c6830fdd2cb602589428a4f2cb438f85271b4d3be660885509def081c1964ef589ea1302779cd650cf93bc60f68a3c9ddf354c2314eed88d60ccc1c44eeb80760eb2774c5e51d2d3b9e0d6881699971f2466587cc9dcb304c33d867d0bc213cc5814ee39d2e17946b24ee1891623e276fc4c71db53b764c18a2519320fbc38e4edb8bba17243904ed988d607c42064ed783e2236276acead08d53b4e35e872308613b4606e89009d9f112423b4ecd8bae2f4a765c4ab089211d2764c37f07553b1e1688ea69c7300dc71c477b8ef6225272fce5f0f413b1647b879890cf219c3404ec3804e00942c74ec18bae15ea75fc13902d53af62dd81ef0aed3aee39d86b100853ae610383149d6f35f41e04eb59cc20c32759c32512553ac60ef80048973111425c4e7d864a33aa495c92b0ea9349e4008573122d30862218d26803b032c00e4bb5976a308200ec37f0039109620a84249b6b2d246da4e07845639f2207c40f1c0d2f1e2078bc680e308ac0384cf5864a33d24bac40512e92bde0138af69bd301246f44eaf81ae246a6c9c3231b2534c62f48d309d5b100c1c44e579cae0c4220bc5cd082d3aae132891a9d530084012875f05a608e216bc2d71d4f068c1b24e85893a3a12752c0e3145139d61928e7492670c944ab89330f713a160258e8489cf19442734ea39bc620ba750cdb310113a7e50083149d3b22a43ec4e9b89ba175c3374e9981ae047a707c30f1c1e1ee2734c1971cd13a5e69d85f09d2b219c3fa4e9389fe30ba748c67b0cfa304c2f08e8f89de0f7a746c2c503f6267a745c1e304393a2601f82389d0f3984187401d80a607fc01a801c9d0b071c06b81249d0703e42424e81859a306273fcbe1062539f60f88e611382339273dc92b0e9539e626f838108b539de59a88bc9ceb081c6c94e7388860232738c3910b1539be26586729cdb0f7453b4e6b99be1faa25bc4b7088e04da730ce6119d3081c6744e619cc21f526b9c2bb1ae539a60d486be9ccf07bc14a426182ca13dc041886704c20a62732c45101bd398e58c830e9cc308143a84ceb926633aa2c1c3e70b05392e0678e4a9cbf25cc51c4e5d8b9e29c2273c4e713f5396e2d3857c9cb30b145604e57925634b272ac32d062130863558aeb0e563082729c2a90b192d562f68b0c8d6711842aa810f013a2d541d3842f00861acc3954e518a1613dc5864e4f884617f26b9cc991ae5393664f810c9c9700cc0874e498e1a0e12723c445088e04ca722c67d182639126a5c4f71a953916528850e9c870e042304e3f89a2108c2aa4d6b8d361abc0214bf986922fe268dcd1b061d2fe66b58c54822f045c449884917f2227c4398795103e390c26b84c706922f2c71f4e43822e21245fc889f103e224c439879506922f2c33986770cba175c71fcc551c7a1fb46138e3e8fbf1f7c4034e41869232646b98c549c7f0afc5e14bf9822e207c5fc8e3d864a34525fcc1171092224c3f68bf911ee1f4c0d389e106ca201c169833f113a20d42f48335066e1a0413184bd0a0a335a5fcc1171092224c43987951102309c1a48e3d0fa613540d389e106ca0afc19f867d0d7e20d435b833714a2049c287815302a20f845fc4e3d822e212440f80d7067e20d419a831503d61d4a691c2171a4538ee71a8a289c73)) (q (ReplayFast.packedGroup 6 0x84c0c08af7072600e463b87109e9b0c041a9841a9ca31efc2f08e509e433c84348818b066d3d2e10b88ad063e0ab46294a6981de162c534847a9e933cfc47e4f479aaa242a7a2c51d15493d0e5b387da9e830b5416088fc9e7f196c2e2866e9e7b1c343934f3b866a18843474f398a3a11ea72fce5f0f393b9e06e816e9d9b01fc29a8be705fd3a3e46c87989cdf218c12e83389c6f18ac4cf4ded87aa0f742f84d9187aa0f742f940f588ee11d407a8af69aeb1a2c1518c249a7f0fac1d74d218212043400680d5017202dc32b4b49835a15440c08b4916c2155433b867307ce196c47e4d19835a136c5bf82a316c2318433b8673188615545a483e70cb6060405188fc99c7031408749658cb23b1c6308ecd0ce122ee4b280dd1176338a4b2c20901ba25941048ce384560cf451c4cb18936119a580c22b067904866908120918700ac6f6486b81ba21ac189486f83f61f6a435cd3906ea2f8242ec49708cd0cce06e8332904b07ec57347f78ce619dc32f885c8f0312ec235476d81b61264092469d99620e6a2bbc4151a7e182a19ecf250d3a1db44028891035a20744f3889b067e1e04419868f0d220cf42db86150aed1db634e876d0fee3b9c5b083650596205c5a48abe8edb1a743b68f250fee20944f38b6106ca21ac6ba888e8edb1a74792876d0fef1ffc3fb876316fe2afc47a8dd88edb1db4412c1ad1602338c46c476d96c20cfc3b6868f0c221a4430a88250aee0cf60f789030679209634786110c2a230c46c476d905a209479a469d8d3a207434e88051e4a258c3b6819f0f871f443c0ccdf11b11db644480ef0f2221bc4f38365021a042444d82cb057600341a486a70d7e39bc527831f127e225c1c7821908f2112c34f469d92c61a743f785450d0a1db40cb81a9102a03bc1a3876708251db62a28685102a03bc1b282cb05762d841a484139a321044209847a8d3b3c944b185450d0a1db43c088030ffa03bc34e83470fee1d8c1a486c30e7a1f0c4ca47818a8a1a143c0834706ca0b3416583490f1a21ac6c888868edb189c3b687630fee1ff40778e37033e1ee473088d89c6f04341b2809b068e0d2445b476d8eda1e060cf8197035215143428f390f0136460778d198d861aac39e87c30ce619c476d8449095611da3e1c6510cba14a423b4781868e1d6c64c87810796177468c87c28edb3ce471b8347069232642a286850bb21db23c0c7c9060e03bc32e84491b2211da3b6c6710cee194c328865d13421f0c271878101de11e4084810d08ee1044006876c8f871f243e180ef0d863a3c23b4f3991b23cde0f888c89e4b017c792833f10513cd60d68d7506c939c62fb8e70932334444c8867a9e6703bc4444c35986a11a262dc71b0cba316a798c3e50e393cbe23c847b096614a2796c2bb1cdd3cae24487829e5314042788748970b27c4640498b970a262c2f0880295eb2bd438d4f27872628a2790c8b3011d26be21e89ae8cd33c3c33d44e78cce19a4273472f800e1cba78fc3df0bc2223a787c5b307bd3c2e2e7857d114e07fc0fb869f117a146c3534ef78b1a16b40f34e8f8e7a14a2035c9e71139017e1a5805f08a201ac44f833f106a3bdc19b8e45027a304c747867a9def0d2c02f833f106a01ac44f867d182619ec2778e8f9a76335a737c09b058a2372721c515154536862f387c49957199c32b4c83819a13544e94bf3867e20b2129c2530cf92f4618a8ef706212df6061810894f334441ef46218b720ac431049ff8b7a2dd234ec1a90d39017e567833f00bd18be222845c84a7258c6098a850a1d057e3e885011121017e02f881500d620743488537182619ec53c8b0280bf057c02f882b12c620b40d689bf0fb21dac412834b068e0d242e886e516fe1fc410388bf00f61bd4361873d0d4e1ac40878b150c5e14ac1298c330002010a02fc06b00be222419a868f182619f42dc886194a20f7a02fc15f10c2017a317c6c30e7a2c54087852b0aa630cc46e801108be1944317405f93fe01ac44881ad00be0cd25a8c3911351017e31388910f2626fc348868f06ca1fac28a85370a7a16e415882b7059a2e3c0478621100a017c1038c330aa60a6c42c841f080216640248397078527fe0358963111216d6609867b0cfa0cd42da8e8e938b07c4573494597e62012439c4d502a1218619a86910d1e304c29b85b907bd057e035886108a2057c44d888710620cd43478c130d2219f42dc853713fd057e035894510c227145a8815f01860334439881d0f761a4434785370c2232ac581487380d6114407f8873035a2f44348868f0cfa304c5be4bd186ca3c2c1b0832d0fd60c341628b18938b1e140d68b60928b222441586838cfa304c33d8a511c15057e035886102be20b441981ad0d221a3c28a85370c2234a42f389450aa1057e035836101fe2f44196815f103a205c3eb81ad0d220d9428a82c51b421a0a0afc06b10e6271419b83110d2219f429e815e938b06b41a3806b0fd60d946138335138a043c7258249063a0c641188f2097a308ac1a4834700d621cc5e884d189a2390a5e8c1ad06960d940878b1501361b0c35e88fd116e1cf439185c70a56154c4fb842e96fb14dc30889ff8106143a439c8910d221a3c609853717a121864b188891d22221a035c34b10c201ac40f486180d6218434885151906205a430c06b12c6) (ReplayFast.packedGroup 6 0x217203ac1b506aa20bc03a88950f16073441d42b191b6209a0dac89900ea225445981b5105e226403a88950f1620441b782fd1e4106d644c8c9706461ebc04f888501de151419087e706c221a43c4835106a606d4158803f021a042c59780c501963d320dacc9706420c8c3d78075112a027c44280ef0fce00e46a0810d0f9a063c46881b485631b0c57b873d1e5d06d664b832100ea22543c581cd06de1904174882709e2140476683de813f027c03a8895192e0c8c3c581b510f6122c158836f06ee209c1cd8533066e23b424142b1992e027c7b48075112a0c843f383230f5e1e2c0c7836710220ac442a803f021e043406183e9863a0f166538314856310e419a82b111be192a0dac96311320d741ad8c9700ea225419087e706461ebc434878b0f1206d41bb81cd0f9a13840668a7b170e118431783ed1e910dde248843906de15b42998826836b325c03a889506421f9c19187af10aa00fc0da831d04720adc1b7818f039a043c06687cc836b325c19187af06421f9c42a803f134e04341bb818f180d027e41783551e8d01d61e287cd039a325c19087e70a8a0c8c3d7886900ea027c07788851dc23da443d8bb9036a392c4b1889906aa0d6c75185d30592296c31c8c71013a27e20dacc9706461ebc07383210fce0d844348789020204140da8b45165d06d643d8c9706421f9c19187af10d21e2416a80a1173a18e42e985c11002378403884c308c218bc5a188bc813f01d404f81b50503325c19087e706461ebc3c48109021a030c01f8039001a3db46e989c4836b027c03a83c50f9a325c19087e70a8a0c8c3d7836110d21e240da887b05020aa459782d500723b5c11d42818f9a325c19087e7063e0c0446c8ea303e20b2411a41b5954a0a0418f830307d201bc16081b516d6293c37042818552083c1f4409f80ea0f143e68c9706421f9c2a283230f5e0d844348789110a3b8443d809f063e0aa41408109021a392c01c80c70d410fa659782d50072028408586390c6e31d42e08689172d027e2a2836110d21e2418b896311320d6c6298239021a027c5974281965e0b540508c4e80eb01d4442896306ba226203acc9706461ebc0758b23018601d405c818108ed01d664b83210fce0c8c3d7835300da01d42a287891d460c542e982c91656296c0f886390de61c9c573842d079a0fa414043c5992e0c843f3862706461ebc43487891ed60e7444280ef1a2e21ec20d80c3018a032c6a089c50322043418a8031007e07c442a84970b3e0f144b54d41833a35024e2cc9706461ebc07783210fce21a43c486a1063e195452784790d7e0c547b682c11389106e0778b87173e269c08580331eda11e432a844b08353db61c98af70e22084c6364f6b9ed620bc7b68c4d1bc53db64b188991ed2325c19087e706461ebc3c484c309c61384267887b0916119c0618b8718922d5a7b5cf69192e0c843f383230f5e21a43c4835306a224dc62483d918c219cc43d88fd0986122c61d8b869ed319647a3c96311313d0e066887a9d270a843634d839d2619f433d84ef1b053cc6174836a850309641404f17832a1542778c3830d3d3b7e33885d3100139be10385d9100136562ec857a8d771aec3f3440d8b7a10326c7cb670fcd1bf637e87e69a1b343418946fd96b61bf264bcef1061d32060d389be97b7037406b887b00be1eba5afcb5f1b1e1eba5afc84300be236443d4b5b840a28f2565c94714791c96737816a8863174c62486710cee18e432e854b1e610dde3f38855007e2b2440c846f10d21e2406180cf18ea031c3888725072a0eac1d6837708622b2c1638b5e95972b245654431807e21a408680a1062a07c4573823705921a840cc843096b32bdc23d483988521532394c6731dbe19c235dc6bb0dfb2d9c40046bb8d76068c0c987290dfa21ea394c8690f120d1c5b946bb98c22f2c13788690f121bf443d84e10cee175c39086bb1d8e0d945e782a300b223f40bc81528dfb206411583611afe036c51e820517b5083610188d88287211c7a1883d09a619dc42381430bb21fca0a1c8471e8620f46c2814281a7134c0a280ff01a5050e42385cb108e171410685d7028508367a18bcf1079050e1068142853f36543a3420d9216202c06b89488287050c342826f1e8620f4423876f10721e8c2698adf18f615e47b3820d053e0b7411d86fd085e2c243918b150d7a041c5ad46fd8aaa0664640429f8df21bf435e872903322d62106c4d315be083414f82a11e2d32062a68555020e2c544e98c96841b3d9c56f82350476083445e869f162a1c9c0838b588287211c7a1883d09a615143b788391092196408b87a315be2f3c74d8f3f0b963d1c63d85791ece320415181429903134c5da8aeb033232027b3c1ab00721554051823a9e8f3a6c1bd8c7a9e87202c7a18f470fe53d962bf8c8d14f53d0e423822b1e85276e25f89da8807100c1c54f6385820b543614f6189b631321dcc3b908d13d7e225844917c6340c76040f7863e05f407b4f5d960615d448d4ea7868e0d245f6cc4918c20f6447e82c31d4d04460888bec9eb7125c6a9846887670ecc2314f5996aa1fca7abc8c50fb53c1e23183871e0d3d5627d867c9c4f08bc7134f5385aa08e27a8c217063d324e28a8c9294d30e3c5344c8f8076323a5aac5e516a93d3e077844308f22a9418f820f042e)))) (q (q (q (ReplayFast.packedGroup 6 0x107c1e0848306ea272c3c1415b810e021403e8029000e00ac3b480db0e4e230c08e87610646063c48581d908ce141c27a815b0e521d2419f8d1f14411ca64f087648a7b001c29e820911b11c9e06d832511851bf6688867d1a3a13dc3a446e1810e001c47183351a7a34ec6b687488d770c9c1b6468386ca18cc31c8175055a103a321c903066d0eb604c83ac8c83123424245d18856170616a86388b6b0d4c57483510d8e269229eca790bca238a29dc4d314bd10662138cbb1312147426c85531a1206546238d750c6d0ff62e58cfc86ef135478b4333988e35d4319407580ea2062158c36d1e62218a157c32706d50a1e279898a8503123c233426785e60ac204fc443115d01d604f8281112e01d4341889480eb01d44218287111a099c43d834900be0d2c3d788690f120d1c2e886ab0d4e1d3c35882af034e1f345af895903e21f9c169823b162e0b4c02f860d1af218dc0208625001a2c52157c26710f601d4421805f0f5e279c4df8e7d0fcd0a1e04f82810b6a225a133c281112e19f404f8281112e13cc282826682db04f40b64281855e1f3403a884317b60c54143887b06660abc3e68281111a07c437e8e851cea215440085d9138d0a1e19982af0f9a0a0444682870dfa2362199c2af0f9a01d44218bdb0cd61ebc02f887b13be2f441968b0106962262157c07510860abc35d4313868e36f2157c07510860abc43d805f09c21ebc1928aa70cee030c7378312855f08ac03a884305022234335809f050e1ebc1a588991bc20cf2143c49911610a0603a884310d21e2414382af10f60ccc40082810f5e0cb41158f3485030a1c157887b0666200403a8843013e21a43c483250fce0b1414087cd11b207c41b3c2c506920d1c61386ab066a1ca4124865d1db609fa157c28700ea210c434878900be134c55087af0cb6197451583250fce0d24613867707da0abc62a433380ea210c19987af17a234645ed87cc86672d6c5e0428780ea210c4348789050e2b2c40082c50fce3cd43d7833310f6036c686433386923c62157c2bf11f90a1e1438acb10010a1e14087cd13be1764632887a850301d44eb8842827719f4609867b09e63c3a04fc07510860cfc4174075992e0c8c03a809f112e04ec44687af0f9a310c28a82810d222262140c88d19a21f3209dc287027634f4133c33507be09a451e413b850e325c19187af00ea223404f889706421f9c434878b0f1220bc32f835306a204ec44a841910020d5444c826706de0adc42682810b4a0abc5778884855f03bc57086ab0e9e183460d863715ee286c312428187be2bf429d869284cf325c19187af105e04ec44a835511320d4c143878b031e218c133888501de0a02133cba91ad21a4209dc82f02760d5444c413b80ea223404f8897105e197c133878b055e0ac4413813b0a763bd4550887a85630dbc43186190c8e192c1588692855f0a1c53e83de850f0a1c44a82af06662002158c51507f90abe64b809f112e0c846c74287855e027c44b86271e7620bc143865f1dbd0a1e13383d7050e189c0308367055e0ac434943678c422bf414b42b1856201d4446809f112e0a1c15786271e7620bc1a8835304ce1e2c3c485150a7a21341b789ab031e07c42a88553098e2c5c31242b1992e0c8c3d7807507aa0a1c15786271e7620bc1a983d7064222140778281031e0dbc57e86930a2a14fc552808900fe21ec17f80dd0a0e26c2157c09f112e226432c82af06aa20bc158837710f50ac63c48c9706461ebc19087e700ea223404f889711320abc44a828706ce0ac432c80dd06b60d741b7818f0b822e644428d4708d621541ba89f48b831a242fd85510aa6131c2124367992e0c8c3d78075111a2254158865906ce0d544174367992e0d9c1bb887b01ba167e55b8ee686ef225403a888d1526174c6f142b187c221a43c484c30a0e29ec43d8d4f0b82253c5ea42af813e225c44c828704ce325c03a888d0f160ddc68083550bee20bc15783fd0562192a1fec41f0c86292c2a942af87ae0abc32383f907fa0d9c75f882686ef226414383d704ce01d4446809f112e1474442859f055e0fe41fb837709a634e443d459f850e027c44b8075111a325c190837709a621ec6a385a086ef027c512889686670a1c13382f316b626aa143cc9706461ebc03a888d013e225c3e68c4311ea334444c4267813e225c2de82670cee01d444684d309b621ec19987cc84cf027c44b85bd04ce16c434789831131099e1ef809f112e01d4446826709a6136c43d87cd1b2203746bf42678b7a027c44b866f14f6197c44c882f066e12fc348409f992e0c843f3867d0cf6304c2de809f09ee0f7c2f28266813f325c19087e70cf616f404f85e904cf2314400409f992e0c8c3d78075111a19f433d8c1306421f9c3e6809f105e3b8c03a888d192e0c8c3d7867d0cf6304c19087e70f9a027c722882e813f06842de886906a22fa404f88010bca0f7c5ba84f31e862b9204fc1a10b7a21a45f4835103f62dd41438ae513f203147a64075992e0c843f38075112e360c40081fb013e270444a41b586a21a9c34f812d0be9027e03a8e91112d01d664b83210fce0c8c3d788690f161e2404f888501de06d41aa882f00ea1f3420d8d17018621ec18a81f106ee063c408810d007e215442e8a5104ce3d6a1bbc36f056e2b9c42a8a250986) (ReplayFast.packedGroup 6 0x1c3c3890b0002036c069848f0f06126c3ba8087010a01f43b08c010f1615c41db8a2106220c5408c81f1019e16041ba846b13320cda067c31503e21d843bc801f019e05bc0b4813d0e9214f4030879306ce1d921dbc007067e242a067c4f50a0e1d2203ccd9b0003001c3c38087010a01f4017802b14720edc3c180010caa0c043b48a21019e1d4c03c84a7121a122428a85370e5e1e4c621875511b20cd437e85bb031e12843a4472f866e23dc48144a788ba27f43774079810a01f404380010602288400383b70f06195451c80d30f0e01e4246896915fe1d5419a8d3d0caa2bfc32980070eaa021c2dd874904d63444550879280f3000400383b70f060c141818a3901a61e1c017801f0056129c22884890a2a01e435186cd01aa068446985510ddf30443c940cf810a01f404380010ed20c1418186550ca60edc3c180071472034c3c386ef1a860d7418c87af157a1cbc06780cb003224343aa8be111b11cbe043808500fa042c01a80110eea117c246890c8ddf0edc3974001800e1e1c377896900020edc3c1802f00561e245c287928f13001c3c38001076e30442a8872f8a2a1cba381c5cb0f1d1bbe3b483b70f0600040038a390dde1bf40038787005e00ac24485150cfa1e4c62188d90ea91bf637780070f0e28e41db8783005e00ac0f884890a2a19f43c98c430eaa037462546ef800e1e1c1db8783005e00ac26189f10aa10bfe01f899c848700fc573899d1d2608da000c0071472034c3c3818f03421d5400081050ed2090c25380dd05fe13d476a8ee685ff063c0038a390f0e06b43b881a10eaa034c25384a105fe1d843a488d903e226742cfc5710f15128606e85070b3d090e3b4800714720004082810101ce1e1c0d68771033206ac1db878301a61de4246896904861d842508bcf03ea1a844fc82a3047112863bc8237179e2b32121c02d00520c84121823d048a166c7034243805200b448f876506422c5415b82f90f1e128472e82428943007c2cc80750b9e23fa000c00714720edc069831f0552000425387690f0611443ba80070f0e06843aa81ad0ee206640d5818f010a00bc0158d2f05fe1d8410b878b0d8e2694244878f127e1f3217fc00708a234bc070c321062100063bc80070f0e28e40d58199055206843aa81ad0ee2063c1db878301a6021c042807d073e12344b484a10f2603845108769066e049c2fa80010216030c06783110d420c843b040018ef2007c03d86f50d7a1ab400080330d41000601680290ec2010c48f83210002003c005876506d20adc2d440e1800e01f419783550ea61a3c348836f06da276c17f80e106560bac52942ff810e01f4190867b0dfa18fc17f44a1951a06643bc81ab003e0aa40d68bcd132d0ede0038a3901a61e1c23784a108a20edc0618c030f121d52370c0ef063e0aa410b8af6876f001c3c38a3901de034c23784a509420edc23b85150dc220021dbc0070f0e1b843a9839f01de11bc32a844b063e1bbc28a851f08e21c0c0d5810d013602741db807514ce162a1dbc0d3076e17dc30a86370f1d1c0e1548779003e1af435687030212043400686a100851c0e3bc82a9003e1b0c3818007035a06842a4835f0eaa23dc49a87928ddf1954077831f0552112422580070f0e1b843a9839f08de11ec377821704321ebc3f38abd123201e408547e7803e2c8c64a800d1ad51ebe0d58e4c8f0315f400d857a8ddf0aa41cf80d3000e1e1c3bc878b07261c5438986ef076e18543c78781043a077c58e857c8f031c4c38a82a90ef2007c570820f0d4e1aa40198c94876f021434a8a330a7e0edc3c046e1873e03bc28e8f3908ee0d6c1ae86550ca20c7c5cc85890bee1e2c57b8a3315c216643b040d38dc21ebc00380d314721e1c3b487e70f0600bc07d47e78186001c60189d31a5e1d52370c6e11a261e0a3e6c97d0a8212ec0b446e18f5e001c0698a390f0e021c042807d01de1f9c4868811035a04342a885550a2e0274043808500fa0cfc1a38a2116921e4c60f86e10f9920463b8876900fa021c04287e7121a001c0698a3901de1ebc3c3801f10221e5c28e83551e720d741ad88e90a9a11dc51081a10caa194422483370eaa119c18f8b99097a141c2c487490b4a1092408c07d010e02143f3890d000e034c51c80ef08de1ebc3c388110f2620643aa84670a0e13d43a4853f0ae201d41888315064207c43b08217063e08d42c68be70ca61e3c315866e9033021c042807d028a283c6ee8a2090231de400f8007183e19ec33e850511ee1d243aa85a50bca17842b881a1180603143b2878f00ea15442aa88a508563c2a3f3c00701a628e43f3878690031a443a947e7800e2a9428e8acf0ea51ebe003878701a628e468987830f5e030c261846712d2134c33e87928f9b021453b47af8986021c042807d000e300c3948755121a119c3c4cd2f0ed11ca655280ef1391056e07581990211034e3b4800702b625a43c380290056034c19181231186063c0e280c30eaa1354017802b13a629842a840d3800e056c4b48787005e00a4015890b01a604740618eaf0eaa23bc26a851513a6120c3c140d3800e1e1c485815b12d2021403e818f03b23abc46183250ec21ca40038eaf11860c943b0890b01a61e4c49389bf0f1d034e0038eaf11860c943b0802f0052007c01584d301a615442aa87750a2a)) (q (ReplayFast.packedGroup 6 0x183c03a42278ae601d208bc59700e9033e2cc80748137161c2d040878b2a01d2042c587044d01f62c3822880f3164c03a40738c2a01d2033c57100e900be2c3839c805b161c2ce402b8b0e0e6a014c401080a118a000c0010ed1007e1b7836d05d60caa003c4cb0c5d0006003802d00020cfc484400180fa021c042802f121a000400f87590932036c014802b023a071c03380070e4e1d84016818f13c2245c68f807309da13e43a4407380fa021c042802f121a007c3ac80db11e20002033c0851bb5007e000807d010e0214017890d005a01cc3c180ef1eaa1e4c07f83610a8a007c00380670eaa067c1b28109021a0d2415180c301360d2c5e884130ec9019e3c980ff06c201f40438085121a001c69789df17a20cb43b2822b067a24ec3cb402d80fa021c042802f121a00040168f550f2500b6003877100f214540168355100100b6000807d010e0214017890d005a1dc45108067066900b63b8807900e61e0c0038029000201f40438085005e243408b8a3901de1514067802d0ca6196425a831f03020aa4294835f0e0a1d02016c0070eaa021403e808700e61e0c0038029000200bc4868117147203bc0168779003e3184339867109c6176448b891f0ec22f2c14680c5019622f41818c86851b03bc3bc801f083609ae0858b231e9508264d3803f01a7053408640cf800e0c041aa865f01a61d4a03cc007000201f40438085005e243403c88f909fa07346978ee7092e3b5203cc079019e0c0432f80d38ce6082426180d284131e2c49f8a7f0f1d045e0e983230ed9034e039878301a60db40038323064228e4604876081a70004039878300fa021c042802f121a001c0c781d3147203bc53481090eea030c42e40cf810e021403e89b3144101e6039878300fa021c042802f121a00040168029000e1e5c1aa865914421a2c1ae8337066a019c3aa8e6d12062664135891f0ec201e40008007031e074c51c80ef08ee11ec6a0810d0caa00fc37040798bee23443c785ff0f1628cc2d184970766159a033c08700fa001c27e81cd11b23b9c1468a8700cd01ce03e8087010a00bc48680010916344a017c001005e00ac03c878300e6017c3ac8493090614c41a5879680e700043b8800701a61d540e680730186254c18883150f260c840f8800704122344381857c80e7001c00080790f0600bc015807316da1d4a039c77101a60004003875512a61e4c0698001000e1d540e680790f06033c3ba849106da0c843b0811700ea26043c78a3f00e5045e015893c819f034c00080070eaa073403c8783019e28e41b7836d056e0c843b0803f17ae269a069c00100f21e0c00380cf147211440a280df019a344c2488775173e0c4418a832103e21d845c389a701ce00fc3bc8243046e0eac1be86a0819f00a4015849303a60c8c091407980f21e4c33d867d0b7a130c4e980c3176101e600380791216017c06987551a5a00040678df70ee9034e00080cf197a1dd2067c05f0eb200bc0148779003e001c24e80cf0eaa3a9c270878f145610e45f840cf8eb200a4003802b1a5a257203cc44308de1144000800700f21d540e68367147203bc55284790a2a033c4a987930ad215ac25183bb073e034c55284ab0a2a1dd45c1878f0886001c26e81170ea615ac20f85cb1095045e3c78087005e00b43bc86850cb2045c18b878b0726164c38886230b4a1c7a18bc58d05230c5c32b41178ef217ec2ff8af481a70004067800700f21d541b38a39154a14540e6877508de1d740b78a75000e1d541b38a3913960dd43ba8aa50a2a00040e6845100fa00bc01483c30866019c498876100e223ac3a4847f01a61e4a067c00100f2001c3aa836714723ca40678c790b3d033e0008079000e1d541b38a3909863ca44e585030f26033c3c7846f0eba034c2e587611af615f2067c375019e0dec3ba80d30b361d82069c01f12e23d3a067c02f005a034c3ba8c79019e1e2a069c02f005210e41e140cf8c1e164a03cc0790eb200040e9802900560c8c08d80c30886117466986ee80f3110c0668d170dde1172000c769000e1e1c03c89690522135400080d3019e030c4e98783092a270c3ba40cf819e351400040cf8ef20edc003807912d21e1c14884d51216000408b88ef0a2a128422e8019034e15541f180d30ed2030c042814500fa0764014802b02360c943b089e114461e0c28b80c906ea107c017849f07860e7c07f831503e2033c2be871b163a3cfc3c7898d0f251286017802b08863caa1dbc00700f225a43c3829109aa00bc01583b71216272c6e88782876f001c03c89690f0e0a440008915018635143b44291800e00043aa8367000e1e1c03c896905221e4c2698779003e242c1a38349076e2a8422a86770cb60fb462a88fd06c6388a1dbc0070f0e01e44b4832989a628aa148c0070eaa000475783b7000e1d5400080d305220464188876885230004014802b02360a4425083150651128600080290056128408d4291800200a4015811b0522128619287688523001c4858761041207c44938d110f1e348c3c585710e9213dc1488680876f001c3aa800106cf0714014800700561da475783230235081e11a809b046d033e00f86b10d3e083c11a82370136010203cc7690002021403e8029000e00ac06d80791216045c067832502360c340ec820710d6142445d40cf80f2) (ReplayFast.packedGroup 6 0x14b41b380671aad099621c80db0646074c08f856f031a13b42c88a2c827f13b42b4800908ce02b426080dd030604fc047826506691f9627683de8f9b10d427c85648f9713e42768074815b15a405685648f5b14c45f342f79a920bda3c7c4ff0f1d1e5e21c864e8823104420d479385a62b9a3c7c4ef07bd1e2e27d867c8e2f023c2c883170c99183e24e81d30add0cce5d983328907172c24144e78cbe139a2b6c2a31e450bde24b871680ff01fc30742e18b360b820e7c1cf05ed151627d8a30893f151424f41d98a8a07620edc54503b514462a285108a1f1514287450d8a8a1432252c545094911062a284408a8315142a0453f8a8a14fa041c56d0105159e2b380828ad715ac04145698ad2020a2b2c565010515be2b7808283a3074404141d583aa020a0ddc1bb010506fe0df808283830704041452d8a5a020a278c4f1010513be277808289db13b404141d383a6020a2aec55d0105122e24580828927124c04144918922020a24ec49d0105158e2b18082887f10fc041455f8abe020a21dc43b010510e621c80828ab7156c04145598ab2020a299c533010514d629a80828a5f14bc04145318a62020a21ac435010513e627c80828a03140404144ff89fe020a219c433010513f627e8082838f071c04141cb8396020a281c5030105155e2ab80828933126404144fb89f6020a0e6c1cd0105125e24b80828b2b16542cec8b30b391e2611489928f0f0be4157441585f20dba170c2f905c1104620884150b151e162aa855101462fba3c1c42109ae15523bccc130cfa179466647778aea002219ec68b06b629ba110c9490011020e0418776828331642c04083902e020c110814110a60cf43f28779180238cc44147798f5a0504429833d0fca00fc1108b5d133908860a08853067a1f9404188650186205c06e80db0f0e1f2c3d681dd007e0bfc10b81fd1d1232b438241418282020c40b80db04421234041881701b60cf43f289a9071a03ea0a0c8171c320502110c7ad067a1f9410b888301de0c7c2c686550bee11dc28a86890d26224a041c879067a1f9404188650f0a0884416865f0ce6115426e8b3517962f3c45e81f51696114c2c0453d800e118479f837b0a7a1c7c3bac2110e222eaa3b8c2f306460daa16fc2ed05be023a19ec81702820cf442087870642251a3b6c4e114811da62cd8cd8867b2fcc110cdb70283020c3ff81411276224a0a0c1410f5a088442080830cd61ffc2ec857d03f60cf43f2476589c2331a1f9cb2b047200e4353427f91660fcc4d942218eca09fc04142038406088408b8ca88ecb002440b8d610ffe23143f2469d8d3a12023b0c32113bd1d761f183851e7a10b2321c2c91049120e2bd857d0cee0f64558801b09c239220d9c643066a120c34a414181061ffc2ec88170282036c43c80d70f9613843ae41418ffe020c2ec881703660c940a0475d8cee020a189c8b30b4506ce40b81b30f960c4c6a2884086271f943ff808310ca1e14189872f89c63c6a0d9c8170fca03fc3ff88650f0a05143978841058a2fcc4f08347069206cc19a809504922d7413e472f902e1bce19181c506d9186e24d88b087e716742ca43d587fe0fe41e442e1864e285a0b6c3d509ea05b2144c2e10b2e0a2409c861a84ff17643ff42538b6619ea041c8910106223c49382530ffd06f60de859084a71cbc3f2889101bf2c1433d40838eba21e439787e50f0a21943b084c301061eb406f82c904fe1f2c06689d311062e1c52d89ad15be1a6c5bc825284ff1d84448850b09ee0f7c2d281450e5e1f9406f82c901061eb43ae887909861e144328a5b135a2b7c34f86b90de607ec4d68a5b046a08ec1098039159a3d3412c85a907e609fa06fc7ff102e2d343ff80830ec21d7444888170f0e252413080de84a71d7444882531125020e40b808310820c8c56c872f158e1f923b0c67d11211d7609d88908107020c3ff8787067e25cc416473f83da0022041c0830696224a041c083067e20b439787e503f60b14137899f112219f433d8c130eba1cfc3138e968ebb33c428785f109761a36039868c81071cbc3f281fb058a267c448806701051cbe679872e8eb3128419a4749822e01e21cbc48d072d1cfe448867d0cf6304c2798f1e8e5f1e1c448872f10821eb402f88790aea3bca397c8171ac21e1a393c48d08c51c961b380fa8e2f35947774705821e042c0ce89f88107020c33e4703856e267a37ec369066e04e42cf46ef9a3a3bca311c0e90215188606d82808c3f00ec50142f785ee28ba2c3c26f0bdd0ac641885870669000600082b084cf0004133461b80021c9230bc0011b9518560008d888c1f000439f45bb8002235a20dc0010835168e0008d9e8b43000443a459f800221c22cec00110c51666000885e8b2f000442642e180020b822cac00110750b8e00082e28b27000438b45918002209a047c001011d161e0f789248ae707ec4e34571844201e229ecbcf000e2b7c45e45218b9621f2265c52102ea1542004c0010011129e30c86928943161c75e44838b0e188203acda300e911fe2c38cca8837263c03a4413993601d21ddca5d00e90ede4b680748767333c03a439d927e01d21cdca6500e9088e1118074872f24f403a4225844a01d21bec59100e90886110807486cf0e5c03a43178c2e01d2154c61f00e90a3630d80748453))) (q (q (ReplayFast.packedGroup 6 0x38f43da805f109229de1908d148c530e3c1bd8e73145227bc2c589f712f20ea40bf82ab12fe18a42bb4a758b3610e41e44a5f8bb6171c52f4a6784f607dc096815294cb0aac2bb4a6188b61184222844701a2115c52fc1f7116d29762ec89f694b71c6c6ea47a789f61e9a529c4fb0cf1293609788129497145420f85649493072c0474a3189ae131c4464099858a085c1b28347047232641a480990aee1632290c4910a412046297868c9003238c2aa4533838214cc0414521887214c440084a71022020a097ca310fc21484097883c947b0c740864521949228f43d485211e4929263f08881025e38b251ece1f14621f82519c32306d928c629087fb03f62d9c607887e92ef166c4bb4a23984608ea510c59b05f228b2088c373061a03ec088855d0911285e569857c94070dfc2c0490392062fbc04649f986420dac1b6895b0b3d263642e84768e1f2f6416481fb0b9e263431c8633047601dc5f2857f084e108c008860d070a1c3c3a6412f86423872096c12d025e22da4c9c32106d60db40e0859e931b173c0fd82c9047615fc31c8ca100220e9c3ae477d8cca2652290c77d0b7a148433d887e8a431df42908da91052263419f883c931b1df42de8da9105226341aa8880931b263450782670f8d26460e0859706d52636179836f127a264a3bec77d13f221fa3bec67b03df36a4414877d13f221fc2f485ed0bca21f45c684a90cfa264426184ef0f8e280c3d481a1139a0cfc4528555107a10ac50b8b170af607bc00d87e10d8a26340874a1786a60d443124a03867e20f41918ad683df0d4c1a88b7503fa1af40f780c50d3527e66d488b9105127c61b38a3693b312442b249d589de19f24e4c2e30c95271e0e081d5011d27161a3882e936310e41e349ab8a6212024cec217007e0bfc7448ac903f20ae41638260932f07341b7499385e607040478619094e14bc2af8a490c9617ac5c647978b361e5a4c7c5310d212636061886d102515162a2867c91bb2f2c46e497d862e19224b6c0db0646047a4b2c06719ad150625f8540871710e4043849106ce1c5c1df856f146a0e2a38bc1d503821c5a4b1c4f909da335a4aecf0700111f9e1b38ca5010e1f9a4acc12d018a05424a9c89d127f037c4938806927b075417e836e92630e1438685388d8b1b1402148df81b62522218c36502ea174c3198431055a237a090c2810241147e1c78427187e11e423d80350896147c48fc69f0811246604c88408823104462d453d882214f21f9c41107e5120e20884828e0b1044382441988221062486c4111d4d06d620881b488631044218490388223d7a47ec4111ec523e62088b1c91eb10447a048f188223d2a475c4111e9923a62088d7491c7104458448df88222fb246ec41112c9235e2088f2c9187104479a48bd882231ea45dc4111db522de20888bc85b7104416d48b588222dca459c4111db922be2088ed2913310445e94897882238e244ac4111cd1224e2088d729123104445b488f88222fe2446c4111c8122162088c249107104459f41b1882206c243dc4111b7121e62088c2090eb10446294871882222d2435c4111a0d21a62088d0290cb104457d42c388220b0a350c4110d411ad620886b490c7104462a485f88222afa42ec41117c52156208899690a71044602484d88222e52425c41115f1210e2088a4c90831044597483b88222de2417c41111f91c76208871c8e431044590471f88222eba1e8c41107a11a9620886a48e37104438f46c388221c82355c4110d551afe20886c28d7b104435f407b882201ea353c4110d79164e2088acc8a73104438d440988221a9a1fdc41115c90c6e2088aac84d710445584261882227e20f7c41113a9076e20888dc825710440954165886a15ba0b1c31b0b1d058621d83c082bb1044261876308be15ec22385bd07de19fc63d880482b31044077826a8157035c416882f1076242c4b98821040a035c228815d02b20984423865f1526242c1028159015605840b289730aea0f7c20483fb02d6276c2b541618a0215d4586415981561f6c0b1815910ce050a0acc161121625cc41082050376072c047825b0526164c34789608157242c10280d703de20fc29c816302b202ac29684c0815705640b081630982061c0ed80ab166114e63ed890b040a035c2288841028609864b982610a7121063ed890b12e6035c27880708a7319ac5d041ef921625cc41087db01ae1e8c18080ef1ea2089a0aec90b12e6208410281dd018616f40ae883f0a7212a40f78e090822110c3b7865f0b8a175c22f83831ced14e62de890b040a05920aec5bd12160814420884502ba059611384a10aea27641ef415d9216081411384a1052a0a64171815d02ca14e426048418b7a21042e5884690832104485483b905e035c416890b040a210c2de884b0b9620ec423484b9216081448e8e6689cf1044180844313a6195c39484e69087035c417882d1216210c42389731042197c11581dd0ede15f42bd8b3500360012421c0d7105e20b4485820504c219f2417c0d7105e20b2420c2051077098434041ef82ca07bc14c482f81ae017c51c805f12e60cfc3d0482d8f3a017c3f948278a62124c240481985f20daa40bc52b08221cec39c87131a4a1c7a408c1c1011d200621d81d501050efe1b38491077d1ffe1b38067146e354a3f3c439092e) (ReplayFast.packedGroup 6 0x2e640c184c309b6131c26b87bb08322b9420e80790b43172c425407986b6206c03c8718883b147418c8b2f063a162423d407986aa20242fb83190b4a18140438079063e03bc3cf8cd51a7a354a20cc51d0d4e1aac623882f0e461c54302842f0726154c79c80ef0361060e79f8a7b02aa172c2eb8bb4806f244c2d040138a3a2cc2005c35506961474009800b006e106420e87d90fae1f6c33e8907066e255c4cc818306d9107628e834b0026002c01b84191c3614741a583550026002c01b841d083111d60aa844308b6298c07a441d8f0e0ac220cc7a30f361ec417c836f031e3be201bc01316560d6c1ae834b0a3a00dc57281550856130c4b38638850b0c3c0f3c9070f460c843cd41a59ac224220aacafb0aa101e6105831d183a01e2005c013165619ac1ad835d06961474005803715ea0b54215831d0c6e153431c897b08ee169c1f784490d4a1cd40aa40378a3a36fc01b8af701ea286c60681378bf6311c312841d0a9a13640d840378a3a36fc20c81b11865005628e8dbf06b60d74328888501ea0fbc4c4400b8a3a36fc595835b06ba0054582800b00f61d3401b8b990ca2221407a83ef1b9900de2d38608802b14746df8013165619ac1ad835d06aa00dc57a8c9f063a083c4bd847708f6194422584491732005438887450726182468488391a0a0f3439b801b0d51005664f86d90e161a6c09b801b002e005468283930e261d1c30483cd02aa02842a8814f09d105562a68553034a13a201bc51d063236fc1ad835d06aa0d2c41d86a70df2079c0aa847708ea03cc18e8037168208e20aac07b0e9a1a9c37c870b0db2102428e86510886112c2248b99006e04dc30483cd0b5a1bb414282390d42006c00b801502aa0eba142c44b001e2b620aac1550a96053a0f3c35d06b61a9c37c86ad10760d2c28e8af701ea3ce4225831d1c1a00de11882dd03f22b2434d400b8a3a0c646df801316560d6c1ae834b160a20ec353807b0d5a1be43a68897063e08dc11a80f305ba00dc07a80410ca2002c5cc86090b5a0a1201bc51d1b7e01ec3a680370d362d0c23a86511732079c2d68608968714746df847316830e942a685530362136459fc8850cad225e1ad835d0a3a36fc582807b0e9a004c595866b063a25ec23b847b0ca2112c2248b9915ee18241e685ad112d2c1628e8ae51b89225e1ad835d0696147444b823b15ca20ec35386a10e161be416e86ed00a60a12376c1b107e313a42a8401396560d6c1ae834b0a3a03bc6df831908ee11ec3d7831f0ca2112c2248af70d4e01ec5cc86f90e9a0fc401f86a1134e2c1400b80130c1208ec2d685a7050a0b721f8c51d01de11ec18c831f165611dc3288b9906b60d746df87af00f61d343768af708920d2c10e8e8b03be2cfc4c48c4707de0fc4425828510e12cfe72d86089657147459580ef063211dc23d831f0ca216245cc4b2b8a3a2cac598c217165e0c6632a831908ed2cbe18f8d811bf92cae59584430a3a25ec18c831d1bf92cae1aa875916552c863cf87d71642202a595c8090fb220a471787a096431e1c40d4b1d9c4a395c3cc4b098096126c0924afd99fe1faa106c20d0011025e04a80970aa52bee050854c95f31d6c600851d06960d741ad8af908ee25ec32a86510896112418f8b99041e225c57e842915ca20e41d7823b07d6006c45b86a90b4e17ec57d4afd912e1d6c353807b0d421be43a68b050c122f9457e4b05884e330c69f8c4695fb0b745d14af986960d6c1ae875b18021474077831d15ea06c403d86ab1866154420e874d110a2e6457c86090886169c57dc6710e6d2be628e84770632195a57ac51d15ca379a577c1d306e12b9628e8dd892331264233462d8212246408542a78836216c01f821705fe3a2443282c105a60a9c572801b0c5a0eba153c10b021a005c10b8d6711d605d41534ae5858209840ee875295c703bc0758bad08110a9e3ca885484af3cfc56785d707a214e437a8ad9054e095a56cc69f03ea2b5e181820f03cd2b3e79f8b750af62f3c1c088b6959b05540a980cb020e0644565c6a1046d2afe5de86a08ef31de433d4abd83fa2b8a55bcd5500112ac668d8806955b2f3c556823503ea359c34f886508122ac422284c5169e116a558c84d0c72393c3194aad955a0b041188b1715622c54268815b11e92ac608181071b1a0c7c2a8818110e92ab64328bcf177a29e411c81f505822a861308c770d79219601c8f52845b083c5e7859310ca0f3c1e68b170b7e08b41178633177a042c06385fc90cb084c1078aa10d421aa40cc88650aa238fc28d88b69543111c0638b41162a056c38f4a79977a08ec11b82c105aa083c1308c730d4129de33e8ca3118528b621c81c7093a15ba461c4f71b8522ee24b89630add0df61be864884470c5c11147858ce6196c3c2406b94ee01aa1e9c439145901ae035867d113e29e444083d30fa6339c46c43d39c7a1ed4424822b0f2a067c1e9890d06ca0d241a38807112231ac5e842698916119a035c84904d229e44408e3d0f6a3ae440388bb113e33ec27d867b035a178403548bb94f2220471e87b504561e5446183d309fa1f4a134ca79110203743e98009067e20d4134889f07a625cc403426999f609a419a43d39c7a1ed40cf836506920d1c16587950d56326463088bb07a62f0a543c67b0b7a29f61908a1694f3)) (q (ReplayFast.packedGroup 6 0x1e5c6fd84610fde138419087b9039a0dca088cbcd022105662e58763022224ac29c87130e36200c273815d137603bc0ac8f2689cf2ba441d415d8ffa2f3c07f882d09ce130c27087b9039a05746fd8439092215ba273c0ff105a1ff4228876308c214f41c58dfa8223044449585cb100e200c1e8874d0ec61ca43f88353126e0d44273860b105e1ff44568ae90a621a32394c0ff04fe20b2088c8070222172c40141118faa24ac29c80ff105a16f417c8111022e0e6a088c0ff105a1f5417c87290b361fd46fd802b14d22bb44a887ef0ffa07c419081108e5303fc41687d505f21b8c38986470c9e17dc20f858d0b160864394837b15da0ebc00782008e531fd41c884390e52274a495c4dd168d23364c1880682470db4495836a808f110c24e8081008e048c4668124925707042c849218d4e32da44bc3ed07ce0eba442c0a310e120e625389c70ad51ebe2ff8c2d0af60e8431847878916118a3b0c73f0f710a1e33e82870cf51d1e21c856483db07b448b473f8e7e23620f5c49708cd05b606e816d092e0cdc19a813903d614fc67747379ac2245a076c38f1d9611e4046871b01da3242227c4f308c502f605e80ef089d1c8e6ec887080ff10f403f44c1891612020c4c18909811be62cd86f883a30cfc41841618bae20ba091c08f1afa07440b08123071a3a9238cc71b19211be6025849d13611bb628a88ee8d5b10fc0584687871e27bc532858a8c13074c24c81248b43012c24e81228a3b122c4d544a583a206fc04744a3931619ea24fc43b011d11d616582bb081111ce281867c883315ac2b4843909450cf624b8289887215ba119cab709fa07347738e1309fa34e2000c233000213f40e689970b2204e40b480dd01b20caa119c1cd0829027e3dd834b013d06c638b856a813f027c3dc87bf04661f445b381b0813f027c3cc82330fa21964005867101de1efc32c875b0b7a172c3e782f313260dbc3db818f021a00e401f87c10872175c2e2864b0bee0cf2119c3550f7a002c609867b0cfa13bc3e285e11dd106c63db81839ac21d5209bc49d1501027e3dd800b06961efc19181d306da1efa01bc4390c8900563e78803051220c2009c44b01e611da005c51d002a2a9401b834b0026002c614897b0362038c18e88470fa21ecc6c981c500f2035c1918cdf03e2046c15b82330fd500560098037002a002c1ae834b0a3a027c09b8419030603bc0d88f388833255c47987c683071ea44ef8798826f14741a5835d001600dc00a8013013e0d6c6df8d01026e06c479c8a1b063a079c0c184d715ea10620a1c1430f7d107674787a88363147468083190cb200dc00a81b102aa135c263841d08e6195a212c7130a71107618f858907261c4420e871a826f147407787af036211ea04fc8470fa221fc4ef876106461fac3d980ef0f5e11ec18c86e0802700dc00a800b06b60d741a5851d013e04dc26d884710fe1094188832306421ecc3f580ef00261ebc5ac44258186036c60187b2826f00dc04f800b069614742a881a1026e340442387b31b3621fa09bc35d0a3a00dc6df835b02aa1a9c39185510342153400a834b03623ce450d831d026e10bc1e6858f084906c628e831906b60d7457b8589165d027e28e83191b7e0d6c1ae844309aa116c0aa854d07c62cfa00ac1b1002a147404f84d51bc911be1d0854c83630054005834b19a2211c19183210f661fac07781a11a69027e00a800b1b8e0054005809f03621fac18880c301b626dc3d941b199a2005204fc22b19a22bf200ac475002a24ac356401588ea277c23a809f002a002c28e81b10c120be40e28c571c3a2a9426987b283630e7c237849f08ea027c005851d036221fc552897b0f66038c0e28e98836314746df8475002a1684313835506b606c426984c709ae17ec41480131b521c645f287fa88eb027c00a85a100160d6c28e832306421ab42528687154a39cc3d984d308e91ab657c87b68d0f147418c8dbf00160d7443f87e10f5206c401f80ef021604343d78477063e152c22583af00321a82252c39f08de027c19184a51da1027e00a85a1073e002c1a5846f0ede211c3df8143013e241c3d184a51e8a04bc0d880dd1241027e1a5800b108e277c41e84d3013d182617c83688bf71edc4ef87e08b430d541a5800b0a3a2e646808651108e20cc3e883370272164403c8aa30f6501e61918d98802b002c28e80790b4230f42138b990c6e18c457280148b43340444d4079801601e43e7878d11360d2c422839f08de06c426184d3025e277c06e8323094a119a03cc687131217ec28e8c33031e36fc0058355069601e4410883306da0c8c26384d70f4206ac5ab4079869601e43df8af907df27e43db40798a3a30cc0c78dbf0986109c005834b00f2211c1b789f906da0c8c15b82890fd61ecc31c8805007e2e7407783ef135a263203cc35b06ba131c26b8b5715ca168201bc00b103a1d9c03c880d0cb22e641ae835b19a206c426b84c70a3a00dc2a984290c1100de005881d0ece01e44068659173233440d884d7098e1eec28e834b10160d5440486ad193e2b940d5879f006e36ac3eb8ac10fdd1ab632c876706b60d74304c82f083b169c33841b186b60d741a5851d14f615440aa854d0b4e06c421080ef1d9e20ba172c2e50b4501e63b3800b103a0e7c5e688130cb20d6c1ae834b0a3a) (ReplayFast.packedGroup 6 0x1d8c4868803073e1e1426d81a70aaa19dc1b283e71207028c4714785891a10e4148c5310f5a1f3414885648dc3128437046fd8942201437e87b90ffa240c3fa876309422014486880306c21e1426184db09c6133c24b843906920d1c19e8565031e061c1b28bcb105e1fbc04882d103ae22c43ea47858ffa240c3fa84a1100a1d8c3c2891882c3058444849198ec61284402890d10060d2c1a48347100e05843ea839d160200bc37c879c8f0b069c67e83650bae1e12481c4a1100a1d8c48184db034e275c3c18785868e1e12481c4a1100a1d8c3f7834b100e2434401839d1802044453487d511621e7247dcbef01e9128633d84a10c4e37b4609868d8b6634aa250c8030696201c19f87f10cfa19ec4c584bd09760cec250868c919b0e1400c8011021d221606d832516111b8637e88048d9b10e404141619d8e19dc5e58c6102c115063fd87ef01ba07c447d416d8ff61fbc24b848d0ffa002c40385410fe205b446c45418ff61fbc46c87fb092e15043ce848d0ffa23dc402839f028a03bc180835106a6197c3f787631cc22b8437086bf0d56286c23d86cd0352152469046fd81e21fea343c0f1100915062a080d908ce13d42838f0c8a83071424d848f0fea0a04261850909ea141c4028d2b0d0e24d43f886fd0a811a1e19385418ffa1f54294cc0100cd11660c5854087ef18c4152887084070d6c57541a99e7e19bc2eb86c2832f0c8467540e181c21cdc3ea40e181c219f440282810f3a00fc39f87b90342136c4db80cb021a15540618429062a164c65340e18cfa201422c85cb05021e743f785c507ee1ff40778203021a042c06181970fe6063c07087d5062a07c45c08ae6832f1ff43b1819703520d2c343841a84070fdc3fe867d100a11642e588030bae17143f782810f3a00fc3ea820301c20d2c580880681c303843f94203807e1f5401a80ef0ec6030c06e81090f72245c0cf81dd0fe62174628820287ef19f440284590bae17143f782810f3a0e7c3b1848b0f0e00242338beb07ee077406180dd0f722e7c29487f3068e067c6308b77105d14a62b7818f138e0424087829d006a00ec13044598cfa2014140879d1796260c33886510cba15ec1ba83790f0e1c6c3fe873901de11dc0c08528883306b44c3826102110a0633e87ef01b6201414087fd0ec6106469389ef071e086c10c858b08d60dd42c0857b075625e44bf85d7001e240a20cc0db12310a0614080db0fdd0f1627c829189da34aa0acca690ff9044624584990ffa29a43ce40f18fde106408887d501e21d8c14881f1002e07d41e28459070215e40ac869f0cea1bce32d865d0a71056606380c902b21e721e2c0f10522005c0f881110faa10643b1839b08b6137427088bd0f72031c6c9879c8737111c41642918b0215f41c080f10032115c20c85c507360a4406380c90f3a1bcc3dc429182221f541078763116e1974148439b878a37ec2e58803010e16f4078845902221f5411a82b707362a22416cec1117900360068017046d1ca61828d76878b1ca408887d5042e106407880c306220c8c3ce83c512e20c7a1e2c2170186040c1e2472982221f5407887630e51106608887d501e21d8c20c872988b21b8e26e857b179e19b417088bc883304443ea87f30696201c078876308aa19dc33989711456172c32f80191006095c059831f042e0e72088c0f1022220b4192822b01863ad2088c321119603c608880f109a6331a1d9c633110a18c2078c11101e20ecc40184550456245c0ee8bcb0dee321429c857d07061b8c10043b387661ca440343b387661ff422188cd0832271c0e984a71c861e7220cc3b30ffa1144494879d13a6130c6ad8418925303c446682f9148d23361d987fd022220b466384c309c224a43dc8a2d1bf50ece0888531076620b42498cc7098613842b481c70f710ece29087f5022227da078c0f11006044466384c309a613843dc83b3145a1d364fb87f48e5304444c144e7856e08e21d9c1110faa331c27087b909a6130c078880308a220b40e680710b2a2332078c0f107661e72229c8fd0d7e18e465080a1021d0ece0888cc709a6260c4038691131e145455287fc81e304443ea8cc709c21ee426984dd0986001c3b181c713ee35646428b750fea114c24e8bcb0a7222dc27380f1023f22e43f840f187a21d3429c87130f721fbc06b87f50ec605a409381390182038c07880f3023e047447a8391064635f431989a90fe60a741a5860c8223172c2e28110863b10e424e808285c30c145924111900604443ce8763063a1964003892b06961fcc17087d5179e0ecc0e987290fea37ec58d844711791ca629c8713073e10e424e80830ade14542618da713a62d421d9cbcf000e1d8c26989fd088e0d5412b42e1863a0444003892b06961fcc3b1853909ce1b4c401879d0b7a24741d9879705c2002c4fe820b088e03da1d9c31d02220d2c3f9879d064e24746fd895115dd0c7618e84d3100e200c0888763000e24ac4a889fd13a614e41bd83830caa111c3fe86d30fea1a7c07b820b041e08643ea807307650c76403800712561a9439e83d10e9a200c088879d0fde05743f98729068e0c741ce860b0b191ca64038349131e14a44bd87fc89cf195418183051de2117a0aec1d3146505666c987b88223171400380ff105a017c2de81590faa172c401891d0222))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf3c24f819b035e06b405285770d6a1bc428c866306c60d140f181f10771078e2d4827d03ca078c32b858f095a11ba24fce29086710cc1e78ec306920d2c2bb44339a1610a41ddc4ab0aa502960cd81af0d79025e355892c80af38a4172837907e20dec76183bb0b8e38a476182e506f60de41f883bb0b5a181415580970d6e1c2c2748d0b00ae02940cd81810aa102966858ec30c0a1aac3a0852b06c6154204bcec30e720d2429586bd012e0b2c0d78429193e02921f8c5d9127631a45e58a5a85570b941bc8ec3071e27bc2c58a1b055622344f7838f0b160aac50d82e506fe0de41bd8ec308660b2c22681df0afa171c35286c317de1cd444183f0889b0e3c2c582ab14363b0c1a4888f0d7a1a6c527844b187110ce4f7838f0b160aac50d82e506fe0de41bd8ec31c520eec2e385ad05060d241b281af0d690eee38d86a50e8a1cd430584e91a162262172cec30b0215ec0f881fb03fe07dc2ec85c70bb60b940d381ad07761c6c34d844d078a0ee41c78a1a878b131422d43b9878a0ee421987bb1c5e1f1a219ce210866236440e44339296389440a43c58fd61f8c3cd87b712961f821ddc1af03363b0c17b86bc87731ecc76287a8870f116c2238445116d0bde1568e5285cb15ec2c0827706c90a46761858f0b160aac575860b0aee1d1428d871a850f176c2e3837b14c10a0622284cd08b509960dd8a4884131b4407b41ed859e26120d9c8c50fad062e2ff83910e2a1c4c0c5896f0c66028c1ae86aa8317170c2ea8bdf15aa14e20b6c70f0fd905666228dba827f187c438411f8d420c7a078c067182a19ea049c2e50d75018e39188fe80031fbc00087fb0d0e19ec00087fb00c603c408f87b9019a04fc1cf87630b7a13540d080cd122a0e041c1810f02ae2b7c04980590d7215f4358869f03ea010a09fcdfb1229047e33e84f70a16094c69540f18ff619ec2de874d0ff619ec2de849f0faa2dd45e7839f01e21d8c33e84c3080a140c2778adf1a561ee434d83bb019a2e1c41d880681e303c43f9811f14fa1f5208fc763179e22b42a085f7154a14543448693100d018e3ce81ed00c5038624e81d30249018e07889110fe5000607887f30fde018c3fa8001023e2014070813f098614243dc82870342273209fc7ef00c606cc3fa40e181e21fcc25184f301c1047e08f87f10cbe04fc000411f82b2200c00087ef023e03c43f9865904fe201a0acc0630fea000421387ef03161e7408887b918ba2362088c4db13d5000603187f50fde03c43f982f70f16201400084c3144a201c088828680031fbc03187f505ee0a043ce8001100e04461dd898f02b1000600088030f1612fa000c0630fea1fbc07887f30522044421a87ef00c61fd43c5880502da0a043ce8265100e28943fa82810f3a00043fe848b17d5000607887f3100e03bc1aa87f1000227e43dc82090fa909963fa87ad04c905b6088878b100a130c2ac8a2517ce201a088c7ef00c61fd407887f30f1620140b682f70222020c2b289c70986129c54442f781e21fcc148c3c501c1044603187f50f1620140b6829109862894403811107390a4607887f3107215ac40381c1138e0d542c886130fe234ec325416d8fde018c3fa816d0aae06ce07880e10fe505b63f7806302da1e743fa81b30ade130c27d8805144a201c14882658ffa29a41ce41b38fea03c43f9855b01c105b624c8dea80c71fbc07887f300c6200c0b681b308720bdc3ce832301b6074c30480830772099217bc063100606cc21c80f10fe605b417b87fd01de0e1c26184fb09f213b451088051a561f5451288070c220e7434982170a2a0c621c3c8030ffa03bc19e818f16fa119a18cc319063d0bde0318803036610e407887f302da0a4429988070b2210cc19e84630aca271c1c3852d1a560bdc30988051ade192a219c063100605b40d984390522201c26184fb144a20120d9c7ef02da0e7c07887f30ec606cc3fe8d9b0f3a10cc3dc853f06421f5439285ef83422fa42a0c217115a26a46b383910e221a6c52782ad03ea0c7c1038ae28a7f03c43f98d9b0f3a0684188830f122e3984061872503e2077410b8235115a0a94250cbe907f506ce3f780f10fe606cc143cd9b0f3906ce3f780630016201c143880502da200c07784330f72136c0d944338fde11442a088d882db018c0b68287100905b624b848d0ffa002c403849b0f3a03bc03188030fde114407887f30366136c0b687b8836703c43f989710fee0e7418f89f9042e1f52031c063100e06cc24b848d00161ff20d9c1b300c61fbc2508432897f32d440244a1900e002c3fe8725093e26043ea449f81e21cdc3f9443388661e2c402443380c632d440341b38fde062e0788d9b0fe504fe3f7811f941a1d82031c7ef093e20143138063091a1a3c34885b70a6e34ac6a98d4708c611a426180db0e4a06cc3fb4063823e1fbc0c58bff092e018c297813e80c7125c07887f31a56354c27c843302c21194205808101ba018a08fc49f100a1a442e58995023e197c25f83370fe1062e24f86270bdd047e29f818b066e047a24fc67d0cf6304c279868c82c3271c2b4856f0a6a127a078c4a1100a03c43fd81610e7e1fba0b0c1610696201a370c193105d058625088050dfa1d8c3dc86e10fea24341a48347131e136c4eb8d0b02c11b8625088050f722f2c63086e10dfa) (ReplayFast.packedGroup 6 0x3cc1d6804d86020c7c071822b015220f43df81c7009902a652681d3093201344b687ba809b126427e80d90ade119408e83b5015201321d6c9950e8d03ce346830106a6085c18f835506a222b407987b50e7e22041d687d318c21d1c624886507b22f0a1d6c4fd0e820eb444e4741839a03bc34c88d1133a0002079c21706020c7c071835313420d541a8833f0bee03cc3a387631ace03bc3a08761000232641f982c70aed1d8e3d187b10d2614d42c889970f311d1e32f8c610ce219cc2d384e314b503ce2fb82170bf2268c00087470f461d843498c6107b214c447a87ab16d603cc5b488b68e8f268c00080e301de21943a0876118c20f644174741907a20fc245853109091a3632f830106a6085c18f835506a20cfc45685f7045624dc3a0868d1772268c00087470ec20cb43df880b01560c423a3c8ad0bf2085c3da886515162f0a346c9370cbe0c043a380010d1a1cfc3e9889d039a2342346c5f70d1a1d8634985310a6a165c4cb874d8f3203bc3e44747943a326422a8a5a8e830cfc45685f70e821d1c0ae88ad06020cfc32f87410d1b17dc34688c7107d1d1e40581d30d2614d43a3865f127200023a3c59706dd1d0649b821706aa1cfc3e9807980f2207a39fc33f12c11cde33d867d09de2d5239ac1d306461cae5b880008e4712940b245438872127427d80db067a159460f81bf0a850c4e189836c8e2f366c40f44e7919e154a08dc11b06d200c4273470f85461c2a03ccd9300f207c459e470b80f62f2237fc48b01f51bf638887150d361aac0068ae88def3a245b58bf48de310b4334c6ab0e550b6616c867d14a21e841aa8a850f690b666098668831719f4609850e80af17fc61688a700ae0e440c587150e261bfc47c86310c6610ac16c42ab85560e52143c37b050e15ea35dc34b0f450b261648c188d6f249c00042538cfa094c3c746b5800219ec33e85e50f1d1a7621c80870e2d10de21b80008d1b14c4349468797a2000231ac947000118ae2bd8375089d183e547830e8c0f18e415286308bab10e42ea424b8c0e092c2d7460981de31d471d415f89e2057a2eec4bb0105172624687248b7716ec00045a998fa020a24fc4390c1d103e3d5805f10ed0eb610b8abd10ca172c5ba82610582180431941e995c22afa03ec1e900f905de0f8841c82bf05dc27f815e82ef2e3c28187c482e7174c31940a1864e2bba04cc767101617242d48099101a05cc40d8c99068e0d2c1a4881f073a0e3c0bb86730ce23b2c2ee882f0c2602841d64177871e194452a89ee82e70d1c2e982cd121a279c21886390692017c207409992aa202c3b385a9098605dc0b984dd09c60fac3dd88b3190a207c40587670b52127c40d84390ade0e74132809912ee1f5a0bbc4af127105ce261880b068e32643b385c90b521c6c35287350c2622543cf8173105e068c3dd8609145a206a0b9c17702e6064c4bd84e48c270d941a488928c13326438d83470b52174c166890d06ca0d2444a840f1589127e24e8497093d17264058767102a0d1c3048955146225542618767092217644c1881f0a621d1c40d82cd0b9210c2304c80d1016326440a87670bb219c433b865d098615ec1ba837906f6223c3c388128bab129404145c9859a174c1a3836519321bdc22a83490d2a20bc2fb86348b8731942ee85c918c6223a2d4cc63068e223426b8f1a8ac317342df8427007e0ebc2bc8ae70c56354416a8c3302ea23a2240c4d7176d0ec627d84630a6212041d885648aaf350c0aa86bc8a9b158454d453f86ba0fc635083f1063d12fe1bd8bcf097d147e5e7839a897f0e6c22d44b5871e187c64480ef0432086c28f44b38b96289a251c1f5046d127e409805f0f3d0bce179800088df361c3dd444d8a0a284a219c6590cde18c434584c314950fc6527883a877f19bc32e8ace8777134c56f8c69159d0ee67b388e2874310e404383be86c7074c1b642f786f60e0443c408b8cfa347404542ab8e2623e20f2c9e10fae0aac0f2838f1622162a172cec3069618a20f2c1e51df60d920f2c03d073e27841b282cd03ca0b9444388770fc60bdc445893b0f16222217bc03d0d221a3c297861107be0bdc2f38a5285ef09bc58042e5807a263c01e839f05561f843f6848b12761e9c3f541e58056079417287e3104e0d2c3f642e580560794155882710ee1264458881485570d2c13ec06b103d07963d581e30f620d2c3da85310d39078e3d4848b0f5502fe2e385db0e3500f60f282bb007a069c1728e2903c60d2405f427198721c6a0f1c1af0866078a05fcec305ca0dfc0f282bb0596102435e803d034e09c452786ab0e820de441785c70afa07dc13a869f089a0d2c29585530742162c61c80b9017e053a138cec303ca0b2c15d86ab0e8200f40d382e50b1e27bc2c683a1093e154c344852a83cb275c01e41e38742162a01ec2f71d8600f4052836506920b2c35e41af8776155201ecec305ca0dec1bc82ab007a162c1d081af074639641bf8a4f0cae078c38d85c70b5e15f413881f119322dfc1dc41af8e1606bc38d865b0cc213a42aa854d0336220c49641e3896612b42a641af896a12bc2a640578a322b5201ec2e506fe0de47618e2900ae07ec5f282c5046a2b042c48211007a0e9c1488553033602942bb86b50de20d142d440579c520b941bc83f105560dfc1bd8ec300ae)) (q (ReplayFast.packedGroup 6 0x35400b8a028e8705fc295406d9116189c42d848d140e11a426187ff0aaa154403688e28bbf1a9439e8ae9136a042447184e702fe154a072c627103e09a41d087b907a21d0c352873d00d61fb43ca889f0bbe29dc3e98be916ea22dc06280e915d226d408488e301ca139a3dcc2690f5a318c44f47ad903e01ac49f87ec8b5b150410b8abc82f705ec0a943a1903e01ac3f683a10bb224fc44f457799721602074c0e9018a04221d0c81f00d623143f64269903e01ac3f683a1113e2d9c13443a18f160e82134c753103e01ac3f68577106a0d4413487d303ba16b406184a08aef1eb4179881f00d61fb413483a10ea616b412f820d040a030c2bb845303aa10fc45d8cc88f5b207c035854d81fe14f6196861684d3207c03587ed074213f406e8269111603bc086803f03d6216a1d0c81f00d61fb4440805f1092392c1d087d3039a14f411e803f021a0974077854d159217aa2a6c06b0fda00fc3ca854c847b017c42481cd0a7a1e5411e86990a0213c44b2453d80be21243ca81f30bd50e8640f806b0fda189c4a9889f0f2a03342708cd3136a1184445885b06ea0e841c0853c85fb0bf40e4836e8f5700ac07d47a790d634dc379479d88222c7a0dec36d037a0daa3c7c7b300be21fa3c6c7a500be213a03ec07d04891b0605c86c08f0b07443f4477b86f622f23bcc447019211723b8c5ad1a8a242a17bc38305ed1d8e2d680088ec3036c51c475989f20f7a3a3c6d50f1d1d0612f8008823b00fc50040ab926e02ac3df4001823a0002054c0a900011cfe55b80008e6f1d8400046ef8e6e0002137c6ef000103c613780f08117022c000473b93220002396ceb900011c5e4e480008e0330bc00041ef83de0002371c77900011b7646f800085bf0b7c00046d98ee2000236acd1d0001104e2098000803f007c000426784ce000230bc61700011b4e1378d908d1b219c0004667965a0002331c86d0001182669880008c07355400045f392e600022f8ca97000117b650880008bd7234400045e9957600022cbc59700011796541800085c70b8c00045e3948600022d6c9490001169e4a180008aef24bc000405b80b6000212dc25b00010bd617a800080d309bc034426384c60002147c28f0001155e2f280008a3309bc2f944cb84de17c212fc25f00010bae175800085330a640004297852e0002030c061000112c62f68000852b0a54000429b85360002229c5e3000110462f5800087e717a40004205840a0002176c2ed00010bbe177800084e7176467e425984e622e412c4257979e1b74064845504ad0eb644d83ad108a1ec426986770bb20e4e1c98000879f134c5358950875b226c0e887e90f1a02962698f3f1e22361433b8a2b184e115420888e30af20e0c38d86b10aaa029402082bf04750e4e1918ada865f0cbc3bd435f8bee22b2197c1d10fd201e43ac8830855f00e45c542a7897e0dec37141f9842e359c18f8303055e31d4258869a83e7085c6b388ad054e07cc11b820700ee00cc571831f149e0aba0f9c1f3042e359c0fc869b055a0abc18f80eb04c20b1c1f942af855a1c04388805f0602163c1c88aa50d1206041af42a7842e00fc17f8e89159207e416382b90d3e32542044293892203ea12ec0c7142908f60778f4f14520c0c18283930c121c4450c80330d3508862708676841b253400041d1844222740e8820d136508861a58221108907460e882218442206a0e8c1d11089083640d8f03041a0c8440d420d908a206c11e87b100be083443e423d847a0c9440d423d9aba206c672830c84433584492416d84ba0002049c093055d01be11e823f009600b2036c06f00da14ac39d873d0e261cb41c8860b0b15055614980008263111428c86630d16180c59984cb0aae2c541e281550aa2102436c8019028e02d434f8b4b0261047606d822082370b643d9407981e601e2054c8df155501e6082807906aa220438b873e80f3085c1aa80790fa60c0439f810501fe02a41a989a1063e0d4426a881f0646346c000811b13a62c5422e8e110daa1b4c35f873b0a56055208dc1050646085c0548301063e038c4d080c3001a1ca408d830d031e07c411a824d1be901e610b83550e7e01e4082c21701520c041a989a1063e0d541a888ad023a03cc3da873f1ace0a9c44f865f020a05b41388547065e19bc2d385770072028c638427181de139c2aa81af0e761ce426b84d3017a09c2082c217031e04145c08238854f085c1aa80f30f6a0c0418f89a106a2254c43282a7073e2b8a197c21710ca109c571416d86a60c04183816d0d7a15dc36c83cf0cce16b4548430780723764638418b8fa231a426b830682db085c4328c3315c5047607980a9141e0c041a989a1042e0c7c1aa83510f6a227c077881f03420514115867d0cf6130c2de8551023a12a4279852b025e1cf4066845312a50476609867b0316335c22887790bc200040b6889c81530c041a98217063e0d541a8833f065e22b42fb822b0152047434683ad0e821ed444f881f0cfa1e2c60984c309de04bc66b80cd0b4a2e1c59b846107022f0a3a0c301063e1a4c29882530e811a363d1873f01de263c41f43ad8d1a1a4c298874d075a1d0679987b2875b073428183ac8d1b227c3e989ed039a0eb647b8ba0823b0d54079873f02ba207a079cb11115902a610b835506a20cfc456865f0d1a) (ReplayFast.packedGroup 6 0x2d9c3e842dd8a3a1484015425181e61e2c3e340bb8f7e09441d680bb12aa1f4447080f30f8e1efc1d680bb05e2255420d803d0f8223142be857b0f761edc0ff837505ba357c2d283cb07621f242468312879703cc3e3818f035a22143cc43b18aaa15441f1851712610c4e07987c708d2030c06d8799035a287a16ec41b0f7e0bc42bd837501e61f1c1d6803d0f821c9c17887bf075a106c01e87c10afa07fc2bd88c5017603cc3e382dd09361e643a681ad021a15541f1809d0d890b763df83ad05e21eec2bd83750afa07dc0ff80bb12aa1f4407987c708ca113c06180db07c20b743cc42f181760eb407989550a8a1f4205dc4c301760f2c1d884c3075a106c07987c70eb615f42bd878103ee0dd41f583130f0e1c7427287c90e66278c34f85ab08960bc21d8c3ad08361efc079803d0afa15ec0ff831387d60e14498870d0e66326427440bb881a1f3c18987d101e61f1c3df841b075a12a426180bb076200f43e0848d12b90ec628e848b076200aa189c7bf075a03cc3ad8312881b12bc25484c308190f2e1d685bd0bb219e43e840bb895a12bc20d865709560f2c26183ad01e61d6c3e4808d0862131c3e884770176259c220c57d0af607fc0fb8cb8886312bc1e584a909860eb43df80f30eb610343e785cf0afa0c4c0ff84eb0e6639242bd440d875a0f8449c87d087c319e42f08da0875b0f8420687d1075a172c3e785bd0f76383c3df833f065a1ef41778419841a00221d6c40d075a1f42206c66b01e623043e342dd85ba1f3a1f0c7bb01e61f1c20d80db07c23acc0f887b70b0205041ba8bfb0f810f960f88c4a87c31eec0798bc10f8d0eb6338865f074316ec3de436387d61c72189c2cd086107e60fc8478860f3b2c38e83e51ac50bf6340840d08d50b761a38418854f07c44b540a580be029203dc07b16a503ce079841a854b0d2441741478a2e2d8a079c1470f7e0d2c3e980f3028e1efc02f87990f760c9458e42a185de1e5a023c047011d09461a587d283f305fc38c41478eb6051c3e887bb03f2094419083230f6e1e6404f82a70b5909460a387d103f209444c1427d8a661642128c1470fa209442e587ce84a31eec1288e65062109462de81470fa21eec2ec82f30eaa081414a825b0b461caa0fcc1470fa21f4c0fc827d0f320a8412885d306261f3a128c1f90fa609440a387d109a61eec4658cc6854309f43cc87d304a2051c3e884d30f761b6452083ac84fb1f4c12881470fa23c7413e87b7032e1eea13ec1470fa21f4c128875b03e600cc3e785cb077507e63e98251028e1f4426987bb0eb60c8419187b70f32041445681f30f7a17dc0198337066a1f3c0938263129e17e430081f91b161a543e2851507c2154425c8199105d07e645687990eb611fc3a681f884a31eec128832101e703cc3db42518f7609444c987b684a30d8c3cc875b03e608f639d836c84670bcc0bec33506de05b44e3414782fa051c3e7867d0cf6304c2f08a510f8906a646287b682fb05f40d480f30fa506a61aa87bc828f051c0becc0f0f6e07c44e887ba828f1d6c10b88ad17b217e45e7810703ea19ec33e85bd0962155c26189f70af61f145fb8381095222dc394845c820f22b471b857c806701b4019839c81cb10441ef403385e60d8431388ad004e041c0728032820f17dc10b822b0c4e0e7c01f8e8901362ef4152870b0c9a3534048844081cb009c03c88ad05e601b431380e4804f009c4d440e58bee085c1b080e5063e05f4156836f0d2621540c78515060d039610b8d670606163c0728bbd04720a9437e870b072203bc57040e5842e163c18186551ace08c437b80ef08ee06044784033842e01dc11b8207046a008401982dd15c631b437d406d81ca1eb444f814700da06640d581a10fa6207c3ca81a90cba31a42ec87df106a08cc4408007178a041c5948579046e31d411d82a10d7908ce0d085de8353207c5b387950fbe20d432f873f1102134c5e78adf1d363cfc0d486a904a22f0a0a3c81f00da1eb444f827d0fda188c4248795028e130c1198881179e12fc42d83a10fa6345c4458541071508ce0a3806d0f5a227c13e87ed0c4621244b18b6705e61d4c10285f0828f01b43d6889f04fa1fb4311818f0c4e08cc3e9823d11020cf442d803f0772222c0778147029a042a0a3c3e7033a06443ca80ef0216052c0a380cb159a09a40fd870e847b01b43d6889f04fa1fb40c7879509c2345c25f8698846701b43d6889f04fa1fb431188490f2a08cc440823d06f612fc01f84dd179e097445e423385fa08ca311c05f033e22043e9881f16ce1cfa1f3c0c50c450ee624587870ade0dd46ce43a180d608f43f6426980d61fb4350823881cb09f43f6406d8c4e09a41d080e500da0f2c1dc889f14ee1f4c26c8555178e3c121dcc0e500da09a426b855507ce3c12072c3a101ca220436583b9113d1b2e2d283f31a1d0ee640f80e5110209a42e2857b1e7e0dd426184db13d211aa072c627103e09a403587ed12a6227c2698f3e80db189c40f826900d61fb43ca87b900da254c725889f09a6155456f88b709a612fc0fa83b880db189c13483a10f72039436580ef00d91b2e40f888100d61fb4570810d007e238c08885df8fa60356301875280db207c03587ed1102039431382690f721a9439e85390d96177c061806d007e0434059874311a6))) (q (q (ReplayFast.packedGroup 6 0x17641aa8e9c84ff09fc730430b8852080a13fc30b03e201ac32c85d915263d943f042678fd62e6c3ed827f17361f6c45487d9141e013432f83330fc2099c549433397361f6c45487d9141e013406e865f04ce19bc261846b06ea0ccc3c28b5d12d50cce2ce85ea84cf16f41338ab284ff1fac13f804d077e1f842698a8d0fb216543c285d3198e030c199427f9ec2283c3c2827f0fb10efe06e83bf0f0a0cce1998314877f1fac13f877f0fb10ec62ec86750986138c19e818f01d211021d6cc61193217644aa88c909c607fc1d0c9310af50e761a4836518c21cbc449439b8b222bba199c1f113823982194c39d00d50bf6408806a853f3d6433d426988e601320e3c1c7009906a64af804c81b3036402641839942076a082c1db021503ee0d58ca1021d035647b804c80db13f4026406b903e01ac3f680d510b6041407d884900da060c0d487b50daa19f460988c319ae01344e784ee830701ac3f6810500da035442d867b0b7a15ca036c0fb109222040c180d510b601ac3f6806d113a190c371810481f7035442d806b0fda03ec3da806d00be2274440879303e20c5406180dd136a067c02640fb81f6041406a885b04a323844fb40fb9102036c03587ed01aa216c18a81f10282041418a81f101f60bf2116c4991c2d041603587ed113e0414424833f106a2d9c3ef419d89a60f3c22d81fd0735041603587ed113e035442d810511020dec0ce822d0b96227403687b506521cd2116c0d510b627dc440419d8bb215ca082c06b0fda227c082889f045a22743da8c85045a01ac3f680d510b600fc44e85cb16ea0dd41bf8251018603744d389b5009a03ac073819d0e0a0b0413442518b962354235422d80d61fb403687b5020b2d9c0d440f3892e1a7414440d5820a212406a8251113e08b433d8c1301e6132a128c06b16ce1fb2116c06d0f6a06d619181bc8307366c3da40d59092060c0d487b5036a01343ef8835045a0354440422d80da227403587ed0f2a11cc5e78353155a083c11681ab00720b542158a790c7206bc42641b59092094441a81a90f6a01b444e806b0fda1e5414f8881019a2f3c1a88353170e2cdc0da86bd03ea1c8214fc84904a220d40c181a90f6a01ac3f6878b034201e42e4888b17d203bc0748d4111d509460c182510dc62202128c1a90f6a01b444e806b0fda1e540668bcf173e2e1c19a833704c6049c2fa86a1155a062c4ea8cd68307227c0c182510352220403587ed0f2a1ed4036889d0b960eec3ef829e86271de405d429f910201ac3f6883500e224dc0e6c1cd009909460c1889f0ea6114403587ed073e180c36e804d0f6a01b444e85cb04a2125c65f42518b96136c08881a1190a31a479f842317d224c20c1c4c3113e1f7c41a865f030601b43da81a986462ac20c1ca57113904160828182831713fc3804183867e36c2082c06b0fda0b140fd81051102017c3da839f16ce0cfc11a899f0476227c41a82130306227453b8087009a27844eb818f093a10e42b78c130f1221820c1cbe503f6017c2e78e810afe32843068383053d041603587ed020a1ed4036889d158e04143da806d113a01ac3f68af302c31cfc026410581b61d8c03587ed158e227416281fb16ce267c44f8a77009a275c3f3854281f7019c67d40f38cf6178444e855700d61fb45ec80668177172c27083be813f1f64190880881170d8419389070fad013605d804d0f9e1eec04f87d301161f442e581610f6e03ec563815d03061ef408280f30d2617dc1548633138e2e02079c1610f6e02ec02687bb013e1f4c07d875b0f9e022c3e880f3158e060c3de835102ba1e641a985cb0f8e0d8429885350e9a165c316836f0186157461a4183866a1a440b68535138e165c1b740fb81161f4402687cf0b96060c2e880fa830707f466e40fb809a1f3c56383a101761eec3ad804d0f9e022c3e880f3158e383c191879901f6164c10985cb18d2197c180835311d619bc0c586bf162e32ac645844b0d8103ee05d87bb0eb601343e7808b0fa22b1c70783230f32172c5ba8d67157a1a7c3d3408b81e61f1c3dd804d0f9e022c0c185cf0351027e07987c70f7601343e780bb0eb60c4c707818306461edc3cc8981013e0d6c3e480fb0fa209441ae85c90f82269421385610b821b1a07dc0f30f8e1eec05d83131c1e027c3e481830f6e01343e7898106461e643ad85cb14f6130c199878709160dd407d8725071a2eec3e0433386b631a41ae84d710962a6416a854706650c4e02687cf0b9e1eec0c181a885bb271c2f5404d809a1edc0b0c1830f75013602681611c1e1eea026c41b01e61f1c02687d3013e1f244d4838d06260b744768489090e116424542dd85ba0cdc3de431381760c8c3dd416182c21eec0c18b670f6d060e0c180ba85bb01341aa87d2809b1eec34780730bee02ec02687bd115a0fba026c04d02c21dfc34280bb0f761b647078799064200cc3db416181e61f1c3e88ca31abe19f2026c0bb009a1edc17c80f30f8e028416e85150a5e14c43e4874d08f605846e0839c82c3125c21c89771442058216ec0bb01e61f1c2538693138e17dc039858b05ba1f246e084970d99013605d82510fa201345b382f2809b0c4c02687bc862709443e880bb06de2d9c4e382f182da0cd2026c0bb06c203cc18082f1073a22b410b85f7009a1cdc18f42f184a2) (ReplayFast.packedGroup 6 0x2cc20285bd0986094c06680850d3208bc326851905e508be53d82530fd61e4421c839f010e1a3c2be84bf179e07d40c7810f08ba08bc5fb4085816616f42618a7b04a6021440e40b384a602cc2d3853307a612ec276852f0b5212f43c745a98b4e14cc05983d3097614bc27884ed010a10e440585a9097e29342618815193a1e7a1e9c5a70c7e18ec1e980b28b4f1aa434943ad8a6a150a11fc3ad0fd502ce129823f0b4e114c2d286950d9616c442884c3109e272c4e985bd0b6615f41c080190b622144221877303ee150c28a8477016622dc32e86748b4f10142d386cb8d2a02144064695847e33041bd8a4c8b6721644fb887e83f3194432d865d071e0de40fc808c8983131426045b1898a150a2d4c55b0d2a271a2d3c6a907bd0cee1908122847f16cc11f4085880a16c43f2833b010a169c19085b10bee10143658b1f115a16a2365c12f09e20cec04285a706c217dc2de85a90bba1b1606687648bbb22b40f3433b810a169c19085f704a6045419d80728b4f02142fb82530b4e0c9425e8847022a0d2c03945a98b7a130c36245a78b62101412983df09da11e425ec5bd11a90ace35d805f0b4d08fe20287e4810b10142d882530a3218fc2d8863b080a16f42618253010a16a411f820b05661b2c1ef84bd09da04bc2ee805f067e0cdc3d045dd8bee211c53d85dc8b5302142d885f7080a16f426182530b521b2c1ef84ed025e18f43ed8847115a1b1653d80728c7b17dc02f834b0f3618a645680728b5317dc12983170b5214ca042c63f0b6218ec2fb84050b7a130c129808505660c5c299823f0b5329ec08a40858c7e16c431d840504a6129404285a9047f1b1411f45a98e6a18f431f863b0b7a130c2d482530bee1264249849d025e1b340398daf115a1f8c31487dc822b22b43f540858e6a16f42618253022a021403986cd8696169e53d8846822b129431e85b10c76101412986c50b4e045418645dd8b1a01ca08ac0db01ae04542ee85128d97271c39546c58a3233a2354c4bb0a851a662cd843912091a5629985428d27101478746918872021c1e4433b8d2234ec19d46918b7a130c1298a7b0d0b0d54419433b880a094c1ef84bd0d0a0cea347ca7b13a62222342c0090a32097a0c4c18d0311190e51b8a350a1d01562ed84d900aa0de41fa462d864e07141b9462389aa0a1a30ec6bd017e15ea30cc5f3104118561298846890b122c26284848c231254017460d8a2a038c1db44ad8376072c2564037810e00da301c49908ca01b42e0c165067a0e22285c4af0a161702300c4ab08cd177e036846688cb03640368464805300a45f545d58bee14542a145a38a16168a2e9c5f70a8517060338b0c8b57012421d80b180b602c22d1c4af161916761c68367115620fa076c38f164e03b214fc4af053d16560dd808e8aff072c278856a8ae7166477e456188a61c5a2a3c53300d515162fb89e300e51446299808e83b310e419e859b0aca061c27e85991412354a0a2c14503b1143e0a2850e83af05142884167828a075a034c14500d101960a28064809b059c026416b82d601320b4c169009906ee0dd804c8397072c02645038a060132280c501009913c6278804c836f06dc02641b98372013202dc05b009907260e4804c8387070c02641c5838a0132284c5090099035e06b804c80c3018402645078a0e0132285c50b009904f609e804c827304e4026406b8d1e01aa2a1c69300d514d629a806a851b0a3403545418c3a01aa29bc53700d50aa6154806a8a67186403542598c2201aa039c07300d5011e252804684ab096412a44eb89aa13aa298c7e7071514be24e85d4878b11141e2452d80221b1200ac2f3002907be2de81ee85f70bec4d74521867e1f6218cc0ef063111b624c846c8a3b173c16689e713ee15ec31c819307021bc2132c26500990afe5e58349057d13fe34f847489fb14bc03544f78a0a1c0227ac79310b10afe69b8c63057d05460a8815700a604b2275c0cd0342055a02ec05d09d30cfc404405d949a017402688ef0a2a0d2c272c69100d5137611581dd0afa1e040024231979e1a84706405d9b661374526805f046220743cf84e500ba18546a58f5d149a017c3cf8615046220743b3850b1b4a030c58a84e90b7a179c19782cd069223fc20d44e98462243a272c8db011d017626e88db00b91376755833480bb023c02e87771a7a2c0a118ca4d09a619cc32d8c6318ca28ac1f686c30ece0d241a388631106388c355402583e208c474f40218042009411b44c58a6201aa050c2f901410c2603c841a82631314098424f881220bc34f824f06122c3a239c49908e505be0b7804c857f218c15f882e885f19a421744bf892214b404144b9864618d2257c4f7009912b6171897d011d057e0af804c895713d402644a789da1d62243c16d138e007a23fca7f101111e63c7884688e713b423344598c9e192c04d8316889714b44ec4431819a204a0f2c1e51019108e24c8722881b1dbc2c0857b07df07fc52f43eb819a11821f0c2f90f2d0f3e2e3857c8797033459b43bf8fb6017c3f0415f828a057a199c0991039050e0a187da861736d435e42a788d60c541ba82a684ff26543c240dd81ba0132133c7eb0f36099c035827f0ebe0ccc0d08c430222136c6628a7b1e7e172c2eb830b11c6027474f43338cb2013446c87e11526)) (q (ReplayFast.packedGroup 6 0x1f5c06b8b5d1191020e0418a4d015f126423284bb06ea02bc642881a815f1264232806d038e1702041c1c7015e02c424e8083156610da041c439010615bc29a84fd0a0202141ef82590e2d10de3eb80b78d4615f2058c0af0cda1f7405889f70b7a1afc29040b186f6321419740af8cda071c34980af093a10e42b78083010a14d417187170a6635f4058808e815f02bc0fe81f5086e16f42bc86bf0a3a16c435485d70b8a36bc05b44378a3a22e421b89f7104510de21b8493013610fc17a864c815f15f42de80ae8d7f10dc249809b087e0bd432740af8a3a02bc57686a9867e208a057c4370926026c057443780e6019c24982fd070f10dc1ef40b78a3e22f41c38b1b016e3382349c32f0d261a52351c1f101ae0c5234ac32f1236172c45c85f310111a4e06b868f96ba3372249c2f1092519b63ed8b670fb6071c405827d149a1a3c422866d093a10e42b78083010a14d428e87168cdb20dc4fb883706f61f6c3b7851f08b619b42c081fd05c220b2347c1c71016035c2e586710cee197c261882102df05bc1ebc2f107ba0f5a31fc5bd07c118ee04285648c530a84025808503b3076453a45e58a6a14ba2efc1cf0b3d06de2fb88ad051904f60e181b7027901d625580748a1b07240dc813d85e2023a026c05b02de013409e850d0e82179219cc1c506d204e62cb81390e820ce22b3c9db0acd0936272836f0a6a165a081c219049900e608180388b6f0c8c0e2836c8737150c29a839a84731a842d9823887570d7400589830b7a0eac2db80c3136e03722dbc35d08d6130c18a81f11ece2b9c2d9c35b0e150eae01f83751d5a34141d5829b03e2090a1afc64f0c960d7c04345a986de169e2af864a8b4301ac28ec5f70c510ba60e6893d06de0ba4249427d81ba12ec036846b092e09f225bc2f107ba165c04781c906dd047e283806102dd00e601c8875023d124e19b8139011d11f60e4808e88b31384339839d068e197432d81a3032628744174407811e0b8c22c41a98cf619f4609855703510f7609c833687af016c047421f93c620320e7c53509c906fe0328296831b1e7c077847a81fb03a445b400d842e1ca40068bab0e221c5452786d701ed03e61ee83d71946075a037c1a10aa101a6034851d113501a60df8847064a2aac06d887f01ae030c03780691112274c26180f91376216207cc1d3093a168407e818d0ad101be0ee879109aa245422e82f7044d01a60df884719be036c55580d70a3a0cbc25b849303a60c9402585a1044e03e42cf806f043e023c21d81cf00d2100c203847d0acd14760df8847064a0be42d344b781b621fc42c82e78b9e27da0dfc0d701b60d2c192887f0f2212dc0df832f059a0d940d183470a3906fe06d887f01ae030c2d3859905ce14d40df852f10b21e44143837b0986117c2b48443092622222d3ccdf01b621fc06b80c30f221da442c828706f613342c0845f088e0fbc4fb44b78f22030c06d80d710fe069c26a833f06ca0d241a382cb0d7e21cc22e86db096d164e3c887b3174e0d241a385bb035a0d94251c05f059611d4386821503ee07fc13088d7021908562be82150b0100963f584a3007e03ac0f881fd103a164c11c8315004a068406e40eb807e039c07580ef046e090c76486a0894703bc44480e30f2221642d6839687d31fac570803907d1108635f8ae10072039c351820f09450156210805482570d444218c6f0255161e04285868ab309641ef4513891600a21f1c3e3126112fe06e8ed9062912f62ff841a883316f420c44bb81ba177a202c02f14450f9658c831487a70374036831d87ca0c52159c06d08d609f6756816e842b176c46640e1842a094c3f580e104fa21646ff887f0932026c12988590fd6021408a8c010bee222432286470ab23a0c2c8427d873e0aca10ac25304fa057c43f84f909da08542db8b8e84fb094c3f588591bfe21fc12987b301c21fac0fd81150bee085417f8858842b021421c8215092e09f2159c25310b2057c43f84f909da2e3c1298b90842b038401782530fd607ec0af887f092e10e40428a23056e08a4325415f84a603843c8808508a2057c24e84790f660f840f987ea82bf094c228815f07ae0f74289843901c20214159831d005e0f4c1f0821487a7094c42384790696071c26280828567166c21c821584a61fac0fd82b304a608a20afc4510872038412984c302be08542fb858b071a0f4c18e859b02290f4e24e84910f663274444431d946a336a10ac4c3010a0c74129815f01c21de421c87910c4e1914325859b056e1fac0fd88c5179e2f9411a85db0422085445b869b0c5e1d14066860b0f66162c24e838d14450c7621c80e104a602141a5884707c21fac0fd822905671c0c32542298bee0452070c2530f22021426182b310fe0c7403982290696211c0af828710b210e4043853107c2193c44487eb056e07ec4e980c3019a20743d98323047600c4070431d84a60acc43f8791010a130c01b88590b660dec22d8461088a111c1f784568567094c27c84ed0e0d09f613e864a845f191c042c693016616f42618a7b010a02cc1a584bb04a6211c11781d3063908be05985bd098629ec27685bd04a616ca042c4ed016616f42618253010a29ec2d9408589da02cc2de84c304a6021453d887e810b02cc2de84c304a60acc0428a7b0f65021621c84f107ba) (ReplayFast.packedGroup 6 0x15142a185150a6a13f423d8599071e077a1d6c31b0106202c1ccc0dd070f248c18a43319e26176456f857b0afa3cfc337838303ee197445b431b83261e8c52681bb063620fa196c587161a0964322431b954a0b8e28a84e4847f1264458880a83bf045c03980671a9a2c320c9ce1b010504ce09986ef108d04ce0ef8083101633a4099823f0f4602c442280ad032620dc24b80a788720a8404280a70ac9064e1cf8399107e15140778aaf0602064c54f423f810608861158209920e30da0efc083101633a409980dd0629064e105854319261d220c4c5cb0d8904ce4058a4d026613840418189108a064c41b84390542199c042845308221e8c58680cd09fa274c2b28491107d064e270837b03260fac3d1419389c20dec4e5876f01fe27dc22d846105021de42e285d70caa034422b831b0e36077c1044189949a1db4099c0830162211448e880b026620dc2cd8439054219340428188826729341158ce903161e8c1bd89f7178a16f42e285d70d4a0a5414d86db0492016c24988210cbe0c041a983311c8e2e4c099418b81ae241c186418988a610442998b0d09fa15fc2ca856a8193242c05586188163172c45c8aae8107032404182530fd5020e0c484510162176433580c90fb6020c3eb818b0f0a064c05687e3068608fa0c9c0db1761062e3af890c831302c42ec808304422932058c0c9016214f43eb40b1819202c43f5867b0316064c33e40b181921f6c04180b1149a126470b87d6816313843af890d14761e143ee849d0872022419682e30cee16f40c4864b098a13f412c8533005e2c7c2528eb707fe02c20c9c4ef01eb155c58f40c98106032407a8387032614f44738406870f020c06480f5032608b65b3853c83270a9c1a482b31d8e31845e58767138903d607a822d03260a9a168c78b1039064e07a822d03250b163b5882e8567138c78a41938192020c0c982578b42206a11dc2fd00ce151c58184f90845064e5e58c611d8e32144df8ea907b22d3c37040f58192020c526805f01ea101c5b384e100be1d5c12b41158326271207aca4d0192020c16880f504a60cbc11d85b10bee0454039423b91120d0c42c849d0872022428e838703f60b1411d8031080a0aca1c3c717016702cc30484fd0ac90d0e2a2806a81eb06ec07a8e8104a317dc03540f584a21ad4169839f00be2224221836503461e44169834710f6139435885151c1a085c07a4251868209444df434190b219ec1a0867c84a33bfc1288888868313bc74a42d1949a020c270876d065e0b4424e843901120cb433b85bd0bb20b8c38b85f70a6612942c58d7d011e0e341e0840315710cb603980370b7a19da168c4e114761dcc5b382578ce6197c12b42b380e61a44033803708021462153c2531039062621c80890a5e14cc38b40c981921852053c33d0872061c0b384fd014e0a9c12c83df1aa6104420540ad898a121424587cd05660f7c27681890ad202b40b342b384b216c2153c561070d039622980e481930324144c80b036f0cb430740c99016032406d849908ce202c06481b701b613e43f2868f108a09640f5843901122d9c2b041eb907e14a441b41b781b611cc31084f9036e0f7a064c083149a13843b781eb037620fc4e980c913960dec5b38837017612744228439016202242b2843f094907ae0418a4d09c21dbc0dd883f13a603244e5837506f62d9c41b849d01762114042843901121c5c2998073005e3ada044c0890bc906ee26284e4836f06dc2d840b1893a0a22041c0b101061e6c3eb83bf01ba3952058c083016206ec1628b67080e017c526806d04a6207406e882503d621620ddc1bb04d2211a0ddcb670163020c05882a7149a1e2c1d6840f103a0acc0dd81cb05c6023c29982f1101222e42de85a70a850ace153879f0ece189c526806d067a203401f82b31b6620245df88b906820d0c2eb8579115e0eba159c06d067a20343cf8ae705a20acc3cf80c301d6269a207c06d01ba119c13e84970ac606ec0e58eed0a221c5a1d6c08301620a9c526878b075a101c526806d1136207406e8467062a125c0f884f4880f094c3d943ad810602c41538a4d02c21a52153c45100be094c3ab8479054e0eb40c781bb0396023c14e82f10f420d941a182d111690eb62dd8070854f017c15387b108a2130c278850107be09642d8840f13960dec3c68439075a1582153c45100be094c23c85cb02d722e472f40b184d2020c42382a7101605ac526806d01ba119c23280b104f905ae3d1876f0976101c0f8845f106e10e40b581bb0396023c29982f1104216c441f83011e9d05ae2b5853509fa0b8c48585f30be2276c1ef806102d5117e1bd840703e21dbc18a80c30a3e117a203caed106e10e420381bb0396023c2998ac30e2d101e25d8451080d12ee26184f10a0202141ef82590b6220fc4e5837b106e10e41d6871688cb01b419e8439092e06ec0e58565011e10fe27e85330ac21c5c2088b0c854f020c422880b087e293403680dd054d10fe40585cb08a219dc2618cdd03e2101c0dd81cb011e0bc441080ab0629101e3fc807082bf0374233827d092e02c62b181bb03963bb42034083810602c413487ea816302c404181c7087e057c3018a4c82bf119424e843902be15ba232c2531c0110fe13480b1010610de563889a8163020c134881d01ae0f92041c08316ce)))) (q (q (q (ReplayFast.packedGroup 6 0x24417a837b0b7a238c3c68649028e2c540068086805f063c2698555151a3c4c78e804d005e01de249895b0289013679f80910386318451d88e2806f00dc00d40458bee01cc164832e805f1dac052401f8036007c01b8a4d008a0cbc017875f0fd6170c269833f0fb2013478981a71e7e1554631836506920d1c051882e809b124c2f982f5009a035c51c4045803600dc52680450ebe1fac2e1804991521482022c037149a319c3c88349015e173c74081fb1d1a0f3c4c3807700f500de526876f02861f6c42384e10ef202ec017c5a1065d007e00d805d1015006e129802f006e006c4c9881c803700dc017801b03a20be41b5802f006e006c0e8832906420c9c00f8415039a01144e3401f805e0be400f89c70a66034a00fc02f06420c9c00f40458a66150c3cf87670a2a131440a80ef12f6063423b8a4d071e19441d8880c803700dc01780a70036027c022804909ca074c0c785cb098a2654520857d0cba197c32d84e303ee07fc3b587a101fa20aa024c037005e0dc415b859f0a6a150c2fb8172808b065c23f401b814e172c4fc801b0bbe0dc40e989c70f3e0a740dd8a41090626541598815099e194c328865b0e3603b42be8049153e1ba4713401b93f2029c2e58327008a1e7c6268995190a232413587670ca6194400d81f70d3e031407381490181029e2ef80e4813f08ac53f809e808b121c19a403789ca011405380370fd61e4428a84c51112020e5f281fb01de004c18c847b08ee083c10b8449118a160405f88691c6901160538037005e13943f585150a6a13142cb888901de004c072836f02fa35040c7883317d223aa01bc0a7006e011401784e50bb2145429a84c50fc6020c3c28591022a1f6432f8aa50cea1f84261857b06ea0dbc2ae8462822b145426287e301061e1427e853505d2365c19b408381de189c23b865104fd01165b38037805e00dc041878505e604542a185330089045601780830f0a0bcc1b784fd0a6a271c2af85330e2e15843ce4083805e172c041817d11721f6201bc0a7006e00bc27285350b2e0dbc4e3829d0aba156c0c780e516c22fa408a846701862e1c0848b9f0012039c20481dd0d3d0456526832f019a14742d489ff094100de2e580a7005e04540c48a4d0b962dd445c80370a8617dc31988ad056e0aa40224037806e145429a84c50b2e20ac1b78319031e156c2ae82131876128208ac02f010603960e6836e814f00bc07287eb080e029c44d851d07360c8c40e40a7814e039456387ea81cb00bc072879b03a628cc3eb40e596ce029e01780a7080e057440e40a7805e029c01b815d0f42197c3cd89950f62147417980d38a8616a427e80e4815b13e40b240a7805e08f419581d3049902261b782f31035020e15b85970c6614d42e9404981de034c50c4045938e0dba01bc2f1138e0932017c0450f16012404480ff008a020c0538115026e067c0b380ad111203bc0bb84970b3610e401b802f078e00c408641779112059c1a1885882cf279c0e841378106011405381338f86207208ac049014e02be2dd8ba6814f012404480450106029c08a80ae806f10e403980370ae6161c29a8564822b067c5b0839c815f01140248083014e11442ec86710cba255464c83631b29029e07f80af073e125c04a8483014e0742057c0ff045602540cf834906ca2d841a3833f0b76208c48681d1112202b401d8a9c812b03fc03f805a811302243d980450092025419980af0bb21d5c33b82b30ce20e74267865b03460452057c4510bb205dc2be40958092022419f8e5e81130224022849901060c9406d83db08ce049425384a50ab615042a14089866620740248089008a020c3b3890d03a20254406823b056600ac260881513de2f2c63089e30436296a04ac4990c510226057804480ff0374343404584a60112034c815064a33b2022c04900d22934022805f080e17643ab8f13068e2f2c22a861307a205d437a8893116a0254464828303ee0952034c045149a06ec024808300fe0ccc19280690112216424e804b026e06140c784a513ce074421c85330ae502261bd8e7e80ff0124041808903a20ccc192807f14ba1dcc22c80d701673cdc18640898bb2017c1668333064a1db40e380d7026e29743b9868280ff10e404486f90ae600bc0394045810601240dd804480b70cfc7504047887218ec3cb4045808a293402f8757080e011c270890d147619dc0e8878d0b7a0a82023c05f0f3e33a402381d1067e0bbc3d084930396016c03f829b14da1e32023c05f080e172c19f89f70f421e3424981cb05da16aa022ca4d008a222402381d102660bbc24e843901661e5a023c1670f222074192819306822e9c17881cf008d064e1a382d7088639e41bd89f7050216fc152416792662072099c8590a8a0b9420982fd0c11011602284e1026633a41928cf9154d04ce02284e1148207441778a3b0cee20342de8796808b24cc09981d1008a0cfc2498808808b0bbc0e3805b008a1ab2099c5cb117220244fb880d038e0f7417882df011e016c21d8a2e809301243c5831a80930eb418d81930f4604cc041822b108e07e442280ad03be125c2cd8439043a0cf42b2853502ce01240ec82fa843b04cc27c84ed065907e62ec8483190a2654159867706ea194c2be86f309861e1c0fb86eb107e07e454f856d0439077e41f80ef106e) (ReplayFast.packedGroup 6 0x8ac28486810b7a3d642bd84a906ea266c06180fb114e056c43888fe812b1dbc4e68c330986145434085bd1eb2281421380ff11da12241c683530c72181c09f40638036007c000802f00c6068426a8c0b019a300c5cf8e3f00de18bc41b8109107e205c28a859d14e5018e3b7822b0ff22084180835300c62a940778443153e145428b8a2906a232ac31280950b120ecc31b85bd10e21a040d584c30aa902563b785430bee0a341d985a312cd018e3fc882106a61dbc1158d71114e025405780c312162c5426888170aea168c34085bd00c502be396880a812b0dec4fb83c513e616fc2e6803b105d00be0008e1b0f45007e00f80af003e00bc00d8d1900be0254526407f884e30cc2ea8630805f0004017807f0f66207405bcce9178101fe00d802f0f66000400f80499cfa0172017c01f0002006c02480b70456030403f85c50bae00bc07680f4805f0744060807f0bae1714115802f01db069c1b282a309b6318c71182da805f01fc2de8933005d01fe03f879f19d233f4747407f99fa01fa064c4d7098e196c1d040c1845603242e285d701da030407ac79f19d23a3a060c22b019217142eb80ed12660302076c4db13ae342c63182a305b5030606485bd03a200be177833f101200bc28384ab1606098c06040c982d633f449988b90cee130c017c0d9005e202205bca4d00ba02c42de85c50bae33a40e882ef151a361405b89330f420f5c14d40b789a6069c4eb855518c6240a024c01f0036000402480b708a21e7c67483fd083902de2e580b08093172c058804907fa01fe49980b7101901262e583fd126603643b3833f18d212cc4048049033601fa058cc65149901fe62f82c2803f000400d8847003e0324058880b19d2247422880ff00fe136c0d08a0f1886044479f8821062a242c0618227041a043c2de80ed0afa003c01b40ed8f0610a41d28290816302c442340df87ee18e2064c001149a202c67480c90629007e11587a3003e29344058ce9041103061eb8296816f036424d8c3480932734261802e803f211c2698c6703a2202c3338a3b106d000600d801f000202dc1df804901be1b943ed40b780021f6c00f801b0f36012406080b701bf1e14069cc170cf6304c6fc40b78f3602dc3eb40c18fb61d7c526805d016e1e1433d867d182616f42f084c3163e12bc05dc1a713ae0aec16582870af60e044778555030210ba05bc5cf059a275c05b4049800201243ed40a7896203d2052c67b12ea19f2000c01f01be000204fca4d0cf6305c554405983f603342c0838109aa273c0d08b87162a0f3c4004001800203fc00f801b013e029c02f8a4d0a7a206c1f98caf0cf2029402c40a78d6e211204fc00100362cec000801b003e027c05381a1101602ec41f80c109861a042de8f590afa15ec0f88375062a113c061848d136a20da060c1a1139a20dc2468c411c2902ee0d088a517d211443b788a101d202ec34085bd16ea15f42bd81f11972047418a40bb8ede11442618941139a169445b893103ea1602053c5090d0216f425f880a813f000400d8a4d013e068445280cd139e320c26a8b15021220dc41f806f01c61b3c28a8817076d027e00f8041853e19f2000c01b008200046d6801f00022b1c19780778cfa304c33d84af1c15000603b8a4d013e000429e409f803e01dc52680410036035404f881b07e632bc33c80a58a0a03e4581409f9902006a03bc041003e006c35b832f05a6275c03b409196ea18cc34d82ad0d7901de03b853d00ee035c3b1407788a2010402e801a80b319ec33e84af1315010600f80df00ee1e8c00f801b101601640208a4c80b3007c06d84f717ba266c5fd8469161a123c0f540418d6e21143b784d50ef22f3c02081f50d361a7c35780590af20f1447c40598d7213542c28bcf0ef227dc2bd838100b2024420482c10461024626a819502f60dda020c4d50d6e21142c28bcf0ef21e8c3b780410b7a1a043b7858106ea1b2441b8b17020e024441f849506ce019c4f88b0d0b760fe441083c106a600c456540918702110c5a788fa808313545e787790b020e0458b86c90b0a2dd434d88b70d5e010411b86a10a360dda03bc01f00ee2b1c03dc8450cfa394433d40778f46202c06b8adc805f04f40b7401f8036007c07f802f0fb61fac1df87d704ce0c4468c80dc805f006c017884700ee36b4017801f0a9a207203bc02f003e211c00d81ad13c203fc23c881d00b703741f2402f803e00bc02d8d190035016e00f802f00be29345b3816116ce016a026c03f01d6043201bcc690aaa3cfc1f1857a805f007c07f8288803f007c01787eb0f3600dc06d831503e2232406d8f08806f1f5c017c02f003e00dc3d9881d003601340d389e10151013606d800103f63a34228806704da312a01bc037045a00dc00f8b670001011606d8467093611ac4798119023e0e2201bc02f003613a401b84db1e7e0acc6138c6112e20d241a3880e806f2d9c2f9849301221cc415f402f803e211c3d187db10162d9c06d8770803f007c01787db00361fac3af818f149a170c54687d900ee024442f8364805f007c0c78a4d003600dc0178791009a07ec7468be5008a0d1c1a485430a2a377c185404d949a11e45d3807709ca1bb40e1402f806e007c0c78a4d0036134c78e8c67065e3c4c5468f3f0aaa107c01787a10eae18f403b819d0cee)) (q (ReplayFast.packedGroup 6 0x6c00c800100e61e7c0d0809500a2202419b8ee5024e2934218887280a3176c2de87d705f206841a980971026113402a859b101a007402881f70205025e0d084d51816320c06689150796043c1c180bf0085025600d801900e61e7c0d087670afa07dc0ff8ee5149a10c426a8c0b19061de458a810f173e020634d804280a31d9c65786791606130c2d2812d02a6014409540558c8e32bc02a407b8342135427580cd07020f2c0a889fb00a2092c12740738ece1e7c23787850b9e15f40f6878103ee035452689f70165018e3c088a706a61aac35e87150d3601ac27285f70a2a162c3188013084e0e4202ac2591605012e2a3836f09ca061c23e404986c2062a01ecee51025006601e85cf118a006201ec03d0036012400c81fb181e1684139889a8033006401e80490036012c13987ea8097000401e867b0b7a29c448840498b6e000201ec019007a173c0d9403d84ae007e3eb801981260002002c0d91611000600d8001000a007c00c8049007a106c41b84270b9e1dbc2be81f103ee01542bd89f703da18c431c8607149a17e413a804b0f4606840d78869105e0314094814e80970884405403d8032001400f8049106e00f400d8273108e1e8c605809e8093006400f80050002006c025804880bf033426a81a1190601bc084860d107d012e20d839f0ede08ac02e804b0f4501762e781a10afa07dc2bd88a503da0174220852d19c5017617b8afe8097202c3b789130096173c26a857d03e207dc2bd82f719f21172024c00100c6006400d801f000a012400c809f00020064002801f073e00f400d822b0f46033426a81a10ede320c48a83810706043c5cf877908ba2c5432a80430d361c6c0fb82191ded010e3578739008614ac04e854e809309cc423403d800200f400c8cf4807b202c00cc01f000a006c4f280490036007c00281a70002074400c805f00f600f408b807300ba16f42ed85d90b8e1e444eb82b705760b2c324841f0aa606bc0c0882e80bb069c4eb82bb0596015467e87910f660d242a185150aa2154c264888f0c3a0f3c1bf805c80f7216468c87a480bf0064024801b003e00140d3807b007a017c3b9878d0f4a0d942de845104ee19e410a84c30e1a31fa03dc00100c70ca40e8405f807a1e3422880948033006c00080050032012420d803d1cf5012600d801f000a2794024404b8c362932024c01b0032007c00280010092012c02f85d900f5017e02f839f00c601ee1cf859280bf114405884788097006c0008005003e006402481d1073e069c0258a4d09aa01ec2ed85d90f2215541b2834900bd012e02583250b36036c442849b030a04841ea8599028a075c1228081087a37a4369807d06f901ee02581d10b36069c26a807b0835017e15d82cb085d01260e8859b073e069c024805f149a106c04a83650b7a0adc65786790c8e14142ac4095834e15f41b281ff04ea0aec165809509861364761857b070a0dd4384846b0d4e030c0bc814e812b069c2be81f703fe09d40a981571d8605e405a84fe80bf069c02f84d50eae0d942aa82b7083e193c2de80ba8093166c192804b0092293406d88850936307c23381850b322e240a240498096166c26a80950bb6171c20d84d51d861554530841f06ea012204ac04b0b360ca403dc57b06ea155420f804880bb07dc1d38261021901261e486110785006600f80050036279400d801f000a069c00081d100321e7c3b388e5065200f415d83490945006600081d1065200043b381d100360174228801f000a069c01e81e506ca012c2cd834706920adc16584750d7a1aac386874f003207c40ff8277048215ec10583850b1a0f343054019807a069c2be85810bb609e405f8385099200640ab401f800a007c04a880b00f6173c02480af1499012600f809500f601243d180050002006c06089c103ee07fc17385cf03da1dbc11588370b3a032c13080968197033c15e85f70ae2242a064c1db154103062e787a30ede08ac2be89f703ee07fc0f680b3914e214c04bc09718ea1abc35e80431779025e0ad8104812b012400f8005000208ac00d809500ee1e142e78097015f142425f4099924215ea04bc22b00ee1e1416685cf149a017c3ab8349083615f447f81f1117e2c5204ac01b003e035402e40498002012467a880b00930004712801b003e0014000822b00ba142406c80490f0a38a4658880c8093007c00d805d0a12036433c85e70bc211ac1c480d9093618046a9401f800a000400d8049003e0254099878e812b176404c8095073e02c422880638bb2018a04ac09501ba02544aa8c8d1b2902565268a5d0f19018e46486710cee07fc064401f80c60004002801f0665018e00080050666035c19280b280930004002801b10160e6442385d9016100be2698330803f0c9471540058002007c01780050036018c00f8001068e01241378a4d00ba017c26a8ce911de16143ab83150186274c3178349012d012619f8049016e3a82031c1a9003d0016000801f000a00be35b81d0800b02bc00d802f1ae206844528063149a1dbc00f80010456202c06088210602025441f84b5153e300c0748219019600142bb409599d208ac04a8837091a0c540618109143e038c261868d0a6e1902060c80b19d21dbc18a890b0bc6030c4a081090d02039c2de84dc815f006c0178d71003e018c526876f0002) (ReplayFast.packedGroup 6 0x2c41f83cf007a2934780804b0b7a00342858680801b2bb44d4800d07222c54212404b99ea3d5a01ec5090c4100ce06a8a4c8033000400c82531276207200cc001127600cc3cf800108361d9c00c800b007a1f5c0fd82ff0bdd00f640e822b181e206c40e801900661e7c0ff803d0087068426a80cd0d6500ce07f80010836002c01987d7006f07ec10b89a9133e16040a0823707220b1c00886de8067000407f834b04562c82011ccd1000100660098018803b260c000401b8c0a16ba00cc81b08de2072009c93b0003006c00080190046010c025801309b606845f4801d0b9606244e68036803b136c49a80331b9220c2009c0430036012c0118019002601ac34780c301ba056c585853b12d217cc4148079003a00fc50c85b480d7010c00d804b00020064019832e8097010c07f80010032004c011866b00363a1c024c32104cd010e00080190026008c00d804909b601bc0258757126a1e842f9806b0f62172c021857d0f5207c43b0831480d70d84179832900d60dac2fb85dc80970c8c0de804b06462b4c66e406f8032004c000836103ce185a024c0190026012400085b7096e0c243d0404b87261ec2024c01b00460064009800106c2079c02887850b96319400fc01f0f361ea401cc0dd0cc5007e73080488027008c00d8013003e0b8c62140138036008c00f80190002004c037401d8b96197c24085d1077633740fe809905823c8a009c04b0ece172c6348b750072197c03c830106a20d4c00e8481144e27d421389a505aa23d41bf86310d8e32ac2fe8471002500e611580ff065600e4404401d901a1d9c2e583bb102631a432f807906020d441a98481003a3374570831f03fa322c41786a1017232aa037c01b00020064011801f00960d8475085cb0ece197c18083530cde01bc0398a27084e181c3188271191e21c2039c7670b960d4c32f866f00de0a2c409848118d2203466e8073003a04240868351002e060a039c8a70f0215ec1d985f9126101be0d5854b01bd012e40d82f3009500e609c803880a30bcc1b5401f803e1e7a021c4db062500e6286836880470064000801b0086008c028806f04561e4401c81a117d201ec43f807d018603141f48073004a20cc0868335062a00fc12481f10b0215f41f68ad7197101f61158ae9004a042203dc1a117d21e4426a80cd139e320c56f8b9f15d217bc3508329155a226a039c22b07d200944754039896e20cc03e889b0f2201fc1a9835106022f3c03d8aad08423d3c107873d0102031c01c81e90d420404039408195d2134458a871f04c2322c58b407d896e20cc03e807f80b604ba03ec3010f2201ec7a785ad065101ee5e7835106f62bb401f81f504ba341413088ea80df0064021802300021ecc02ec3231cc5014602180230fd600bc00040238032006c33d86b70daa19f4609805d00a206a46f881a1098616f40f7850f065e033464184a900de04245f48743004605fc39e88fd01f62b7c04840738856139a028c0010cf6014419182d880bb0064000801b00ba01cc0d086d50d6e1e1433e84c30cf616f4609806f0b0a273403d8df103dd01ee0d080cd190615ec58a8109021e0e0c75d874280e70254052405d86c2079c31a82d900e61d42028c5bd142d010e021881d003209ba021c051003e0174409801b0836135476187790f3e10c40d08c9d021e302c5cf8915162a0044021869b00d6086454a401f803e017602e841a80e70c9c2f6405180a22072031c2eb0c59017612888ac80a300640d4401d81c603bc1cb88148033106c000801b00c6006400e82730b4210da00ec1fb003a232421b401d842e07ec11a82b70095006603180510032000400d801d0f0a01741fe85cf14fa1faa02ec01b000200640288063003a1e142e7805311921dfc0f881f703fe07b400d8785000201cc7618c6700ba099c2fd40738f3631943d480dd19ee282a029c7eb005f0c8467f401d805e09cc3f5801d13f220ca00ec02f013a09cc3f582f906421e440d08053025e01ec2de85db0b8e01cc42c801d00fa130c264807f0b0207dc13d83ef025a03140a7407f8f220dd423580c302122aac07381dd10d101f600e85c70bb60684533801d0b02040c03e407b85f20c841398791034215f42bd81f103ee07fc1ba807b10b201f4261846b0186042408780e70076020203ec1a112b201f434f85f7108610a403f407b8b36091c0188cf9021d014e1a984d5019a13ac04b846100a615f40fb807a813b00bc13987b2805f02543af879b0fd6099c01785fa812b0c841b5859f03720db2040c69f108501fe4de854280fb16342c583a3147901ce2cd86470c9e14cc03e8031077a0ed4618810e80c719ec2de88c500020144609867b0036006403984cb00e61e1433d8d3b0b7a2a1c3af87d90afa07dc0f6806280e719ec2de88c50cf6178433e84c30b7a304c03982d9034201543af8b1f095213cc2be812f03ee07fc0668c8318162e7c0878adf010101ce33d85e1182619f42578b1f00ab0c8440c40518032000400d80510ece1e7c40e85d9119209cc3bf81f103f607dc0ff87d700aa1e140f6805d8f0a15ec00d800106c2229c4298c6710aa05c40cc8bbd0b3e0174018839f074600b4659858e80bb00dc08684d70a59015617c804a80a30144563825680a3006400d80730ece1e7c0d080510f0a173c03f805c80a3))) (q (q (ReplayFast.packedGroup 6 0x14601580730456003440d832b00a101ce02380548053003423180291d5a0a62037c31f060a14fa035c2f3002210e4042835e80cb073413e4055800200343c58355128a20ca015c055005600040068065196a1faa032c4fb182e029c33f405580aa00ac03280010b96125c25e843280cb00040328055092e00341a5884709f61a042de862b1eb10196015804700c90156000834b00aa019442384fb106e000401586810a2620fc61e841a80cb00340cb8059903a13ec60b8b7b0cfd01560158047996a0002008c01105e60cf400489c703aa081412d8155052a1044032402b800200ac0188047093237ba023c02b008e1f5c006853c809b0d14000404780561e1400083550fb200f600682328057012c015823f00561e1401e804700970d2c00040478002125c00682ef10160d54410890b041a16f40428cbe807b00ac018800d0f0a0bbc01e841b00021aec228800d008e012c20c8982808f011c40a403d807a106a025c34b00930d54410404780021964405880d071e278c3028047060e19ca023c19f00023b0c1598c6106ca22640518eea8087375c405402b8f0a02843c2800d05de000401886590056125c34c80470bee1454345402b8f0a00340cb879f001a065c000880d008600ac37f881501de0e3c10f868908f5010e00682ef00020d5440482dd090e088a018c25300020d2c30a87eb04a60034018403d89161eaa01dcbcd000100c60cb881c8033003435b4005864e0012006c0011276006420d800d0002173c3d74019801a2b1c00c803d0fd50066018803b00321e2c0974019803200c401d803d0ebe0574024403d803200c44c9803a803300c401e8019083500f60068001007a00c4203834b106e1dbc2e780430b3a0a4c41f8aa501de14943448a2906b618cc1678af6807b00041a5803b19ea1f6a018c03d0002002c1a5800d0b9e013402587dd0ebe1f8c3cd805706ba07b42e487e1006204c478081f703fe311c15e80c88097012c01d832115a600c2026c03b01fe00041a5803103e20a12025c00100160d2c006876f006500ee01d881d009a012c3c58812809b00342e781590001012e173800c807700ec01ecac7001900ee01d803d05a2204a00cc001001a173c2ff857d0c660064318403d80020d2c40e8767007600f4024c4070086003431380f08087003400085cf0bfe15f43c088a70c6607dc167835d019100f63eb8093101500ee0068ac70002002c1a5800d0ece00ce02b841a8063270400640198af607fc167875c800b07140024013810206641fd400d80260032008c1cd00da0cf2006c32f000200341a586150032094c008803101c21fac019812f007603cc42c800117ca209416382b9007e07ec3c8834b009a03ac0c7810b077222240ba80830d7a21042918a6f0296053405f83790b060fd201dc019001a00041a58615006604bc12980310fd607ec00880e10076216404d857d0b0220942de8375056e191c3c385f713c6222201dc019001a00041a58615006604bc01882530fd6038421c833d038216440fd88ad0bee2b0c3254033801a094c01887eb03f62bc40198011001a094c01887eb00020d2c30a80e10f2210e429880870362222428a80828067003412980310fd600443c881f280630034000834b0c2a0cec00c401b86aa0002008c00d00020d2c30a8019080e074c1918011025e126406d80ad024a37cc070849f071211b2008c001001a094c1a58615080e0284070849f10b20dec70287ea801b0cbc009800d003600640198011025e00ec20d81fb034200047618cc517d200c201dc0d30fd500de76185ac80632f9446285810bb614e44988b65136e0844637401180320154000834b001a006c0198019070e00040d08cc5001620fc3b78a4d01860424087890b01ce00c40ee840d00221a6c01b8837007620ea01bc375073e166c24683c91972107c451403380320034019803d0836000400580370f36366c3f0403d80320034000834b149a1aec06d8001001620fc2478e14806700640068a4d00662a1c00087b3001638c4444403380020d2c00c8cf50d750036006801b00b200ca006c013023600340da8018801b00041a5800d1276211a006c0010696006c006803d00b21f6a01ec01b001a08ac019c0cd122a0e0c021400d80320004228834b00361dbc31188370d7633d443787db1e022f94005800d107e021c1b384950c8619f200dc0130002006401e80ff00e6006c019887f01ba002c444806b00920d7402582af0b92019c42c8d5f007e090c4ee40498002002c44480ff0b020dd4234848d0622216417f804880970124025401b8036106a035c1f103f60124186401b80d6006c01e8ec3003201cc07f81f300920c42035c01b007a006403980ff00d607c40fd8049061d01ae55581dd01862c5476180011e020d74035401b8032006c5ae8c0e80370064000803d1d863c0403980c3162a303c0f881fb03ee07fc1ae835500de0c3c2e3866100360c8412483350fb101ce01e80010696006442380ff036e01cc52680dd0a120c72039cd71070e0004780835d0ede030c4858b1503ba01ac0ff8355104201bc33083350b8e092400d406f8d4a22dc36d81350be901ae00083cf1c061a9445b86db0bea0b843328134807b00f403b87b2807b00642db803c809739ac186403d80020d2c00c88470d761dbc67a87db10de) (ReplayFast.packedGroup 6 0xec000834b001a00ac3af876719d20a12015c03b0002001c0058031000e000401584d502621de40068427138600cc36480d10bfe3ac42c6403b802200ec01f811a80770004003802b179e13542c2877906961dbc098803a807f003401f87670646185a01fc007000200ac26a8131179e16143bc803b801600ec1ae835b123d00ce1bd89f705560ea2018c001000e002c1a580328057006c015800106960034020802b001a00c416c403b807607d439086d08077083c18180f6806300c448484b9101100c62f985b7123500ae00880010696211c01f87b2805300340d440118076001e0088a4d000200a44c1803100020d2c024803100020d2c410880b0052171432c802b1d36011407f876f000e013402784c30a0213c4586806715da2f3c59a86970085013e000802900620d2c022800701ae172c19781c702d22bb441b849d0872159a026c1fd0af22cd44164049801a1fe2022c00d008a0004018834b0ff10116000802b002200a40228a3f00e101160188001069600a4410800d101602ac5d8803100020d2c015876f0d762f3c0148f13031e012441b800704ca0a74022832f1042199400685bd0b8a013459a88bd0af2013c22a88b6809f0004332821116962ca4103844506b21c7a026c439010e12b2024c77b018e26d2022c001069600c4410877d005300a4018c031000e0034022832e8063011c018404585e60392018c031000e09a401fc00d00ba2072018c007039a00c4134803d801a2512018c0010056001c008804f0a061a12015c00100560d2c4058007039a003401e8047006100ae0158001001a0d2c3fc80488057001c00681cd005600f62f587848057000465a800d000e014c2818060800f0044526802b001a00040288007007a138401f832f05e629ec2de85d7179e01143ab804d0f4a1de43bd404d88720d7a022c03d09c2001c000803f179e29ec2eb85c50cb203345858d1715be18bc4dc80430a4e369c0c88b38807f1db401ec007045601440158001001a101c0668bcf16162e1c01f839f007a0cbc12982f308722e7c0228609009a02142258888809b3d3c077830507e10116327864b0452021a01ec051080e03340038bcf007a27ec3bc862f082e011201ec00100a2101c0668007099a137c01e85bf009900f626f84cd000200fc1cf8051080e03340038b87161600f2026cb8716160d6c5cf882e807f014420380cd000e2e1c5858bcf001a0d041bd803f15da26e44fb8b1b075e225c0fa804d088e2c1a026c051080e03340038b0b179e003426184cd009a2bb44fb81f51099013642c89d51d2a19fa003c05500560134000834b000e079c3b68064800f01641cf805509c200040158011001a033453d85bd0b9617142eb87851a2e001c179843907c21f8c38d864b07161c44738405980a20154270804d005600340cb879b00b21f7202ac02b001a013402a874700c10196091878480c3275433f8197014d01563f5804d001a00ac331805100222dba026c061054e1384000805100561db402a804d14f60e7c2e285d7179e1d9c3cf881b0ef20334021869c80c300ac02882a70eda1e14270800100aa29ec31f87d680ab138402a879e80b303344dc404580022e1c585804516ae16fc5ba403d807a311c3188633085a0b043344055819a11841bd880c80a300ac00680510e6a0cbc3b6802b001a014402e832303a61d1c33f8373051e0c3a028c02b03a60a9c026c02b001a1db40444045800222dc34d8b1305aa20ea021c9d3000e22dc38d8774805700041a5802b0c2900f60668b22805700040088a4514990046008800d007a01b40158045000216ec021402b805600f41e9402b805600f402a805108a21d9c03980111036000435d806d001a260c1a68a2517962efc2de85d70e3a01342548809069e178c45783df00c210d420583751aa62ff440640518022202c015822b002201cc422803d00da00340af403d809600ac0008011007a126435d876f091620fc24b8837007e0f9c6b8803f0002278c4f78dcf0c0a08441bf886906f22174291808c807b000402a802b0022014451f8001185600f2028c00100aa28fc015801100aa000435d8051001a002402c8345033e260c5e582b318c22efc1a68365069e16f415b820d05890166015801100aa000435d846701861dbc02c882117960acc6308357170e0d644174059801a16ea028c001007b202c3b388dc805300041a58614802300a40088d9b1036003400881d30bd500a60068011008e366c02c401180aa01cc01e802900a200ac006806500d60bcc0088439127a130c27684f9010a192c0df89350b7234a2035c00106aa20c2032c06b1b9100f600681cd00ca0222014c073001a00f43d8879f05e600a43e5803d0f3e000403987b1001a0bcc01482270ec201dc1aa87a080ef00342358ead05e63bb414b816d05b900a63d2802b045611440008355180222b404d87a103c617dc1178028807b000402a8a3f00a200f4061846b06ea34ca01ec07b091600ac000807306c22e1c5858b9f00fe01dc1aa80ef134e00f4411407780ee214203fc07710ad01ee028802b00aa01cc1b0807b098624d4480800d01862e1c5858b9f00fe17cc03b882280ff01dc3a5407b8002119c0618b8716162e7c014807706aa208a03bc001001a16cc5d2803f134e039c11c4029801a0024102825f0051)) (q (ReplayFast.packedGroup 4 0xa00dc0bd0d82042200bc007000206ac41d4003808e001c00984c709ae00040058659002200742e28da70a7215243868713072a000c466861f0405000e36186e7000219646d380030b02003c00ac017021d000e00080070cb2004400685810402000c0f08ab48013000400280070016002410b88ad006e009c55e8d6716ca181400981f5098e135c45b4009801a006c00480dd1d4100261b08005008e0004003800b001a002441888090ed620ac17980130986281c1d588228013001407f804704560034004850700e9002600a801f0372072404782b1062e05b415a82250011007e1b48763065500660088a4c800b003400880050032007c3cf4019800a106c00680791cbd001620d80190002003400880070042007c00580048043106c00c841b01b200341b080790ee2008200cc00d00221ea400c8079102620a41918338800b03643eb8815000a38ca00cc011001a018c3f04013944a0002008c0130022006419740118022000434280110079004e009802b0002001c008834b001a00c43b7884700160104605883700ae017a018c01b002600340108031034a1f62018c197115100860068ea0802700ac0098b0b0ece2b4401040138002001c0158bcf02620d741ad8aad041e00c40638305002500c610780070d421a7c47c85d08057) (q (ReplayFast.packedGroup 3 0x3b943eb800b10360bac034848f1b76015c52c839f041600b412285e902262402002c00d00060014054881c801312e405b875080070044526813b000e00040018011000a21fc3c887b3108e20740d0802f0fd60d745f4807d018603141f486a1004a01ba002c0030046001a001c011149a0354000834b000600445268007001a050c40580dd0e59000e014801900062074006805a8007003400480030ebe00e43b34003800a000c5e58013000e135c26380010016196400886a50a721c6c3868713002e006c32b8303060a1a7c007837f006a00542c0400f8002001c0058011072223340b18581001e0432001c0050012) (ReplayFast.packedGroup 1 0x12c0088a4d0006000440580db001a1dc2000c003000a001c20d8d9b00023b944c0881a800f00340028003000e000404580090ece)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292802 : (runProg 6 (evenMask 217) (s2292802,get4 s2292802 0) p2292802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  intro h26 h27 h28 h30 h31 h33 h44 h50 h52 h58 h59 h60 h64 h66 h73 h94 h113 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292802 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4012,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z885 u26 26),(R u101 Z1937 101),Z2813⟩,⟨⟨(R u71 Z321 71),Z4139,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1099 u150 150),(R (R Z2217 u105 105) u123 123),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z547,(R u57 (R u27 Z1248 27) 57),Z2370,Z3608⟩,⟨(R u31 (R u7 Z725 7) 31),(R u50 Z1729 50),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4050,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z947,Z2022,Z2855⟩,⟨(R u7 Z343 7),(R u7 Z1135 7),(R Z2272 u124 124),Z3322⟩,⟨Z596,Z1431,Z2392,Z3670⟩,⟨Z771,Z1819,(R (R Z2697 u114 114) u124 124),Z3944⟩⟩,⟨⟨⟨Z163,Z4072,Z163,Z163⟩,Z1019,Z2059,Z2895⟩,⟨(R Z410 u137 137),Z1189,(R (R Z2325 u105 105) u125 125),Z3385⟩,⟨(R (R Z647 u69 69) u73 73),(R u31 Z1555 31),Z2432,Z3757⟩,⟨Z794,Z1866,Z2755,Z3968⟩⟩,⟨⟨⟨Z293,Z4116,Z293,Z293⟩,Z1056,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨(R (R Z490 u66 66) u73 73),Z1210,Z2348,Z3470⟩,⟨Z689,Z1606,Z2474,Z3900⟩,⟨(R u1 Z819 1),Z1905,Z2781,Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R Z4018 u26 26),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R (R Z913 u66 66) u114 114),(R u101 Z1941 101),Z2829⟩,⟨⟨(R u71 Z330 71),Z4145,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1105,(R (R Z2222 u105 105) u123 123),(R u31 Z3231 31)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u57 Z1254 57),Z2374,Z3632⟩,⟨(R u71 Z742 71),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2613,Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4056,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z969 u91 91),Z2029,Z2862⟩,⟨(R u71 Z367 71),(R u31 (R u7 Z1146 7) 31),Z2276,Z3327⟩,⟨Z600,(R (R Z1442 u91 91) u124 124),Z2406,Z3694⟩,⟨Z775,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u37 Z2710 37),Z3951⟩⟩,⟨⟨⟨Z186,Z4078,Z186,Z186⟩,Z1023,(R u57 Z2076 57),Z2908⟩,⟨Z447,Z1195,Z2333,Z3412⟩,⟨Z656,(R u31 (R u27 Z1559 27) 31),Z2439,Z3822⟩,⟨Z798,Z1870,Z2762,Z3972⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4122,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1067,(R (R Z2167 u105 105) u122 122),(R u57 Z3124 57)⟩,⟨Z497,Z1217,Z2354,Z3500⟩,⟨(R Z701 u94 94),(R (R Z1653 u94 94) u95 95),(R Z2484 u128 128),(R Z3904 u26 26)⟩,⟨(R u65 Z840 65),(R u37 Z1909 37),Z2794,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4024 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,Z921,(R u37 (R u7 Z1971 7) 37),Z2834⟩,⟨⟨Z334,Z4151,Z334,Z334⟩,Z1121,Z2254,(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128)⟩,⟨Z573,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2379,Z3644⟩,⟨Z759,(R Z1787 u33 33),Z2639,Z3935⟩⟩,⟨⟨⟨Z141,Z4061,Z141,Z141⟩,Z982,Z2035,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z386,(R u71 Z1171 71),(R u37 Z2285 37),Z3353⟩,⟨(R Z620 u5 5),(R (R Z1472 u30 30) u157 157),Z2414,Z3743⟩,⟨Z779,Z1845,(R u101 Z2729 101),Z3956⟩⟩,⟨⟨⟨Z261,Z4106,Z261,Z261⟩,Z1034,Z2117,(R u57 Z2924 57)⟩,⟨Z458,Z1199,Z2340,Z3424⟩,⟨(R (R Z675 u30 30) u142 142),(R u31 (R u27 Z1564 27) 31),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3854⟩,⟨Z802,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2767,Z3978⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4129,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1077,Z2181,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u27 Z505 27),Z1222,Z2359,Z3519⟩,⟨Z705,(R (R Z1657 u95 95) u128 128),(R u121 (R u113 Z2525 113) 121),Z3910⟩,⟨Z864,(R u37 Z1914 37),(R Z2802 u114 114),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4029 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z932 27),(R u101 (R u71 Z1997 71) 101),Z2841⟩,⟨⟨(R u7 Z339 7),Z4161,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1127 u94 94),Z2262,Z3318⟩,⟨Z591,(R u31 (R u27 Z1353 27) 31),Z2385,Z3663⟩,⟨Z765,(R Z1813 u97 97),Z2683,Z3939⟩⟩,⟨⟨⟨Z158,Z4068,Z158,Z158⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z2054,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z396 1),Z1183,(R Z2299 u173 173),Z3375⟩,⟨Z628,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2421,Z3752⟩,⟨Z787,Z1860,(R u101 Z2742 101),Z3961⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4112,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1049 u5 5),Z2135,(R u57 Z3106 57)⟩,⟨Z479,Z1203,Z2344,Z3443⟩,⟨Z679,(R u31 Z1569 31),Z2463,Z3896⟩,⟨Z808,(R u101 Z1895 101),(R u50 Z2771 50),Z3983⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4133,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1092,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z526,Z1226,Z2366,Z3545⟩,⟨(R u31 (R u7 Z719 7) 31),(R u50 Z1724 50),(R u50 Z2560 50),Z3919⟩,⟨Z876,(R u101 Z1933 101),Z2807,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4013,(R u1 Z15 1),(R u1 Z15 1)⟩,Z892,(R u101 Z1938 101),Z2815⟩,⟨⟨(R u71 Z322 71),Z4140,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1100 u30 30) u150 150),(R Z2218 u105 105),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z548,(R u57 (R u27 Z1250 27) 57),Z2371,Z3610⟩,⟨(R u71 Z733 71),(R u50 Z1732 50),(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4053,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,Z2025,Z2856⟩,⟨(R u7 Z344 7),(R u31 (R u7 Z1137 7) 31),(R Z2273 u124 124),Z3323⟩,⟨Z597,Z1432,Z2394,Z3689⟩,⟨Z772,Z1822,(R (R Z2699 u114 114) u124 124),Z3945⟩⟩,⟨⟨⟨Z164,Z4074,Z164,Z164⟩,Z1020,(R u57 Z2067 57),Z2904⟩,⟨Z440,Z1191,Z2329,Z3386⟩,⟨(R (R Z651 u69 69) u73 73),(R u31 Z1556 31),Z2434,Z3816⟩,⟨Z795,Z1867,Z2757,Z3969⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4117,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1058,(R (R Z2164 u105 105) u122 122),(R u57 Z3117 57)⟩,⟨Z493,Z1212,Z2349,Z3491⟩,⟨Z691,(R u31 Z1614 31),Z2479,Z3901⟩,⟨(R u1 Z823 1),(R u37 Z1906 37),Z2783,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4019 u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,Z917,Z1957,Z2830⟩,⟨⟨(R u71 Z331 71),Z4146,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1106,Z2250,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1328,Z2375,Z3633⟩,⟨(R u71 Z746 71),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4057,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z970,Z2031,Z2863⟩,⟨(R u71 Z368 71),(R u7 Z1148 7),(R u37 Z2278 37),Z3328⟩,⟨Z602,(R (R Z1444 u91 91) u124 124),Z2408,Z3696⟩,⟨Z776,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u37 Z2714 37),Z3952⟩⟩,⟨⟨⟨Z187,Z4103,Z187,Z187⟩,Z1027,(R u57 Z2080 57),(R Z2909 u128 128)⟩,⟨Z451,Z1196,Z2335,Z3415⟩,⟨Z663,(R u31 (R u27 Z1560 27) 31),Z2450,Z3823⟩,⟨Z799,(R u37 Z1875 37),(R u50 Z2764 50),Z3973⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4124,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1072 u69 69),(R (R Z2168 u105 105) u122 122),Z3158⟩,⟨(R u27 Z499 27),Z1219,Z2355,Z3501⟩,⟨(R Z702 u94 94),(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2485 u128 128),Z3907⟩,⟨(R u65 Z843 65),(R u37 Z1910 37),Z2795,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4025 u26 26),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u27 Z922 27),(R u37 (R u7 Z1973 7) 37),Z2836⟩,⟨⟨(R u7 Z335 7),Z4152,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1123 u94 94),Z2256,(R (R (R Z3262 u95 95) u123 123) u128 128)⟩,⟨Z583,(R (R Z1338 u89 89) u122 122),Z2380,Z3645⟩,⟨Z761,(R Z1788 u33 33),(R Z2645 u123 123),Z3936⟩⟩,⟨⟨⟨Z155,Z4063,Z155,Z155⟩,(R (R Z991 u28 28) u148 148),Z2048,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z389 1),(R u71 Z1174 71),(R u37 Z2287 37),Z3359⟩,⟨(R Z621 u5 5),(R (R (R Z1494 u89 89) u94 94) u95 95),Z2415,Z3745⟩,⟨Z780,Z1856,(R u113 (R u101 Z2732 101) 113),Z3958⟩⟩,⟨⟨⟨Z264,Z4107,Z264,Z264⟩,(R Z1044 u5 5),Z2122,(R u57 Z2925 57)⟩,⟨(R Z461 u26 26),Z1200,Z2341,Z3425⟩,⟨(R (R Z676 u30 30) u142 142),(R u31 (R u27 Z1565 27) 31),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3866⟩,⟨Z803,(R u101 Z1889 101),Z2768,Z3979⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4130,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1083,Z2185,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u27 Z509 27),Z1223,Z2361,Z3521⟩,⟨(R u7 Z710 7),(R (R Z1658 u94 94) u128 128),(R u121 (R u113 Z2529 113) 121),Z3915⟩,⟨Z865,(R u37 Z1915 37),(R Z2804 u114 114),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4030 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z935 27),(R u101 (R u71 Z1999 71) 101),Z2843⟩,⟨⟨(R u7 Z340 7),Z4163,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1128 u94 94),Z2264,Z3319⟩,⟨Z593,(R u27 Z1355 27),Z2386,Z3665⟩,⟨Z768,(R Z1814 u97 97),Z2692,Z3940⟩⟩,⟨⟨⟨Z159,Z4069,Z159,Z159⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z2055,Z2886⟩,⟨(R u1 Z401 1),Z1184,(R u101 Z2304 101),Z3380⟩,⟨Z629,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2424,Z3753⟩,⟨Z788,Z1861,(R u113 (R u101 Z2745 101) 113),(R Z3962 u26 26)⟩⟩,⟨⟨⟨Z287,Z4113,Z287,Z287⟩,Z1050,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3110 57)⟩,⟨Z482,Z1205,Z2345,Z3446⟩,⟨Z682,(R u31 (R u27 Z1571 27) 31),Z2465,Z3897⟩,⟨Z809,(R u101 Z1896 101),(R u50 Z2772 50),Z3984⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4135,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1095,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨(R (R Z540 u73 73) u91 91),Z1227,Z2367,Z3546⟩,⟨(R u7 Z720 7),(R u50 Z1726 50),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3920⟩,⟨(R u50 Z877 50),(R u101 Z1934 101),Z2808,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4015,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z895,(R u101 Z1939 101),Z2817⟩,⟨⟨(R u71 Z327 71),Z4142,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1101 u30 30) u150 150),(R (R Z2219 u105 105) u123 123),Z3211⟩,⟨Z551,(R u57 (R u27 Z1251 27) 57),Z2372,Z3612⟩,⟨(R u71 Z736 71),(R Z1734 u33 33),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4054,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z956,Z2026,Z2858⟩,⟨(R Z360 u136 136),(R u7 Z1139 7),(R Z2274 u124 124),Z3324⟩,⟨Z598,Z1434,Z2401,Z3690⟩,⟨Z773,Z1825,Z2700,Z3948⟩⟩,⟨⟨⟨Z184,Z4075,Z184,Z184⟩,Z1021,(R u57 Z2070 57),(R Z2906 u128 128)⟩,⟨Z441,Z1193,Z2330,Z3388⟩,⟨Z652,(R u31 Z1557 31),Z2435,Z3820⟩,⟨Z796,Z1868,(R u50 Z2758 50),Z3970⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4118,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1060,(R Z2165 u105 105),(R u57 Z3118 57)⟩,⟨Z494,Z1213,Z2351,Z3495⟩,⟨Z696,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2482 u128 128),Z3902⟩,⟨(R u1 Z828 1),(R u37 Z1907 37),Z2788,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4022 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,Z918,Z1958,Z2832⟩,⟨⟨(R u71 Z332 71),Z4148,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1108,Z2251,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1335 u89 89) u94 94),Z2376,Z3635⟩,⟨(R u71 Z749 71),Z1765,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4058,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z971,Z2033,Z2869⟩,⟨(R u71 Z369 71),(R u31 (R u7 Z1149 7) 31),(R u37 Z2281 37),Z3351⟩,⟨Z605,(R (R Z1445 u91 91) u124 124),Z2409,Z3701⟩,⟨Z777,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u37 Z2716 37),Z3953⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4104,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1028,(R u57 Z2083 57),(R Z2910 u128 128)⟩,⟨Z453,Z1197,Z2336,Z3417⟩,⟨Z665,(R u31 Z1562 31),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3824⟩,⟨Z800,(R u37 Z1876 37),(R u50 Z2765 50),Z3975⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4125,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1075 u69 69),(R Z2169 u122 122),Z3166⟩,⟨Z500,Z1220,Z2356,Z3505⟩,⟨(R Z703 u94 94),(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z2486 u128 128),Z3908⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1911 37),Z2799,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4026 u26 26),(R u1 Z41 1),(R u1 Z41 1)⟩,Z924,(R u37 (R u7 Z1974 7) 37),Z2837⟩,⟨⟨(R u7 Z336 7),Z4158,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1124 u94 94),Z2258,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z587,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2382,Z3651⟩,⟨Z762,(R Z1791 u33 33),Z2679,Z3937⟩⟩,⟨⟨⟨Z156,Z4064,Z156,Z156⟩,(R (R (R Z992 u28 28) u52 52) u148 148),Z2051,(R (R Z2883 u64 64) u184 184)⟩,⟨(R u1 Z392 1),(R Z1177 u95 95),(R u37 Z2290 37),Z3372⟩,⟨(R Z623 u5 5),(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),Z2418,Z3746⟩,⟨Z782,Z1857,(R u101 Z2736 101),Z3959⟩⟩,⟨⟨⟨Z267,Z4109,Z267,Z267⟩,(R Z1046 u5 5),Z2124,(R u57 Z2928 57)⟩,⟨(R Z465 u26 26),Z1201,Z2342,Z3427⟩,⟨(R (R Z677 u30 30) u142 142),(R u31 (R u27 Z1566 27) 31),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3868⟩,⟨Z804,(R u101 Z1891 101),Z2769,Z3980⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4131,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1088,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u27 Z512 27),Z1224,Z2362,Z3524⟩,⟨(R u31 (R u7 Z713 7) 31),Z1712,(R u121 (R u113 Z2532 113) 121),Z3916⟩,⟨(R u50 Z868 50),(R Z1931 u166 166),(R Z2805 u114 114),Z4005⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),(R Z4032 u26 26),(R Z61 u130 130),(R Z61 u130 130)⟩,Z940,(R u101 (R u71 Z2000 71) 101),Z2847⟩,⟨⟨(R u7 Z341 7),Z4164,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1129,Z2267,Z3320⟩,⟨Z594,(R u31 (R u27 Z1358 27) 31),Z2388,Z3666⟩,⟨Z769,(R Z1817 u97 97),(R (R Z2694 u114 114) u124 124),Z3941⟩⟩,⟨⟨⟨Z160,Z4070,Z160,Z160⟩,Z1017,Z2056,Z2888⟩,⟨(R u1 Z402 1),Z1186,(R u101 Z2311 101),Z3382⟩,⟨Z635,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2427,Z3754⟩,⟨Z790,Z1862,Z2753,Z3964⟩⟩,⟨⟨⟨Z288,Z4114,Z288,Z288⟩,Z1051,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨Z485,Z1206,Z2346,Z3449⟩,⟨Z683,(R u31 (R u27 Z1572 27) 31),Z2468,Z3898⟩,⟨Z811,(R u101 Z1901 101),Z2773,Z3987⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4136,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1097 u30 30) u150 150),Z2203,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨(R (R Z545 u73 73) u91 91),Z1228,Z2368,Z3550⟩,⟨(R u31 (R u7 Z722 7) 31),Z1727,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3921⟩,⟨(R u50 Z880 50),(R u101 Z1935 101),Z2810,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,Z901,(R u101 Z1940 101),Z2819⟩,⟨⟨(R u71 Z328 71),Z4143,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1102 u30 30) u150 150),(R (R Z2220 u105 105) u123 123),(R u31 Z3226 31)⟩,⟨Z557,(R u57 Z1253 57),Z2373,Z3613⟩,⟨(R u71 Z740 71),Z1749,Z2594,Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4055,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z968 u91 91),Z2028,Z2859⟩,⟨(R u71 Z362 71),(R u31 (R u7 Z1143 7) 31),(R Z2275 u124 124),Z3325⟩,⟨Z599,Z1437,Z2404,Z3691⟩,⟨Z774,Z1831,(R u37 Z2703 37),Z3950⟩⟩,⟨⟨⟨Z185,Z4077,Z185,Z185⟩,Z1022,(R u57 Z2074 57),(R Z2907 u128 128)⟩,⟨Z444,Z1194,Z2332,Z3390⟩,⟨Z653,(R u31 (R u27 Z1558 27) 31),Z2437,Z3821⟩,⟨Z797,Z1869,(R u50 Z2760 50),Z3971⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4119,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1064,(R (R Z2166 u105 105) u122 122),(R u57 Z3123 57)⟩,⟨(R u27 Z496 27),Z1215,Z2353,Z3496⟩,⟨(R Z699 u94 94),Z1649,Z2483,(R Z3903 u26 26)⟩,⟨(R (R Z833 u49 49) u145 145),(R u37 Z1908 37),Z2793,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4023 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u27 Z919 27),(R u37 (R u7 Z1962 7) 37),Z2833⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4149,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1115,Z2253,(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1336 u89 89) u94 94) u122 122),Z2377,Z3639⟩,⟨Z758,Z1773,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4060,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z973,Z2034,Z2875⟩,⟨(R u71 Z370 71),(R u71 Z1165 71),(R u37 Z2284 37),Z3352⟩,⟨Z609,Z1447,Z2411,Z3703⟩,⟨Z778,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R Z2722 u49 49) u181 181),Z3955⟩⟩,⟨⟨⟨Z247,Z4105,Z247,Z247⟩,Z1032,(R Z2086 u33 33),(R Z2911 u128 128)⟩,⟨Z455,Z1198,Z2339,Z3420⟩,⟨(R (R Z673 u30 30) u142 142),(R u31 Z1563 31),(R (R Z2457 u44 44) u176 176),Z3825⟩,⟨Z801,(R u37 Z1885 37),(R u50 Z2766 50),Z3976⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4128,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1076,Z2170,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z503 27),Z1221,Z2358,Z3506⟩,⟨(R Z704 u94 94),(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2487 u128 128),Z3909⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1913 37),(R Z2801 u114 114),(R Z3999 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4027 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z926 27),(R u101 (R u71 Z1988 71) 101),Z2839⟩,⟨⟨(R u7 Z338 7),Z4160,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1126 u94 94),Z2260,Z3317⟩,⟨Z588,(R u31 (R u27 Z1352 27) 31),Z2383,Z3661⟩,⟨Z764,Z1799,Z2680,Z3938⟩⟩,⟨⟨⟨Z157,Z4067,Z157,Z157⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z2053,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z395 1),Z1182,(R u37 Z2294 37),Z3373⟩,⟨(R Z625 u5 5),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),Z2420,Z3749⟩,⟨Z785,Z1858,(R u113 (R u101 Z2738 101) 113),Z3960⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4110,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1047 u5 5),Z2126,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185)⟩,⟨Z478,Z1202,Z2343,Z3430⟩,⟨(R (R Z678 u30 30) u142 142),(R u31 Z1568 31),Z2462,Z3895⟩,⟨Z805,(R u101 Z1892 101),(R u50 Z2770 50),(R Z3981 u26 26)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4132,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1089,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z515,Z1225,Z2365,Z3525⟩,⟨(R u7 Z714 7),Z1723,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3918⟩,⟨(R u50 Z871 50),(R u101 Z1932 101),Z2806,Z4006⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4033 u26 26),Z88,Z88⟩,Z944,Z2011,Z2850⟩,⟨⟨(R u7 Z342 7),Z4167,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1132 7),(R Z2270 u124 124),Z3321⟩,⟨Z595,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2389,Z3668⟩,⟨Z770,Z1818,(R (R Z2695 u114 114) u124 124),(R Z3942 u26 26)⟩⟩,⟨⟨⟨Z161,Z4071,Z161,Z161⟩,Z1018,Z2057,Z2889⟩,⟨(R u1 Z405 1),Z1187,(R u101 Z2317 101),Z3384⟩,⟨(R (R Z646 u69 69) u73 73),(R u31 (R u27 Z1554 27) 31),Z2430,Z3756⟩,⟨Z791,Z1865,(R u50 Z2754 50),Z3965⟩⟩,⟨⟨⟨Z289,Z4115,Z289,Z289⟩,Z1054,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R (R Z488 u66 66) u73 73),Z1209,Z2347,Z3469⟩,⟨Z685,(R u31 Z1577 31),Z2470,Z3899⟩,⟨(R u1 Z814 1),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2777,Z3989⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4138,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1098 u30 30) u150 150),Z2214,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨Z546,Z1231,Z2369,Z3551⟩,⟨(R u7 Z723 7),(R u50 Z1728 50),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3922⟩,⟨(R u50 Z883 50),(R u101 Z1936 101),Z2811,Z4010⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292802 ok2292802)
