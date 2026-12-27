import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2470182 : Store4 := (node (node (node (node (node (lf 155653) (lf 56628003282983) (lf 52232641470487) (lf 3342673)) (node (lf 1302673) (lf 7449600047) (lf 436899747296051232) (lf 11274936360)) (node (lf 7895918115861830975622) (lf 104466222497946) (lf 128108541542600) (lf 1032271)) (node (lf 53330676293663) (lf 1646665) (lf 8389492828) (lf 53330676293663))) (node (node (lf 4630585349) (lf 127005875364007) (lf 5973401673) (lf 3219847)) (node (lf 10805715081) (lf 35737416605713) (lf 468429893160960036) (lf 125355869110316)) (node (lf 119307280507017) (lf 12953575599) (lf 8389501005) (lf 119307280507017)) (node (lf 123705863954589) (lf 7969930299079227113608) (lf 3326211) (lf 123705863954589))) (node (node (lf 1122313) (lf 128104447402149) (lf 1008925627905540248) (lf 85772107743256)) (node (lf 1946329107) (lf 864788446912512144) (lf 4353900032388126785574) (lf 12885549120)) (node (lf 1286173) (lf 7121298999747529801888) (lf 8523735087) (lf 1286173)) (node (lf 8265006124671624741008) (lf 15906480325) (lf 3211543) (lf 8265006124671624741008))) (node (node (lf 92919001391241) (lf 216197523944275980) (lf 69825498701911) (lf 105563585773596)) (node (lf 30238650343447) (lf 531454995955236886) (lf 7047274537) (lf 13893173320)) (node (lf 3468267126628559306774) (lf 13490495621) (lf 811059) (lf 3468267126628559306774)) (node (lf 6778331173) (lf 6510223437) (lf 3309887) (lf 6778331173)))) (node (node (node (lf 1204357) (lf 10846928735012546469922) (lf 4353854988144777773078) (lf 3195229)) (node (lf 1433759) (lf 11745452199) (lf 1153045214564843680) (lf 125355600674856)) (node (lf 13745439023113) (lf 106115557073053) (lf 7315742819) (lf 14362312790)) (node (lf 35736342732817) (lf 3837319128084159971396) (lf 69826907979838) (lf 35736342732817))) (node (node (lf 10000343173) (lf 1384489) (lf 53332287234073) (lf 11543830572)) (node (lf 14027071633) (lf 4362477609) (lf 129757943210180) (lf 105565330604086)) (node (lf 119309428072601) (lf 12819292335) (lf 68726792429613) (lf 119309428072601)) (node (lf 88521223381137) (lf 1486246157188972620) (lf 3227913) (lf 88521223381137))) (node (node (lf 22541666230281) (lf 8560081976655523119240) (lf 53332555816989) (lf 105563317338136)) (node (lf 10182728842672787832836) (lf 3691405347) (lf 130857454854342) (lf 125357211287616)) (node (lf 846764701413228684) (lf 9445602264933327044768) (lf 7449976913) (lf 846764701413228684)) (node (lf 11208532131) (lf 1695823) (lf 3244321) (lf 11208532131))) (node (node (lf 6198790635083801870468) (lf 130304812884133) (lf 69825364418591) (lf 13892812828)) (node (lf 47832447049751) (lf 104465954168982) (lf 860261) (lf 126457259802696)) (node (lf 10671579287) (lf 125907840311429) (lf 974951) (lf 10671579287)) (node (lf 88255274378863047984037892) (lf 6510223377) (lf 3342661) (lf 88255274378863047984037892)))) (node (node (node (lf 1335431) (lf 100616656707747) (lf 999917878962077846) (lf 3277151)) (node (lf 1187857) (lf 1450033) (lf 6778806307) (lf 100067101294636)) (node (lf 396330512580509704) (lf 69823350956087) (lf 7315742821) (lf 15033401440)) (node (lf 53328528744465) (lf 3837319128084159971336) (lf 3162371) (lf 53328528744465))) (node (node (lf 11074183301) (lf 26940786663433) (lf 14564384969) (lf 13422878792)) (node (lf 5570207763) (lf 97318524526761) (lf 1062977070777794724) (lf 13893025846)) (node (lf 7969822186296669536392) (lf 4362584112) (lf 15906668748) (lf 7969822186296669536392)) (node (lf 123705863938193) (lf 1679437) (lf 3244303) (lf 123705863938193))) (node (node (lf 9740061028098951421956) (lf 1342130966160039970) (lf 68725987057693) (lf 117657945423896)) (node (lf 86321931657349) (lf 409620) (lf 130857387475110) (lf 13423370312)) (node (lf 2214846487) (lf 1613893) (lf 7315529777) (lf 2214846487)) (node (lf 1351717) (lf 909391) (lf 3211559) (lf 1351717))) (node (node (lf 86321394720901) (lf 8707709974640019669132) (lf 122609909481630) (lf 126454307012636)) (node (lf 87421443301523) (lf 106115288719529) (lf 860233) (lf 14362992726)) (node (lf 14966579351) (lf 56630687899719) (lf 8523800663) (lf 14966579351)) (node (lf 95119098552453) (lf 5839151123) (lf 3162443) (lf 95119098552453)))) (node (node (node (lf 873787397950718084) (lf 127005875314855) (lf 1777753) (lf 3195245)) (node (lf 3288604689) (lf 4362477615) (lf 1876069) (lf 11543371820)) (node (lf 101715094462613) (lf 69823216672799) (lf 68726792478765) (lf 15301853284)) (node (lf 87046200935750735069642768) (lf 128107132035269) (lf 3252619) (lf 87046200935750735069642768))) (node (node (lf 1122439) (lf 468396903785332744) (lf 15101272265) (lf 15033491552)) (node (lf 10403111059) (lf 97318390276241) (lf 61029808365607) (lf 12214829110)) (node (lf 10671595675) (lf 106115691421873) (lf 7449960551) (lf 10671595675)) (node (lf 123708011454617) (lf 6241755205) (lf 3178773) (lf 123708011454617))) (node (node (lf 92918464454789) (lf 11745452195) (lf 1826911) (lf 10201579544)) (node (lf 702645114753925252) (lf 34638307680279) (lf 57731273498697) (lf 15033983072)) (node (lf 6375596059) (lf 1459221259681832964) (lf 59380607877168) (lf 6375596059)) (node (lf 6778298403) (lf 1958095) (lf 3195179) (lf 6778298403))) (node (node (lf 918820095555379332) (lf 4228259887) (lf 53332689952801) (lf 100066832859176)) (node (lf 118208171548823) (lf 101717040758936) (lf 128108608659657) (lf 15435874383)) (node (lf 35736342749213) (lf 127008023060679) (lf 7986667575) (lf 35736342749213)) (node (lf 1368103) (lf 14497120404) (lf 3293515) (lf 1368103))))) (node (node (node (node (lf 286739) (lf 56628540153895) (lf 47834326425623) (lf 3227987)) (node (lf 1433745) (lf 11879702695) (lf 123709622460577) (lf 13892911144)) (node (lf 7896026205551422750854) (lf 12953559213) (lf 128108541313192) (lf 1695870)) (node (lf 18143888220177) (lf 40136939708425) (lf 69826438225983) (lf 18143888220177))) (node (node (lf 2483200005) (lf 6715398561535624495238) (lf 48934106505241) (lf 10201653272)) (node (lf 11879456905) (lf 4362477613) (lf 486445941139210276) (lf 126455380754476)) (node (lf 101715631349909) (lf 12953575583) (lf 8389500973) (lf 101715631349909)) (node (lf 106113677910169) (lf 8560262138234951729288) (lf 3350935) (lf 106113677910169))) (node (node (lf 22541666164741) (lf 97318121824393) (lf 6376104027) (lf 92369177608216)) (node (lf 1946361877) (lf 450611) (lf 4353927054535982366758) (lf 13893107776)) (node (lf 88521223397525) (lf 9445602264933595545776) (lf 69826438324327) (lf 88521223397525)) (node (lf 1335331) (lf 13758931085) (lf 3227927) (lf 1335331))) (node (node (lf 110511187435657) (lf 486415151055273996) (lf 53332690001951) (lf 13087506460)) (node (lf 47830836387863) (lf 105015642742935) (lf 7047274569) (lf 117661166649416)) (node (lf 10805829787) (lf 125907571875973) (lf 679987) (lf 10805829787)) (node (lf 3020201989) (lf 6510223433) (lf 3350935) (lf 3020201989)))) (node (node (node (lf 1335429) (lf 10847144907794660253730) (lf 4353827965996922093590) (lf 3244381)) (node (lf 1695903) (lf 12819226791) (lf 1153045214162190496) (lf 126455112319016)) (node (lf 48929945346069) (lf 1564735) (lf 7315742763) (lf 14362329174)) (node (lf 53328528777233) (lf 3246987285079943315464) (lf 69826371108926) (lf 53328528777233))) (node (node (lf 11074084997) (lf 26940786663461) (lf 6510288921) (lf 12214919222)) (node (lf 7674638256168252833928) (lf 3288670225) (lf 129757943210148) (lf 13087719478)) (node (lf 6789122479188201341064) (lf 12819292319) (lf 68726792233005) (lf 6789122479188201341064)) (node (lf 106113677893785) (lf 1695949) (lf 3326217) (lf 106113677893785))) (node (node (lf 40133852274697) (lf 8560118005452542083208) (lf 68725718605853) (lf 13087473688)) (node (lf 86321931657363) (lf 3691405331) (lf 130857454854310) (lf 126456722931776)) (node (lf 846763051944411276) (lf 9445602263833815416992) (lf 7449976881) (lf 846763051944411276)) (node (lf 11476967587) (lf 663631) (lf 3178789) (lf 11476967587))) (node (node (lf 7379382255801213173892) (lf 6936768500368374268044) (lf 105784551419033653416149022) (lf 117658213859356)) (node (lf 10256632915856673923090) (lf 101167352037526) (lf 7047258153) (lf 13422788680)) (node (lf 12819095707) (lf 15369543813) (lf 974935) (lf 12819095707)) (node (lf 95119098552483) (lf 101553310987325458780586000) (lf 3211591) (lf 95119098552483)))) (node (node (node (lf 1335443) (lf 127004935774371) (lf 122060287959190) (lf 3318163)) (node (lf 2214731785) (lf 3288719405) (lf 7181492323) (lf 105564659515436)) (node (lf 396334361072549896) (lf 69823350956079) (lf 8389501035) (lf 15033417824)) (node (lf 53330676293657) (lf 3837319128084159954952) (lf 3187075) (lf 53330676293657))) (node (node (lf 13221666949) (lf 26940786647049) (lf 14564384921) (lf 1105999)) (node (lf 3422740499) (lf 106114751783085) (lf 1892455) (lf 117659958689846)) (node (lf 7969822190145161576584) (lf 4362584096) (lf 15906668716) (lf 7969822190145161576584)) (node (lf 123708011454621) (lf 5436448837) (lf 3260687) (lf 123708011454621))) (node (node (lf 9740205143287027277828) (lf 96218878664867) (lf 68725718491165) (lf 123155503644696)) (node (lf 10537345173) (lf 3355738132) (lf 1908841) (lf 1597519)) (node (lf 4228128799) (lf 55530505183301) (lf 60480388137040) (lf 4228128799)) (node (lf 2751766563) (lf 1712335) (lf 3227943) (lf 2751766563))) (node (node (lf 95118293082253) (lf 8707709976289488437388) (lf 1843297) (lf 10469998620)) (node (lf 100615582834835) (lf 106115288719513) (lf 860201) (lf 15033172047)) (node (lf 14966841503) (lf 1468220762757857351) (lf 8523800631) (lf 14966841503)) (node (lf 125905692598437) (lf 1522266157846519826) (lf 3195211) (lf 125905692598437)))) (node (node (node (lf 1089541) (lf 100617059360931) (lf 53332287348809) (lf 3285391)) (node (lf 5436088337) (lf 35737416605737) (lf 59930162520101) (lf 13892943916)) (node (lf 88520954929289) (lf 11732417495893667069982) (lf 8389501029) (lf 15436054630)) (node (lf 87046201075363972919820304) (lf 128107668906181) (lf 3260675) (lf 87046201075363972919820304))) (node (node (lf 1237127) (lf 468400752277372936) (lf 15101272217) (lf 15301927012)) (node (lf 84672462880915) (lf 106114751766673) (lf 61029808136231) (lf 12214845494)) (node (lf 10537361555) (lf 141300197744825) (lf 8523735147) (lf 10537361555)) (node (lf 123708011454609) (lf 7315497029) (lf 3195157) (lf 123708011454609))) (node (node (lf 110510650499205) (lf 95669055742114) (lf 53332690034775) (lf 92369446043676)) (node (lf 1237015) (lf 34638307581975) (lf 57731273498665) (lf 15302418532)) (node (lf 4228112407) (lf 1459221259950268420) (lf 974947) (lf 4228112407)) (node (lf 3020234789) (lf 1712209) (lf 3178801) (lf 3020234789))) (node (node (lf 918828892453707908) (lf 7449485359) (lf 436900847076180048) (lf 105564391079976)) (node (lf 118209782161559) (lf 105565532782744) (lf 128108608659625) (lf 15436734566)) (node (lf 53328528793629) (lf 7896134315035445444742) (lf 8389492828) (lf 53328528793629)) (node (lf 30239321546787) (lf 1605780) (lf 3342667) (lf 30239321546787))))) (node (node (node (node (lf 141839281831940) (lf 56628540137507) (lf 52232641372183) (lf 3277139)) (node (lf 1695889) (lf 12819243183) (lf 1153045214564909264) (lf 117659019165736)) (node (lf 1253401) (lf 12953559197) (lf 128108407095464) (lf 123159664394326)) (node (lf 35736342732825) (lf 44535120453641) (lf 69826908110942) (lf 35736342732825))) (node (node (lf 4630683653) (lf 8486285992611741450374) (lf 5973401625) (lf 10470088732)) (node (lf 14026940553) (lf 3288702993) (lf 130307766132933) (lf 11543740460)) (node (lf 119307280490633) (lf 106115691372719) (lf 7315497005) (lf 119307280490633)) (node (lf 123705863954585) (lf 8560262142083443769480) (lf 3178761) (lf 123705863954585))) (node (node (lf 40133852209157) (lf 6789194545579406164104) (lf 6241869907) (lf 94568200896536)) (node (lf 1677893637) (lf 417827) (lf 4353927053985891008550) (lf 117660629778496)) (node (lf 88521223397517) (lf 9445602264933595545760) (lf 69826438291503) (lf 88521223397517)) (node (lf 2617548835) (lf 15906480269) (lf 3277079) (lf 2617548835))) (node (node (lf 110512261177481) (lf 97318390292621) (lf 69825498701855) (lf 109961632350236)) (node (lf 47832447000599) (lf 855785096552431766) (lf 7047274537) (lf 123158724870216)) (node (lf 10805829783) (lf 15369609413) (lf 64877763379250) (lf 10805829783)) (node (lf 6778363941) (lf 53331750363153) (lf 3178821) (lf 6778363941)))) (node (node (node (lf 1597573) (lf 10847144912193109418018) (lf 4353854988144777674774) (lf 3277149)) (node (lf 1695919) (lf 16040452263) (lf 6913040483) (lf 11275305000)) (node (lf 18143619751945) (lf 35738356211759) (lf 7449960547) (lf 125359358771296)) (node (lf 53330676293661) (lf 3837283095438648967176) (lf 2105568) (lf 53330676293661))) (node (node (lf 13221568645) (lf 22542605918217) (lf 5973286937) (lf 12886007872)) (node (lf 1204243) (lf 4362477585) (lf 127558718357668) (lf 109963377180726)) (node (lf 7969714099905612644488) (lf 1581121) (lf 110016824868412175078228012) (lf 7969714099905612644488)) (node (lf 123705863938201) (lf 1679555) (lf 3162383) (lf 123705863938201))) (node (node (lf 40134926016521) (lf 8560118009301034123400) (lf 68725987057741) (lf 109961363914776)) (node (lf 10268876947) (lf 3355738132) (lf 1071984270166769830) (lf 12885917760)) (node (lf 846764701413179532) (lf 1614019) (lf 7449747505) (lf 846764701413179532)) (node (lf 11476983971) (lf 647239) (lf 3227941) (lf 11476983971))) (node (node (lf 7379454313395251101828) (lf 8707709976289488486564) (lf 105785658228184424664121374) (lf 123155772080156)) (node (lf 10256777031044749778962) (lf 855785096552431766) (lf 7047258185) (lf 13422805064)) (node (lf 14966579355) (lf 8412634141899923931268) (lf 974903) (lf 14966579355)) (node (lf 125905424130211) (lf 123709085556937) (lf 3227975) (lf 125905424130211)))) (node (node (node (lf 1597587) (lf 100617059377319) (lf 118761685827734) (lf 3342687)) (node (lf 3288473609) (lf 35737416622121) (lf 6913024035) (lf 13087637548)) (node (lf 396334361072533512) (lf 69823350956063) (lf 7315742765) (lf 126459138850916)) (node (lf 53330676293649) (lf 119310502125765) (lf 3195139) (lf 53330676293649))) (node (node (lf 13221798021) (lf 216195324652584968) (lf 123709622509721) (lf 1695879)) (node (lf 10134659219) (lf 106114751783081) (lf 61029942616135) (lf 123157516910646)) (node (lf 7969822190145161560200) (lf 35738289045536) (lf 15906472108) (lf 7969822190145161560200)) (node (lf 106113677861009) (lf 6241787981) (lf 3293455) (lf 106113677861009))) (node (node (lf 9740205152083120300036) (lf 11745468587) (lf 12839366271999406604316) (lf 125354526933016)) (node (lf 10268876933) (lf 294932) (lf 7047274597) (lf 1695939)) (node (lf 6375612447) (lf 55530236715013) (lf 60480388137008) (lf 6375612447)) (node (lf 55528088969251) (lf 1695943) (lf 3309863) (lf 55528088969251))) (node (node (lf 95118293049477) (lf 1433647) (lf 53332690051153) (lf 10470015004)) (node (lf 118207768879251) (lf 101717107875993) (lf 7047028777) (lf 15034081376)) (node (lf 1318945) (lf 1468229558850879559) (lf 7986798679) (lf 1318945)) (node (lf 125905424130181) (lf 1769668) (lf 3244363) (lf 125905424130181)))) (node (node (node (lf 1409359877) (lf 127005338427555) (lf 6510288983) (lf 3252619)) (node (lf 5436219409) (lf 26941055115281) (lf 486445941139456068) (lf 117659287601196)) (node (lf 101715631349911) (lf 11732696719070564040734) (lf 7315693645) (lf 15436071014)) (node (lf 88521357631641) (lf 128106595131529) (lf 3285391) (lf 88521357631641))) (node (node (lf 1368199) (lf 468400752277356552) (lf 14564270233) (lf 1106044)) (node (lf 1220629) (lf 106114751733905) (lf 4353927054535982596166) (lf 13087801408)) (node (lf 10671579283) (lf 141300197744817) (lf 8523735143) (lf 10671579283)) (node (lf 8264866511433774596240) (lf 7315628109) (lf 3227925) (lf 8264866511433774596240))) (node (node (lf 92919001325701) (lf 1417261) (lf 69825498701915) (lf 94568469331996)) (node (lf 30238247673875) (lf 531458844581576742) (lf 860263) (lf 1597564)) (node (lf 6375596055) (lf 13758963909) (lf 974899) (lf 6375596055)) (node (lf 24741763391493) (lf 53331750395977) (lf 3326257) (lf 24741763391493))) (node (node (lf 385041) (lf 4228243495) (lf 436900847076180000) (lf 13087604776)) (node (lf 118209782145171) (lf 1564827) (lf 128108608430249) (lf 1015887)) (node (lf 35736342749209) (lf 8486430125394151096454) (lf 1024108) (lf 35736342749209)) (node (lf 56627600613411) (lf 14497120404) (lf 3178833) (lf 56627600613411))))) (node (node (node (node (lf 1106053) (lf 56628540203047) (lf 4353854988144777773126) (lf 3178845)) (node (lf 1302663) (lf 16040468655) (lf 1013431976446263456) (lf 123156577386536)) (node (lf 18143619768341) (lf 12684992669) (lf 7449976939) (lf 125358687682646)) (node (lf 53328528777241) (lf 57729259986953) (lf 69826908110910) (lf 53328528777241))) (node (node (lf 4630814725) (lf 8486322024707362447494) (lf 6510288969) (lf 11275395112)) (node (lf 11879587985) (lf 35737416572945) (lf 128108474179749) (lf 11543756844)) (node (lf 119309428007061) (lf 106115691372703) (lf 68726792429645) (lf 119309428007061)) (node (lf 123708011454623) (lf 745549) (lf 3211529) (lf 123708011454623))) (node (node (lf 40134925950981) (lf 8560118009301034123428) (lf 68725987057755) (lf 100065759117336)) (node (lf 1946329093) (lf 417811) (lf 128108608413863) (lf 123158187999296)) (node (lf 846764701413228692) (lf 9445602264933595480224) (lf 16040706222) (lf 846764701413228692)) (node (lf 6644080675) (lf 1062963875027648652) (lf 3178785) (lf 6644080675))) (node (node (lf 110512261243017) (lf 130304007577765) (lf 69825364451415) (lf 10469629980)) (node (lf 47832446984211) (lf 104465954168998) (lf 57731273269289) (lf 125357748158536)) (node (lf 12819112095) (lf 13758931077) (lf 1040503) (lf 12819112095)) (node (lf 6778298373) (lf 5436416017) (lf 3227973) (lf 6778298373)))) (node (node (node (lf 1204359) (lf 96218610196643) (lf 122060287959238) (lf 3211615)) (node (lf 927837191354318982) (lf 16040583343) (lf 7181475939) (lf 11275321384)) (node (lf 396334361072549908) (lf 35738356211743) (lf 1941613) (lf 126458870415456)) (node (lf 35736342700049) (lf 3837319124235667931144) (lf 2105536) (lf 35736342700049))) (node (node (lf 13221601413) (lf 57727112241189) (lf 15101272279) (lf 1597575)) (node (lf 1543675923) (lf 91880723694654925561987088) (lf 129757741613220) (lf 12214460470)) (node (lf 7969822190145161576596) (lf 35738356162593) (lf 130307497500845) (lf 7969822190145161576596)) (node (lf 106113677893777) (lf 13826097346) (lf 3211535) (lf 106113677893777))) (node (node (lf 40134926082057) (lf 8560118009301034107016) (lf 53332555702301) (lf 13892780056)) (node (lf 10537312403) (lf 409636) (lf 127558852591782) (lf 12885934144)) (node (lf 1302559) (lf 1630403) (lf 7315726385) (lf 1302559)) (node (lf 93469629776035) (lf 778319) (lf 3326245) (lf 93469629776035))) (node (node (lf 1155085) (lf 8707709976289488486540) (lf 123160269275294) (lf 125354795368476)) (node (lf 10256777044239291965458) (lf 104465886920854) (lf 7047258153) (lf 14362001487)) (node (lf 12819095703) (lf 1630279) (lf 8523800679) (lf 12819095703)) (node (lf 125905692565667) (lf 6107619411) (lf 3342663) (lf 125905692565667)))) (node (node (node (lf 1597603) (lf 127005338443943) (lf 122060220711062) (lf 3309923)) (node (lf 5435957257) (lf 3288719401) (lf 13060772241828668530722) (lf 109962706092076)) (node (lf 84122774184073) (lf 69823216672815) (lf 68726792478821) (lf 15301836900)) (node (lf 87045020344130017658339344) (lf 128107668906183) (lf 3227907) (lf 87045020344130017658339344))) (node (node (lf 7231862348606289805445) (lf 468400752277372964) (lf 119311441666201) (lf 14362402902)) (node (lf 10403094675) (lf 106114751766697) (lf 61029808365639) (lf 125356540198966)) (node (lf 87421711769747) (lf 4362469408) (lf 1957999) (lf 87421711769747)) (node (lf 123705863905425) (lf 7315529805) (lf 3326223) (lf 123705863905425))) (node (node (lf 84122371432581) (lf 11611234467) (lf 12839492372788972978204) (lf 10201563160)) (node (lf 10537312389) (lf 1499191) (lf 7047274597) (lf 14362894422)) (node (lf 2080595991) (lf 1459208065542299652) (lf 60480119504944) (lf 2080595991)) (node (lf 3020202019) (lf 1827023) (lf 3326247) (lf 3020202019))) (node (node (lf 112711552966797) (lf 3288719399) (lf 53332690051105) (lf 94569274638376)) (node (lf 100615985504407) (lf 106115288604825) (lf 7047028777) (lf 15302516836)) (node (lf 18144022470681) (lf 1468229559387799623) (lf 7986798647) (lf 18144022470681)) (node (lf 125905692565637) (lf 1769620) (lf 3260747) (lf 125905692565637)))) (node (node (node (lf 2483101701) (lf 127005875298467) (lf 53332287348761) (lf 3187075)) (node (lf 10805715085) (lf 3288703017) (lf 486445941139456036) (lf 123156845821996)) (node (lf 119307817394327) (lf 12953575607) (lf 7315693613) (lf 1032316)) (node (lf 106113677910173) (lf 8560262142083443769540) (lf 3293443) (lf 106113677910173))) (node (node (lf 1630343) (lf 92919941079177) (lf 123709622395033) (lf 1106046)) (node (lf 1677893651) (lf 797232803100295312) (lf 4353927054535982596134) (lf 109964048269376)) (node (lf 86871888846994) (lf 141300197744801) (lf 7449927727) (lf 86871888846994)) (node (lf 8265006124671624773776) (lf 15906513101) (lf 3326229) (lf 8265006124671624773776))) (node (node (lf 110511187370117) (lf 59926672416805) (lf 53332690034719) (lf 100066027552796)) (node (lf 47830433718291) (lf 531458844581576726) (lf 7047274569) (lf 1597566)) (node (lf 6375858207) (lf 15369576645) (lf 811091) (lf 6375858207)) (node (lf 2751766533) (lf 5436448841) (lf 3277119) (lf 2751766533))) (node (node (lf 1216014783430770704) (lf 7449468967) (lf 436900846807679008) (lf 109962437656616)) (node (lf 118209782210711) (lf 1400987) (lf 128108474212521) (lf 1695868)) (node (lf 53328528793625) (lf 8486466157489704943750) (lf 1024092) (lf 53328528793625)) (node (lf 30239724216359) (lf 1761367) (lf 3244369) (lf 30239724216359))))))
set_option maxRecDepth 524288 in
private def p2470182 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182631486088c0b18c4302450d87aa14321d7c635075d178e31985e2869f00fc1a7437f87aa0dfa1bdc3d506f50df61ea837c8c0718d43014377879a0dda1bac3cd06e90dce1e68372875f18bc1d74017802e0eba006c00d075d005600a83ae80331b6400c46638dba0062325c64b0031188635580188c3f1af400c461d8dae006230dc6630031186636d80188c2f1b7c00c46138cfa0062304c6950031181636880188c071b5400c45e38da600621a7c34f00310eb61d68018869b0d3400c45dd8bc617722ebc5e30bad173e2f185ce8b7f178c2df45ab8bc616aa1d4c613075101fe309807e800b184c002459b8c36166a1f9c61d07e5174e30e85d28b9b18742e645c38c3a170a2dec61d0b7917b630e85ec8be718842f945958c4216522fcc6210c3116ee31086088b6b18842dd45ad8c3e16b224bc617092d0fce30183f28b6318141f943a98bf20ea203fc5b500fd16b62d6807e8b3f16c403f40058b3e00122cdc59b00091e1617a87848e5b15dc396405f887a017a3cec4d70f3914361a7850c8ed30bc43b4446b879e11aa236c3cf08d90fae1e583ea850f0f64143406d807201b2034c03900d101ae01c806a820300ec08041038076040a113c03d044d089601e8224844700f4111446f87ae11ba1b6c34d06d9151e1ec854688e30f5c238437f869e0dfa1bdc34f06f50df61a7837c8f330f5c3cc48578a7a215624684be8b6716cc03f479b800a1e6c2e04853858e0b140ef859690a3161c2aa82970b0a15540af82ab0bbf177c18d484f81ca0b822cac5950009213602c8244850b14f42c340a7814e0a1208ec2e7023a0bba425c561093d172e07e82e88b2300140f485910c3e172a424c49f108f158416948458a1e09c2421c0ff05d1104607d8410907320e416f484188d2119c3ad483d907a01fa41fc0db0f81065e03f8197107b16b430f85c69077080c29e84c29073036c09748378b26179241ac0410259177e2ef807e8b67186c2d9483385f20d023edc5670fb520c60f086a08e8b0b0c3a2482f83c21e72416c2c30e8520ae0e887fa8f0b0ba417380f70f0920a610a82e68f9f159c3e7482781b61022192c327064a023a412c1e503b61a223a7c74f09ee138c345474f8e9e19fa411c1db0ff51d9e15e8766904303ec099481f80c202aa40ec3e30ab1206e39a812c9033036c40bc459082520560f5825704d5204e12b81ce80cb0194126481187de116c203480f80e606a40a6480d8c3e164400245e78c3a179a405c0db081516a630e85a88ed70bc43b5480988a215fa2fdc5fb0751201e0f084eb047920160fc82ee90070b0c170480188620fda145c3e50721059e17582e90516059a3ffc1d104891ff624984950e6d1fee16182ce8ff3038406e85988fef078439c47f588b2105a3f9c0e50af20b7a3f8c1af06451fbe1b884c08fdb0aec159808e8bb70abc2ed807e8fa710a43e947eb85460cda2d7c5af00fd0b360f082cc8fd30dc43f3c48d09791f9614d83368fc7086417347e1831a0cda3efc3e309011f7607e82ea8fb715b435d45f58bea0ea23ecc18506651f5e07d84148fab0c2c17347d3830e1f4602781148f9f15a438e47cd81f61f2e17a82e88f9313ec255411b823609123e3c21105cd1f161b284ae83bb077411e45f78c1a16761d4859d0bed1f0e1ae843107e91f06027842d02211efe27a83e307211ef607d82ea8e8b15dc3a247bb89b6080c11b47b98406139c11c47b7836a0af417b8348863b01fc18e85df8b66186c2ef47b58a3615f23d9c0a7011d16e600280c90b22187c2dc47b186ca0fd23d7c35f09f212b23d6c4f10cc91eae0fa836b09591ea607b808e8f4f05d419947a585860b7a3d1c3110b111e8618883328f3f02f439e45f181aa0fe202fc05f06c20e8a143c0a7050e023a2c9c5930be20ea23cec48d093d1e6e31085948a1b0dfc27e837a893b141c286849c8f3305b42374797871e025c1c447958aba16223c9c5430b091e461af84a88f1f14f42a9478d827602ea2f9c5f307511e2e06983f686470c84191450b88c21622131c2b1011d098610a832905c9094613082630a1609423c4c24d0392093a3c3c31f05d11e1610a808e8f0707b412547818432092a3bfc01d05a91df61bc84148ef714a42be477986be12b23bbc21105d51dd610882448ee700641a6834f07451dc62b6876f85860b721e2c26b04da0f1403c43238646023a3b5c2150ed51db610882e4850b0a140b3c167011d1dae19282e48ed30ad410a824c8ecf0ad40474765837204b23b1c43d019a04c22ecc6210bb11d8624684d709411d7e36481b90e191d7629f85390eb701fc1d485af0c4217ca3acc31106611d5e27d84ca8eab061419b4753840612fa3a8c4250dc51d3e27286e88e9b15dc25f856105c116de2f785a380fe168c2db474b83a20b3a3a4c1db059d1d1e0f282ce8e8b080c16e472f8aee1cba3a1c1e1059d1d060c983328e7f06341994599800a01fc2ca86210b5d165e00285990b2d1cf616182d08e77036c16f473985860b4a39bc0050752165c30e85f48e6b02f416847338a1e15f2398c2910661168600285a30b41176e2d6861f0bb51cbe10184bf0ac20b72396c2070a7e12fa395c3e1089e1202394c44908b611f2393c727083a109c37147278e0a10843724725883a10ac328472386be0fd2390c2a30661) (ReplayFast.packedGroup 6 0x1a524ddc53d11d926e62b783130a8a161a4dbc6c505461a724dac30512f20d024d9c31f068526c628d879c935f11942c449ad8ade215a0b4c16902010e5e265839709a1240e06989029357031402281149353087c1754247825e00a409940a3848e028c125487183ea07b41a784ce8f6719a443847a38ace1e8a0b1c1630f65269e02784290229258e4b182e0934b078416380bf05a5268e28b857c934314a40f2884a933f1b4c167499d8892117423e45b18b6215924cdc1f9048926661f1847a8923123c24849978a7a12fa176c0f705d926560798762932703ec21984149323112c2bf494585aa0b3c06080c7058a15fc2cb857d0896114c4a2498f8892117423d484787ea0fdc1a880bd108e12821abc80d0bca0d5a3c0c2f50f01263617a80f70265262e09a81650261262613c848108fa02740af859e930f174c2cf498584f609dc25f49838ac21d0a4bdc1d903ce1b4c4bd498181820b424bfc2cf0ac212824bec1d90b2d25ee16880c10b2925e60d7819f011d25de04a80970ab125d6010835a92e70de43eb4971812e024c23f496f91ce101a4b6c2c3118d25ae0e282ce92d314642be49678bea07142cb406b810601aa431c2ad0a42218a307c371081911b6307846c92cb064408941ff83fe07ec2cc4963845a0442490c92105a12396472811292c3080c4afc3110ae61dba4acc2c312b20cc24aec4470afd256e2bf857d077a111c2fa495985ba08ac167495786620cdc187830d12ab06543ad4953854e25460ca8336929f118c22d875a929b030c16a494b85aa0b3c4a4c0c50da5251e2d7859f0b2a1b4c05f82d09097212c167482f8a3620ba4a2c5170be9250e05483a092830784251493f89d6078411b493d83a20b5249dc35f0f5e0ff449cc1d1126f02f416a457188ce15c429e8584926b0c4c18a875a92670d441fd49318a2615f2497c8630af924b62a0853b0eb5214e16a885305a124ae1f184df0f1d24a60fc84c2924f01341f38922924b02bc075492389be0dc41c847e789aa15bc29e87e690af135442b47e98ae214f43f44921817a0fda48fc0250b71247623084630639246e10f82ee92330f8c23f491786e2130a44fc511113d24561aa86d292270a4412249118abe12f2487c0d507f200b409845f186c217c243bc3e910ed1f4e06187d2911f0784447490d86de1032485c371097924261f184f50aad241e0d782bd0695241614f887c920710f41fc490188760fda187c30f11ff060419948fd85c20b742cd815b0b8a03b247dc0bd02ea04d247cc1e705a523de2b982c306220b7a47ac3730bda17d22dbc4bf097a08042db837291e70fdc019836c8f530bcc19282e705d208843d448f181c6037c2cc42c985920b2c2ca48ef88c211ea476c57108c21612475c5230af91d5615487548ebb15642aa83e907c21d72474c27f04f608da473c55f098112462fa84910b2d239616d823a91c70a5418983308bb317642d748e181de044a46fc2a7031f063c19b48dd82fe038408945f7838e159222ac5f708a9236e027839091b3042411c41d58922075246bc4f90955077602181dc91ab0b7443582de91a7063c2cf48d180ea00da467c23d038a08ea466c187021d232e106823a91931bfc00b800d002a18ba463c0c305a10a7614e823c918b01240c1811491870a441a348c1853e0aa434948bf86320c5c2d748bd83c221220eac1d5093d22ee0ad810e9173078416a48b78616201245ac049031e0452459c19311630aa419b48af85520cc2456c237003e08ea455c04f0471117e22f847c91530f2c1e88556866b0aa419a48a787960f3c23f48a5852e013c1f1823b04fe155a451c79b01dd05560a981550b11066e41e819a91430f441e78584913f14742fa489d8a7a15bc2c2489b8a22123c24f433b85d60cec177489982fe043a44bc1f901b60bba43cc6c310f1225626886fa90e30034438483183b620c2449c1db05a9224618983150b3d223e24684db093d22360c981850cd9222e28586b2851b1324267828d0a8d222629b8554910f0dbc1c4450b8ae2142a142c56f050922162cf85ed06e9220e2bb820309b61234260488188ba11943ad487f8092064408a487d809e13d411e4875801a21d243dc049055608f243cc017002a003430f487787c21d6a43ac015002e1822439c29b06611efe02787be90e3005c00a861a90df013c21487be90d707fc43546118c2211aa436c0e50d8921ae0fd87f890d30f342db837690cf1c34277868690cb1bcc2cc48638532144c3ad48618b120ccc198857f02aa110c23580990b4618522f1c5e30b31217e12b81eb0422073a078c0cd01e603c4095826100c2023a42ec31f06060bcc1a087ed01ee0ba242dc2b705ee0d0242cc36b006a14c413947518c4a109430e46df8cb210ac38946dd803210ac31246db8cb210b437646d98db21d4432646d9884210b432846d78daa194c21686e48dab10ac213864c8da70b1416385968da31af413783c307f51af61e083fa8d57159c3e7821f0c2d0ace18182b305761a52078c0f1027a02ea34ac323011e04e41804103826a04ac21981028cfb196c0f0866e8cc70d341fd464b84aa095c301808e80f300bc03c40198c720062317c63d0cc51896311864a8c4318ac310461f8c5a187a30ec6370c39186e312861a8c3318ec30c46178c7e185a309c6270c25)) (q (ReplayFast.packedGroup 6 0xc6c113869a86371bfc29189c8844f1c0c03c81ab07a60f5c1138291068e163421d8486844f01e40d582bf0d620b0c09d84f3044e156450f827109e60f541e483d70386225417088ad04760b7406d8097082e1782113c2bf0d620b0c13886ff027613cc114863507aa0f24046808b010a0f5c287851b0dee286c18d864b0c06070c0e78895044e0b84456823b05ba235c06d86e1082e01342f0c6f1117e039c2ca431b86d612ba15fc13b05820c7c15f42c18dfe08a431a808d01160214160857d0a1e146c29186f70d36286c50b42bf8e061bfc16b8271027601e4279822907920234042832d03560bcc1a283410b1a0a4415f847305d203ec378894d0df614f4142889d10a2155c0af84670a42144c1d485930bc217f418d807d04fa245c1f5494d85ce087c50f42718ace1c0a03cc0790dfe193c1d5857d0a461a6c18383030f661d5436140798dfe15f437f864f00f2148c34d851b0dee0eac0e88a1b0276253203cc6ff00f223ac34d40798dfe193c17f807905221ccc13640798dfe13cc17f8085136209c44e4851b0dee12bc01780790276180c0e781f90476013c1af86e0939315f437f49b189e61c0c1ea83ab0a1e14c42aa853d0df6272414681f909f226c411d4a0394060b524c3c9870419287e3018075143d088e1a183090d3507360e68222944b036c2064a2383c208f2510c0f305d5287e068814c943b0c4439f494d929a1eca50dc1f703de180a50cc09d0eb5285e136827300ea192a4a8c0530b52167a150c89105422542509c0470da6167a507c047047928361ea83d7085e103a505c9c50de1281e0ca85a293fb07c44fe489587aa0f640fc8203112927261ea83d909a126c602786e08807100c260496186aa16e249cc1db046d241e17980fb0f0d22e60f08238908b02bc17048198616142a3cdc35f073d05be1828907064627220b1c16f1396023a08ec1630506047219ac2910669156e0f087148233087c48d811905cd14162b0855b05b913ae40c8588850f1e6c4924263860e095c5058a1304c6223c422828709d61c5c2778983136113ae1838257141613ac143c2570a0a0a1c50583070022029c0a68939039d1416143830b04c6223c5058845060e004412b8a1303f2072410f826b05220acc49f86c90d6e15b44ac428784c6223c5058845060e095c5098017050e072410f82710a1e1af405e857d0e2e0e6e3fb86b8850f0c1c00882571416284c13181cf03a2005c4478287126e1b42143c307060204e4143893702990a1e143814309960fdc1fd839b0a09223e1098812908b0c1c12b8a130fe113ae399826e866b0c2c198426384ae0c1c19a8017060201dc3e2813909d6098c3f8c6890f6a1a32131c011102a0ae413144eb860e0cd400880170f8a01dc12b830109d602f4069822902861fc444782fb11721c644b082e7039221142be48b98022005c3e2825709d602f445c49b184de09ac28781d1093d223e12b8717111e1c6a3f8c257060e0c0409c80110fda1fc4419488f83c208a417d87390d720b9c44781c9108913ae03b8307029a1af41fd86d102ea09c41a8835d05220acc0e884eb13621c5c3b0871a9363281c19b86c88fe3095c18383010272004400b80770fda0d1c137826b0b1a0f040e483f505de10bc05c433594160cd417e8a0e866b0c1c00882571416284c0538a0d04d607443f88175061626c419a8a15915e1b3a19ac9b1050a0cd436549b18d121a344d8868a942707bc50482708f8b07bc29787c494230aa43434a0f860e0522506c307102a282e03b8016941314bc00b488b91161ad24b0c6b70e2a258436444eb89d613d43734a078a36128a502c36101ae0fe2145c04d0515280e06386d294030aac14b88808a9311742c2854908f527fe190830093fb01d413949fb8b120a042c249f984aa09aa4fbc5b30b8a03ba4fac44d0b0127ce223875a92930b541678949138127c60ef81d30b2d20f641e8198902707ac40949ef858615dc10182e093db13a42ab49eb85ee018409549e98092259242cc36710b1273e02589ce81e3003c078492f87aa0f64266485191422142454c2ad125d1d76454875c90af15d442b4989914e262242cc02f10b1273e214828a923b0f3c48e492d87a224b243bc3cb10ed253e1e7894e90830f3c42048a589ea2292078c2f501e122061e78880922315d448848f5879e23d212dc2f104b521c617889ce905f13844174695860a1a520b3c9b502cd1fa627d887089ab13543f4484d85722132355c6ab0fb521d634d887480f30f0c03c450d807e14321bfc03f06fd0df601f837c93cf0c1c0a6814700ea04ec30b49db8e0600344ed49e5839a0892036c0a100d9278e00e85b893c3029403449df86be0fe220fc0e5083e23324eec3e309be0e221aac35503ce12824edc703002e005430b49d9804603224ebc51b1281275626f83711223244420549d3843227324e8c31f05cd21360f8884c91eb118422e88f4939f27244838324939b13ec267437b807e0dea421c3251086023a4e5c21506520b9a4e4c343068a0ad44bc49c78426132a4e2c0fd082d270e1f2847e8fdf0c1c09d814a89b3136424687ee9383268c4ad49bf87ca0e4a0b7c2eb02de0b9a4dec51f03ca1e72489c1d1122526d601d803d05d505a6473840a817302e40b4425b863e0c141738215042226d415b82bd04b6) (q (ReplayFast.packedGroup 6 0xb361bc899280af034402b812d835204b2111c2a90fc1048e2b382230cb215ac38584330ace088c32c82cd07ee00cc09186aa859b159c11186590ad61c2c3ed80fb059a0bcc3c346ab8ace15ac38587db01f6033435582ea859b0b341858567044619642b5870b0fb603ec3a189170d1d1d0e2b38a14859b159c11186590ad61c2c3ed80fb098e1a3c21982cc898f0bd410c82e4859b159c36782a9098e1c642b382230cb215ac38587db01f60b3405e812d0082201a263c7db0ace088c32c856b0e161d0c0e881db0d4e03ec4c98a09098e0bba504c85d13b528161b581f7095d27d60da81a3011d27ce1ed839291a3034446849e188661e2a4e4c0150c492706097813501f2018404749b1861a0a6419849898352023a4bcc00d002a005c30c478384221e0a038c1f500e200da4a6c28113e5252602b813480c7018c047492f8552242248bc2f504320baa45bc05d048e04c40538031048908d619888b704691bde065861e8a1b134428684ca8447159c2b5870b0dee088a12dc2f104b600f44e8484380820e3a1cac3f7072a0fea36fc3b90711157627884e90dcd07060a3814b02ca027c0e042238f9e1f6c36f855d0432088a2aec5670e2624bc2b389170e321c042ae8842925f159c38f49178ace1f3c36f87db04321b3c0c989170ece0bba48bc5670ad61c2c3e787db0dbe086427d80fd0fd220c4256490586ee0e2236fc6df0ace1a3a3d4c83107e91b7e36f85670f5124060068015002e187246bc015001a005c00c48a583b6241244ac1d1047121c63da870c90630dac1b287ed875e1efe00a801706991d0e2ae82ce8dbf159c082855d0e261b7c3a185670e3e202433a856b0e161f3c08288310dda013c27b856b0ad20f8c45287bf07260d443f6887f134e05fc43447438e861c6242ec3650a5e12c2421c2d1018a02fc4a4897d138120c61af84f908620de41d1839f140a2782412c0170c091fb605e83fa8f5315ac38586f7885e1bda3cdc1f30d451e160ad81128bc302f42f0476786160cca3acc1f309591c0e13c89468dff07e437dc30b05c91bde2ae89208deb2094418867682df2624199407980f205ba0b1c07902c5047603c811c8de301e43b346e180f22822131c07904c5096e03c825a8d8701e442146b180f221c234dc07912f11a5603c87a8801b01e4006401580f20052078c07901e11a0e03c87ec856701e4159466980f21a5200bc079002d193e03c885c864b01e419240a780f2029a325c0790f09059e03c8166864701e4191408f80f2023a31ac07704d600c40a643698a5e0da2301c0d706ce0ff21b4c1f706d212c22f0c35107f900ce1fa803307ed16662188722859b157416643d981b61e1a1ebc47d076a11fa1eac1930fd50f4e1b889dc831f0ab40c743c9812e155a1d5c195055a0cda03cc0790dfd089e1f1855684470bc44e8408d817e03142d040798e06089c03c858d011a088c37083d90df6166450686f084470eac1ea83d309fe1e6a046c22700f2163421784390de21b842cc83d90df501e604686c3075601e41e485e10de21ed437b822305ee0bc432786b107ae106421784310dea1b841f184f107b21bec29e878f113a0a142ab85230a42144c232845d062e176c2fa804b0322179c1c989ab06b50f5e358831b85862482111c5e10de21ed437b808d0d860f541eb8a0d0636103c37a843110121b8433483e307b21bec29e82850f1e155c18585230522088a2f0c5e10df6089c1ecc3ab07aa0f642fec4fb099117862cc86e10a7a0f4c1eb88ed0dea10e424245998a7a13742b3808d0d860eac210837113aa130c14280db03f20b6c18586b109130bc417243ab80f21a0a18dc3d507b2134c26e84c90df509c60498392839b0dc4203408d8e060734188831506261ac413886fb0afa1c0c2908513011a0f2444e83370afe110c431408d865a0f240ba808d0dea06544ae875a839b1c0c03c8683050a1bec13886b10ae615f43b7851b03f2073437b427180f21a0c1ea8219139a089e3da86f6839b13ec497408d87a60f5c2c78488811707142cc40858a4227d203cc0850d6201e436182a90eb21c0a03cc0850d620b0c03c874904e101e604286b1058615b403c84f304520f5404683d707b22254170876f0e06036c185841706021bc40e684d10df614f444e84050985021611380790dfe18d4045808507561b0c18f831b0afa1a6c287851b06061bdc1808a1b095e0dac32543ab85520cb437f83c907a60f5c381858f0afa14842898331066e238c2bf831502ea122437a844712a909c6181869a844f1bfc4e4852104e21b0c1d580ad13e2089a1d5c6ff1262178403c83c9075617d44ad89910dea1ecc0d980cf028d089e03c86ff044e15fc4e4852112620f541e483d7059e0b542b182c3017a1ac405d89c501b603cc378864f084a031420486d3088617d2138c6ff05520cc419b815302ea0cb44e48521126202b41e983d70afe163c24486f5032a111c13845e1815a1bfc1d5893106361a6c18383030f661b0c4c882a9115e0cdc0a9818904e20afe29084530b0109c627983c90bea1d6c4f8827d046d089e1ea83d70ada1ac42b58a0a80f301e4113830706361a6a113c22700f3022c09f80b707561ecc03c86ff0afe114448086f4844f09c41ea83d9057e1ac4113830b0e8a1dbc37d82c183f21342113c13b0582) (ReplayFast.packedGroup 6 0x2136185858312520b92409c32b0ed91f3e3a182d5059e031c2b082c5137213043e5c5950ba2082237fc6390dd11a6606580188c1f1a64307846108661b12307c69900de1b2c20c86ff01b603ec362843d0c1e1afa37fc69900de1b2c09382f5083210cc362843d0d7e138c1b886ef880e157c2c486ff0981067602e80d10e9e04ac0ce808e8dd30bd4069874f04c21f2c195808e8d3301bc20c8105087a1f3c06d80fb079a0f3c22e846508c21c242be857f08ee218c19b43cd8dd205041e686f90e3615fc2c2857d01d627ec34c43cd8dde1024206856307e20f341b885850dd6150c4ad82cf05a216f44ec46ef8dde1c24371857f0b0a26e4075844d088e150c3ad819513851f3e09384330f321184384857f08ee0ccc18587ca8f331f2c18585888dd31e643e786e88f331e64204840d07de0f3440985890b0a26e40c683150a860cdc23f83d714311e66371866b031a23fc075833306261e623c9c313013a1e4c3ad47cf8ce2063448c479987ae229c33585a3133a16142a185fa8e9f01840d4812a8d4706744c442a79396023a150c47706650a2614489e4824f01bc20c8105024e1b3c33d86c70d961b344048433087a1b1442686be82df27ec23e847b02aa026c0cb412780de05bc389870f0de61a1c38889b91142106438986870e1e13943798105028221cc34f830704c6049c38286ab087a034c372878d06e20064205807501b6282a093c70f0e2626e437983ff01f610dc43087cf06fa0c2c1748127082e1e640a3416f80de0a8420c82a70d1e1c7c33a818d08a21f843a1880f02dd0a9e15385d88583202434642a7883210f421982a705820f4447642c188c203ac1608809113a19c2160c4610ce60b0437542a180de106416b810505421a3c34586810d1a03ac219843d0d0a19fc23088ed06e2150c20680b392b6170c05942a18832050403782d7020a10cc15087010e3a1c2c27286ab087a1bb41b8840708160a2c23180b30b8a16cc14a820106620a0426142a180de10cc21e874f05420f4447686ee8543041416b841900de050421e86fd05421ba4351829b03b6283c4cf42a181d6238c150857f088e11344aa869d0d2e2136230884c85431c2435284610d560a824aac96912aa1f924f1c6a712c3098c4f3494f8cda22163a1880f11c62212439c29b10e6076c3f288e3062a08f4492c093107921361b886ab080d204e338858b86e21992153c6ef0cd606343a187e10666203c153454585aa08f416282c713c50b0647f89248543102407580b30b8a170c15080eb0b160ccc2a281950b65018e01c8062851f0a3c286406f80de0bd416086cf0d8e10cc3ffca130d890b06037821905821bcc3ff866d05ea0bac173812106160ccc19882910532091441381d104691ffe160806f01a618e417a82190f1a0b9c0b1830b0e421a7c409884d00310b0603782c105ea086420c8a0314220dec4e689610cea1c2c3768719031a13b419b83330e5624641d5829905220c2c4a784c7113604843ff496184320bd44b0818d142b1f5419942c1828201bc4b080d30c7e0bd410c878d05ce058c18587210d4e204c160496194062582509c2190faa142a4b0c21914220dec4e682f5020a0bac1738121061615741988291048a074416782d50ac20b14163850b0dc625843834a1185ea086403384fd049a0a443ea833094070bd410c87bc8583213430b406f80de1b1c16089818cc2202436649258e86203c4fd859e91ff062c4e142c180de1b1c367867b08321b0416b8105028210cc21e837b0d8a1afc23082c108fe0f94355840911fe056c28548ff816617144fd85b28d57158c1f882d1059e077c0e985b8858313dc23086c1058205544fd819685830264160853712110b0604c804d058208ea037c41900de1c4c3798687087a238c35588a18cda1d0c4078885904e0cdc19982a7854e2242413c1790312167a407c9f104691d0e16389808d571a1c08286ab14220cda355c1410e26238c37284f70de61c442be81550a1e20f4153804d013608f41c981d103c20d44257870c80df10f40374699888e113409440eb862a23fa059c92501d602cc1684251879a2212037c06f04a2176634688090cb5094611186650cce1aac339423594060b3a037c06f060e08d4380868f0dda1c7c35384f70afe25a414d81db0e9208f4223844d142a17d211ac419060e10cc11a868d11d619da11ac3070d321d242b188eb11c61bac384823508c2209a094c5070e8501be037868f0d1a10cc2be86fd0a4619da037c2d700de1c0437684f702521a9c14d81db0fca0cc411b8181032a09f418e412981a61e34131861700ea203c4f3814b0252286a037c8e30866034c37e86990536076c3a48337058a05d40c081951142053403785d904a11bf6069878d04c61bf41fd834d10330d9c00646fd8076001c01e861d10320bba34cc6a50d2e1a6435542358dfa0c1c352829b03b61f943a48235030206545094a1b827226d404782fd04420b9a50bc0cb01a218ba4cfc1db0536238c1988337062a06544cf859e8f1b03cc3c64a15808e1b4a506c22106520bba505c14d0f9f04a40d481668247048c3e74a09871e1e5c02849c9886624824a6c1e50d3d243e07d84331326243c1a748078d4a0c2433947db801a005c4e4474387561d6a355c8b10afa06040ca85130a4222bc2bf894d125d)))) (q (q (ReplayFast.packedGroup 6 0xa3c20c81050d5e1acc35c846101650db641883fa805f00bc1b643a58d8e010435a8687051f0c444ac41bf81a21bda093c3bd094502a604d883c80df026409340578a7a24ba020c04109420bd43678713051e19d40c680570432285202bc0410d9e01bc250828f0cea1c4c0c682f50e3a18e4033867106fe0cdc1488057017a033406a82d50c2e07443ba405780ce0bd431f8131026a262c07981bf01520e941d0895506c21a9c02b86168ce3019c333c2f501f6264c14387770ce118e638e818d0dda0df421389930e160dc4199830b07ee0bd405e80cd01aa0b4430b856310161db22a6c7190a871ed438f450d804607142dc44a180821a3c36784a1051e19d2250c2230e250f360f08983059e0b54250849f058a0b1c0128124851f01bc3c541a9858a0b1c2dc412d859e0b5416282c7123d048613188930d4d032e0fb88d080af0844489404180ae01bc09680410c72048406582190d8e0bd4508837b139a1c3417580f301ee28540ba8135017a035416a81a90031032e10c863905ea017403082eb01e603dc00c808f051e1f1a020c12d00ae01bc388804101960bd407d82870eee0a8606680d50031032e1bf872700ce0a8443840418d8e015c17a822900de15f4065866d0082019c28680fb06fe0a8428d870c80831c3c37986e506fa01044c9870481971c3c17a80cb01a61c141fe8351079a1b941af8870879b138c1b888430799143603382f502621d8c06a86ff003101063a182d709c60dc408c87cf08ce0f34020838f07220ecc01387fd097a13042a18966879b04641b884e3079a036c20589110ac6160c16888fb06650f3642687a7026506a6489894c825b015c17a806f035218b433386cd025a2024330412d8d96015c03780cb025906a602b82f500de06a44da812105ea284c10c87090afe285423b8585054f14dc28641a980ae01bc34081a9054e107423142a7820a118c23082a700ce1e6406d83cc854f118c23082f50f32036c204856305a223b405e813502ea0cdc2a6847e8353015c17a806f136a1a6407b81a900c20a9a0d4c69901ee034c17a813503520a9a34cc0d305ea04bc3a781668d03015c17a806f01f60a1c3eb877706fa019c338c76301aa0d3a333c1210ffd176606a861e898f086427d87e90f01048610c82f501f61f5c3ee84c70eee22dc1a740cb85ea0a1c065812086c7019c150c35f09fe0e8a113c0cd0c39053e03382f509fe1e0c1d283a306c61dcc07981330152059a090c2f501f60a1c3eb877701a20d3a08cc4e306e2046208ec53d044d046651286ee80af015c36381210e1e01bc38886870de60414442866d01a6047434f887309ee219c49d86e480af0464090867b13021b2c03780570dfa1b34475869280af034c3c6862d0d820b5c07d841512e628341b784130d7e116421384f70b1227ec145830b0bbe246c0a7834f00ae023a112c9710475046615081210d16089406980d5019a196c309818d0ece0462150c2250242088c06980d5019a19cc2ec861b0afe046418582a10b11176637c88850ce102ce2be858501d61aac28380b308110bfe4c184a08243048436382ff0d0e13943798105110a19b4439869904c61a7a17fc68709ca1bcc08288850cda21cc34f8711023b0c1c31c857d0a1e235c03b814b029a0bfc17e811d04dd15163a1880e88c71c24404866a850f03ec098812f0142059a090c121044a034c4c0424b88c21022112c06f07ed04b64dd86c4824b0eec1ab4121824a048406985d88243049434084b300de048432d82250d0a03ec0964225831a118420e833701d60ccc23f83d70e521e4a096c415072a0df2090c1250d0201bc346812d0d0a03ec090412d88c210742bf844d088e26e42c280eb0a861d6c0ca8337024f027423f41218966048409386770ef616643444125824a02f406988e301d6088c16882d50cce0b1416381df0b2a254c2d74125820a049406d80fb025a088c3358461083a1aac204412d82821394082812d0dfa0a1a096c29b03b615143a4412580de04b41118125137619aa092c4e5082a0dbc092412d896601bc11286fd024f098c0908127025a0bba093c127007e1052112c4e504960894143424b8536076c3f2824b04790a1e4dd869c849705d441a4225902e2272096c225011211bc209412786560ca404780630259049629e84c303f20a1418582ee82430df43eb406f824a1b3c389806f024e10cc385871d083210f4376828708321c7421e86ed06e2204427182f501b60484206840b1222118c2b1855f098207e43a5871d0dda0dc42718701048a092c148850107c61d744ee85390932248c1dd883712e90a1e1b884e305ea0b5c08286e90cea06343a1833306160b940fc84c10ac2157c24a82d1080e102c0638463050d1ba631f86e8930b0fc4057840a92ab13fc4de8718922707ac12282b10572023a450c8411139183e10a8244824b183c363806f0e1e049c09280db01f610f438284190dca138c1b8853d122104963878433087a049234cc0d10d311bfe17a876d10be0c2c390869e824b1bfc092870508320bd411482d70dca138c1b880d301aa0334377866d003221343e7821112260cc237fc43d0e0a106437982f504520b5c37284e306e21bfc33687430dde119c23487cf109a0ccc1988175031204ac0208391071e0ecc01387fd09822614432c1c510c9) (ReplayFast.packedGroup 6 0xb4416282d50326043c08a8333066e056c04a801f0e051e2e223857a83bb0a7c0ee4159862e056238dc34b068a0c9c378471580ea1e2a2adc55b0e351a2e18388410291156e2ad87b50e29156e2ad868b106215f428785230f3612ba2adc55b0196156c2be850f03a21fd641884ae8ab71c54277855b014a1fd416a47ef86be240a3cec6e1095d1d8e1988237047a054c13e89248e0b15142fa416f830a030c3ec82d1066e0c5418982c505aa05bc08a40cb81960b52360c89106661d8c198452983220124240809d047912461ae8902837f074c16282ce8037006c36486cd11d61a4c131881706d906b605f870480371b343bd86930a52098c0d68649102e23cc3bd869304c6205c3bd869304c6006c30f87ef00ee21e200dc17509de078428d84a306a215ec1fe841903c213bc00d89a50d8202cc28d81d5093e1e74251859506ae12441a885d1009e21f422383fd0472044c13b86c7085e21b410641ad8d9a048c3bd86930a5206fc0d68040837f098c0df88f384c605340a380750276187a294c57d0a520c1c34948e7888a1592333c0670866199a46bc297055616ca07ac0f50829234e1a58343036a0c8a076c2e105ba056c07646f79262264415f875b11521bda3dfc36106ba1efa468c35f127a12ba465c56105a122ee1d78017001a00541a683f48dd308b437448b78baa082a456c53f0402130a445c04d10e70aac11d48718096259220fc0c3083d219e15582970eb52196131864490c3159c2c383310a9615f242cc461081921561b583fa893b0c4424e484d84c601dc03a80150cc51e662aa85590a7e02a229cc5390f31210e4c88331066605e44544841860e1a6c12a89fe906f15f432b48358a5e0052412c409080e03a4128481781ae033c30f480f92d2256a0e0c0cf038105760ae83c2901706dc4fa8040900715ac1b884e309811e160a987848fff02c42b247fd8dd61ebc38d439f873e078c4a541c1860e070201bc30700ea216401b47f5817a24ca3f6c7f512311f5e06d83c2873f1b4c16880bf073d1f3e0f3897c8f4f1cf435a47a589ba12fa3d1c2fb05d113160a988ba870f131425f838706e5083e10781ce8f431fbc03b80148a57098c34843a583c60b521cfc3a50b2d0bfe00780070c4902960f082fe806700cc1fa835d0fd901a63488263002a1882015c35f07460e7c052806900561de228cc52b0a3217ea3ccc4930979137e26f84e10cfd1e564a589f1017e214a3c9c1f913591e2e06b814c8f03033c06b8018805f00bc1fe476f87ee0fd401980cf06991d9e22183ef080d1d8e14c86148eb313fc3bc4729806a0d32355c0d5129115de06780d70c49150610c82ee82b315042c3415782b2055c3ca82de89b715dc26d43cb8aea1aaa054c3cb0151058e4da81628d0315d44ea419d800e067226dc4db0d0101c6008891280b3016403847278246200a38ec0cf0f1917c621e85f089b315d426c471389f61d62387c1b513d50f0e09187a4805f0f0c0174705858e0b4237fc4f304751bf62aa8557076e0faa37bc189066d13ae16482de893b23dc199873d09d61fea156c33106660ab414c849c8d97174c10446af802a0034412461582fa234a300c8cf119517f609d81468b57013c11d446b8c2a11aa275c15101150f7e1ef88408973018409a41c18276070405d441381fa104a200c27d097d0fce2d58600877325c408942a78da60fcc2b2416f812a007c4a3412788ba1622059c3b9024d010605986cf00821aec38f8713025304a438c857f089a111c380830f134622a44ab412985860b44065c0bd06d9026602e836b0195022e01187a5015e0cc4199876f013209dc04540b382521c4436380410d6a02cc0b784010e1e0b0c18884eb054d1006379831109721e942c489b908022182153c31112be161c0fc82a689730b0c188856512be12e42c3449d82f208d2124c1eb042609220b7c2c3062210cc38287a512be039c07482d106620ccc3fd802304ee02644324129808204a435480b306361e7c36686c1020a1064219843d10121b1435f837b08c205bc285858513f6113422383190d5e0fec36585370d820d442fe86c909da127443b875b04e309c423f449d89da1272357c4e306e2103420382db11cd1a6616189c88a1b10cc1fb4129808204a437b8698825310cc082850d0d5e1ae4359857f111611342238315062623b4094857c8df323cc1fa46f7820a143618882c305a2257c47b873f0ff602bc28642358b5e167c4bd82348ddf017409846e9838a082a372c2b113f10e9636981d7059d02ce05983a48d57106c273837112dd0a3e230841b133102ce020828f01660c6c35444eb89d60b7a34cc6b910121e2c32f428f808202cc3c5828f0cf2287432d428f808202cc3c5828f0d5e221432f468184062152250c8ad00a502ce05984a10de61a1c4a786c6894310cc21e80b30832010425086c10d5219ec33086c50d7e118447f850b06320c5c2a2859e894310cc05980410942063434087a10cf11a0602084330166128414786af1109128632f84a10cd519c60c08a0681670e9421e84330832010405986a90cf61b14366850b020a1b04230814102de0c642c282c30ce220b43644671888e113435f84f70d8212641f1892d0a7601342c983930bca18e6168802506b502ce2198041016619e434284a188c21e8a059c1410866)) (q (ReplayFast.packedGroup 6 0x45416a873d058a007c15c88a308c2142c4b889fb0bbd0ae626289ae8543035c464836707f50966181825882cb05943b041c183c21d820b2c7b90706220a09fc01300160362020c1e1128900b61598715033e1bec01683fa80331c4400c86870de6059402086c70d161c441318781060615f428782b30d8604fa0dec42312450596382866c827f1bec0a6411b86060aec0cf863d0c760c841a1409f85720ac401a408f8cd2085408d876a80331a2c02086c7056e0c0c00c81eb04ae09b43998710803301043638019038204fc18f82f1013e059404781bc82cb0594174409f80821b1c3458303003219b40da809f0ca6030c388868b00821b1c15b857d0a1e24f4139413f8d6a070402086c70d160c0c15b82a10e26068c33481b5067e0954180868b04aa010436383030586006415b82cf03a20f14004813e85431ad400c87af0cd9070600c866d00821b1c3458303056e070442d83410ca60bc43d341c1803219b402086c706160c7c01b86b505be0a840e042df8f5e1ad20e0c2c302460104363873b0e1d006602086c703821a2c13183090c7a1b7409d814510f200620e0c68b04c61b1c18487810bfa1c5400c4041865a070432981230081022e16181230ff60b4404582de8383070438687b50e21070636b8105065a1a2c13181c10f02215400c46d78e22223433680c30de6202c38686d70afe0cdc199899108a6056c45446d7820a1b5c087480b920615f225cc1b509711fa60da84ce8d3f0d7c033875903da07d431b80cd07f11a2e34f88eb0e210ace159863b04ca04e434540f586f203d23f1c43109951e9e06187a68f93018409947bf8646023a3ddc66902651ebe16188c70ca5060e08a811103061fe23cdc6670022264a36bc4190e461b5a28fc1e509d2147c425477d86460d223b9c29f12710cf617b833d05da193a3b7c53d09ba0dc449486288ecb0bd4311440181ee00d2081c53f0801022e081808a8d2b080c161812305c21d140ad87bb117209e404a895084b30aec34a81a30c75083e12c820e8e370af440f4007800e1c6a3abc00710411ca600388168577001c15d4713800e203a37dc0070f351a2e003868a8de3001c40546dd800e2102361c00710991ac600387be8d47001c351469b800e1ca234ac00711a51a0e003876e829f001c0a74669800e27d2331c007138101e600380788c9f001c378464b800e1b0a31fc0070d6118f6003869a899f001c267463b800e1a0a1a6c007069918de00387728567001c15943ad800e0eb2299c0070cd10c96003864e8647001c19240a7800e029a047c0070c9500de0038322806b001c047402d800e035c1b58035005a14cc3418036878f0d9c1e3452b8a56197a319c46502aa11f2318c431081d18b606188cc8c57001c33146298a7a1a0406d86fb0509156e3e4855a8a8315042ad4627938e156a311c7e30ab5178e4e9855a849309242ad44c7898e156a166c2cd0ab5140e4d4855a8a031d5c2ad44fd8e26156a259c9170ab50a26259828889f7223c2ad44f98fd2156a146c28d0ab5134648d855a899f1a542ad44cd8f5e156a265c77d0ab5087610e855a844308842ad4217842e156a109c2130ab5087e10f855a86f30de42ad42198432156a264c4fb0ab5127627e855a877313e42ad43af89a2156a1bfc4cd0ab50df6265855a85ff133c2ad403f8992156a01ec4b306fd00e62598500802312cc1be400f8966140a003c0390c5615b43198011000e003c24e403b868e0d1415b82f8807318ac16182d1017a00e4314874706da18ea01cc62b002200f416182d1017a001c007862d0072186c18281b3007d00e605e80390076030c311843b0ec9040e0a88332810f08dc04a8238807b00f431e403f829a01dc1d7403d807e18ac2b686dd0586247c01e84330c6e04140088007001e006416b808700720b4416780bd00460bfc30d81ab02060bdc31381d30b7202c4057840908c2185a17fc011000e003c4048018807f18ac2b68041007b18ac16182ff002200f431b891f086218c436e8007001e006401f803b0fd90bfe00882ff0772041c40d43b980220bfc31583b9021a1cf21dcc6dd0022001c007801905fe18ac2b682df05c209f40bf81910222031405f896b0bc500f60088007001e0064315856d0dba0bfc48f83ff007a11021cbc191077100f631580e5007a18fc476846110b214dc20483970ac6156c25d82e0923f247c1fb48f9818a23e248fc79f0c55206e39e862a8ea302bc20446dd8c560044003800f0ea2006436e841d0d3218da3a8c419007e0044003803b001e206c20a8750903718ac2b686330022001c007881b0c3e127624e8616903718ac1618419007200ec0dc881a92271e7c4ef462b8c5618f401d803d0c7e0044007800705de0c7c30f830b10c102a62aa855902a60a040544705932224c438247d786161f5a382c2bf0e09240e06185170a4e06b416882d5058a079c4c887369043019c07d88210ed627d2125c41d049523ee049839091e70fa4155855890f307c4372428f87c6263c1478461089e11fc47f817b125a16123efc35f07f50cbe14c832f0fbe2464223815f0eb51dd60f6877486c710f41b1486d80ce0bdc1274821886e208240bc14310810aee1a5834505760c8a407c2f711a51e6e34d884104aa051413742a782460a9a1cfc39f101d0e9606283a48e07) (q (ReplayFast.packedGroup 6 0x43c062873b03a2196c105811300960e2c332420b8ada01bc10b864101ca10941e1872706320c5c47b810f017a03140e2808d0bd202fc2ca85d104160d6432d873b03a2043404d83750b160e2e3ac837f8cde1ed43394375881a0e2c2c186651222134c26b87790cdd0d661ba840d0816160c2af8911090a135c1ac437586a2162c21c83fc84e30c44430421780de050621d831a80df15b420e84610a160c4418c8317058601bc08281410b0a2024138844d088e085a141c3f101ce102210bc2cf05a215f401185070bf616fc06480b10ea10506161841d0a160c5c18c831108c21b3410b814106060c1416882cf0d4a19cc06080c703a21d1c0ed81d70b2e1c5c346859f0eb223fc37542178a160c44366806f020a107418b831908c205d40d5847d08fe19cc224846107d2113a0a0c50b06221b3403782c30ada107418589bb028219cc16781d108e60d1417b868d03c21c5c14787fc828301bc069841d08c2142c188856d020a0504366830b050625c41ba86eb07ca085c47685370c22134c499839286eb034c16cc43d07ed0a0e230831106320c5c138870d032e16ec1eb845707de24643434271844a065c23e421789ea11cc34682f7068901be2b6850b062e0c6418883ff0f3e0f3c037838108820ff41a88461083a13c41f1827109d501be1e7879f0ada11842c2864d00de1b743ef865480df15b420e84610f3e0f3c326850b05ae0e5c2c2880905b2089418886490c8202441ca844706160c5c18c806f060a14dc1bf837508fe05d40a38139006a0a0c10b883286eb21dc283857c85b30c5c18c831108c20b640cb881107ae24b2037c50b06ea0b6c1e7856d083a0c5c18c831109a61274321806f0b390dd62b6841d08c20e5c2c2850b0e4e102420683ef097612d416c8375044a17b4226853b0be912d63cf83ff09690f3e3cf856d083a11842c2850b07fe0f3c25ac38108820fda201c64110ca15da1cbc56d083a142c18b831908c20ffc32b80e5072e1c9c206807f0baa23b41e784bb070211041fb80bd0e721ba4088401b803619821e7c46101ca0e5c20682d988c20b6418b831904a20f3c25a84bb08050ad615a86688dbb15b420e84610a160b641e784d708060b6c25d840c8c6b10f43914225844a11f2308c1f905b624341bf459d88c213ac1288811089f23b429d892d10ee0f5c23d844f032d13ae230828f032e246225bc0ab03fd0b662b182d90811100e20182e0879f11842af83cf080d100e2018564879f12dc47643bf80ce10f409a4225813611ea037c461044a1184037408b8622022a087c10f079e044216ec59d0c210b262be8517059e25fc48a874085670bc410c89d08157077c0628738805b0b2427582dd01ba07ec2ca402986060acc016872913b6098c03b8149027604e430b80310c6a00a41398255077e02ac01a402d84c60c0c4b086dd027600b430b481f809221ca40dc0670dd91426284857c902f24c41c145098a12141c242464b864620a432547ff804e009416a44c7888e1c021bec23703f20df2259c4b301e6131a242c4e312150f6e22c83db090906c60d88034837710842308118834f069c0dd80348c0f115c2c986068f9f048c3e7849b058e159405882d08753048c2fa88530da60ea439b84970ffd203e2f385f4901714dc01f43cf8126066a16fc3cf05bd01061e780408e0b0f3c382408b879e022a0c1c3cf03051a561e7869482df0f3c0b746c1879e1b023b1c3cf0ec50e7e1e7839e8e070f3c38147f9879e261a3dcc3cf11ad1ebe1e7889e8f4f0f3c43346f7879e1bda3c8c3cf108514661e785188e6f0f3c39b42ad879e0ab23c0c3cf126918561e78614846b0f3c11a476f879e27da3b0c3cf110919c61e786708bbf0f3c2ef4197879e065a3adc3cf104d1d5e1e7883c8bb70f3c2ed4741879e256a0ffc3cf03fd1cee1e789468e370f3c47845b7879e16da0cdc3cf03351c4e1e788d48e230f3c448470d879e22fa380c3cf0eb511561e7845487530f3c1d44593879e164a2cec3cf0b3917ce1e785f28bf70f3c2fd45a3879e168a2d9c3cf0b6516be1e785ae80ff0f3c03f45ad879e16b237dc3cf10d517d61e785f48b3f0f3c2cf46f3879e218a378c3cf0ff10c761e7831c8a03086428046d789e219fa363c34506960c9c31d46c38a7e0a4c2ab43cf82460f3a1e8c4ef01490f3e1e783d10b0a1c0235ac1b9025d1a7e1dc87908c630de431841198ade0462345c56f0edd1a1e2bc882482b315cc0ac41578ae6055a047c2f7011d1a0e21e869e8cdb10e401941cd8aea0732329c4e1115913d627a888a8b1b10a443844b985ee12e207ac43701e914ce0da871a890f0bcc3ab400785e2001a041c0830de111ce239858c888311cc220446f88e611ba00cc4870031121624280188917122c00c41b7836e00620ddc1bb003106860d08018834b069400c41a7834e00620dcc1b9003110be2178018886b10d400c443f887e0062241c48300310fb61f68018836306c400c443b887600620d9c1b3003110e621c80188103022404085328c7b0de417f45fd83e6156a1e2c4f7078907a639e82cf004607a21e2c42d11b50e0e2158193066e0cbc2c0855109010cbe21583ab088e11340c988a7066e1d04381895b065e22a406285a900aa1e121b3c2630d050c861ee844d09010b7e0d6842b024618b4061818705a2) (ReplayFast.packedGroup 6 0x158c16282c706aa165c0db8219034a0bac0e880db0d4e212c20484670f5d06de26c8241090906a6091867700b2108416b82d1059e008c0e881d9034a123426c8371090a261412041a58cee0bd434982190eca058c18580610e6209120cec49d042d05ce270883a82cf108c1b88767081607342f980e308d9053e21d86b482670d041a1812b88e6069a032c2f1064e0c8c3278064823f10f41b089430d55020e02c8227006101762eb85fa80b30164219811f010605d4185833300b9047e041805901f60bd4099806700c21ef410a8219023e00d208ec08300b203ec17a84350f7a085410c811d02ce00d419c811f82e60044208411d80c206dc09940838f9a016202ec05905ea03ec3bb801900ba176402c80cd00bb0bd407d87770032017430f87dd0b960a1c10c84370022047202ec0fb05ea017409581230106059a08ec2f5050e10d407d80bb138a05ac237407b83520b3a02cc2f50e1601ec335811f0e0e08bc069837b0dc6178c26e871d029e03dc02c861d03da083c01a86a300c2090c3ba843b0522047202cc0d305ea0dac02c8246823f13a408f807b0cd6067434e89a10e11067638e82630c3a180c480411f80f619ac0a7871d023e147c34e830704c61c5430e407b80321b140ce8707045e0dec2f181a500f506760ce81a5814210ea0cec0190d8a0bd403d82190faa0ab20a7c2f504c21c2c2b381a5029e1db4195803500c2020c099819d0875069617a8261033a10ec098812f00c206920cec46305ea098438e80d30e9e067401a88130c390286404870880f70bd410580f3019a03c409880a100f5082e385812305ea08fc07b820b0c3a053c02e81350106091e4e580348417006442f869d041626dc19b420b838605d412180bd05a20b5416381e31372082a121c2f5026a090c030803484870bd44e5423f85ea090c3b6830b066605d40998061047d090e30e814f0ddd05a62b483710842102c2b183f105a2031c2b481691222102c13f87cb0ac625aa120c27f0f9508fe130832b006904f640184d9092a1642047c0cd011e03cc17a807b80f602ea047c0f305ea01842b48083019a04aa018c5690062033407980bb05ea03c4041807b827a098401a40398562183a018c6ed0ad20bd43cd86e30062181402e80d50072020c0b182151376069201cc135137610ea018c0190d7e1e6c371853d09ba217c34b872105460c4c2ab83370aaa0edc04d851511410066047801905ea08fc4e840198032090404782b305ea1e6c01c807b03ea00c40f8824301b603dc327824d03f2091c38389bd0d39091e11386970dce1dec1cb4241811e0bd40e487890c9e0c9c176407b80f60af43df407b807201ec21d82f5049a07e417182b30f36187430282f5044e036c1f7824280f700e417182b30f361da433482f500f6263406d864f0f120934302861d03f2089a01cc2b30f3600f417187690cd20bd421e805f131a18dc327878880330acc17a8039090e17c44ca80190482091c30e89bb0c2d091e18f82f50f8d09061598487007a10f41d083ed117501ee17a824e80330bd44ca843d090e023c34d839906ba07ac00c807b036a1efa03dc43d05ea0efc069807b0a660c8c2398246803306e44c68471003100e6171838b00720cf430b403987160b8c159801113260ad4047824100721872120c2b3011e090417a83cf884218a201cc1ed00710e2e159808f03ea00e21a4c1b9087604d215ac08f05c60cf430281f505690cf604781ed05690b8e07980cd04850ad601c82b2849f1dac3dd424385ea1dac334812a829f0334259408f85ea023c15a824f029e10ec099414f85c6023c0a782f500c2090c3be433980ce10fc09942b585c608540a782b485c7053c047800705ea0e2c327833905d90ad607b82e30f6e00d2127c08f029e0acc17a82b507160d24108832305c60184387824f02650ad60a7808f000e0acc17a864f067203dc3b682e504862634095824f887a1092047c2b5011d091e17a8349131a193a0a7c3cf067a0854334824f029e091c385424f85ea03ec3e4864a848f0f3c19e8215089e19a40a78247049e03cc10880d50c2d093e17a881b0265091e0a782b3079e0cf410a844f0cd208440fc82f5044e036c12380cd0c2d089e210837109c615a40b4414f856615a41e7833d042a113c0fc82f5044e12d406d80f7022e193c12784d3029e0dc42108168829f0cf410a84b5079e113c0798227042207e415980d507fe00f4302814f10ae186225ac3cf067a0854227866904220bd4099824700ce12d40668604896b0bd411382b308421a2a113c3cf067a0854227866904220bd425a8133048e01843258226896b0f3c19e8215089e084407980fb0967035430e444f8cd20bd425c8401025d0cf617a833d048a01843df43978dd610841cb444980c2266a212c0d507df00444c980cd07af187430281bb0c2d0f3e239843a872f1c7c375868b0e110e5606a862e87170bd4122808f00c21df2164c4ed0afa145c16487cf0e810dd64b481e30e6d0d660db81a5834a00d2117c0670cce0d8c01e84b2842f084c31e420b8b2e1d6a087c2c3059e085c320806f01ca109447b83c306320c5c08780c50e4e07440e2808d0bd21cec105882d0092080c117866f0226133404d86650ce60e4c2be83bb06b5082e10b864101ca1c9c0e283c306320c5c037842511ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2be16182af03a60b3a029c0dd00a60ffc19e405380a61c2438f817313de101444e405381d20374082820309ca15b4085818909861d342b0815b01ce0d743dc85c500a60dc407680af0211014e085820309ca15b43a6815b0476130c06e810501d20d7414b85ad0b4a08cc02982270e710d7611d85550aae14841c283eb07e6058211dc2ab079104261c2855704661ce2073c0dd09ca080c082810b0ada1d340ad81890ac208ec3dc85c502121394101823b052e042c3a6815b0556167c11c80e713e10cf608282030ada062424a82af85860b3c39e81df055d0ce60f082270d29085e3ce805682171394397410981da02bc39e40e98312124c24a85610406139439784db0ada0374082873d059e085c11389f10b2a1d042b6873d042e0b3c3a4856d021209e40744109921208ec2aa8557012e0edc0b0852d0bf2169a070c6eb0b321c2206ec33904061394161874513de0b4407080dd0212041c08588e5047209e44f8881f0b3d0ce632b87050586080c27289ef05a202bc0c48227092a16e219ac73d065f089c10b85b8855f085c47e409d891a14f42b987e70e5a09341b9809d0bde17b42ee87af0aa615541f482ae82f305e4324432986460d0a032c0650c4505e632b817901d725742bf80eb0afa1bcc226856706620cdc0ca84770f02141c2c241798cae0ca402b857d0a1e0cac0bc864108060c1c3ed82630f4201dc312814d0c06120c1e3432b862621820bcc65702f20ccc18a86f682f3195c0bc86f6865323ac32b432788721c8a18cc57d050a14842898313062a1bdc44e857f08861152186c57d066e148428981950302238c263857e86072274176c4e10a7a0f8c1f483e108c211942db8493110223d432942e781ae033c30c42e384c61c5430c80cf0f4107be1c889750711005e0f78056802b005c0068015069d07ce0f9805685c3010c11e42cb844200d215ec5230aa9026e04d88fa856b111c2a4878a812b0f8c2f987010bd60ddc3cb8391012a008415a8112844b27ec11285ae83fb12540fe8996856b146c40e42b185220a7c1a382878606015a13dc55307b61612130c4c50bbd044e407835a8097012c1c8809b0225096e217840e849f01644c98684848f091c240424d88ba1612123c44308fd06c60c081950b5d062e342864313c2196a098c1a1036101b6097806d026105ee0bd818b0b3d07b60f68758813b14f41b985ef048e1e3c2aa809d0b460c6414242478a2a149447a858482ff0f9c2ac41738ada05ca0abc17f0632055a058c5950161090e161856d0afa145c29382cf0afe1f3c24d88e70be9090621783f6840f1cb4103830d0a09058625086fe82af03840ab846502c105b60b6846e83eb05fc22f40578d4a07d4418805707f508fe28784a51016154a02bc0570f3e1a42113c01d004608e210bc2cb1089024e2aa80930aa5083607287268397074404040e98b820aac11585af01da03a417041898ada13943a940b18e1a1c4a040c4f71155015e040831f00ad019610c849d00c9029642885550aa609e4049c09d0bb5020604086a68107188c3c982e68103020c33b86a510ea0ec403f865d012602f406980810c89024e279836d07f61a841a889d68103020c33b86a510ea0ec403f865d09e6048c04086a10dea146c424408190ea13cc02b832d05ae0d941b680cf01ae182404084af095a143c428853d0772134441f86968103033c06b8609020a21d402b81cb03920204177810101b61f0c3e086968107015c091801905e2191431182e709ba14f40fc825b0cba030c46584be80ff26442a289310be9015e3498083118213cc45888af02a601fc11d823d119e09f40ef805711be1cea02bc0830d262304279807f115e08ec13e88b102a60294350864500ae1a5c049859f10a602f421e89de812722c40c487ef0cb9015e0418693118213cc03f823d03be0744457823b04fa233c4588153014a1a8411482d70702015c2ca85970ba216bc3ad820d032a026c3cc800f0aae143c25d84b106a20e3202bc6450d26020c45788c109e601fc11d827d119e22c40a982d7058e0b4405e80c10d4e015c0ca843b07ed015e3fc80570ead01fe3498123010622bc4588153118213cc05280930d4e1d8447187110b5a01fc2d485bd10a6171c00e810d03321b4c0648053000602c4497881d0a0e14f424b8564841f0d7c25740a581061a4c16b81e109de2304511893f014a22c416788af0ffe054c04986d304fa1c4418e420b885e0fd2041c6a5010607d63da86a0836f0a0413d8330834b12f4260827f0411020e353867701060c2c1948547050a1402041c6930d4e020c322867710621a9443a83b1034a132410c8541095212b435e80b509f106962be82850a260c5418986f7113a15fc221832f08a9028e0d687cb058a25aa041c0a303f219dc02c83ff034a1a840d4803d02461374353853d113a130c20283630105028e33b81a50d4206a402c82f50d4e028c27f83cf0d2d028e0d286a10cee0bd4510816300c2028c3c181f50c1106a617a84c9043228840b184f90145069633b82f50d26069434b80670352086424e8765066a09320d4c677034a1a5c03382f50d260b5c26b86a70f2626b429e812503a207641228291066e0cc44f6809b06261b2c3884125859e25fc42582c5058e1ffc09241a5824619dc02c842109da0bd416b81a90ac2) (ReplayFast.packedGroup 6 0x36434786bb0052178c1bd842f0f5100a6077804d0932036402e86590e3e047436d89310dda13c4022802905a9011609180bd04821c2c1b880cb0afd00a638f8123126206b427882d10afe158c162857d077a148c0b380290b221c2c2c789ab008a05d41b940ef81b2017432c871f0246047436d8931035a1bb434780c313220afc168857f05aa17d42b185c30da615f40f189ab008a143c1ae81770222059c077411d8e3e1ed4193871880bb153406c868f00ba08bc35d405d826a1aec06c868f023a1c7c09186ed08420b442bf8561058a15f41de85430e3206a426e83710a1206943b3805c826b1aec06c868f017a0bd421d89cb025f0d6409a812f00c2100206cc0d9027e073c0f8c8eb0e3d073e026812182420aa419b817513c506ce10d8253039d04b6096897e827f0364367810f0e3d04ce01486ce821f013447580288213106c1e940d98e0a1c7a05bc1b3009901f61368346809b19cc026807c81230c2c01b833f078611cc06d8090812b14ec04a40b58212155413b82790ee102b616180a5885e2482048c43b05ee1f22046c351110e08fa026c673014a1484289850f0122137447580b5024602340268675050a2274185845902be02dc32f83990c82036432d81fd0fea07440c480170c3602b4087866b08ce1e9c1708736821f10bc20940d983e6089c17881f1021604ca05bc0e7021e196c33581f30eb2004412d40a5812213744758123009a0cb433a82850a7a22742aa815f04f202940738092816b01342be8523050d0246091808d10621ecc105836d064e1ea41bd866508760a34264865b11d607dc1b384af01b2074405a408d811a23ac163408d8fea02dc33288eb009a07440f98189002e196c30d80ad016a0234185831f006e19d432f80910b120e743b88465096e1902046c1d111d6005c0c4861b009a02343fd865f05e603cc3c3408d816e19940e888eb03e6196c00b81890c36013414380b5015a13dc21384990c8221f4040804f052207e409f80c504c2197c17c81fb11ba0d0404681ff02ea17a44df832106b5098617780fd0882083e41883f8827f020443e8277084e013419687390f82269c43f826102a21dbc2858674816b013405e80cd016a1ce4320865f01020c7c40240b791d601341af8635058e1a7c1fd80bd027e0a1c10781d103e6062439c865b0c36197c1c680b7016a0c0414482ee858f07dc3d942af8e7a080c197419987c6109c1c9404d8cc2013433a8673126215f4195857f050a148418c889d088e057c0a9c3ab0e01043600180c881971d9c22a83b50dbd02a614d81bf021901361d08673009a01f63da866e809b032c0e8804d00fa19bc26687ac80fb13a4026c04d0cb607441bf84c9055e1eca026c66103a208a433e82a9099a19940ef804d020a013c17d86ff00fa02fc45788b113e209f430a407d83f210b43e088b501b61bec175865e809b19840e882290cfa0aa4266866503be074c19a80a90cc219cc45789310e7a0b444298337058e17243a081530b2a06642e8807d009a1802054c2290cfa077c0e985b9015a186c1b3850f055222bc458881d01510cd6330812303860e8c32d84f305520ec4086823b039e07e410f86ff046e197c33e84cd0cca013c19a410d83b6224c3a487e5021a08f21d8c6610746196c15484f30386074411e83b111261d243f2810d803a0b1c08685b88763005c1bf43a386720e864758672873b19d408783f7086619aa1ccc1b904cd0e5e0c081950ff1065e434886f032d0e36185831f0e8a197a118c4d70ad214f44d68303049a08044f6878f055608c4288851d050a1e14380438b85a617844a043858fd2099a1bcc12708ba27ec2ef411b8236199210bc017042d048605e80d7019e048430b4373885e082c245835113e50dae02c86b286d3139c48542e387820fd202bc2e300ad00e601c8056805300a402b4367940a015a1b1c7a100ad046e08d805684b3096402b40998132015a04fc09f00ad0d86363805686bb17f402b433d89fa015a124c24900ad0ce627d8056807700ec02b43258e2a015a15dc2bb00ad0c2641a8056860f1b9402b42b793fa015a038c07100ad0abe42e805684c7098c02b429d86d2015a140c6e100ad09ce3e2805684df216c02b426d8c76015a135c85f00ad09a6368805684cf0c9402b4265902a015a039c07300ad094e129805684bb099402b425784ba14d212ac26700ad01d603a80568477095c02b4227856e015a10ec26f00ad01de03b805683ef14bc02b41f184da015a0f5c27300ad07061348056834707c402b419d83d6015a0c4c1f700ad05ce184805682bb0c1c02b404980920a7208bc2c3059e257416881d7011a14642be408985ee02240d186628217095402b410984fe0a043b840f982be0572034c20306721fda031c42b084e191c35685f1084e1ab4215864700c619e435c80f50d6e1dec404865f092201a207ac4ff0d05018e03184270d5a03d41a8835f03821ada07ac41907e9018e20e86b3084e1ab421586470832132c07a80f90be21884084811700c6087431e839d07f9042620c842b0c8e107435984270d5a017c33c810909a60ee41e686b6821310642158647083a1acc21386ad00be19e41bc83a306a20d7c1e886b681db09ac02b405f81ea0de4033849d033a017c31b40e98d52016433d40e78a7a014a06ec36700ad)) (q (ReplayFast.packedGroup 6 0x16c08c858302dd016e17a86eb024a10f403381d103ca265401c826b072a18bc4c5805b0069018600f865709d2022c35c812d0d1a0bd402c833302ea03c403084d50dd604941df81d103ca01c41ca412d803e07844c1876100f60d54092406186620a4400f82f50432058c030824503a20ab409641fd86160c443b286b8835710bc0d541fb8ec21d8a0f8c13b028d03de00d867a80a71a3402986b8814f0bdc0cd834a80e3084421e806700e2091407b898d014e0b920f4c0730099077e026825d0601074e21d802580ba0fda00ec025003a054a00dc6cd0e0a006a0e7c73d0d51071e02e850c838b033c1fb41b78a1e148c0f984aa8367033c06b861e835f04e418041ab85c61be20a4c7e3029218c20b8c415029305c4237404d829201320a5c14b0099051e0a3804c833f067c026407380e6013203ac07500990346068804c81af035c0264143828601320d2c1af0099066e0d5804c819f033c026407780ee013209cc139009904de09b804c828b0514026413b827601320cbc197033506860f0838a833318cc112416189e605820c9c2c303d1063e2b78302830b15bc1764119884204620bbc5670b0901b600f82de80130024036416f8aea12120aec57506d1054e2788198825f005c3fa411f85ea04ba02dc05b023d04fe2b5824a827b10b43e84135802e06ca032c2f100c902be2bc828281530a1c15d40a5885a04fa051c0590bc60ffc1bd406d819a01b204fc123015d01e64d88078803f029404f8755009a22c40ba84f3003e02a405140a5803e1f643908333009a05d4051c26302ba04d419283630c55027e09e83a5013e0614026801f014602940e181ad031e05da09ec09f030a013400f80a304c6029609a836c813f007c346809f0fd6028c0f983370532054c0c7801f0eb21bac4d580a5062a00a2052c6eb035a048c2cf873b0da60294167870906f60714427813d0bc61ae20a9c09f0e060f5400f80c302a5007e00f893111660e0a00fc16f003e05f6498857f0afa148422a41778b2e1b04014409f813e028e051851f014604c64758716814705bc02680a30f6a098c09a813082a710ac026870304c602f4098c36302a5028e014816f009a04c40c9833705220574131871705ce028c2be83630d12143c15b8618826300a40b7804d0e2e028c344815d04c60b9c1b1861900ea0c9408e813082df00a40b7842d085619b409f4173809a098c50b878d02a70a84317413581ae033c31740c7818e030439b4115892a1e92088c08512622574187815281bb0574026407b80f60b52051c32b11be1e5430a87110665015e1d983b70945015612f82ce804f20b435c401f824625743da8057035a15f4287852302e6007c062802701ba01540db827d06ba1e942b084950b220b3a013c1230afe007c0628445031e0cc4199829902fa185439d894b0da617da00fc95d02461ed402b809f02e615f429181ad0afe110c222818f05a20b5439e8561058a164400f8027022a04440be80a306620a642a7854b0aa218543b783930ba6101c10484bf04a1028e09187b500ae15f429182d10ac2143c06e8055036e09f43d2835c80ab03744ae87b500ae027c0b9857d0a46143c2bf8443088a063c1d380550e7a131418e831906b901560d68123031e031409a8561058a0b0c051880d0b4a17941ad873b0b4205f40ad87850bde0cdc20480550a9e152c2a88387120904d60918565059e071c2c840dd92ba048c3da8057013e05cc4c8804d0afe15f4291830b065a03743428443088a1024072867901c6036c0828177031e0c7418c813481bb10bc06e4177862600a20b9c18f055213cc45788b10f2a17fc30a81b704fa16ac37e409f885a04fc20c872280af05cc344857d0a1e148c4ae8991009a098c0ae82e700ae0d8c0d0809f0c3105ce15488eb066e05d40c2804d02ba015a04fc09f056d059e182804c80bf10f402f410f80321adc17b832d021e0134404875f0e7a15f405e8523029e1f5c137410f8356006435b857d0a4609bc04882f7044e043a0a6c14d00990556384806f0d7104fe35786eb08321ec43da86e6826b15043d141338aae0af41f186ea82531fec35c4121803619ea08ec1a3060d01b6079806c822f10c44ef40f9824603e40aa8918821f05cc1a5410393761a12077c9bb0e11034e081815f01250176069804c808b05cc02640298a861c7c0f8804500ba196401482c3059e1cf40d68023017a030c02682410e16039439381c50b22048408786ce808b00a4161804505a103660c889770229011602e86590052030c026871f022e0114099409983a607ec39c88d90e4d017638f805d0d1e00a4416871901321bb421e89128133017434784f700521cf405e82c3059e074c0ef882d0e320414091870512620cbc115822d0132257440e81990a42044a04cc43b041d017602e831b0051023e05e824080bb017421d4079861e167a02ec71f08e6011436782f700ba114403c804c80bb16042918258808b04a4014c71f00520114404804c808b00a438f86bb01b21a3c022865900b201741ff837b01de1c642f1808f11d601641ff837b0bc60bd404c826b07ad03be014871f00ba0b24376405d81b21a3c35d80450cb208bc2a64045808a1b3c38f802901b2205a022c71f0052036435d868f08e62024026863f11d605ca014c71f00521ed438c4029823a) (q (ReplayFast.packedGroup 6 0x4c28d81591136021415a88f3110203ca048c0270052019c022806f0c8e01740cd8147012204ec0a7417f8336099a0bdc04502f609b20b8c0771191054617b822704de0c2c01b84490ee104b600c868c804f00e4013805a81e717cc096402781e605c400980670f6a0e640134139816e01140a6814700e604e417c803704da0d0209bc2ef026e0b2a09ec2ab02fd046637586b9009e05640c140f3807203ca063c2c5018d03ce336801302e2078432b806701e60b5c09e8045016e0b5405e814d028e046403980b90dd60c8c4028080827b0294009817103c2269406182d3118a158416286eb03c213bc43e87c1027a0d5414b871b02a2228a079c65702e2019c0798045016e04040098067017a035c06787f7029f14ac31040f382e2004c061839a819b0334079814e82e305c43f8419780261ed402dc02900b61b320b8c039002613a40b84175819e035c3174171800a00a20b4c0cf01ae1882069c0130052159c274851b00ce123429e828501a622720b2c2430025050e0b8840e826300d40858300825b15cc386858880db01b432b40b18ace0b0c04c80ab016104ae002868c823f0514180406983c213bc034410f82ea0402083c0db020e1fb2080c18d119101a60b280688107020c35c407d808a01f2076c045044e029a06ec19f0255035602e82d880fb0bcc0964071905a004a033c51f002500e63da80138e2e004c404871700ce037401c88eb00b30bc418f8287009a272c0d340398262016403380dd00721b2202cc0670e2e004c37380dd00b21b2400c8655018602942bf874305a2114c22582c505aa0dd418f8229050e164402681751355016602c806782621adc009806712da1952033c6b701ba1c5c014807d050e043a01cc01f0caa0bd40338995087e03b403880390c32035408f40ed833a068c30c405981ba1c5c373801f0caa016417a82d70452004c2ae82bf0f220c2c31182e901b605a206ec6890e2e1c14009407d81161b22009c13100fa004c0148717003e195404586b701ba1a2402c88ed0a7615fc4ae8861089a0eac3c040dd8e2e0aa4186407d80fa11cc009407d8d9201f40d2819f006a09b4022803702160c040a28143043a09a4298407d8d92065c3648045068e01f4136823b035d004e06e8012809b089c1788340802706b436480b7008a01340e9807d002608ec180813912f219b4136807706820994076821d05f207240d58101067501f603e80cf01ae18620d6c6c9016e065e022803705fa07a20bdc13903bd013602680dd803e074c32a407d81ba051c0a6813b02f5013636480b701ba25e403b804d05fa04e403e4191885621fc2d185e90f8202744d3871b06b6065c1dd892a831b01dc0a6417b80ea18620b1c4dd0a7a0af2096c361033e069413683288257069401a4117883a23ba068c5af0a4a14542f9402d81ca036c16d8203005a17ac38487e306ee0a2c37540c1803e1b1204ec04f02a5024603a80d1029900be37583e3084e00bc04880830d9a007c1d5818d0fc21cfc32b847f0532057c04e402f8dd6012c35c82c3005e1b3400f83ab031a081c168830f0cae02f404e402f8d7225b40178656813b08d42d185e9025500be37582f7005e26f404e402f805e1ae416183e30096045c39e86c3003a030416781d70b42165c2f4817b02570f8c213804b0e5607bc28683710e11045e17b809d88e60962048c6eb084e020c366801f031a195c06a80cd0fd609ac317408380320bc432b83d90c59012e02584f10dd613a438b84f301ea1a32025c4dd09d21c5c27886eb010613cc3468657003e1b3402584390e6a277a041c4f10dd613cc34684e90e2e137426980830c7a1c2407a8657003e1b3403286b9083e13341af83fb019e13e2041c4f10dd613cc34684e90e2e03d432b80830113007c36640838cae1374279868d09e21bac274871709a6020c32b82190d72084c0fc87ab0c5e033c08b820d0e11020e26e84f30d1a012c463402f80321e7c35c40058e2e016c00281250d9a0794113802f05860a1c35c82f113a226cc18f821502560d02017c6cd03ca089c0e886eb05a202f401786570186020c17886b9011201bc4008708811310e41fb408383ca201c16880bd044e020c23980b7029a0d0403980368107201c030c34b0686069401b402f8dd608a4366886d00320bdc033849d0d720d24037809c800b016c366802f00960014167404b85860182002c02f000a0ffc38b81e702460e040258657035a07642d085ef06ee16540f2805b0d9a0b4405e80c3100e04644e782b30d72055c386873b0ee209fc2c34005805e012c32b87170452016c3668709000a018615986b8800b06b416187fb0fe6039447c81d9062e1c9c00288b680971c5c02d86cd00320bdc35c82c30e7a1d1c05e8227050e0964286870900de06e40488340805f0e0438b805b0d9a018435c82c30e7a1d1c16780bd03a2012c143865709aa1c2421984b9011200d4017830680971c5c16182cf03b21d1c39e848d06aa0e0402d86cd014a06b4061859b0b2a201c04187090fe60dc4072804b0e19020e06180bd058612341c0812307fe020c386811903220f9412385b0823310bc05b80f1805e0532041c3ff058612340478123024e16c2030c71700b61b34178831f0105016e38b801f0cae13a404586b9025a1a3402c82f507fe01840fe848d007a) (ReplayFast.packedGroup 6 0x18e41580d9023e09c407b400b8002001400586a9101215fc4ae8861089a0c540e386b311da0eac496400b800a0004404806f038e022c3624005800205e400f86a90d9a03dc4158733022d0006000800500160744094400b8d72068408f88230d19001635c82c30e962324050819080030014005806303a61c14000867880c7002c0028473101201740cd88eb008a018c0c481f1029d018e08086ad00c6202409182b501da19e402fc085126206fc3a08127003a214a005c005028200144758809033601740378045031a240421980150285000608f80010af90016002800b0d720b0c3a5865702021bac02f8061914a1a3202fc11f022e01b402f825680b7047c08b808d00d9002e475800580b61ae432b804b000a07440c987390d1a02fc43d80b0800b1ae432b804b02020294005800501860184346809901560462030c11f00e205fc062862e80170404375804b0cae070c005868d02b202ac097850f027a02c437880bf0f81001632b8101014a1bac02586b9065a05d40cc868d02b20264055813900de055c43780050e120dbc434810713d1002e005822700d5016e03081d100b615f42908513059e0b544c880c680b7018400b81d10e6601d402d83fb017a1ce40b4407580c2064c00b80570d36033c03a813880c3067403f80610e6604ba06cc733008502a627986d680ff15fc229807f0c8625b433c40618142018203ac2f908e6034c054406180c206740d084d30082143c0cb80450246036405b820b0db201d405e840302d2035c16187390c261874072896280eb18ac03a814c81b30be423983fb023602f4201816901ae10a41f180f901b201bc05a861310d20f120d0c0a100d90676399817e80d7047c313824900d6151a0ccc0a102c9018635881370202042c0b2806704aa070417c8015005610e4404847300c1065e06783fa8323019c020403f85fe00fc1108546800306dc0004005800a0642051c0a3000104be0978000811b02340004135826a00020c4c1890001064e0f98000830700140f7417f86ba00020bdc367000105c61408000802f005c00040e181c200020b2c33d0001052e0d48000829307b400041378d3e0002089c005022504ae2808000824f00141d440f581ea0002092c0050325047e2648000823b178c00041178ab60002087c0050c71042e1dc80008203133400040fb93be0002079c217000103c61b68000818b0c2400040b991a20002015c02b000102ce3d48000814320c40004095853a0002043c273000101ce3bc800080e31eac000406d895a0002034c00506b5019e0fb800080bf0d94000405b894e000202bc4a90001010e2558000808312bc000403d89fe000201cc547075d00d61208045016e051c0a680b900ea01cc19184d1026e18aa013c001099a0ee40e8837c802716640004005893200060cb8005006a00e4483803d05e6009c0148001002606ec40486eb006710f401940138002004c12780410e1100e601a80950009002600c82f308660b3407d80090a06243a002c035004e004c00284ef0072018c02b80430d65015e0148567004e004c00081e109de0a3c0924043802607842198846807301c4002c0350002009c00288090d71001601380290026000400284d7101204aa002c02700020b04014802700de0004050802700520004009805f007213b440480048073000401388090dd500d60008029004e00b6404806c800300b4000857d00b500b6000808700b5000603480270052004c21580350462009c009803509de01a401c802d085600a40f080010a52159c16b832d00ae010c0fa837880af004c2778027085600a402b847b022e116438486310dd6013c1a983928087004c01a84ef00d200e4033802903c200042b380b3091e127c28785070b0e0c2c02140b38be6009c00984ef085600a429485670c660664380845908c223a438485870c6209e443e86ea800300e4016803500d20b5c06280130052009c0f084ef0166269421584570c0e182c24785c3093e141c0bb88ed08ca11dc00082a6818b004c014802700d200e4033803503c213bc05989a50856159c022845d024e0c2c021850f03aa22f44a080bd018a0d5c0878918808701140b880d3029a05ec0ba823b04390006000804311c1021e28d8012805b01a401380290026159c21580390d720b0c47c803509de07844d280b113d200b40434035802600e4014868d006a135c002403580721a34033804502e20ce40ba81010296067c0d2813b006a0ce408e862a81a701140cf81a504da00dc01a810b023e0872048c19f04d901a6079806900ce05fa034c091065a03c432b806901a503c604880290ade019c02280270336017403480f100de0594161868d0e120bdc1378433061620e2078c06701e2009a034c0910026052403486b88293024441780128123024404a80f380ce100c03380450292067c0d2826d006a042c13487da812b019c1c240918246024432b86470052009c0378651002603cc32684ed084e02520a4c18d0fb5025601480270026146c1f182b5016a021407c80950aa503ce0a480268123019c048802701e603c6078867881e7019c013802900de062c078c47301d9024604886570052159c009864709de03ca048c19b0122019c022802700e21acc02e8433029203c2079c2c30026078428d80f308320682079c029004e)))) (q (q (ReplayFast.packedGroup 6 0xde2e885210be500ae0008013002e0ffc36c856909ba14f401586570dd60dc434082850986036c072830b03f2122435c402b8002005c00980050a7a2274233802b12620afc2fa85cd006e016400086470d5a030c465816e806f00042b48125040a0452015c00100260ffc36c889d08d2119c29e856909ba161c185832d016e0114026802b0c8e1ab41b8868102de130c06f849504fa1f2c2ef809b135500ae000853d09ba0cb401585130a4211542bf4017800a005c0dc80370d0a0dac01d88eb0e1100de01b800111d6004c0088993015a1ae201bc1b9006e04b434686b90077064c1438150806f074c016c0010a7a15a42c3889d132224c415f802c806b0004142830b050e09ba00bc005006a00dc00b8708806f000432886850a7a0a140bb815f006e25b402c86b2806f0004196828506161a14113819309ba14f405b8045009a1acc015850f03d601dc4804035800a00ce21780b2805b057c16e40178002148c0b18285113a15ec14982a502be110c2d1846a800b00140144015806e0002004c00104f20a12003c001039a157c0ae40058012001400080130022264c07788eb006500160038009005a000400984df001e0014375865701de1a3401a87d30a1e005c00a4005800215bc29e801311da1614042800502061b8c4848a010a2624aa002c0010ade14f42c2845908e6004c36a8809050a0c2c04280050022105c06d80ff04da0d1c06e8275026a00f4495850f002a00ea01ec0010ade14f42c28465049a137c326867f006a27a428987008067000400982f30022264c01988090dd606ec384403388e601f2016c0010012001c00984df006600b432b868d009e076c11c831f01e207e417780bd107d00b601681db05aa02f4078402d873e190a00ac01300ea00b405e8403019e18141a687c1009e005418f88968077004c09780750076184c22081c4807701d401680cf0c25005e00b8042805b0004008807500e218aa003c009003200b4003800880671bac1cf864c80130024019803b0002041440486b90d1a01bc101809e807700cc004803b038e055201dc0010026137c0cd853d050a2274239830b007623ac2ab8045118500ee00083e3030a19fa019c0090066004c40486eb0cae1f4c3464033800211cc17c801300660a14022830b007602441a14009801200f440486b90d32055201ec00908e6059c0cd805d05ee029c1a2864f02d6051a01cc371030500260048001002600de404802e801311cc009803300020114142830b001200ea019c00109ba14f447581330dd61ae449582c300a900260c980dd00120514183402b816a024a009c66d0066004c012802b0cae1c243928187006e1a34014800108c2063c23f4037804a107c041402b9012009633680d50049001e0b382f11396037423980068013059c004402580020e0401280370cae1a3421584e50056076c024800b017a05d416981c301c21dcc0ee82010da61c6c44c859e80571ac4079802a806f1ac41fd80bd0e6602e201ac001031e1e3a012c149004a00ae0ba800a804b23ac01e819300e5005602b804109a62252006c095001900260d2819f006e04c2002c02d008900060148005020a000416b8009002a009407b88eb0d1a076c14d804b0e920cdc16288e3046e0e5c0fd40258296001200ac0090002001400a86cd005610ec0a5868d0ec20092015c009000a000400a86cd02961a341118172802b001400a8027887602ca00ac009000a000400a80a301d603da00ac005087a04040e8893701f50026002800105e600ac26781b5002a002421d80cd0d56009c3174009800a006434680090e120bcc3c380db027e158c3a4402b91d60052013c21f13a100560008385000b00a4002803f002a195c47581790566190c382840300690056002801f002a23ac36682b30d1a00ac37581370a1e009a015c01f0d9a0acc0304015807e001400a8081003e1b34159868d026e1bac01580c30f82036c18f82ef014207e40e58040805700d40978174802b007c01f8123000a005401586bf01ee04ac08e817f0a6e163c1bd850f09e210bc13d402b8e6600ac06182d503a201aa015c01502f600d405e80cf025e0acc1a686130c0a0d3c02087c10072074406d8064802b1ac409b810b087205940338015005500fe002803f0daa016c32b864d02f20acc3218123056a017a02dc03f0daa007c03686cd0d7e20241cf81210326016a036c03f000a0acc036839f0d1a2294375406d800a0acc01f806d0d1a1bac3e9807f0103019c464407f8dd60014159868d013a0d44020801702ea0fea038c0fd138a05b405d406d800a0acc01f86d5101201b4287857b0152113403a850f0f16007c091800505ae05c4062807080eb206406b83fa80e3184c315885111e602f415c892c80db202401f800502f601c4220837b08e6071401cc2b300da01041a68135043e00e2038c00502f62024159803f08e601ac03680cf01fa04ec05d406d802e0744309860510fa0c7c06982b080d702840204065810207e419d403f826e143c41b8005007e04dc287801f00ca15f434680278096009a01fc005026e019c0858015007d0196032857d0d99016e1f184f100b500160028028804f0a7c444802680c726c4088400b8d620fea000c00100161ae404586cc80170014000800b11d6018c35481d30afa1d84287817f0cf1) (ReplayFast.packedGroup 5 0x426e82a3066e06540c0802d06d6109c1f1881d06e21b0c29280130b3d003600782a3066e06540c089b105861fec39e81e30ce206c42d685e90b6a16940648051001a0e9c08781530dc6107422d80ae8007001c0008005002a1a3407a80110dd6109c00186b9049e0bd434580288007003c1d587fb0e7a01e401185bd0b9a03240018124800b00143668015800e006400a80170002003c458818107562574042893105521d0438085a90a7e08044978160802f001400d40158002137400a841d084e007400b867f005a081c088401591d60054003800112ba021449884dd003e002c2c980630bca00c4015867e806300041f18038805b001c000802b80621ab200fc001000e0074008824f00c61434359401d800e200407a8684802b0014003867b01ea005400b8001000a001c00783e309ba24c4042895d0bf6164c2df85cf0bca060c1b880e90e7a049400e810c8033202402e4017800a001c33d80f50d7d004e2f385a900261ffc0344013801e0e3c50481e30efd003e0828006801b000415184dd061e0eac068875c80130abc0004007805200140bc800f000a00040bc8009018614f4404802d05a219b42b0816f000d0026002800902f223ac0074009800a05e40048005003e0482004c001000a05e40078229001219b400880a5000e007c00280010ade14f426e817708b20a1400682d704b603042b8837102de14e426180cb092a15ec13e80370411003600280010d52003406080e50d0100260028179003e0014000853d11da030426e817708ca116411480130022001c20b83e301b6155c2c680090bb5004e002814903662002007c00501110036002808f039d001e002801f0d7d00160148001000a0cb400b84e5000e003429e80e7001e0a7c0ed8773047a155c1008097050a177c0af889c801f000429e82290732014a003c017000a003400080130cae029427285690dd6003c000804f0a7a0dc40de8007124e14e432983de801f00cc384400d802e1c14000800d113a119c002817c801b0004009801704520014007802d11d602dc019804512020034043818d019e0eb200bc0010ad2004c00b802b0a7a137401a803b0026006421086ea8033000400c84dd0ad2004c000853d0dd61ae41b88681050a0b6c2614035800a005c01588eb0372000426e853d0ad2004c01a803b8cfe10841b882850d02130c16d867905e61a2a015c01700561a34000801307fe1b6429e86570076000400986eb0d720bc4345403b8002004c07286810dd500ae47580010026005c1ff86d90ad20cb429e84dd00561a3433f86430b0e0dc42b8868102de14e426180e501c6125413e82090126)) (q (ReplayFast.packedGroup 2 0x109c0df800912a60cdc199829500160f74006891d08f90036408847508ae1034306815b0b65002e007838907220084119807a8007001c0008003002a1a3407a802e8007001c02e80050006071c005800d001e000415184dd0ad2004c0c5867f083a0dc408483e3103a204429c8391004214940894013800e) (q (ReplayFast.packedGroup 1 0x3c008800309ca15a400a805d0dd6109c0df80090d72264c384800b12660004007837107120e3c23c8047079608b403d400b8002003c1b8856909ca) (ReplayFast.packedGroup 0 0x380270002000c1118004800300140128001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470182 : (runProg 6 (evenMask 217) (s2470182,get4 s2470182 0) p2470182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h28 h30 h33 h56 h58 h60 h64 h90 h93 h106 h110 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u93 Z3138 93) 121) 125)
  have u127 := (R u125 (R u121 (R u93 Z3144 93) 121) 125)
  have u117 := (R u125 (R u121 (R u93 Z3149 93) 121) 125)
  have u109 := (R u125 (R u121 (R u93 Z3150 93) 121) 125)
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
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470182 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z924,Z2183,Z3696⟩,⟨(R u71 Z320 71),(R u7 Z1149 7),(R (R Z2461 u64 64) u176 176),Z3988⟩,⟨Z541,(R u93 (R Z1494 u89 89) 93),(R (R Z2694 u120 120) u124 124),(R Z4130 u127 127)⟩,⟨Z768,Z1818,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z768⟩⟩,⟨⟨(R u1 Z39 1),Z961,(R u60 Z2231 60),Z3868⟩,⟨(R u71 Z365 71),Z1196,(R (R Z2565 u58 58) u178 178),Z4011⟩,⟨Z581,(R u93 Z1581 93),(R u56 Z2767 56),Z581⟩,⟨Z788,Z1866,Z3327,Z788⟩⟩,⟨⟨Z141,Z1000,(R Z2274 u124 124),Z3939⟩,⟨(R u26 Z446 26),(R Z1233 u120 120),(R Z2618 u179 179),Z4068⟩,⟨Z652,Z1653,(R u56 Z2815 56),Z652⟩,⟨Z809,(R u101 Z1937 101),Z3424,Z809⟩⟩,⟨⟨Z184,(R (R Z1097 u30 30) u150 150),Z2388,Z3965⟩,⟨Z499,(R (R Z1365 u28 28) u155 155),(R u56 Z2654 56),Z4104⟩,⟨(R Z728 u143 143),(R u106 Z1753 106),(R u57 Z2927 57),(R Z728 u143 143)⟩,⟨(R u26 Z879 26),(R u56 Z2025 56),Z3611,(R u26 Z879 26)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z938 u3 3),(R Z2193 u171 171),Z3743⟩,⟨(R u71 Z330 71),(R u71 Z1167 71),(R Z2485 u110 110),Z3993⟩,⟨Z548,Z1540,(R u37 Z2706 37),(R Z4145 u126 126)⟩,⟨Z772,(R Z1839 u164 164),(R (R (R Z3234 u61 61) u64 64) u191 191),Z772⟩⟩,⟨⟨(R u65 Z63 65),Z970,Z2241,Z3902⟩,⟨(R u71 Z369 71),(R u56 Z1200 56),(R (R Z2588 u113 113) u122 122),Z4035⟩,⟨Z591,(R u93 Z1590 93),Z2771,Z591⟩,⟨Z795,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3353,Z795⟩⟩,⟨⟨Z158,Z1019,Z2333,Z3945⟩,⟨(R Z462 u42 42),(R u57 Z1250 57),(R (R Z2641 u113 113) u123 123),Z4073⟩,⟨(R Z702 u110 110),Z1657,(R u56 Z2862 56),(R Z702 u110 110)⟩,⟨(R u65 Z840 65),Z1958,Z3471,(R u65 Z840 65)⟩⟩,⟨⟨Z188,Z1120,Z2401,Z3970⟩,⟨Z512,(R (R Z1390 u89 89) u123 123),(R u60 (R u56 Z2658 56) 60),Z4109⟩,⟨(R u71 Z742 71),Z1757,(R u60 (R u57 Z3001 57) 60),(R u71 Z742 71)⟩,⟨Z887,(R u56 Z2031 56),Z3641,Z887⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z945,(R Z2218 u105 105),Z3754⟩,⟨Z334,Z1182,(R u57 Z2497 57),Z4000⟩,⟨(R (R Z570 u28 28) u140 140),Z1560,(R u56 Z2754 56),(R Z4151 u126 126)⟩,⟨Z776,(R Z1843 u164 164),Z3317,Z776⟩⟩,⟨⟨(R u65 Z69 65),Z976,(R u106 Z2251 106),Z3916⟩,⟨(R u1 Z396 1),Z1209,(R Z2593 u122 122),Z4040⟩,⟨Z596,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2800 u117 117) u120 120) u126 126),Z596⟩,⟨Z799,Z1905,Z3385,Z799⟩⟩,⟨⟨(R Z162 u3 3),(R (R Z1049 u5 5) u29 29),Z2345,Z3952⟩,⟨Z477,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R Z2646 u113 113) u123 123),Z4080⟩,⟨(R u7 Z710 7),Z1712,(R u56 Z2875 56),(R u7 Z710 7)⟩,⟨Z864,(R u37 (R u7 Z1974 7) 37),Z3500,Z864⟩⟩,⟨⟨Z284,Z1127,(R (R Z2434 u109 109) u127 127),Z3975⟩,⟨Z520,Z1425,(R u60 (R u56 Z2664 56) 60),Z4117⟩,⟨(R u71 Z749 71),Z1773,(R u57 Z3011 57),(R u71 Z749 71)⟩,⟨Z902,(R u57 Z2080 57),Z3661,Z902⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z952,Z2223,Z3811⟩,⟨(R u7 Z342 7),(R u56 Z1191 56),Z2541,Z4006⟩,⟨Z575,Z1572,Z2762,(R Z4157 u127 127)⟩,⟨Z780,Z1856,Z3322,Z780⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z994 u28 28) u148 148),(R u106 Z2260 106),Z3926⟩,⟨(R u65 Z424 65),Z1220,Z2607,(R Z4048 u126 126)⟩,⟨(R u93 Z628 93),Z1634,(R u56 Z2807 56),(R u93 Z628 93)⟩,⟨Z803,(R u37 Z1910 37),Z3412,Z803⟩⟩,⟨⟨Z179,(R u93 Z1060 93),Z2382,(R Z3959 u127 127)⟩,⟨(R Z487 u90 90),Z1353,Z2650,Z4090⟩,⟨(R u7 Z720 7),(R (R Z1736 u33 33) u42 42),(R (R (R u56 Z2885 56) u64 64) u184 184),(R u7 Z720 7)⟩,⟨(R u26 Z873 26),(R u101 (R u71 Z2000 71) 101),Z3519,(R u26 Z873 26)⟩⟩,⟨⟨(R Z295 u69 69),(R u7 Z1137 7),Z2444,Z3982⟩,⟨Z526,(R (R Z1444 u90 90) u124 124),Z2676,Z4122⟩,⟨Z761,Z1799,(R u57 Z3015 57),Z761⟩,⟨Z917,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3668,Z917⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z926,Z2185,Z3701⟩,⟨(R u71 Z321 71),(R u71 Z1161 71),Z2479,Z3989⟩,⟨Z545,(R u93 Z1528 93),(R (R Z2698 u120 120) u124 124),(R Z4131 u127 127)⟩,⟨Z769,Z1822,Z3231,Z769⟩⟩,⟨⟨(R u1 Z43 1),Z964,Z2232,Z3896⟩,⟨(R u71 Z366 71),(R u56 Z1197 56),(R (R Z2567 u58 58) u178 178),Z4012⟩,⟨Z584,(R u93 Z1582 93),(R u56 Z2768 56),Z584⟩,⟨Z790,Z1868,Z3328,Z790⟩⟩,⟨⟨Z155,Z1002,(R u37 Z2278 37),Z3940⟩,⟨(R u26 Z452 26),(R u57 (R u26 Z1239 26) 57),(R Z2619 u179 179),Z4069⟩,⟨Z679,Z1654,Z2817,Z679⟩,⟨Z811,(R u101 Z1938 101),Z3425,Z811⟩⟩,⟨⟨Z185,(R (R Z1102 u30 30) u150 150),Z2389,Z3967⟩,⟨Z500,Z1384,(R u60 Z2655 60),Z4106⟩,⟨(R u71 Z733 71),Z1754,(R u57 Z2928 57),(R u71 Z733 71)⟩,⟨(R u26 Z881 26),(R u56 Z2028 56),Z3613,(R u26 Z881 26)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z940 u3 3),(R Z2194 u171 171),Z3745⟩,⟨(R u71 Z331 71),(R u71 Z1172 71),(R Z2487 u110 110),Z3994⟩,⟨Z550,Z1553,(R u37 Z2710 37),(R Z4146 u127 127)⟩,⟨Z773,(R Z1840 u164 164),(R (R (R Z3235 u61 61) u64 64) u191 191),Z773⟩⟩,⟨⟨(R u65 Z64 65),Z971,(R u60 Z2242 60),Z3906⟩,⟨Z386,(R u56 Z1201 56),(R (R Z2589 u113 113) u122 122),Z4037⟩,⟨Z593,(R u93 Z1591 93),Z2773,Z593⟩,⟨Z796,(R u101 Z1889 101),Z3359,Z796⟩⟩,⟨⟨Z159,Z1020,Z2339,Z3947⟩,⟨Z467,(R u57 Z1251 57),(R (R Z2642 u113 113) u123 123),Z4074⟩,⟨(R Z703 u110 110),Z1658,(R u56 Z2863 56),(R Z703 u110 110)⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1962 7) 37),Z3488,(R u65 Z843 65)⟩⟩,⟨⟨Z189,Z1123,Z2404,Z3972⟩,⟨(R Z514 u3 3),(R (R Z1391 u89 89) u123 123),(R u56 Z2660 56),(R Z4112 u126 126)⟩,⟨(R u71 Z745 71),(R u106 Z1758 106),(R u60 (R u57 Z3002 57) 60),(R u71 Z745 71)⟩,⟨Z891,Z2033,Z3644,Z891⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z947,(R (R Z2219 u105 105) u123 123),Z3756⟩,⟨(R u7 Z339 7),(R u56 Z1186 56),(R u57 Z2499 57),Z4002⟩,⟨(R (R Z571 u28 28) u140 140),Z1562,(R u56 Z2755 56),(R Z4152 u127 127)⟩,⟨Z777,(R Z1844 u164 164),Z3318,Z777⟩⟩,⟨⟨(R u65 Z70 65),Z982,(R u106 Z2253 106),Z3919⟩,⟨(R u1 Z401 1),Z1210,Z2594,Z4042⟩,⟨Z597,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2801 u117 117) u120 120) u126 126),Z597⟩,⟨Z800,(R u37 Z1906 37),Z3386,Z800⟩⟩,⟨⟨(R Z163 u3 3),Z1050,Z2349,Z3953⟩,⟨(R u106 Z479 106),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2647,Z4083⟩,⟨(R u7 Z713 7),Z1724,(R (R (R u56 Z2880 56) u64 64) u184 184),(R u7 Z713 7)⟩,⟨(R u26 Z866 26),(R u101 (R u71 Z1988 71) 101),Z3501,(R u26 Z866 26)⟩⟩,⟨⟨Z287,Z1128,Z2435,(R Z3978 u126 126)⟩,⟨Z522,Z1426,(R u60 (R u56 Z2665 56) 60),Z4118⟩,⟨(R u71 Z751 71),(R (R Z1787 u3 3) u33 33),(R u57 Z3012 57),(R u71 Z751 71)⟩,⟨Z903,(R (R Z2086 u33 33) u42 42),Z3663,Z903⟩⟩⟩,⟨⟨⟨Z35,Z954,Z2228,Z3823⟩,⟨(R u7 Z343 7),Z1193,Z2548,Z4007⟩,⟨Z577,(R Z1574 u29 29),(R u56 Z2764 56),(R Z4160 u126 126)⟩,⟨Z782,Z1858,Z3323,Z782⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z995 u28 28) u148 148),(R u106 Z2262 106),Z3928⟩,⟨(R (R Z436 u89 89) u105 105),Z1222,Z2613,(R Z4049 u127 127)⟩,⟨(R u93 Z631 93),Z1639,(R u56 Z2808 56),(R u93 Z631 93)⟩,⟨Z804,(R u37 Z1911 37),Z3413,Z804⟩⟩,⟨⟨Z180,(R (R Z1072 u69 69) u117 117),Z2383,Z3960⟩,⟨Z493,Z1358,Z2651,Z4092⟩,⟨(R u7 Z722 7),(R (R Z1737 u33 33) u42 42),(R u57 Z2920 57),(R u7 Z722 7)⟩,⟨(R u26 Z875 26),Z2011,Z3545,(R u26 Z875 26)⟩⟩,⟨⟨(R Z298 u69 69),(R u7 Z1139 7),(R (R Z2456 u64 64) u176 176),Z3984⟩,⟨Z529,(R (R Z1446 u90 90) u124 124),Z2677,Z4123⟩,⟨Z762,Z1813,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z762⟩,⟨Z919,(R (R (R u106 (R Z2168 u105 105) 106) u110 110) u122 122),Z3670,Z919⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z932,Z2188,Z3703⟩,⟨(R u71 Z322 71),(R u71 Z1163 71),(R Z2482 u110 110),Z3991⟩,⟨Z546,(R u93 Z1529 93),(R (R Z2699 u120 120) u124 124),Z4140⟩,⟨Z770,Z1825,(R (R (R Z3232 u61 61) u64 64) u191 191),Z770⟩⟩,⟨⟨(R u1 Z44 1),Z966,(R u60 Z2233 60),Z3898⟩,⟨(R u71 Z367 71),(R u56 Z1198 56),Z2579,(R Z4015 u126 126)⟩,⟨Z587,Z1584,(R u56 Z2769 56),Z587⟩,⟨Z791,Z1869,Z3351,Z791⟩⟩,⟨⟨Z156,Z1017,(R u37 Z2281 37),Z3941⟩,⟨(R u26 Z454 26),(R u57 (R u26 Z1244 26) 57),(R Z2620 u179 179),Z4071⟩,⟨Z680,Z1655,Z2824,Z680⟩,⟨(R u1 Z814 1),(R u101 Z1941 101),Z3427,(R u1 Z814 1)⟩⟩,⟨⟨Z186,Z1105,Z2392,Z3968⟩,⟨Z503,(R Z1388 u89 89),(R u60 Z2656 60),Z4107⟩,⟨(R u71 Z736 71),(R u106 Z1755 106),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185),(R u71 Z736 71)⟩,⟨(R u26 Z882 26),Z2029,Z3632,(R u26 Z882 26)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z943 u3 3),(R Z2195 u171 171),Z3746⟩,⟨(R u71 Z332 71),(R u71 Z1174 71),(R u57 Z2490 57),(R Z3997 u126 126)⟩,⟨Z557,Z1558,(R u37 Z2712 37),Z4147⟩,⟨Z774,(R Z1841 u164 164),(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),Z774⟩⟩,⟨⟨(R u65 Z65 65),Z973,(R u60 Z2243 60),Z3910⟩,⟨Z387,(R u56 Z1202 56),(R (R Z2591 u113 113) u122 122),Z4038⟩,⟨Z594,Z1606,Z2778,Z594⟩,⟨Z797,(R u101 Z1890 101),Z3382,Z797⟩⟩,⟨⟨Z160,Z1021,Z2343,Z3948⟩,⟨(R u106 Z470 106),(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),(R Z2643 u113 113),(R Z4077 u126 126)⟩,⟨(R Z704 u110 110),(R u101 (R u65 Z1692 65) 101),(R u56 Z2869 56),(R Z704 u110 110)⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1971 7) 37),Z3491,(R u65 Z849 65)⟩⟩,⟨⟨Z190,Z1124,Z2406,Z3973⟩,⟨(R Z515 u3 3),(R Z1392 u123 123),(R u60 Z2661 60),(R Z4113 u127 127)⟩,⟨(R u71 Z746 71),Z1761,(R u60 (R u57 Z3003 57) 60),(R u71 Z746 71)⟩,⟨Z894,Z2048,Z3645,Z894⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z948,(R (R Z2220 u105 105) u123 123),Z3757⟩,⟨(R u7 Z340 7),Z1187,(R u57 Z2503 57),Z4004⟩,⟨(R (R Z572 u28 28) u140 140),Z1563,(R u56 Z2757 56),Z4153⟩,⟨Z778,Z1846,Z3319,Z778⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z991 u28 28) u148 148),Z2256,Z3920⟩,⟨(R u65 Z415 65),Z1213,Z2600,Z4043⟩,⟨Z598,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2803 u117 117) u120 120) u126 126),Z598⟩,⟨Z801,(R u37 Z1907 37),Z3388,Z801⟩⟩,⟨⟨(R Z164 u3 3),(R u93 Z1051 93),(R Z2351 u42 42),Z3954⟩,⟨(R u106 Z481 106),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u56 Z2648 56),Z4084⟩,⟨(R u7 Z714 7),Z1728,(R (R (R u56 Z2881 56) u64 64) u184 184),(R u7 Z714 7)⟩,⟨Z868,(R u101 (R u71 Z1997 71) 101),Z3505,Z868⟩⟩,⟨⟨Z290,Z1129,Z2437,(R Z3979 u127 127)⟩,⟨Z523,Z1428,(R u56 Z2666 56),Z4119⟩,⟨Z758,(R (R Z1788 u3 3) u33 33),(R u57 Z3013 57),Z758⟩,⟨Z906,(R (R (R u106 (R Z2164 u105 105) 106) u110 110) u122 122),Z3665,Z906⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z956,(R u60 Z2229 60),Z3854⟩,⟨(R u7 Z344 7),Z1194,(R (R Z2562 u58 58) u178 178),Z4009⟩,⟨Z578,(R Z1579 u29 29),(R u56 Z2765 56),(R Z4161 u127 127)⟩,⟨Z785,Z1860,Z3324,Z785⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z996 u28 28) u148 148),(R u106 Z2264 106),(R Z3936 u126 126)⟩,⟨Z440,Z1225,(R Z2615 u179 179),Z4066⟩,⟨(R u93 Z637 93),Z1641,(R u56 Z2811 56),(R u93 Z637 93)⟩,⟨Z806,(R u37 Z1913 37),Z3415,Z806⟩⟩,⟨⟨Z181,Z1076,Z2385,Z3961⟩,⟨Z496,(R (R Z1363 u28 28) u155 155),(R u60 (R u56 Z2652 56) 60),(R Z4100 u126 126)⟩,⟨(R u7 Z723 7),(R u106 Z1749 106),(R u57 Z2922 57),(R u7 Z723 7)⟩,⟨Z876,Z2022,Z3551,Z876⟩⟩,⟨⟨(R u7 Z305 7),(R u7 Z1146 7),(R (R Z2458 u64 64) u176 176),Z3986⟩,⟨Z535,(R u125 (R u93 Z1489 93) 125),Z2683,(R Z4128 u126 126)⟩,⟨Z764,Z1814,(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190),Z764⟩,⟨Z921,(R (R (R u106 Z2169 106) u110 110) u122 122),Z3689,Z921⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z935,(R Z2191 u171 171),Z3742⟩,⟨(R u71 Z327 71),(R u71 Z1165 71),(R Z2483 u110 110),Z3992⟩,⟨Z547,(R u93 Z1534 93),(R u37 Z2703 37),Z4141⟩,⟨Z771,Z1828,(R (R (R Z3233 u61 61) u64 64) u191 191),Z771⟩⟩,⟨⟨(R u1 Z45 1),Z968,(R u60 Z2240 60),Z3900⟩,⟨(R u71 Z368 71),Z1199,Z2583,(R Z4016 u127 127)⟩,⟨Z588,Z1585,Z2770,Z588⟩,⟨Z794,(R u37 Z1875 37),Z3352,Z794⟩⟩,⟨⟨Z157,Z1018,Z2332,Z3943⟩,⟨(R u26 Z457 26),(R u57 (R u26 Z1245 26) 57),Z2630,Z4072⟩,⟨(R Z701 u110 110),Z1656,(R (R (R Z2856 u117 117) u120 120) u127 127),(R Z701 u110 110)⟩,⟨(R u1 Z821 1),(R Z1957 u110 110),Z3469,(R u1 Z821 1)⟩⟩,⟨⟨Z187,Z1115,Z2394,Z3969⟩,⟨Z509,(R (R Z1389 u89 89) u123 123),Z2657,Z4108⟩,⟨(R u71 Z739 71),(R u106 Z1756 106),(R u60 (R u57 Z3000 57) 60),(R u71 Z739 71)⟩,⟨(R u26 Z884 26),(R u56 Z2030 56),Z3635,(R u26 Z884 26)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z944,(R (R Z2217 u105 105) u123 123),Z3752⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1175 71),(R u57 Z2493 57),(R Z3998 u127 127)⟩,⟨(R (R Z569 u28 28) u140 140),Z1559,Z2753,Z4148⟩,⟨Z775,(R Z1842 u164 164),(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127),Z775⟩⟩,⟨⟨(R u65 Z68 65),Z974,(R u106 Z2250 106),Z3914⟩,⟨(R u1 Z389 1),Z1203,(R (R Z2592 u113 113) u122 122),Z4039⟩,⟨Z595,Z1614,Z2798,Z595⟩,⟨Z798,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3384,Z798⟩⟩,⟨⟨Z161,Z1022,Z2344,Z3950⟩,⟨(R u106 Z473 106),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R Z2644 u113 113) u123 123),(R Z4078 u127 127)⟩,⟨Z705,(R u101 (R u65 Z1698 65) 101),(R u56 Z2872 56),Z705⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 (R u7 Z1973 7) 37),Z3496,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z247,Z1126,(R (R Z2432 u109 109) u127 127),Z3974⟩,⟨(R Z519 u3 3),(R (R Z1393 u89 89) u123 123),(R u60 Z2662 60),Z4116⟩,⟨(R u71 Z748 71),Z1765,(R u57 Z3010 57),(R u71 Z748 71)⟩,⟨Z897,(R u57 Z2076 57),Z3651,Z897⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z950,(R (R Z2222 u105 105) u123 123),Z3773⟩,⟨(R u7 Z341 7),(R u56 Z1189 56),(R Z2511 u33 33),Z4005⟩,⟨Z574,Z1571,Z2758,(R Z4156 u126 126)⟩,⟨Z779,Z1852,Z3321,Z779⟩⟩,⟨⟨Z87,(R (R Z992 u28 28) u148 148),Z2258,Z3924⟩,⟨(R u65 Z418 65),Z1219,Z2606,Z4044⟩,⟨Z626,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2806,Z626⟩,⟨Z802,(R u37 Z1908 37),Z3390,Z802⟩⟩,⟨⟨Z178,(R u93 Z1054 93),(R Z2354 u42 42),(R Z3958 u126 126)⟩,⟨(R u106 Z484 106),Z1341,(R u60 Z2649 60),Z4088⟩,⟨(R u7 Z716 7),(R (R Z1734 u33 33) u42 42),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u7 Z716 7)⟩,⟨(R u26 Z869 26),(R u101 (R u71 Z1999 71) 101),Z3506,(R u26 Z869 26)⟩⟩,⟨⟨Z293,(R u7 Z1135 7),Z2439,Z3980⟩,⟨Z525,Z1437,(R u60 Z2667 60),Z4121⟩,⟨Z759,(R (R Z1791 u3 3) u33 33),(R u57 Z3014 57),Z759⟩,⟨Z909,(R (R (R u106 (R Z2166 u105 105) 106) u110 110) u122 122),Z3666,Z909⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z958,Z2230,Z3866⟩,⟨(R u71 Z362 71),(R u56 Z1195 56),(R (R Z2563 u58 58) u178 178),Z4010⟩,⟨Z579,(R u93 Z1580 93),(R u56 Z2766 56),(R (R Z4167 u126 126) u127 127)⟩,⟨Z787,Z1865,Z3325,Z787⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z999,Z2267,(R Z3938 u127 127)⟩,⟨(R u26 Z443 26),(R Z1231 u120 120),(R Z2616 u179 179),Z4067⟩,⟨(R (R Z647 u69 69) u109 109),Z1642,(R u56 Z2813 56),(R (R Z647 u69 69) u109 109)⟩,⟨Z808,(R u101 Z1934 101),Z3420,Z808⟩⟩,⟨⟨Z182,Z1089,Z2386,Z3963⟩,⟨Z497,(R (R Z1364 u28 28) u155 155),(R u56 Z2653 56),(R Z4102 u127 127)⟩,⟨(R u7 Z725 7),(R u106 Z1752 106),(R u57 Z2926 57),(R u7 Z725 7)⟩,⟨(R u26 Z878 26),(R u56 Z2023 56),Z3610,(R u26 Z878 26)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 Z1148 7),(R (R Z2460 u64 64) u176 176),Z3987⟩,⟨Z538,(R u125 (R u93 Z1493 93) 125),Z2689,(R Z4129 u126 126)⟩,⟨Z765,Z1817,(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190),Z765⟩,⟨Z922,Z2170,Z3691,Z922⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470182 ok2470182)
