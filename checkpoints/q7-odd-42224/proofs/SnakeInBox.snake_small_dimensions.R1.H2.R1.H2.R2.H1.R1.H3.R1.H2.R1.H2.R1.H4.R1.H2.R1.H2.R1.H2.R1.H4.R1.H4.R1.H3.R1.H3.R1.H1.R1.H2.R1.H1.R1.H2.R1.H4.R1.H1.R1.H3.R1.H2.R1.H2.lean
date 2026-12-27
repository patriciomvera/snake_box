import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2289659 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 4026826772) (lf 7986667575) (lf 141839281831940)) (node (lf 5570207763) (lf 876623) (lf 1409159) (lf 5570207763)) (node (lf 423355959239458838) (lf 14832853149) (lf 131953610063926) (lf 423355959239458838)) (node (lf 127005875314855) (lf 132506789404873) (lf 127005875314855) (lf 127005875314855))) (node (node (lf 13221601413) (lf 532541) (lf 141304358887647) (lf 13221601413)) (node (lf 10268876933) (lf 1695823) (lf 105563317338136) (lf 10268876933)) (node (lf 35736342732817) (lf 140202699579551) (lf 16107724912) (lf 35736342732817)) (node (lf 15771984035) (lf 893005) (lf 15771984035) (lf 15771984035))) (node (node (lf 92919001391241) (lf 4362567712) (lf 3178761) (lf 92919001391241)) (node (lf 1253401) (lf 6107619411) (lf 117658213859356) (lf 1253401)) (node (lf 123705863938193) (lf 876643) (lf 17047347326) (lf 123705863938193)) (node (lf 1450033) (lf 140203773485287) (lf 1450033) (lf 1450033))) (node (node (lf 1302663) (lf 1468220762757857351) (lf 3195211) (lf 1302663)) (node (lf 14698127515) (lf 999917878962077846) (lf 12886310976) (lf 14698127515)) (node (lf 303109) (lf 127558852591782) (lf 303109) (lf 303109)) (node (lf 106114751766673) (lf 1007715) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 1335431) (lf 64874877435926) (lf 8523833451) (lf 1335431)) (node (lf 1220629) (lf 1925325) (lf 13422878792) (lf 1220629)) (node (lf 10671579287) (lf 14832738461) (lf 12885549120) (lf 10671579287)) (node (lf 468400752277372964) (lf 128108541313192) (lf 468400752277372964) (lf 468400752277372964))) (node (node (lf 1122439) (lf 1581231) (lf 141304358904001) (lf 1122439)) (node (lf 30238650343447) (lf 909391) (lf 117657945423896) (lf 30238650343447)) (node (lf 53330676293657) (lf 6510329936) (lf 117661166649416) (lf 53330676293657)) (node (lf 792728653582860428) (lf 62129856929895) (lf 792728653582860428) (lf 792728653582860428))) (node (node (lf 95117487743109) (lf 1614019) (lf 3326223) (lf 95117487743109)) (node (lf 119307817394327) (lf 1810649) (lf 139648446742556) (lf 119307817394327)) (node (lf 123708011454617) (lf 59380608024644) (lf 126458870415456) (lf 123708011454617)) (node (lf 62125695639569) (lf 508967238281003088) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 3288473609) (lf 8486430125394151096454) (lf 3342667) (lf 3288473609)) (node (lf 121506840682637) (lf 15101272279) (lf 1695916) (lf 121506840682637)) (node (lf 1368103) (lf 860263) (lf 1368103) (lf 1368103)) (node (lf 132504104607913) (lf 811059) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 2483200005) (lf 101717107875993) (lf 999484) (lf 2483200005)) (node (lf 1677893637) (lf 1053962173398220994) (lf 15033491552) (lf 1677893637)) (node (lf 14966579351) (lf 69825498701911) (lf 126456722931776) (lf 14966579351)) (node (lf 6789194545579406164104) (lf 130857723322538) (lf 6789194545579406164104) (lf 6789194545579406164104))) (node (node (lf 1122313) (lf 1499311) (lf 141304291655872) (lf 1122313)) (node (lf 87421443301523) (lf 1958095) (lf 139648178307096) (lf 87421443301523)) (node (lf 106113677910173) (lf 123710025179345) (lf 14362992726) (lf 106113677910173)) (node (lf 1433647) (lf 69826438324327) (lf 1433647) (lf 1433647))) (node (node (lf 918828891648401540) (lf 4899512325) (lf 3178801) (lf 918828891648401540)) (node (lf 6789122479188201341064) (lf 1761367) (lf 11274936360) (lf 6789122479188201341064)) (node (lf 2617548835) (lf 1892455) (lf 139653412798566) (lf 2617548835)) (node (lf 97318524526761) (lf 9445818464107210014928) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 10805715085) (lf 468414498119122952) (lf 3318163) (lf 10805715085)) (node (lf 990879889489084556) (lf 15101272217) (lf 16107536496) (lf 990879889489084556)) (node (lf 30239724199971) (lf 57731273269289) (lf 30239724199971) (lf 30239724199971)) (node (lf 417827) (lf 974951) (lf 417827) (lf 417827)))) (node (node (node (lf 10000343173) (lf 101717040758936) (lf 69827176611950) (lf 10000343173)) (node (lf 10268876947) (lf 15906480325) (lf 85772107743256) (lf 10268876947)) (node (lf 35736342749209) (lf 69825364418591) (lf 1695939) (lf 35736342749209)) (node (lf 8560118009301034107016) (lf 893035) (lf 8560118009301034107016) (lf 8560118009301034107016))) (node (node (lf 84122371432581) (lf 2089119) (lf 3252619) (lf 84122371432581)) (node (lf 118208171548823) (lf 62128917192721) (lf 105563585773596) (lf 118208171548823)) (node (lf 88521223381137) (lf 9445746397716005126304) (lf 15436734566) (lf 88521223381137)) (node (lf 1450159) (lf 140203907735787) (lf 1450159) (lf 1450159))) (node (node (lf 1216014783430770704) (lf 13758931077) (lf 3227973) (lf 1216014783430770704)) (node (lf 7969822190145161576584) (lf 531476438915366934) (lf 126455112319016) (lf 7969822190145161576584)) (node (lf 2751766563) (lf 131407277777095) (lf 2751766563) (lf 2751766563)) (node (lf 132504104607919) (lf 9445818464106941382832) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 14027202705) (lf 8560262142083443769480) (lf 3219847) (lf 14027202705)) (node (lf 6375612447) (lf 14967070875) (lf 12214460470) (lf 6375612447)) (node (lf 100616656707747) (lf 860233) (lf 100616656707747) (lf 100616656707747)) (node (lf 4093943829) (lf 8523800663) (lf 4093943829) (lf 4093943829))))) (node (node (node (node (lf 1106053) (lf 1499191) (lf 1040507) (lf 1106053)) (node (lf 5570224147) (lf 1486246157188972620) (lf 12214919222) (lf 5570224147)) (node (lf 10805829787) (lf 15101305037) (lf 139650191573046) (lf 10805829787)) (node (lf 8486322024707295297670) (lf 132506789404841) (lf 8486322024707295297670) (lf 8486322024707295297670))) (node (node (lf 11074183301) (lf 4362575901) (lf 17249067231) (lf 11074183301)) (node (lf 10537312389) (lf 663631) (lf 13087473688) (lf 10537312389)) (node (lf 53330676293661) (lf 9371954918371161129118) (lf 17047249022) (lf 53330676293661)) (node (lf 130304007577771) (lf 132507057873069) (lf 130304007577771) (lf 130304007577771))) (node (node (lf 110511187435657) (lf 35738154827808) (lf 3162383) (lf 110511187435657)) (node (lf 18143619768341) (lf 5839151123) (lf 123155772080156) (lf 18143619768341)) (node (lf 123708011454621) (lf 811043) (lf 126458199326806) (lf 123708011454621)) (node (lf 35737416622121) (lf 140203773452463) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 1695903) (lf 1468229559387799623) (lf 3244363) (lf 1695903)) (node (lf 10671579283) (lf 122060287959190) (lf 1597612) (lf 10671579283)) (node (lf 95119098552483) (lf 130857387475110) (lf 95119098552483) (lf 95119098552483)) (node (lf 132504104607917) (lf 1007699) (lf 132504104607917) (lf 132504104607917)))) (node (node (node (lf 1597587) (lf 531454995955236886) (lf 8523833435) (lf 1597587)) (node (lf 1677893651) (lf 1794255) (lf 1105999) (lf 1677893651)) (node (lf 1302683) (lf 1826911) (lf 13893107776) (lf 1302683)) (node (lf 468396903785332744) (lf 131957033337000) (lf 468396903785332744) (lf 468396903785332744))) (node (node (lf 1237127) (lf 1581215) (lf 141304358772929) (lf 1237127)) (node (lf 47832447000599) (lf 1712335) (lf 123155503644696) (lf 47832447000599)) (node (lf 53330676293649) (lf 6510329888) (lf 131954818023496) (lf 53330676293649)) (node (lf 1062946280693907620) (lf 69826572574827) (lf 1062946280693907620) (lf 1062946280693907620))) (node (node (lf 95118293082253) (lf 1630403) (lf 3178773) (lf 95118293082253)) (node (lf 101715094462601) (lf 1777813) (lf 11544100904) (lf 101715094462601)) (node (lf 123708011454609) (lf 59380608024612) (lf 131956428636256) (lf 123708011454609)) (node (lf 62126769446929) (lf 508967238281003056) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 5435957257) (lf 8486466157489704943750) (lf 3227987) (lf 5435957257)) (node (lf 720662262378037388) (lf 14564384969) (lf 14362706006) (lf 720662262378037388)) (node (lf 30239321546787) (lf 7047274569) (lf 30239321546787) (lf 30239321546787)) (node (lf 132503030800529) (lf 679987) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 4630683653) (lf 106115288604825) (lf 884796) (lf 4630683653)) (node (lf 1946329093) (lf 5436448837) (lf 15436144742) (lf 1946329093)) (node (lf 1826975) (lf 53332690001951) (lf 131954281152576) (lf 1826975)) (node (lf 8560118009301034123428) (lf 1941613) (lf 8560118009301034123428) (lf 8560118009301034123428))) (node (node (lf 40133852274697) (lf 1499295) (lf 3162371) (lf 40133852274697)) (node (lf 100615582834835) (lf 1712209) (lf 92369446043676) (lf 100615582834835)) (node (lf 123705863954589) (lf 9445746397716005191888) (lf 15033172047) (lf 123705863954589)) (node (lf 3288719399) (lf 69826438291503) (lf 3288719399) (lf 3288719399))) (node (node (lf 647185) (lf 1459208065542299652) (lf 3326257) (lf 647185)) (node (lf 7969714099905612644488) (lf 52232641470535) (lf 13892911144) (lf 7969714099905612644488)) (node (lf 11208532131) (lf 4353927054535982596166) (lf 139654083887216) (lf 11208532131)) (node (lf 106114751783085) (lf 9445818464107210014896) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 10805715081) (lf 468418346611163144) (lf 3309935) (lf 10805715081)) (node (lf 990878240020267148) (lf 14564270233) (lf 17047060606) (lf 990878240020267148)) (node (lf 56628540137507) (lf 925801) (lf 56628540137507) (lf 56628540137507)) (node (lf 417811) (lf 974935) (lf 417811) (lf 417811)))) (node (node (node (lf 11074084997) (lf 1400987) (lf 69827176611934) (lf 11074084997)) (node (lf 10537312403) (lf 13758931085) (lf 92369177608216) (lf 10537312403)) (node (lf 53328528793625) (lf 140202833862875) (lf 14362894422) (lf 53328528793625)) (node (lf 11745468587) (lf 925805) (lf 11745468587) (lf 11745468587))) (node (node (lf 92918464454789) (lf 1144019870683611294) (lf 3285391) (lf 92918464454789)) (node (lf 118209782161559) (lf 123709085556881) (lf 13087506460) (lf 118209782161559)) (node (lf 106113677893785) (lf 9445746397715736690848) (lf 16107044943) (lf 106113677893785)) (node (lf 1433771) (lf 140203907735783) (lf 1433771) (lf 1433771))) (node (node (lf 1187975) (lf 918844288368394372) (lf 3211591) (lf 1187975)) (node (lf 7969822190145161560200) (lf 531472590289027094) (lf 131952670539816) (lf 7969822190145161560200)) (node (lf 303139) (lf 130857454854342) (lf 303139) (lf 303139)) (node (lf 106114751766697) (lf 9445818463007429755056) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 1204243) (lf 8560262142083443753096) (lf 10201653272) (lf 1204243)) (node (lf 2080595991) (lf 122060556427418) (lf 13893025846) (lf 2080595991)) (node (lf 127004935774371) (lf 860201) (lf 127004935774371) (lf 127004935774371)) (node (lf 4026941476) (lf 8523800631) (lf 4026941476) (lf 4026941476))))) (node (node (node (node (lf 1597573) (lf 30239925518358) (lf 1007723) (lf 1597573)) (node (lf 10403111059) (lf 1695949) (lf 12886007872) (lf 10403111059)) (node (lf 10805829783) (lf 15101304989) (lf 13087801408) (lf 10805829783)) (node (lf 1384489) (lf 128108608430249) (lf 1384489) (lf 1384489))) (node (node (lf 13221798021) (lf 499741) (lf 140754603065566) (lf 13221798021)) (node (lf 1237015) (lf 647239) (lf 109961363914776) (lf 1237015)) (node (lf 35736342700049) (lf 9371950412022486253726) (lf 13422420040) (lf 35736342700049)) (node (lf 130304007577765) (lf 132507057627309) (lf 130304007577765) (lf 130304007577765))) (node (node (lf 110512261177481) (lf 17248559265) (lf 3211535) (lf 110512261177481)) (node (lf 18143619768329) (lf 1522266157846519826) (lf 126454307012636) (lf 18143619768329)) (node (lf 106113677861009) (lf 7181492323) (lf 131955757547606) (lf 106113677861009)) (node (lf 62126769446959) (lf 1974385) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 927837191354318982) (lf 127008023060679) (lf 3260747) (lf 927837191354318982)) (node (lf 120407194820755) (lf 118761685827734) (lf 13423181896) (lf 120407194820755)) (node (lf 95119098552453) (lf 1908841) (lf 95119098552453) (lf 95119098552453)) (node (lf 132503030833297) (lf 1007667) (lf 132503030833297) (lf 132503030833297)))) (node (node (node (lf 1597603) (lf 64874877337622) (lf 999532) (lf 1597603)) (node (lf 1946329107) (lf 1925327) (lf 1695879) (lf 1946329107)) (node (lf 14966579355) (lf 53332690034775) (lf 117660629778496) (lf 14966579355)) (node (lf 468400752277356552) (lf 16040960235) (lf 468400752277356552) (lf 468400752277356552))) (node (node (lf 1368199) (lf 2089153) (lf 141303419248833) (lf 1368199)) (node (lf 47832446984211) (lf 1695943) (lf 126454038577176) (lf 47832446984211)) (node (lf 87046200935750735069642768) (lf 53332622835744) (lf 139651399532616) (lf 87046200935750735069642768)) (node (lf 1062946280693907596) (lf 69826572574823) (lf 1062946280693907596) (lf 1062946280693907596))) (node (node (lf 95118293049477) (lf 1613893) (lf 3178785) (lf 95118293049477)) (node (lf 119307280507017) (lf 14832672917) (lf 100066832859176) (lf 119307280507017)) (node (lf 8265006124671624773776) (lf 57181181870116) (lf 139653010145376) (lf 8265006124671624773776)) (node (lf 11215908654132681310224) (lf 508966138500743216) (lf 11215908654132681310224) (lf 11215908654132681310224))) (node (node (lf 3288604689) (lf 1646665) (lf 3277139) (lf 3288604689)) (node (lf 8117288054694580748428) (lf 14564384921) (lf 15033794656) (lf 8117288054694580748428)) (node (lf 30239724216359) (lf 7047274537) (lf 30239724216359) (lf 30239724216359)) (node (lf 132504104607889) (lf 549504032302579762) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 4630814725) (lf 105565532897448) (lf 2089087) (lf 4630814725)) (node (lf 10182728842672787832836) (lf 7315497029) (lf 16107233392) (lf 10182728842672787832836)) (node (lf 1318945) (lf 69825498701855) (lf 139650862661696) (lf 1318945)) (node (lf 8560081976655523119240) (lf 7584194667) (lf 8560081976655523119240) (lf 8560081976655523119240))) (node (node (lf 40134926082057) (lf 2089143) (lf 3195139) (lf 40134926082057)) (node (lf 118207768879251) (lf 62128917192781) (lf 11544002588) (lf 118207768879251)) (node (lf 106113677910169) (lf 8302034753247350751392) (lf 15034081376) (lf 106113677910169)) (node (lf 7449485359) (lf 110621361574202983892762670) (lf 7449485359) (lf 7449485359))) (node (node (lf 647199) (lf 13758963909) (lf 3350935) (lf 647199)) (node (lf 7969822190145161576596) (lf 52232641470487) (lf 117659019165736) (lf 7969822190145161576596)) (node (lf 93469629776035) (lf 4353927054535982596134) (lf 93469629776035) (lf 93469629776035)) (node (lf 132503030849709) (lf 8892402629997261095088) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 14026940553) (lf 8560262142083443769540) (lf 3252619) (lf 14026940553)) (node (lf 990879889489035404) (lf 123709622395033) (lf 105565330604086) (lf 990879889489035404)) (node (lf 56628540203047) (lf 7584161865) (lf 56628540203047) (lf 56628540203047)) (node (lf 3691405347) (lf 974903) (lf 3691405347) (lf 3691405347)))) (node (node (node (lf 13221568645) (lf 1392794) (lf 69827176546398) (lf 13221568645)) (node (lf 86321931657349) (lf 15906611405) (lf 11543969816) (lf 86321931657349)) (node (lf 53330676293663) (lf 140202833862871) (lf 15033983072) (lf 53330676293663)) (node (lf 11611234467) (lf 7584194637) (lf 11611234467) (lf 11611234467))) (node (node (lf 92919001325701) (lf 1581121) (lf 3326211) (lf 92919001325701)) (node (lf 118209782145171) (lf 132506252353737) (lf 109961632350236) (lf 118209782145171)) (node (lf 123705863938201) (lf 9445746396616225063072) (lf 16107823216) (lf 123705863938201)) (node (lf 1433767) (lf 132507192058031) (lf 1433767) (lf 1433767))) (node (node (lf 1433745) (lf 1630279) (lf 3227975) (lf 1433745)) (node (lf 10671595675) (lf 531476438915268630) (lf 139649252048936) (lf 10671595675)) (node (lf 2751766533) (lf 130857454854310) (lf 2751766533) (lf 2751766533)) (node (lf 97318390276241) (lf 1007735) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 1543675923) (lf 647245) (lf 10470088732) (lf 1543675923)) (node (lf 6375596059) (lf 15101305051) (lf 123157516910646) (lf 6375596059)) (node (lf 100617059377319) (lf 7584161865) (lf 100617059377319) (lf 100617059377319)) (node (lf 4026941460) (lf 7986798679) (lf 4026941460) (lf 4026941460))))) (node (node (node (node (lf 1204359) (lf 64874877435942) (lf 1007707) (lf 1204359)) (node (lf 84672462880915) (lf 1794253) (lf 1597575) (lf 84672462880915)) (node (lf 1319071) (lf 123709890863261) (lf 109964048269376) (lf 1319071)) (node (lf 26940786647049) (lf 132506789159081) (lf 26940786647049) (lf 26940786647049))) (node (node (lf 7231862348606289805445) (lf 1581239) (lf 141304358904033) (lf 7231862348606289805445)) (node (lf 30238247673875) (lf 778319) (lf 10201194520) (lf 30238247673875)) (node (lf 53328528744465) (lf 1843297) (lf 13893173320) (lf 53328528744465)) (node (lf 130303739076749) (lf 1957999) (lf 130303739076749) (lf 130303739076749))) (node (node (lf 110512261243017) (lf 1153027619828400288) (lf 3244303) (lf 110512261243017)) (node (lf 17593863946248) (lf 14832836805) (lf 131951865233436) (lf 17593863946248)) (node (lf 123705863905425) (lf 7315677253) (lf 139652339056726) (lf 123705863905425)) (node (lf 62126769446953) (lf 62129856946257) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 1187857) (lf 7896134315035445444742) (lf 3293515) (lf 1187857)) (node (lf 1286173) (lf 122060220711062) (lf 1409103) (lf 1286173)) (node (lf 92370051022980) (lf 7584161895) (lf 92370051022980) (lf 92370051022980)) (node (lf 106114751733905) (lf 811091) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 873787397950718084) (lf 101167352037526) (lf 8188166204) (lf 873787397950718084)) (node (lf 1946361877) (lf 1925339) (lf 14362402902) (lf 1946361877)) (node (lf 1302679) (lf 69825498701915) (lf 123158187999296) (lf 1302679)) (node (lf 101716168335497) (lf 15906726059) (lf 101716168335497) (lf 101716168335497))) (node (node (lf 1630343) (lf 17114341551) (lf 141304291786976) (lf 1630343)) (node (lf 47832447049751) (lf 1827023) (lf 131951596797976) (lf 47832447049751)) (node (lf 88521357631641) (lf 6510215200) (lf 14362001487) (lf 88521357631641)) (node (lf 1062946280693858444) (lf 69826572574767) (lf 1062946280693858444) (lf 1062946280693858444))) (node (node (lf 112711552966797) (lf 5167980613) (lf 3211559) (lf 112711552966797)) (node (lf 119309428072601) (lf 120960776175764) (lf 105564391079976) (lf 119309428072601)) (node (lf 8265006124671624741008) (lf 59380607778852) (lf 131956831289446) (lf 8265006124671624741008)) (node (lf 11216124826914795094032) (lf 141303419347177) (lf 11216124826914795094032) (lf 11216124826914795094032))) (node (node (lf 5436088337) (lf 468418346611163204) (lf 3342675) (lf 5436088337)) (node (lf 990879889489084564) (lf 15101272265) (lf 15436447846) (lf 990879889489084564)) (node (lf 56628540153895) (lf 7047274569) (lf 56628540153895) (lf 56628540153895)) (node (lf 450611) (lf 1040503) (lf 450611) (lf 450611)))) (node (node (node (lf 9463472261) (lf 105565532897432) (lf 572024230805094494) (lf 9463472261)) (node (lf 86321931657363) (lf 14027432133) (lf 17046757502) (lf 86321931657363)) (node (lf 35736342749213) (lf 69825364451415) (lf 13423370312) (lf 35736342749213)) (node (lf 8560118009301034123400) (lf 7584194667) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 9740061028098951421956) (lf 2089135) (lf 3227907) (lf 9740061028098951421956)) (node (lf 100615985504407) (lf 62128917192777) (lf 100066027552796) (lf 100615985504407)) (node (lf 123705863954585) (lf 9445746397716005191840) (lf 15435874383) (lf 123705863954585)) (node (lf 7449468967) (lf 132507192090855) (lf 7449468967) (lf 7449468967))) (node (node (lf 647215) (lf 13490495621) (lf 3178821) (lf 647215)) (node (lf 7969822186296669536392) (lf 531476438915366982) (lf 123156577386536) (lf 7969822186296669536392)) (node (lf 1351717) (lf 4353900032388126785574) (lf 1351717) (lf 1351717)) (node (lf 132503030849705) (lf 9445818464107209818288) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 11879587985) (lf 8560262138234951729288) (lf 3187075) (lf 11879587985)) (node (lf 2214846487) (lf 14967087323) (lf 13087719478) (lf 2214846487)) (node (lf 10846928735012546469922) (lf 7584161833) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 3691405331) (lf 8523800679) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 11074117765) (lf 4362575901) (lf 69826908110942) (lf 11074117765)) (node (lf 10537345173) (lf 14832738445) (lf 100065759117336) (lf 10537345173)) (node (lf 35736342732825) (lf 140202833862815) (lf 15436636262) (lf 35736342732825)) (node (lf 15772000427) (lf 7584194637) (lf 15772000427) (lf 15772000427))) (node (node (lf 110511187370117) (lf 4362567728) (lf 3350935) (lf 110511187370117)) (node (lf 7896026205551422750854) (lf 132506252353681) (lf 13892812828) (lf 7896026205551422750854)) (node (lf 106113677893777) (lf 843875) (lf 17046683727) (lf 106113677893777)) (node (lf 1958063) (lf 140203907735727) (lf 1958063) (lf 1958063))) (node (node (lf 1695889) (lf 56630687899719) (lf 3342663) (lf 1695889)) (node (lf 10537361555) (lf 122060287959238) (lf 12215222326) (lf 10537361555)) (node (lf 335909) (lf 1071984270166769830) (lf 335909) (lf 335909)) (node (lf 132503030833321) (lf 974899) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 3422724115) (lf 745551) (lf 11275395112) (lf 3422724115)) (node (lf 6375596055) (lf 123709890977949) (lf 126456051843126) (lf 6375596055)) (node (lf 127005338443943) (lf 7047028777) (lf 127005338443943) (lf 127005338443943)) (node (lf 3355738132) (lf 7986798647) (lf 3355738132) (lf 3355738132))))))
set_option maxRecDepth 524288 in
private def p2289659 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x115c1294649844a1742323c0db020a035a322c1b503660d522b5c3e90ad5190e04681fc8c8307ec1f4834c8c7f056c21b41cf82be073a31ec13f0262019231dc403083118e617582de80d701a403583cc8c5318a42074637863a109c21245b783de16da31ac1ef03f518ce0ef83d28c6307bc2d7462f87d60b6a316c3fb0bb918ae2038410861b0c4c18685728c530f841a44627840207ec048843a8beb17d40fd46258c460d2228dc15f069d06260af8188872f0e5c31241c5838a146c2b98625880a103a2ffc3670bfd188e1f0840c8c43004c04a432d856e0cb2304c21f04810e561ca86088c3f07040c8460382be180a2d2c25f06a50dc612f8370823b0474120445d82c207fa0f5c3fb09ed075e0f581d684c3098422e84628b3f0f9420c41f785820b0c2b041f583ea07dc21a437186e216941f4859e8b4b0ffc2d2461d863a0b7a30dc4030c330fec20d405180a203d20e1c1c3047d185e1d584188c2b00d41394613873e1032308c2a3054e0ca2307c2a305520f22306c0f90835182e15482a7082d18261ce84628c0f0eb41fb84168c0b0e541a0834a8a43142c2904109800a0422301c33f06da0d2a23cc4fb001a001400584788c030fe42c5457d87ee15f2291c30f062a15ca28fc0050a3d1486006800b000a11da28fc00b001a11aa084c00d001611ba05fc16d02d616ca042c109010a02fa28ec04b0351146e0e283970ae5063e0b4820b014a034c0c780d48a330f041c84423867a108c19a4443833a058c0bc81548163026405980b101a208c40208064887707c40f9843683c307842bf4343861e0c44234843b088600041a183ec816302c407180868a2f036c06882ed017d14160af84b289ef07bc10444e38336067422a8064897710dc1d08462894706b40d483a3001a00140b344918a16067c002850b033a067c0058476801f12540074487892212ea23ec47b094511e6241847888ef121423b4475891e11d2238c49308e111be23e846e88db125c236446b890211aa233c48908cd0a462468290849700bc125426b855a09aa133c2ad04cd09a6156826888ab123422a4263854a098a130c2a504c10a462438290801b00341484005800a0a42005c00b0521003e290800e8977147400744a38946003a23cc4f7001d11de282800e88eb146c00744718a3e003a237c4bb001d11b6291800e88d7138c00744678a2e003a22ac519001d092e125800e84930924007400188aa0002229c45508a50a0e2388282858b11d4162445d88ea1172230c47908c110d623c843480b311dc02c42c588d60b12223c46f0589110e23682c48507119c14140598886016221ec44700b1000621e800084eb175413a45578802155a01fc2f3007d107e1b4841e876b0aa41da45c78706171a05fc02b017d060e016818286470abc191425b8492096a192c2af064909ae125826a84cf092c1334269849609a22ffc3ad067e0d522fec3dd082110ae215831d066d17ee11285ce8bf302ac1054435886a00022fbc30b0b8115f61d6841880ef01dc2be45f587d20d2a2f9c2250b8917c61a583e903fd07960ee806483ab07940ea80648bdf0c2c20d45e1811217822f6c30b05bd0a7e14e829f035917ae11284108bd3100c206444d80b2110c23b844c8bcf029401880d28bcb100c1cd840c8bc70e4c20645e182ae158a2d5c3ef0b55177e0f7859e8bbb07bc10345db809603aa1c6c5c1092e15fa13ac27507190f661c083bb07b117661dc83a307ad175e0f7856a871b0f641ed829d071a0a4217bc2f705bd09d6124824b04e9175615882ab07b1174e15b83cc8ba316540fd45cf880610422e6c0a506160b8a2e5c163033a06a22e4c19d02a9171e0bf83bd06b917162ca81fc8b870b0418682d68b83100c20d45bf809604e407a443388ee10cc000445988ea11621e5c1b3079516f611284128b770eec1ad45b984421452234c469050516de04781fc8af7083c0de857a8b6b125c2a085928b6702a405384388b63057c2b145af81561004104445184be0d5a0e9c1e103a601920e6c1cd08a20162222c44500b116b619f83528b570fd4281446388c60a0a2d4c0bb05c9119609d80f488770a0c21d84648b4f05a41ab45a582de0d5a2d1c3e10695168615b82728b3f0ffc2b6459d87f2112e201858a84ef0e6c20740958002025421984770895075e0eb8064807f00fc12b827683b307b40ec80648b370afc19d441f867e0d2a138c403081d09be138806b04dd107620f83dd083916661ef83e50835165e1c981ac8b2b0f942084593846208cc032459181be021a230c4610505157e11b855e8b1f067410e458d827a034a2bfc2290afd162e188841a8b0f087408385868b13065c0a981988b0f06ec032458584ca0b922c1c179041d160619f8369069915fe11580648afb06e42bdc10700c915e60a480d28aef15dc0ed81df0a2515de27081e909e115d6179809901ad15ce02c8283088a11e4230457183020d82224c393082510fe02c843f089115be05880868adb05bc103456b82be07ea2b4c1290481048e09182408873000402c843508f2111221bc001087210da2b3c1ef03f9159605282088ac707bc0ff456180020a0c21b847508c5157e11c806488a3110c23b84508abb086c0d6455b828204cc0324559870606040cb4557815e0c4c16c83eb041115561b983690a9d) (ReplayFast.packedGroup 6 0xc4c16e4121843e146404981c3024110f600380df0bb601920acc59d0a19048e0d38196819f033c287851505da112c28640cf819e048a090c241022e048421e409382b2024a28cc1f30c850b260af818c824706942a640cf819e0a142e781230991024e04981fa819f069416484f3013e042c2df8663019e195c157450b8166164227dc1c10351134e002800d09a513a60a2813500c9138e1c1863289a7002c23e44bf827201920ebc1d70ab100e601c80da891b010c09c80da88f3025c23b442b85d2050c182842a87bb0e0c1dd835e873f0e7c1168478873f11e41ee83f5073d053e0708448820b03bc079810500e2053a23cc5ab044e0fbc28a83dd87ba113222ac0050016003423a4449801600140068486882f11e428043c187820d8a1efc00b001a00142384259861209621e8c3bb0c6d0f3e1dd838107a10e7e11a84f4841b00ac01782e480bf017c106410b80be042a1c6c05f0c79075e02f81d6800b017c002400b80be002a058c05f0161074e02f81d283c3017c0f0400d80be003203bc05f00ed0dde02f855e86db017c1c641d580be07521a1c05f0af5076602f81d88563017c2c342af80be164a156c05f0afd019602f80648557017c2ad42a18442144214fc39b06950a3602781a9053e008c07a428b8442138212cc0a304b20b3a142c225044212e203cc15b097500660b28195003a0064167407580ea01e40cb4109844a12e4270830106120edc290405f80be1504084822d0a1508760a8843883770e7c209405f880610341cd805e8127024c100415587c6181a02fc4e90a7a017c0aa82ab05620f540e081e30376142a0b7c21f0245017e02f8109844217f411085c5082610442ca8407080a0f7c0fd84fb00220a842ee84f702a201f425d40638c8a08fa02fc36502aa14f415582b10a1605bc2698383070e07a429c852707ae10a421685410a6a0cfc269828b051a0a1432f84e90bf60424031805f03970594339406387e201ec03180bd880617a41d083990345018e20182ad055e07bc27d80bd0c0214c202fc48d00c6017c22a84e302c606aa0d1c1cb0b8105be28581550a7a0aac158816f034614d20b7c16f079e13ec10e8531068602940dc4343855a0abc173421d8a1608b410e416f879e13ec0b4816f0a720ab41588362843b16742a041a3885a068c1eb41558a7a0db40aa41a383c613a20aac155072614f4156866f0a82068c2dd853883470fc420683e507be15b427d418b82be062a0aac4490a7a068c26984e905160ddc1a1853903be0e4c1468285083e055c0d482250212013410e80df02aa11521efc403046a15021e7c2270a150dde2698393079e0ddc0b485dd09f50dde1f883f50a72060427d423b882a08ea1a1c3830685068e274853d0726068c1ef85d5082e10a41bb44178726128c28543df8a7a0db61c9836c879f08d41bbc5e90a810db61e785e9097e1502106c10f04620192102c5e90aa506e610683df0409069e0e0823e834b08842e7418986ee168a0a9c5cd0835042e0dc85c9034e0db40ce815302aa055c08581ad07260dec2d1410b833a06e40a981550b92069c1b68009082e07040f081a500ee163c08581d506f6062407a83090be2146400645f1837614542f28512831305540ab80890be208041cd82210a25054e0dc85c9034e0db40ce816902a606a40e0837b0311172e11084f48b9305ec2e4436d8012172c20b819d035a06a41b6839302ae136c1b985a28b9707040f08670837f06b40d4839302ae0d2a0dcc1a70012163c08581bf0372172a0dfc1a7001206740df8157035207040f0815f0ce306ec26741bf834e06fc004819d06ce0e4c0d681c103c20e6c0dd851286cf0d9c2d1c5a30819147611082708947088420941bf833a087408581a70012105c0ea84a306d906ee110823e834f06740048417009e012c006857f0abe08740858593047606ec0df81a70721128e0ce800902c6147410e81bb021601921b6c1ad074a128a1b3c36706da0ddc2a7436789b60d9c26c434f87360d3a049c0930875105e070858e878f102c1878417078e0ca223cc48309f611e409f857e88f3137c0f18671090613ec2bf804b01e2157407083a5074611e20d0c1a1043919ce02681ae803f007c0754671890613ec33884df03c60e8c0cf81ad009615fa338c309060211e20cdc19b035119be20185e28c4f0884313466d889a057c110866b87ca07ea334c3a108251136110841082b305740ac8436825b113409645c982c61722333c0e101e50ede0cf83a3076e0e4217dc0e105f51996109804101a102c600380b086870ab4158835e83970a9c1a141c583960712186c2a7061902c610880b08a470a9c2914261854e09822bdc6570af5147e274851e84d700bc1354269805e09a2331c0f501de013406f846c88a3150400284508cc3067c10e465f84a205841a644518a820034005846c84c30c44187826084cf00bc13340bd817a0b9a1b5c36b067e114232ec24f04a21582087c10f041d196e11084a08cb3100c20b461f82ae187a32bc02b005a083a2bec4030af917fe1fb85fe897f0ac4157842483cb011c0cc41b983720792084c4bf0211071e11081bd838e08fa0ddc1bb037a055232ac4050732103a329c0b30ae9194605d82ed05c9193e1cd84128c9b17140ad8161011a12ea325c22508af023c2e244338866)) (q (ReplayFast.packedGroup 6 0x144421e84290bd2154221ec44b0a2208b42a8839f044e13fc21e83ad0b3a1704052854306160bb4171443d889614441138493087a13ec0f4821889f7176c27d8246887b131421e85fb0aa110f6225822d0a2107a622581e9098a16b427741e9887a112c28881e90926192c2568213058110f622585110852154421e85ce8b5b144424985db021616b423880df0136173629380ee8b5b0f141d48375074a0e8c18083de887b112c28884290aa2100c1e28225098a13bc085843d08e2178c1d4443d89de089426285110926176c114822b013610f22b4c04b0559112e225823d0541112e2258327047a10541cf80cf0ad1112e2a8844b0ad315a4256444b8b5a17440ab84ef0b2e112a2d6c16f0989165e277849300960dda225c09f092616a422581d5035e0e941d183de8abf088c08b450b880e103227dc22b03b113de11282a109de131425fc143060a042c1ba847101360bfa1bac04d0abd0d26112856681e3176c0784343813611c2183c4030aa10b2611e815f054217420d2c4010c4d04b61cd83750691041612f83428207022c18340e98516042c0d284f68037057c1bd848509c2042c00d85cd01d213dc18283090602041424884770b4601341c9839b01d606b4096851281d30dec270810b02be1734242810301d20c2418084910b4601dc2cb410389c2042c242810308ee085606f85ac82070dec0af84e1009a03cc08185a3009a12141c9839b0a2607542ae401b873e1384242801b027a12fc11b80ce8037042c0d2837b073e061427b8305019e0c24180850b092211dc11a804d042a03ac06e85170062006c27d82c889ef042c07a80ef009a037c23b42c388261044202862b0c9901ce02382ed00e50b061238145055907de16182c103ee197427b41178376045a29ac22109090fe60b4829a82ab0fe40aa419982ae15dc0cc43a98aee072a0d9c40503650d1629a810b093907161d48344822f18ac11f8241022e07122eec19f03c206b22edc22907191756335840e8b9b028c04d84768b6b0fbc15f85ef0675035e01580d681ff03fc1d645b3828e13a4067435787e6097c1b78356803f008c00f45ad80e20ac22d5c63109d516a6180866687bb06041ee459f86120c04224459985d21872200c1610c7d0b9e01782e7091d01c6079807101dd00ee01d8165004d0d0e20083428b27124c15745918a5e15ca2c7c4030c150d1e1f683470819162e085847083eb07d41f645878bc60f5223ec007000611f22acc57b02be15620bac207041205d40b985b28b0713bc085834d08e115d60b481b8868b0d141a9434381560d0a2afc0a301e9156e04d80a3090d14f601082ce868718bc2d740e781560d0c07381b8804b00941244039814200e229ac09b014611f2082c1050a4f0c24285c301069913de1d08348888f037c238434387f6167c2d7416d81ee18341f2820881fb0ebc0b6834281f703f407d8599041103e6120823f00da03e20bdc1f902f5054e1cf815282130884084435587ee0d5202fc65700bd10e608586628867026c285436b87fa0daa205c1450cc90eb61cf84f685370e7c2ee402185360082187c3e503f90c1e0f981fc823f047c30441eb83d609042b3830f0c690aae0cd82aa824b042c183411982320492096c0dd03a903e607c812c860f03bc07a80df009a003a17fc0df01de0bfc183834c861f03dc0bd421d8082036a092c1250889041606f8105010d063601a837f031906ce1cc840c8257102c08ec30f0835033e0958515019e140c2dc854d0a7e07bc0fe811d0c6a05ee00884f700fa08fc12085dd00da06cc10e412b825610ca0acc16302f60652095c0cf025613d4201858b02b20eb4286415985da0562121c001088d04ae0678243044207bc0fe862d03d6107408e8241047e18d403e812b036605440088438891b0da42d6441d85520a9c20e419b83a2066a23cc0990ab5054e0a984f6875b07bc10485cd0b810d561d68354869b037c330800a8687167c10340b5812e02d2121c5cb0b9d0086010825a834b027423c40b5816a1642073c3a702d20d7a067c1a50a2a033c2c384c880e7084405d865100e6160c2af40cf834a1454067834d013e16e40738343016613cc2ba803d0b9211b2073c09f01ce153410884970aa214f42a385350a5a011c246852701b6191c032811502fa090c0e0819109e6058c0b2846c8a6b03041b7825f0a6a029416d83eb07ce0b0c0fe81fb06ae00440a88094869b069426e85150b0e0d34264458782de15321a6c1a50b72161c136837b02be15ac0fd8201069a0d2c0f881f300260a522c3c1a50b72039c060852d06fe057c2b581fb0402197c2bfc1f103e602522bdc1fb040207c40f986208aeb084406d81390b690d561aa83e10c0d15b604c80a1090d05560aa82d88687027c10880d50a620d0a2afc5750142092a2adc0a108ed14f61088073012e14f206bc02901ad14f610880bb00e616a42c1809d0495149e059809701ad069621981a5019e100c29380bb0a7915662b5834c889703742254433834a143a049c519012501ce05d80d701aa01cc1a14295852a10ca2a0c38f08a914f62f782e28a6b14d40b784c88a6b125c29a4539858601f416d444f8c3e08fa0bbc435089e05da1f1c25f05ae0f8c20d45358422027c1578531808204e406844bf825e12fa293c58b0a19112e09780ea8387) (q (ReplayFast.packedGroup 6 0x16c10440cf873e08f410e84ab019e045c11a84fc822f0e7c11e821d0956033c11085330ace045c04484c3053a14c413541e5870e079210ec53300f3088403c4145828a087215dc16900550536175814c81b3010406c42b9875e0ac61e5829a80e701cc0018650855f130c085855a853b02941d6417b816e019202dc05b02f508160948064824b042c150800f01360492000c001053a04d40e9409d813a081210ac225042a131a102c3930409027611685128003000404e40f1800203c2156c0010b650aae00085dc854300042ed40258002009214ec00105810a4600084e883af00040eb427780020e320e9c00103a50926000824883c300040f04077800201da135c00106ed075600081d483b300040ec426980020ac2132c001055d087e00082ac80cb00040324215821613c206ec001053a013406e81d30ab9083627a8417096d01e632a81030b2a104420981fb0122101c03c415d818a0572049c3dd0125039e073809282b3056404941eb89c6024a0ebc1d7012507a61e78092837b0f4404941098212024a0ddc3b70125060e2e480928303171c049417f87b2024a0aec571012505462dd8092829b1614049412982fe024a08fc265012504561de809282270f0c04940f78302024a06bc359012503161c1809281870e1404940bf86a20e2204bc3810125023e1a8818280c30d8c049402f86be024a016c35d012500ae1b0809280530d6c04940098776024a003c35104d5000e1a88268800300a411e811307ea122c00084970a6a07aa000c001005e000c2cc848e8007044c0018001001200ac318847c80070024001800708de044c014821f018900a60048003000e00a408f8485022607bc00080090056025c23e402b85e2027c01640298226002400081ef03fa02240018007090a00a4237802b08fa023c1748060811f00240448003000e00a4237802b08fa044c10680618c62123a015c2f1005900a604480290056023c23d82f10af1016e07b8240805b00a4015858c8003030c08983f501ae0004176848f05e612240048003000e121c101806100b600bc0168029022a0894237846b013e04ec28b821308fe0dc42498129017e0f041b640bf817e03d4077804f01c20a42094c02f005a0024001800706160c4423683c1017e03d417d804f05210456061811303de00040048003000e080c030802903fa022408a846f027606f428b4115822603160f781fb02b6044c0f781fb03fa0044315851908261044202848b0975030e0048003000e121c08983f501ae0004176848f08ee155c0f7848b0a6a07f40bd81fa817f0c0418482908003044c0f78001001204540018007090e00ac173830b0655000608a848f01ae0bac244811307ea002423e814d0186158c0ab80c5014e000c003848702521214093802d00520a6c05f847f000206540ed84808003044c14d815109160d9422e81750002124c22f838304c6168424a40bf8226122c0ae80be829b044c1fa8208822b002408a40d781ae083424740d78012035c08ac47d0c62044a048c09108b9035e08981ef0012000c00380d703fa045408fc22508dd0456014802b0375035e0148009000600ac003808901a6035c112811f08dd035e014802b0112034c06b811300c2016c08a814d037b084c2eb847e822b00a4015808901a604540048003000e04ec12084768377027c069811f827614d2089c483046a125c2e782270a69025e1fa802f005616bc24782e908560b842fb84968127024c0dd8510812713bc08981e90a92024c09e809702160bfc238804d060a03d208bc2c30c69044e277823d0542024c0f485490926044c1788303037a0ddc0a382bb0845044e262811303d2152429b8117084e157c2a74117847a0a840de4113822e153c08f8215012607a42a482f10926044c0ea8277028e0cf417e83df0bb2154418385b4842b07a42a481170a9e08f41508493057e085208fc1170a9e07a42a4809305e2047c13bc23d0542124c10ac377037b173c2a8411f828e166a08bc4c5047a0a8429b8116812712b40dd85110126047c262409389de0d0c0f48549060a024c0dd82170b26050422341bb845a15440f4854909ee173a049c1e90a92085427b84d90126153c25684930592057c288842d0402023c27d84c4812707a42a4853709ee0e5c27781bd0a2209dc262862b0376024c231427783d212fc2a4421583d2152427b864f03d2152427b84ad092608541f284030aa207f4044808f098a07ec182859709de055c1558446842b153c0f4854909ee12b413b839309de077c10a8457098908560f4854909260c141a1810b088e072c10a847084ef07a42a484f7081d07e616382cd01b507a60f4854f0c9e07e415081e90926089426284ef04ee0ae41c9829d06020f7c2c1838f03c206a40ab816506cd0ae60fc82a1044a131427f84ee83930ae40e483cc84ef124c2b441f983d2153c13b839b061e07e4209430f83d215542a7839b0b4509de2a184c5087a09dc24984ef0bb6111a13bc1e90a9e0a8418782768a8707a42a7844b873616f2200c40108c502760f08246812f025c04e858a887b13bc1a184c5011217ca1a1c0a30136162a0f4c493089614440f484d902be192427784c5021610f41c985db09fe0dd41a1844689ff042c249852706120c0423883df009a1772223c10b01de0dd4223443d8896) (ReplayFast.packedGroup 6 0xda411a84f3000e113c01fc1fb0c8217d40f881f3054a0a52003c0470422194c01382d1000e05a40bc85ff08d613c41c3803e80bb0a2c1cf84cb004e0de4108820300ba0fa41f581f103e6197c21b808701ee02c4107805f021e08d40ab80a50082075c27985f505b213c418b817e80bb0e7c2658027040607f40fd801102ae056c058833f06d6097c140853900b902c6265821109c203dc02f8041034e0642039c38700e502860ef81e480e7011c15f8252804f009c10880bb041e01cc07b4027846a009c05084c109d6027c0588433021602dc23a8163009a09640b281cb035216a42a040278142130404f8211016210cc06480cd09d6042c23a804d02ca0dd40fc8026816302cc05884c081670844118809f0a6208cc03240b1846a02862fd8546810f0a041ab805d836e05da01ec3f1007a028404c80b3010e1054058805d01c608c4032403d807a028611a852c807b08ac295836907e2084420a80730a5209e4233803d0142034402e805f02d205f40ed813681a3034406d80a502aa06f2115c22b08ce09e622184e48457089c28382350a5a13940ef851d03a60e4c0e584bc83b70c441aa4155862205520c7c44d080603c42a982350a0100c601884128317063c0a3c147026f04dc032416b83a6131a078c22100b502060b382a1059101c620a82d10b3a07440e381430456087c15782d705920c9416580708027004c31884988027004c259808109720a1402d4081896a076c078821e802716742eb85b101120a140a4837b030a14140f780c107ea06f40c5816b080612d413c8013012a02041a342798806146c1a78393098e071c13c41e183c213c213bc3450931006e00d84b884370894105c4f300461322078c21300820eb414d80a502d2102c2f081908047042c0788289051e067c1a6846d009a0aac01183a302ae05942a9814f09b903c611e80f0831707bc0c585e70415074e2de864900630e841cc82250c56146401840f18216145410f804b045209dc11581d301e2086c06f80e108da0a3422840f18a2a03c4180830908a1079e0f3821e84f70e1c150827a854b0054009820085470e6c311812c850710e4279428186de169213fc14100c90546033815084fb0c4415642798456087c20c82af074e07560ea83d684eb100c1f7841a84a70a8413c401f855e007a038c0e100e107de17c82e683d3094c22c8052806300c4200405b8062016a03cc03100f1073601881f682ff00c41ca4175806215820a8c03102e90466018811881f300c407c412180620482083c031039903ce018865c81bb00c42b940ab80620a0a049c03108c101de018846880b300c421f40578062111202ac03100b1014e0188462806b12ec018c6110062107429f821d055100c601a80530062041c0a885250a760a8402a84d101e605fc179405580621494150810700a6057c2c7853f04e205fc0f481d903aa0e4c14585d480a70a0413f827d00ae015402983ef07e60bc429f4035820e0aa401a8093012e0a84166801f058601dc13a40938062149201ac2a9054e0a9415182c1037a059c29784a70a4a099c1f9837901ba0b742c78273015614fc01a84f90126134206ec37901b90aa629d815185520a8c1cd815085e7163c29f411f823e18e206ec3fd054e0a9406e42f184d21642177c3fb083105d61ff8174855b0fdc1f140fd87f603f207dc3fb01f50516109814480bb017415642eb864e10ba174c32708610b9e1938322803f0cec00f42e1866a007a16bc339003d0b5619b801e859b0ccc00f42c9867a007a0a3c147003d052e0a5801e826704cc00f4137826e007a161c2fd003d05260a4801e85830ba400f42bf85ea007a15ec331003d0abe15f801e85430af400f4271863e007a135c31b003d09a618e801e843b109c00f41d1860a007a09ec13d003d05060a0801e838f10b400f41bd85e2007a0a1c143003d059e177801e82a30dcc1e4402b823e00aa018c03106fa0e6c30740318c22007c01884d104da041c29d80c5083a14fc0de826702a100c615282a306fe045c253827300620e7c15382a5083a14fc308801f05e2059c16b82dd07d602940af81fb03fe088404485790a11059e297831d05c6029405d83ad09f1045e1bf861481bb0b5c1f380dc820f0cfc1cf836901b903ce0ef84e681bb0a941548352819f0b541f6401f89da033c26b80dd0a96007c0e38189098606ec08b859f009a0dd42d480f3020e059c0ea855c838f033c04481c709ad059e06e854b09da0e8c1d28448803f087406784d702be13b406e854b03c6033c26b86490c06130c1c9810b03a2007c0b3421d843a143a0e3c15f040213b411282ae8313057c324414f8736062206ec0dd0a1e179413540dd819e071c26b402383c206a200fc4ed0046013415080f5003e03740a741d189da07440d7421d819e19b426b41d189da012c10f414f89da03ac155814e82c707740e88064819f087426184ed019e143c0ed826902c6067411681ab0a9a08941c9827084d708b42a64269843a130c067850f044e087c27e826b0ada09a2135c4fd044a16dc255426983de0e7c067850f0aca102a10ec0cf0a1e0a84276810b0a1e076c2ad821d090e059402683750352067c2cf421d81be173208bc4ed0216121c06f852700e301c413480ee819f087425580cf042213f4110853300b707bc1cf863503fa)))) (q (q (ReplayFast.packedGroup 6 0x19e00d84ce80c708d400f405d867e057202dc39f01fe05b41964043827a000201cc09f0001008e0698000803f074c0008023003e025c02d401f8086017428a801f02de000200fc0630962027c281801f09ba0844065843304ca11b409c804b019200e4163803a80c7017428a809700c5017611385028087010c02e80970b89017604481d3000204f40e8828280a307440004041828e036c06a804102f5007e00f804381f612c200fc01f03a6030411e85b902be0dec2bd8640803f074c08040138286000600084b3003e131c282814e8003007c02e80130932089c10984b7000208b410f8245075a0bac05280768027007c2638373002602440b083e9053d004e02e822d044e010c26484b700261304160807c8087007c263805d030a0e7c1b9823d045a089c10f84c9096e019c0098043015204ac0f7807105360eb426080a5014e053425e82b700a20e7406e817102e900de1d5803680db02b415840518572041c1e6401f81b213241f7805d044e087c03684b70616004c2608051038e0b040a5801e80a3017410f8067044e12dc06c84c907de01b407f8403083202b402c805081b308b402e4077837a084c06c406d80ba08b42e084c880bb12e41108413021e12e41108655021a0e6c1d0807708a601b402e410f89720884315410d821a0a142e8410d897204341428113096e193c087411380b612e2087c4b301ee055c26380c50166064c1088063093104360c2850482170e7c095805308760e7c0d1410385da054a080c20b0a2903ee04b864b0992018c011c0230a29018e08181a500c5028611e81ef0419018e208866900c50256162805280ff003c26d406d873e0da419f823f0482191403681ce80bb0e7c1b482210b0208040fd82a503e201fc0e98435012a017408c8240800f028400340238046001a000c001000d03ce0ac800681db060c00340eb8376001a071c1eb000d00ee01d800681af066c00340d38216001a00cc019000d03460df8006819b124400340cb8886001a064c5bf000d01260248006809b013400340c7833a001a05ec1ad000d013e0278006817706ac00340b9835e001a05bc3a3000d02d60ee80068167077c00340b18bee0b7a01ac0350b79003e007816a813b16bc2a2407582d201d2025c04b000d003e057823d013a02c4003823d013a003c2938124816308f41d48006801f042c1d4800e815f063c28940ad836e0a6a018c0310c9102ae27a8027099d02a62048616812f086c2dc4093842a003a046c19f000d01be03784a0810b0e94003406f8b9e08f432d4069879a06d41e4405f87e21232006c1d5000d001600680050016092a02bc3c70a1500de15b809301ba116c131827300d200da028c11d003900de1cd85d28067078c0034017806609cc03780c6802304cc13f4007800e02cc02884e10022127402b803700be13ca003c05109c208b42798403000e137c0f780b300a21384008849d002e16bc0a984ea80fb100c0a9407182a2087a021c11b008501ae1e28577070e0f4a02bc05109c2173c02b406187360dcc3144051800e03c426f4043815203ec18a8100802f001c26f81bd058216ac24e401180fa084c2658071013e04ec00b8011059e1394126825504ae057c2c0806101a6010c0284061814a139400384df037205a407780850056053c04b84f0802f01c404f813b016e074403583090602147c04f813b016a01840d080eb002e11aa030c07d0196074403882e3045a0182043c22900c901f609d809f00e203540528007075a137a038c1bd05da01ae275859d00ad018608681f680af08b42794055879206d40834037800e137c014c02903de0fd404880bc8053029c1d6401d836610341d080768023001c26f83f5002213c41be808704da007413384eb073601c401b81bd059e093409683e907c200a41d383c905660bbc2798113028e0b8421082c8805306f400384df07ea00a4030838b0252062a01bc00709be0fd400e84eb002213c41be808700e20304151839b06fa0adc1e485d3036a142c2ce824f006e0d041da80ab08e500de127825107360df400384df07ea0adc1e485d3036a0d2c01b8329000e137c1fa82d300aa01b4197405586260c3402b840503e900de15b83c9036a09cc0358187006e110402a80af038501c619f836b04be04b40b981c5049a094416781cd037a0b6c2e180ad01e5004600e84eb0182001c26f81ef00e2159c0fd801102b6104432a840700fa0044209808d006901c6112805f051612d403884f2803b0bb413680b1010e0b3c12d801d017602dc09d8291096a08bc11285cf09e502de00384df053a034a058c2ed0162021c16740b1850e09b4176824d00420a6414b8087016202dc15184f10176032417182df0172000c0ec83d701ae0f6a064c0bb019213cc17385fb026a043407684b48193001c26f832100be08bc2eb8065028a132a05dc00709be1384145805a816f001c26f8087016e02ec02f842900b6138205dc2a309e102de27982e90bf6119425a40b181620b8409e80b383a612d2058c00709be0c2c134861b09e5021e00384df0112027c1a484b480fb025403e83ac80c71014203805280bf08b41454007844e001c0af828b0ba1017619f8062800f001c24e807909c1001e265821109c2017427280470516001c07b80c30245001e14584cb00ba1394023821109c2) (ReplayFast.packedGroup 6 0x167400040138bca0832001c0030cda004c097800280270054009814900a206f401040158312000a009c00306f6057c011818900a2004c012801504da059c01f82150032028c04d8092804b089c00181850312008c0198013047a086402280a1048e16c40e38089095e04e402440238296000a010c039003b008c00cc0a7059e027c02680df0491005e2f48000800700340014011814e027c0268128801b1794000400b8afa0002001c003000f088400840038006012c267400380fe0004059804b07de000c0de8007001a0e1c023807304f60974126825504ae005c0798249013203ac0c0800b0475005e19f83690b02055c2d381948023173c000400d8006074c0218020800f000c0de807f016608440068387008e001c329802504f50036001802705a2012c03f826700ba00340ae8221004e0304000803d055a00c41b580d9036e03e2006c02705a2099c0de8507019601040d8817d001a031408a802e801b00041bc81bd0806097c156801d04de093401a812c800701fc059800305420e1c00083ef080618ec1d385868007012c03f801100060064000806f00f2005a001c003018a0b0400083ef0806014c0068619061618ec17183a7014a15d401640038002000c160840300a600342f6861880a70b04000840302a613d200cc0c504ce0004037813f0032039c0064019800201bc06284f503de0aec0a040178a0e143408284f48023012c03f801700aa03dc062800100de02cc16080790022074c0768051003211dc04d8134802f000403783ef08060cfc1b48059027e01e428380d90cbe097c1d983b10bd20e8413a8317003a014c00b843b019d016600083ef00060b04058405584ce0572008c1d304620042025c07f000201c410f404583a6083201dc3a70c75007e17b811105bd00560e3801300a20202007c0fb023e025c17c809e800303a4000400d80f2127a004c10f023a0192000c009001a000400a816f09460e4c00782210b2a07ec0ab80b3003d005600482210c9d002600680150aee012c060800906ca0de4283804500c613d410b83f9032d002632580c10aee003c01d8507008a003c1c380230aee01541c98063073e13d410b81ef032e0024069808e80ab141c022800f070e168c0cc8063042d0116022814e8077192c01d839300c603041cf84f5042e07bc048800902a2053a004c0c500120f5407780d3040e01d40324015800200340258061030a0e6c28583730c4a168c0d9801503d2016415a8127023601541e6406180020e6c1b982b700d20adc1cd850b06e60cbc31281b3024e046c06e404b83a6012c03084a0804b16240124061801e018408380970a42033405b80db0721018601c80608097112c250803907360dcc0a2814f00c2013c05a804b012e033431180d080c305140a640598a160cbc0d981370c490036072800d00c603c4266400d81ca00040b7800c80930274280400181d2012403c800103a6014413b814f00960162000c04904420004327800f0062055202cc123014d01260e980490942018c27a81ef00b216bc286405980c613d414e81308077008c2d18625081a06cc0ab815b02c20934127840702ea01ec23b80a3009a00ec06b8146809301440008043037a0554024812d00ee003a00fc0590171000600f84cf000200c61118030803f0624000c001099e018403c849a80030004006c37b0442057c03c85588003058c03084a102be0144000850701520e4c0c681c102b202b400682c1017e04fc16b82b3022e097c00f400d815a0b2416a82af01ea050a000c051015a020415081670002048c166806501aa03840928085001902a605684a1083e002403180a909ea18c409f41638296144a0acc0010246050a030c0e5037a04b41268155015e0884030415580a2010c05680810041053e0698146829b029c02cc0d301de01620a5c15f029d051e0778064828b043c08e8142810f044c08c80868287034c032402180a206f401c80208267079c099404f820e013c053414187ea17e202cc04b00c9007618c831700b2007200fc009003d04fe03c850c827b029c09dc04b043d04e602882c10026048629e80a6819301e4110815f0ad60484064865f007d0086010812c826f0a4c0f4413581be027a072c12f099d02a6054801e8017002c072856e81f7053407d811e8267084c086824681bb093c06e40cb819611e2098c2c101520b8a097c1890035008601080a6825b00e402882ce82230b9407dc11101f504a606f8476818f031c23b4035844a0de431585eb07c2197c11286550c9214640ad8034824b02dc00640bf82ce0af41eb80bf07b502160428520817f02fc004400182660002091c141000104760978000823304c4000404b80960002026c04d0001028e0518000822704fc000410f82720002086c13b0001026e04d8000820f0c2400040df81be0002080c41505d503fe20a82e881f71054173401f884a007a07ac271003d03be11c801e81d308b400f40e1877e007a06dc3b9003d0026004801e81b30ff4140404981d20a12020c211008100ce01981e08077012401d40118022000206ac26b003d034e11b801e819308042bf81fa815b087400f40a984d2007a038c40307de071c20c83a70bd20e4c03840a781ea000204fc0ef0001013e0278000812f0c04000407d81c2000203bc24d00c101c615781ed07ad)) (q (ReplayFast.packedGroup 4 0x5cc041824280170e841cc839300020fbc001850700d60e9c02f82610cb1002600280090cda006a004c017000a000400180ff07260e6c03f800b00de00e42e7822100ce03b408480e300220454004400b800a002a006c00107de00ec071400b80f2002c27a4005844e001411e800b001a0832005c0010052000a002c227000a004c007849b001612bc13b801503ce02dc046813b0179004e002800f002608f400180190001004e000840307ee0cfc0f783ed000600042ce85e903660e84104812b01060252007c005047a057c20f85df07360832002c22700260e7c002849f093609dc00080030b3a12a400784a506f20084000840300060e6c15b805700da184c02d80370791003e0018001001e030c08c8113040a00aa002c001002608f400180050033083400c84cc800b0004001859d000a13540998101078a0072002c10d0072013c001800105da003c0908097003e001400680eb00fd006609983c50201004e009849f06f6006413b8021895e03ac00ac015010e04f200ac107012e134a009c015047a0004009837b003200760868039009e008400e809f05da01f42a280eb08a900860868039009e00042018003012e0084075800508aa0bb400f40218002040c2a2401982be00042018003073603f430286130392148c30d40158006) (q (ReplayFast.packedGroup 2 0x80c005865f001e01bc13e80aa801f00141c980030002042c03d81f3011607fc0ab80b901760134063400d800a000c033800101fe0032004c01700120da4002800f0192006a007c005073600241b4833f0002100c00180ff07de01fc2e782210b96019c0f783ed0016197c00080030b3a0fbc14d83ad0256) (ReplayFast.packedGroup 1 0x217ec00b800700120e4c002839b015e00341b4833f0006019c059801b07420e64000840301fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2289659 : (runProg 5 (evenMask 217) (s2289659,get4 s2289659 0) p2289659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h22 h26 h28 h33 h44 h46 h50 h58 h60 h62 h64 h93 h94 h95 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u31 := (R u95 Z1553 95)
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
  have u106 := (R (R (R u122 (R (R Z2998 u90 90) u114 114) 122) u124 124) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2289659 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R u57 Z3015 57),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u1 Z396 1),(R u37 Z1880 37),(R Z3902 u22 22),(R u1 Z396 1)⟩,⟨(R (R Z728 u31 31) u143 143),(R u106 Z2362 106),Z4046,(R (R Z728 u31 31) u143 143)⟩,⟨Z952,Z2679,Z952,Z952⟩⟩,⟨⟨(R u65 Z68 65),(R u62 (R u26 Z1513 26) 62),Z3245,(R u65 Z68 65)⟩,⟨(R u106 Z481 106),Z1958,Z3945,(R u106 Z481 106)⟩,⟨Z772,Z2427,Z4096,Z772⟩,⟨(R u93 Z1067 93),(R u62 (R u50 Z2770 50) 62),(R u93 Z1067 93),(R u93 Z1067 93)⟩⟩,⟨⟨Z184,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z3351,Z184⟩,⟨Z546,(R u57 Z2076 57),Z3972,Z546⟩,⟨Z799,(R u57 (R u50 Z2493 50) 57),Z4131,Z799⟩,⟨Z1182,Z2843,Z1182,Z1182⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1787 u3 3) u33 33),Z3663,(R u71 Z327 71)⟩,⟨(R u93 Z635 93),(R Z2218 u105 105),(R Z4002 u22 22),(R u93 Z635 93)⟩,⟨(R u50 (R u26 Z884 26) 50),(R (R Z2644 u113 113) u123 123),(R u50 (R u26 Z884 26) 50),(R u50 (R u26 Z884 26) 50)⟩,⟨Z1222,(R u57 Z2923 57),Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1364 u28 28) u31 31) u155 155),(R u57 Z3116 57),(R u65 Z26 65)⟩,⟨Z440,(R u101 Z1892 101),Z3916,Z440⟩,⟨(R u71 Z742 71),(R u106 Z2373 106),Z4068,(R u71 Z742 71)⟩,⟨(R (R Z992 u28 28) u148 148),(R (R Z2697 u114 114) u124 124),(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u95 (R u93 Z1581 93) 95),Z3299,(R u71 (R u65 Z115 65) 71)⟩,⟨Z499,(R u37 (R u7 Z1974 7) 37),Z3952,Z499⟩,⟨Z777,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z4106,Z777⟩,⟨(R Z1123 u94 94),Z2807,(R Z1123 u94 94),(R Z1123 u94 94)⟩⟩,⟨⟨Z285,(R u101 (R u65 Z1692 65) 101),Z3390,Z285⟩,⟨Z579,(R u122 (R u106 Z2155 106) 122),Z3979,Z579⟩,⟨Z803,(R (R (R u50 Z2562 50) u58 58) u178 178),Z4148,Z803⟩,⟨Z1201,(R (R Z2880 u64 64) u184 184),Z1201,Z1201⟩⟩,⟨⟨(R u7 Z340 7),Z1814,Z3670,(R u7 Z340 7)⟩,⟨Z693,(R u106 Z2250 106),(R Z4007 u22 22),Z693⟩,⟨Z917,(R u60 (R u50 Z2649 50) 60),Z917,Z917⟩,⟨Z1226,(R u57 Z2927 57),Z1226,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1428,(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190),(R u1 Z43 1)⟩,⟨(R u26 Z454 26),(R u101 (R Z1904 u69 69) 101),Z3926,(R u26 Z454 26)⟩,⟨(R u71 Z749 71),Z2388,Z4074,(R u71 Z749 71)⟩,⟨Z1017,(R (R Z2748 u113 113) u125 125),Z1017,Z1017⟩⟩,⟨⟨Z141,(R u95 (R u93 Z1590 93) 95),(R (R Z3313 u124 124) u126 126),Z141⟩,⟨Z520,(R u101 (R u71 Z2000 71) 101),Z3959,Z520⟩,⟨Z787,Z2466,Z4117,Z787⟩,⟨Z1129,Z2817,Z1129,Z1129⟩⟩,⟨⟨(R Z296 u69 69),(R u50 Z1728 50),Z3545,(R Z296 u69 69)⟩,⟨Z593,Z2170,Z3988,Z593⟩,⟨(R u1 Z814 1),Z2594,Z4161,(R u1 Z814 1)⟩,⟨Z1209,Z2906,Z1209,Z1209⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1842 u44 44) u164 164),Z3756,(R u71 Z362 71)⟩,⟨(R Z702 u94 94),(R u106 Z2262 106),(R Z4013 u22 22),(R Z702 u94 94)⟩,⟨Z928,Z2657,Z928,Z928⟩,⟨(R u57 (R u26 Z1244 26) 57),(R u60 (R u57 Z3001 57) 60),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1444 u90 90) u124 124),(R (R (R Z3233 u31 31) u64 64) u191 191),(R u65 Z63 65)⟩,⟨(R u106 Z470 106),(R u101 Z1937 101),Z3939,(R u106 Z470 106)⟩,⟨Z764,Z2401,Z4084,Z764⟩,⟨Z1022,(R u62 (R u50 Z2758 50) 62),Z1022,Z1022⟩⟩,⟨⟨Z178,(R u95 (R u93 Z1595 93) 95),Z3322,Z178⟩,⟨Z526,Z2031,Z3965,Z526⟩,⟨Z795,Z2485,Z4123,Z795⟩,⟨(R u95 (R u71 Z1163 71) 95),Z2834,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u106 Z1756 106),Z3635,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z597,(R (R Z2193 u44 44) u171 171),Z3994,Z597⟩,⟨(R u26 Z866 26),Z2626,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1217,Z2910,Z1217,Z1217⟩⟩,⟨⟨(R u71 Z370 71),Z1869,Z3868,(R u71 Z370 71)⟩,⟨(R u7 Z714 7),(R u101 Z2317 101),Z4039,(R u7 Z714 7)⟩,⟨Z945,(R u60 (R u50 Z2661 50) 60),Z945,Z945⟩,⟨(R u26 Z1305 26),(R u57 Z3011 57),(R u26 Z1305 26),(R u26 Z1305 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1341,(R u62 (R u57 Z3106 57) 62),(R u65 Z19 65)⟩,⟨(R u1 Z402 1),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3906,(R u1 Z402 1)⟩,⟨(R u71 Z733 71),(R u106 Z2366 106),Z4049,(R u71 Z733 71)⟩,⟨Z969,Z2680,Z969,Z969⟩⟩,⟨⟨(R u65 Z69 65),(R u62 Z1516 62),(R u95 Z3247 95),(R u65 Z69 65)⟩,⟨(R u106 Z484 106),(R u37 (R u7 Z1962 7) 37),Z3947,(R u106 Z484 106)⟩,⟨Z774,Z2432,Z4102,Z774⟩,⟨Z1106,Z2783,Z1106,Z1106⟩⟩,⟨⟨Z185,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3382,Z185⟩,⟨Z547,(R u57 Z2080 57),Z3973,Z547⟩,⟨Z800,(R u57 (R u50 Z2497 50) 57),Z4142,Z800⟩,⟨Z1187,Z2850,Z1187,Z1187⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1791 u3 3) u33 33),Z3665,(R u71 Z331 71)⟩,⟨(R u93 Z637 93),(R (R Z2219 u105 105) u123 123),(R Z4004 u22 22),(R u93 Z637 93)⟩,⟨Z891,(R (R Z2646 u113 113) u123 123),Z891,Z891⟩,⟨Z1223,(R u57 Z2924 57),Z1223,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1365 u28 28) u155 155),(R u57 Z3117 57),(R u65 Z32 65)⟩,⟨(R u26 Z443 26),(R u101 Z1895 101),Z3919,(R u26 Z443 26)⟩,⟨(R u95 (R u71 Z745 71) 95),Z2382,Z4069,(R u95 (R u71 Z745 71) 95)⟩,⟨(R (R Z994 u28 28) u148 148),(R (R Z2699 u114 114) u124 124),(R (R Z994 u28 28) u148 148),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u95 (R u93 Z1582 93) 95),Z3300,(R u71 (R u65 Z125 65) 71)⟩,⟨Z503,(R u101 (R u71 Z1988 71) 101),Z3953,Z503⟩,⟨Z778,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z4110,Z778⟩,⟨(R Z1124 u94 94),Z2808,(R Z1124 u94 94),(R Z1124 u94 94)⟩⟩,⟨⟨Z287,(R u101 (R u65 Z1698 65) 101),Z3412,Z287⟩,⟨Z580,(R u122 (R u106 Z2159 106) 122),(R Z3980 u22 22),Z580⟩,⟨Z804,(R (R (R u50 Z2563 50) u58 58) u178 178),Z4149,Z804⟩,⟨Z1202,(R (R Z2881 u64 64) u184 184),Z1202,Z1202⟩⟩,⟨⟨(R u7 Z341 7),Z1817,Z3701,(R u7 Z341 7)⟩,⟨(R Z699 u94 94),(R u106 Z2251 106),(R Z4009 u22 22),(R Z699 u94 94)⟩,⟨Z919,(R u50 Z2650 50),Z919,Z919⟩,⟨Z1227,(R u57 Z2928 57),Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1437,(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190),(R u1 Z44 1)⟩,⟨(R u26 Z457 26),(R u37 Z1906 37),Z3930,(R u26 Z457 26)⟩,⟨(R u95 (R u71 Z751 71) 95),Z2389,Z4075,(R u95 (R u71 Z751 71) 95)⟩,⟨Z1018,Z2753,Z1018,Z1018⟩⟩,⟨⟨Z159,(R u95 (R u93 Z1591 93) 95),Z3317,Z159⟩,⟨Z522,Z2011,Z3960,Z522⟩,⟨Z788,Z2482,Z4118,Z788⟩,⟨(R u7 Z1135 7),Z2824,(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1734 u33 33) u42 42),Z3551,(R u7 Z306 7)⟩,⟨Z594,Z2181,Z3989,Z594⟩,⟨(R u65 Z840 65),(R Z2615 u179 179),Z4164,(R u65 Z840 65)⟩,⟨Z1210,Z2907,Z1210,Z1210⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1843 u44 44) u164 164),Z3824,(R u71 Z365 71)⟩,⟨(R Z703 u94 94),(R u106 Z2264 106),(R Z4016 u22 22),(R Z703 u94 94)⟩,⟨Z932,(R u60 (R u50 Z2658 50) 60),Z932,Z932⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u60 (R u57 Z3002 57) 60),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u95 (R u93 Z1487 93) 95),(R (R (R Z3234 u31 31) u64 64) u191 191),(R u65 Z64 65)⟩,⟨(R u106 Z473 106),(R u101 Z1938 101),Z3940,(R u106 Z473 106)⟩,⟨Z765,Z2411,Z4088,Z765⟩,⟨(R u93 Z1051 93),(R u62 (R u50 Z2764 50) 62),(R u93 Z1051 93),(R u93 Z1051 93)⟩⟩,⟨⟨Z179,(R u95 Z1604 95),Z3324,Z179⟩,⟨Z529,Z2052,Z3967,Z529⟩,⟨Z796,Z2486,Z4124,Z796⟩,⟨(R u95 (R u71 Z1169 71) 95),Z2837,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩⟩,⟨⟨(R u71 Z319 71),(R Z1761 u114 114),Z3644,(R u71 Z319 71)⟩,⟨Z598,(R (R Z2194 u44 44) u171 171),Z3995,Z598⟩,⟨(R u50 (R u26 Z873 26) 50),(R (R Z2641 u113 113) u123 123),(R u50 (R u26 Z873 26) 50),(R u50 (R u26 Z873 26) 50)⟩,⟨Z1219,Z2911,Z1219,Z1219⟩⟩,⟨⟨Z387,Z1870,Z3896,Z387⟩,⟨(R u7 Z716 7),(R (R Z2325 u105 105) u125 125),Z4040,(R u7 Z716 7)⟩,⟨Z947,(R u60 (R u50 Z2662 50) 60),Z947,Z947⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u57 Z3012 57),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z1362 u28 28) u31 31) u155 155),(R u62 (R u57 Z3110 57) 62),(R u65 Z23 65)⟩,⟨(R u65 Z424 65),(R u101 Z1889 101),Z3910,(R u65 Z424 65)⟩,⟨(R u71 Z736 71),(R u106 Z2368 106),Z4066,(R u71 Z736 71)⟩,⟨Z970,Z2683,Z970,Z970⟩⟩,⟨⟨(R u65 Z71 65),(R u62 (R u26 Z1519 26) 62),(R (R Z3258 u123 123) u125 125),(R u65 Z71 65)⟩,⟨Z493,(R u37 (R u7 Z1971 7) 37),Z3948,Z493⟩,⟨Z775,Z2434,Z4103,Z775⟩,⟨Z1115,Z2795,Z1115,Z1115⟩⟩,⟨⟨Z186,(R u95 Z1642 95),Z3384,Z186⟩,⟨Z551,(R (R Z2086 u33 33) u42 42),Z3975,Z551⟩,⟨Z801,(R u57 Z2499 57),Z4143,Z801⟩,⟨Z1191,Z2859,Z1191,Z1191⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1799,Z3666,(R u71 (R Z333 u69 69) 71)⟩,⟨Z638,(R (R Z2220 u105 105) u123 123),(R Z4005 u22 22),Z638⟩,⟨Z902,Z2647,Z902,Z902⟩,⟨Z1224,(R u57 Z2925 57),Z1224,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190),(R u65 Z33 65)⟩,⟨(R u26 Z446 26),(R u101 Z1896 101),Z3920,(R u26 Z446 26)⟩,⟨(R u71 Z746 71),Z2383,Z4071,(R u71 Z746 71)⟩,⟨(R (R Z996 u28 28) u148 148),(R u101 Z2729 101),(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u95 (R u93 Z1583 93) 95),Z3310,(R u71 (R u65 Z126 65) 71)⟩,⟨Z509,(R u101 (R u71 Z1997 71) 101),Z3955,Z509⟩,⟨Z780,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4113,Z780⟩,⟨(R Z1126 u94 94),Z2811,(R Z1126 u94 94),(R Z1126 u94 94)⟩⟩,⟨⟨Z290,Z1712,Z3469,Z290⟩,⟨Z581,(R u106 Z2161 106),Z3982,Z581⟩,⟨Z808,(R (R (R u50 Z2565 50) u58 58) u178 178),Z4152,Z808⟩,⟨(R Z1203 u22 22),(R (R Z2885 u64 64) u184 184),(R Z1203 u22 22),(R Z1203 u22 22)⟩⟩,⟨⟨(R u7 Z342 7),Z1818,Z3703,(R u7 Z342 7)⟩,⟨Z700,(R u106 Z2253 106),(R Z4010 u22 22),Z700⟩,⟨Z922,(R u50 Z2651 50),Z922,Z922⟩,⟨Z1228,(R (R (R u57 Z2929 57) u58 58) u185 185),Z1228,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1442 u90 90) u124 124),Z3211,(R u1 Z45 1)⟩,⟨(R Z462 u42 42),(R u37 Z1911 37),Z3932,(R Z462 u42 42)⟩,⟨Z758,Z2392,Z4078,Z758⟩,⟨Z1019,(R u50 Z2754 50),Z1019,Z1019⟩⟩,⟨⟨Z161,(R u95 (R u93 Z1592 93) 95),Z3319,Z161⟩,⟨Z523,Z2025,(R Z3961 u22 22),Z523⟩,⟨Z790,Z2483,Z4119,Z790⟩,⟨(R u7 Z1139 7),Z2832,(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z315 7),(R u106 Z1749 106),Z3613,(R u7 Z315 7)⟩,⟨Z595,Z2183,Z3991,Z595⟩,⟨(R (R Z859 u89 89) u113 113),(R Z2616 u179 179),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1212,Z2908,Z1212,Z1212⟩⟩,⟨⟨(R u71 Z367 71),Z1865,Z3854,(R u71 Z367 71)⟩,⟨(R Z704 u94 94),Z2267,Z4035,(R Z704 u94 94)⟩,⟨Z935,(R u50 Z2659 50),Z935,Z935⟩,⟨(R u57 Z1250 57),(R u60 (R u57 Z3003 57) 60),(R u57 Z1250 57),(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R Z3235 u31 31) u64 64) u191 191),(R u65 Z65 65)⟩,⟨Z477,(R u101 Z1939 101),(R Z3941 u22 22),Z477⟩,⟨Z768,Z2414,Z4090,Z768⟩,⟨(R u93 Z1054 93),(R u50 Z2765 50),(R u93 Z1054 93),(R u93 Z1054 93)⟩⟩,⟨⟨Z181,Z1606,Z3327,Z181⟩,⟨Z535,Z2054,Z3968,Z535⟩,⟨Z797,Z2487,Z4125,Z797⟩,⟨(R u95 (R u71 Z1172 71) 95),Z2839,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩⟩,⟨⟨(R u71 Z321 71),Z1765,Z3645,(R u71 Z321 71)⟩,⟨(R u93 Z628 93),(R (R Z2195 u44 44) u171 171),Z3998,(R u93 Z628 93)⟩,⟨(R u26 Z878 26),(R (R Z2642 u113 113) u123 123),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1220,(R u57 Z2919 57),Z1220,Z1220⟩⟩,⟨⟨(R u1 Z389 1),(R u37 Z1873 37),Z3898,(R u1 Z389 1)⟩,⟨(R u7 Z720 7),(R u106 Z2356 106),Z4043,(R u7 Z720 7)⟩,⟨Z948,(R u60 Z2664 60),Z948,Z948⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R u57 Z3013 57),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1363 u28 28) u31 31) u155 155),(R u62 (R u57 Z3111 57) 62),(R u65 Z25 65)⟩,⟨(R (R Z436 u89 89) u105 105),(R u101 Z1891 101),Z3914,(R (R Z436 u89 89) u105 105)⟩,⟨(R u95 (R u71 Z739 71) 95),Z2370,Z4067,(R u95 (R u71 Z739 71) 95)⟩,⟨Z982,Z2692,Z982,Z982⟩⟩,⟨⟨Z87,(R u95 (R u93 Z1580 93) 95),Z3298,Z87⟩,⟨Z496,(R u37 (R u7 Z1973 7) 37),Z3949,Z496⟩,⟨Z776,Z2435,Z4104,Z776⟩,⟨Z1121,Z2806,Z1121,Z1121⟩⟩,⟨⟨Z187,(R Z1658 u94 94),Z3385,Z187⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u106 Z2154 106),Z3976,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z802,(R u50 Z2547 50),Z4146,Z802⟩,⟨Z1200,Z2862,Z1200,Z1200⟩⟩,⟨⟨Z334,Z1813,Z3668,Z334⟩,⟨Z652,(R (R Z2222 u105 105) u123 123),(R Z4006 u22 22),Z652⟩,⟨(R (R Z914 u90 90) u114 114),(R u50 Z2648 50),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1225,(R u57 Z2926 57),Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1391 u89 89) u123 123),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R (R u65 Z34 65) u69 69)⟩,⟨(R u26 Z452 26),(R u101 Z1901 101),Z3924,(R u26 Z452 26)⟩,⟨(R u95 (R u71 Z748 71) 95),Z2385,Z4072,(R u95 (R u71 Z748 71) 95)⟩,⟨Z1004,(R u101 Z2736 101),Z1004,Z1004⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u95 Z1588 95),(R (R Z3311 u124 124) u126 126),(R u71 (R u65 Z127 65) 71)⟩,⟨Z512,(R u101 (R u71 Z1999 71) 101),Z3956,Z512⟩,⟨Z785,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z4116,Z785⟩,⟨(R Z1128 u94 94),Z2815,(R Z1128 u94 94),(R Z1128 u94 94)⟩⟩,⟨⟨Z293,(R u50 Z1724 50),Z3500,Z293⟩,⟨Z591,(R u106 (R Z2165 u105 105) 106),Z3984,Z591⟩,⟨Z809,(R (R (R u50 Z2567 50) u58 58) u178 178),Z4158,Z809⟩,⟨(R Z1205 u22 22),Z2896,(R Z1205 u22 22),(R Z1205 u22 22)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1839 u44 44) u164 164),Z3706,(R u7 Z343 7)⟩,⟨(R Z701 u94 94),(R u106 Z2260 106),(R Z4012 u22 22),(R Z701 u94 94)⟩,⟨Z926,(R u60 Z2655 60),Z926,Z926⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u60 (R u57 Z3000 57) 60),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1443 u90 90) u124 124),(R (R Z3232 u64 64) u191 191),(R u65 Z62 65)⟩,⟨Z467,(R u101 Z1932 101),Z3938,Z467⟩,⟨Z761,Z2394,Z4080,Z761⟩,⟨Z1021,(R u62 Z2755 62),Z1021,Z1021⟩⟩,⟨⟨(R Z162 u3 3),(R u95 (R u93 Z1594 93) 95),Z3321,(R Z162 u3 3)⟩,⟨Z525,Z2028,Z3963,Z525⟩,⟨Z791,Z2484,Z4122,Z791⟩,⟨(R u7 Z1148 7),Z2833,(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z316 7),(R u106 Z1753 106),Z3632,(R u7 Z316 7)⟩,⟨Z596,(R (R Z2191 u44 44) u171 171),Z3992,Z596⟩,⟨Z864,(R Z2618 u179 179),Z864,Z864⟩,⟨Z1215,Z2909,Z1215,Z1215⟩⟩,⟨⟨(R u71 Z368 71),Z1868,Z3866,(R u71 Z368 71)⟩,⟨(R u7 Z710 7),(R u101 Z2304 101),Z4037,(R u7 Z710 7)⟩,⟨(R Z938 u3 3),(R u50 Z2660 50),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u57 Z1251 57),(R u57 Z3010 57),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u26 Z1512 26),(R (R (R Z3236 u31 31) u64 64) u191 191),(R u65 Z67 65)⟩,⟨(R u106 Z479 106),(R u101 Z1940 101),Z3943,(R u106 Z479 106)⟩,⟨Z770,Z2418,Z4094,Z770⟩,⟨(R u93 Z1058 93),(R u62 Z2767 62),(R u93 Z1058 93),(R u93 Z1058 93)⟩⟩,⟨⟨Z182,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z3328,Z182⟩,⟨Z545,Z2057,Z3970,Z545⟩,⟨Z798,(R u57 (R u50 Z2490 50) 57),Z4130,Z798⟩,⟨(R u95 (R u71 Z1175 71) 95),Z2841,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩⟩,⟨⟨(R u71 Z322 71),Z1773,Z3651,(R u71 Z322 71)⟩,⟨(R u93 Z631 93),(R (R Z2217 u105 105) u123 123),(R Z4000 u22 22),(R u93 Z631 93)⟩,⟨(R u50 (R u26 Z879 26) 50),(R Z2643 u113 113),(R u50 (R u26 Z879 26) 50),(R u50 (R u26 Z879 26) 50)⟩,⟨Z1221,(R u57 Z2922 57),Z1221,Z1221⟩⟩,⟨⟨(R u1 Z395 1),(R u37 Z1879 37),Z3900,(R u1 Z395 1)⟩,⟨(R u7 Z723 7),Z2359,Z4045,(R u7 Z723 7)⟩,⟨Z950,(R u60 Z2667 60),Z950,Z950⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u57 Z3014 57),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2289659 ok2289659)
