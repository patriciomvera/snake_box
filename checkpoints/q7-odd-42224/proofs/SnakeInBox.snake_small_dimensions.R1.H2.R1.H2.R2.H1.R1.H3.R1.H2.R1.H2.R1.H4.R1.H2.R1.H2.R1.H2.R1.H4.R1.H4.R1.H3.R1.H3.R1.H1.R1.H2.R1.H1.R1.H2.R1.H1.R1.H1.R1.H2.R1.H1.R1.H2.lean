import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16107724912) (lf 155653) (lf 155653)) (lf 8412490009117514285188) (lf 128107668971721) (lf 3187075)) (node (lf 95118293082253) (lf 1062944631225090188) (lf 102157552558725185994768402) (lf 3227973)) (node (lf 702645114753925252) (lf 12349513876) (lf 140752589668568) (lf 1106046)) (node (lf 4228128799) (lf 35738356260913) (lf 62129722712165) (lf 14362706006))) (node (node (node (lf 1409359877) (lf 14362001487) (lf 1409359877) (lf 1409359877)) (lf 127005875314855) (lf 5436448837) (lf 3162383)) (node (lf 1695889) (lf 16040583343) (lf 122060287959238) (lf 3342673)) (node (lf 100615582834835) (lf 104465954168998) (lf 59380406698020) (lf 126454038577176)) (node (lf 53330676293663) (lf 140750441873584) (lf 62129856929895) (lf 123157382692916))) (node (node (node (lf 7231862348606289805445) (lf 15301640276) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 22542538801160) (lf 778319) (lf 3244321)) (node (lf 11879456909) (lf 106114751783081) (lf 6510305365) (lf 3178861)) (node (lf 17593863946260) (lf 833265998702641304) (lf 60480052543526) (lf 15033663584)) (node (lf 3615787041520735256611) (lf 97926090784102505085681668) (lf 62129856946225) (lf 126456051843126))) (node (node (node (lf 84122371432581) (lf 126459138850916) (lf 84122371432581) (lf 84122371432581)) (lf 11745468587) (lf 101553901350691461298487312) (lf 3260721)) (node (lf 1220629) (lf 3691421747) (lf 52232909938719) (lf 1409159)) (node (lf 972878684850667656) (lf 69823350956079) (lf 132506789404841) (lf 117659019165736)) (node (lf 95119098552483) (lf 7896134315035445444742) (lf 811091) (lf 13422362691)))) (node (node (node (node (lf 1161964990027153412) (lf 1597566) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 56627600613411) (lf 8560226109437932765320) (lf 3252619)) (node (lf 112710479093893) (lf 4228259887) (lf 46734747664404) (lf 3260743)) (node (lf 30238247673875) (lf 1499191) (lf 6913040483) (lf 98966247473176)) (node (lf 6375596055) (lf 35738289143856) (lf 62129722662989) (lf 16107536496))) (node (node (node (lf 4630683653) (lf 15301640271) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 7315497029) (lf 3293455)) (node (lf 1695903) (lf 62125695688745) (lf 999917878962077846) (lf 3195229)) (node (lf 118209782161559) (lf 106115288719541) (lf 129757943210180) (lf 11275567144)) (node (lf 53330676293649) (lf 680003) (lf 62129856897071) (lf 12080611380))) (node (node (node (lf 1630343) (lf 1032276) (lf 1630343) (lf 1630343)) (lf 101716168335525) (lf 1827023) (lf 3178789)) (node (lf 936845489248239752) (lf 97318390276241) (lf 8389402709) (lf 3342701)) (node (lf 84122774184073) (lf 1564843) (lf 128108608413863) (lf 1278076)) (node (lf 93469629776035) (lf 112713432342661) (lf 62129789829168) (lf 13087801408))) (node (node (node (lf 110512261111941) (lf 131956831289446) (lf 110512261111941) (lf 110512261111941)) (lf 97318390292645) (lf 132506252353737) (lf 3178813)) (node (lf 29138736029701) (lf 3691405331) (lf 105785658223678075989245982) (lf 1105987)) (node (lf 10671595675) (lf 11732417495893667069982) (lf 128108474212521) (lf 131952670539816)) (node (lf 125905692565667) (lf 44535120453701) (lf 8389500989) (lf 1695939)))) (node (node (node (node (lf 1597573) (lf 123158724870216) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 876621) (lf 3318163)) (node (lf 918828891648401540) (lf 7449600047) (lf 51682885648454) (lf 3195211)) (node (lf 47832447000599) (lf 34638307581975) (lf 6913024035) (lf 13087473688)) (node (lf 12819095707) (lf 141300197744825) (lf 13429788191944845590604) (lf 105565196386356))) (node (node (node (lf 10000343173) (lf 16107044943) (lf 10000343173) (lf 10000343173)) (lf 8486322024707295297670) (lf 14027432077) (lf 3211543)) (node (lf 2214731785) (lf 62125695639569) (lf 119311441666201) (lf 3211615)) (node (lf 6715326495144419672198) (lf 106115288719513) (lf 129757741613220) (lf 12886179904)) (node (lf 10625756967207516225552) (lf 1613893) (lf 69826438291503) (lf 13087719478))) (node (node (node (lf 40133852209157) (lf 131955757547606) (lf 40133852209157) (lf 40133852209157)) (lf 6789194545579406164104) (lf 62127843418185) (lf 3211559)) (node (lf 5570207763) (lf 132503030833297) (lf 1567320846489043020) (lf 3285391)) (node (lf 119309428007063) (lf 68723839311925) (lf 1071984270166769830) (lf 100066832859176)) (node (lf 55528894275619) (lf 1026930679425286276) (lf 141303419314353) (lf 12885590080))) (node (node (node (lf 110512261243017) (lf 16107159664) (lf 110512261243017) (lf 110512261243017)) (lf 130303739125901) (lf 8855378520966094717072) (lf 3309885)) (node (lf 10182981044251920580612) (lf 29140480991253) (lf 1843297) (lf 1695879)) (node (lf 86322065875085) (lf 12953575599) (lf 1080992019110232232) (lf 12215222326)) (node (lf 125905692598437) (lf 43985364631620) (lf 8523726910) (lf 14362894422)))) (node (node (node (node (lf 1597587) (lf 13422788680) (lf 1597587) (lf 1597587)) (lf 100616656707747) (lf 1695949) (lf 3211529)) (node (lf 1216014783430770704) (lf 11745452199) (lf 423386199232135190) (lf 3342667)) (node (lf 10256632915856673923090) (lf 34088551759894) (lf 59930162520101) (lf 10201235480)) (node (lf 14966841503) (lf 1153027620231119024) (lf 130307497500845) (lf 12080242740))) (node (node (node (lf 13221601413) (lf 1032271) (lf 13221601413) (lf 13221601413)) (lf 26940786663433) (lf 1062963875027648652) (lf 3326231)) (node (lf 5436088337) (lf 11216124835161333678096) (lf 123159866572952) (lf 3342687)) (node (lf 18143619768341) (lf 101716973658265) (lf 61029808365607) (lf 1278031)) (node (lf 3422855203) (lf 46734143692805) (lf 131957436039342) (lf 12214501430))) (node (node (node (lf 40134926016521) (lf 126458870415456) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034123400) (lf 62127843385361) (lf 3326247)) (node (lf 10134659219) (lf 132504104607889) (lf 69825498701911) (lf 3219847)) (node (lf 828746454143238280) (lf 1564735) (lf 132506789404901) (lf 109962437656616)) (node (lf 55528894275589) (lf 12027664488512367419458) (lf 8892402629997261095088) (lf 126456722931776))) (node (node (lf 7379454317793297612932) (lf 130303739076749) (lf 5704933395) (lf 3309887)) (node (lf 86321931657349) (lf 29140413874196) (lf 6510223393) (lf 15301927012)) (node (lf 86321998758028) (lf 12819292335) (lf 7315742763) (lf 13423181896)) (node (lf 99517413499013) (lf 43985364615176) (lf 17248944352) (lf 15302418532))))) (node (node (node (node (node (lf 286725) (lf 1015875) (lf 286725) (lf 286725)) (lf 8412526037914533249156) (lf 128107668906121) (lf 3195139)) (node (lf 112710479126669) (lf 1062946280693858444) (lf 5704933445) (lf 3342661)) (node (lf 810731505810817156) (lf 101167217803412) (lf 140752589668560) (lf 10470227992)) (node (lf 6375612447) (lf 35738356260897) (lf 68727060930667) (lf 15033794656))) (node (node (node (lf 2483101701) (lf 14362992726) (lf 2483101701) (lf 2483101701)) (lf 100617059360931) (lf 663629) (lf 3211535)) (node (lf 1302663) (lf 8781505959783715651750) (lf 999917878962077846) (lf 3277139)) (node (lf 118207768879251) (lf 104465954168982) (lf 55531914428452) (lf 131951596797976)) (node (lf 35736342700049) (lf 1597507) (lf 69826572574827) (lf 125356405981236))) (node (node (node (lf 1122439) (lf 15435874388) (lf 1122439) (lf 1122439)) (lf 26391030841352) (lf 909391) (lf 3277089)) (node (lf 14026940557) (lf 132503030849705) (lf 8389402715) (lf 3195245)) (node (lf 13745371906056) (lf 864792845495894168) (lf 56631426072614) (lf 15302099044)) (node (lf 11208532131) (lf 97926681079912863791333380) (lf 62129856716849) (lf 131953610063926))) (node (node (node (lf 92918464454789) (lf 131956697071716) (lf 92918464454789) (lf 92918464454789)) (lf 11611234467) (lf 123709085556937) (lf 3309873)) (node (lf 29138736029715) (lf 3557187619) (lf 69825364451359) (lf 12080701492)) (node (lf 972878684850651272) (lf 69823350956063) (lf 128108608430249) (lf 123156577386536)) (node (lf 99517145063587) (lf 8486430125394151096454) (lf 811059) (lf 13423370312)))) (node (node (node (node (lf 1106053) (lf 13893173320) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 8560262138234951729288) (lf 3260675)) (node (lf 112711552835717) (lf 7449485359) (lf 1761367) (lf 3293511)) (node (lf 47830433718291) (lf 34638307680295) (lf 7181475939) (lf 100065759117336)) (node (lf 6375858207) (lf 35738289143840) (lf 68727060930637) (lf 1409148))) (node (node (node (lf 4630814725) (lf 15302516836) (lf 4630814725) (lf 4630814725)) (lf 6715398561535624495238) (lf 893005) (lf 3326223)) (node (lf 1695919) (lf 62126769446959) (lf 122060220711062) (lf 3244381)) (node (lf 100615985488019) (lf 101717107974313) (lf 129757943210148) (lf 1409180)) (node (lf 10625612834976808763408) (lf 811075) (lf 69826572574767) (lf 12080627764))) (node (node (node (lf 1122313) (lf 123159664394326) (lf 1122313) (lf 1122313)) (lf 101716705222823) (lf 1958095) (lf 3195173)) (node (lf 1204243) (lf 132503030833321) (lf 8389402701) (lf 3211631)) (node (lf 101715094462613) (lf 1564827) (lf 131407143297191) (lf 1278078)) (node (lf 1351717) (lf 125907571875973) (lf 62129789599792) (lf 109964048269376))) (node (node (node (lf 92919001391241) (lf 15436054630) (lf 92919001391241) (lf 92919001391241)) (lf 97318390292621) (lf 123709085524113) (lf 3195197)) (node (lf 46730922074117) (lf 11289650596080848748562) (lf 123710025162911) (lf 1597575)) (node (lf 10537361555) (lf 11732696719620923834398) (lf 132506789159081) (lf 11275305000)) (node (lf 125906229436579) (lf 40136939708425) (lf 8389492796) (lf 688195)))) (node (node (node (node (lf 1204359) (lf 125357748158536) (lf 1204359) (lf 1204359)) (lf 10846928735012546469922) (lf 876611) (lf 3326211)) (node (lf 253969) (lf 11879702695) (lf 51682885648406) (lf 3244363)) (node (lf 30238650327059) (lf 34088551858214) (lf 7181459491) (lf 109961363914776)) (node (lf 14966579355) (lf 141300197744817) (lf 132507057823949) (lf 12080144436))) (node (node (node (lf 13221568645) (lf 16107823216) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 15906480325) (lf 3227927)) (node (lf 3288473609) (lf 62126769446929) (lf 123709622395033) (lf 3244383)) (node (lf 7895918115861830975622) (lf 101717107875993) (lf 1062977070777794724) (lf 1278019)) (node (lf 1335331) (lf 46734412161093) (lf 110620845065368920025317422) (lf 109963377180726))) (node (node (node (lf 40134925950981) (lf 14362312790) (lf 40134925950981) (lf 40134925950981)) (lf 8560118009301034123428) (lf 62128917192781) (lf 3227943)) (node (lf 3422740499) (lf 106114751733905) (lf 1826911) (lf 3309935)) (node (lf 101715094446217) (lf 173727132655668) (lf 127558852591782) (lf 105564391079976)) (node (lf 29139809902597) (lf 1026932878448541828) (lf 132506789224625) (lf 117660629778496))) (node (node (node (lf 6198790635083801870468) (lf 1032316) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318390243469) (lf 8855446076609906966672) (lf 3326269)) (node (lf 86321931657363) (lf 33538661720085) (lf 6510338129) (lf 1106004)) (node (lf 86321998758028) (lf 12953575583) (lf 1080992018976014504) (lf 12886310976)) (node (lf 99517145063557) (lf 360328107062231048) (lf 8523595838) (lf 15033172035)))) (node (node (node (node (lf 1597603) (lf 13422805064) (lf 1597603) (lf 1597603)) (lf 127004935774371) (lf 1679555) (lf 3227913)) (node (lf 1187975) (lf 12819226795) (lf 122610110881943) (lf 3178833)) (node (lf 10256777031044749778962) (lf 105015777091735) (lf 55531981545509) (lf 117657945423896)) (node (lf 999903581552459926) (lf 140750441922744) (lf 131957302001868) (lf 13893009460))) (node (node (node (lf 11074183301) (lf 1695870) (lf 11074183301) (lf 11074183301)) (lf 26940786647049) (lf 1695823) (lf 3326235)) (node (lf 5436219409) (lf 97318524526761) (lf 778331) (lf 3195235)) (node (lf 13745439023113) (lf 106115288604825) (lf 56631493189671) (lf 1695900)) (node (lf 6644080675) (lf 55530236715013) (lf 131407076245678) (lf 117659958689846))) (node (node (node (lf 40134926082057) (lf 131956428636256) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034107016) (lf 62128917192721) (lf 3260715)) (node (lf 10403094675) (lf 7084346957107568115856) (lf 53332690001951) (lf 10201653272)) (node (lf 972861642219094152) (lf 35738356211759) (lf 128108608659657) (lf 11274936360)) (node (lf 10773132748219717271556) (lf 12027736546106405347394) (lf 9445818464107209818288) (lf 131954281152576))) (node (node (lf 1155085) (lf 792728653582860428) (lf 6107619411) (lf 3326271)) (node (lf 99516339658901) (lf 32988905898004) (lf 53332622835744) (lf 15436144742)) (node (lf 10537304204) (lf 12819292319) (lf 7449960547) (lf 1409103)) (node (lf 125906229502117) (lf 128107668906183) (lf 17248944320) (lf 15435874371))))) (node (node (node (node (node (lf 286739) (lf 1597564) (lf 286739) (lf 286739)) (lf 1368103) (lf 8560262142083443769540) (lf 3219847)) (node (lf 112711552868493) (lf 1433647) (lf 5704933397) (lf 3211591)) (node (lf 1237015) (lf 12148048020) (lf 1153045214564909264) (lf 92369177608216)) (node (lf 6375596059) (lf 35738356162593) (lf 68726792478821) (lf 15302230116))) (node (node (node (lf 4630585349) (lf 15033172047) (lf 4630585349) (lf 4630585349)) (lf 127005338427555) (lf 7315529805) (lf 3244303)) (node (lf 1433735) (lf 1450033) (lf 122060287959190) (lf 3342675)) (node (lf 100615985504407) (lf 101167352037526) (lf 59380406452260) (lf 10201563160)) (node (lf 53328528744465) (lf 565315) (lf 62129856929839) (lf 126455917625396))) (node (node (node (lf 1237127) (lf 16107044948) (lf 1237127) (lf 1237127)) (lf 26391030824968) (lf 1712335) (lf 3293473)) (node (lf 11879456905) (lf 132504104607919) (lf 8389353557) (lf 3244397)) (node (lf 17593863946248) (lf 864792845361676440) (lf 60480052314150) (lf 15436316774)) (node (lf 11476967587) (lf 97926681115943859833552900) (lf 62129722499121) (lf 12214829110))) (node (node (node (lf 92919001325701) (lf 15301836900) (lf 92919001325701) (lf 92919001325701)) (lf 11745452195) (lf 132505178579145) (lf 3195187)) (node (lf 46730922074131) (lf 3557187603) (lf 69825364418591) (lf 12214919222)) (node (lf 1269787) (lf 69823216672815) (lf 132506789388489) (lf 125355600674856)) (node (lf 125905424130211) (lf 8486466157489704943750) (lf 679987) (lf 1695811)))) (node (node (node (node (lf 1204357) (lf 13422461000) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 8560262142083443769480) (lf 3285391)) (node (lf 112711552966797) (lf 4228243495) (lf 47834326425623) (lf 3342663)) (node (lf 30238650343447) (lf 34638307680279) (lf 6778806307) (lf 105563317338136)) (node (lf 3468267126628559306774) (lf 35738289045536) (lf 68726792429645) (lf 1409150))) (node (node (node (lf 2508919334607006007301) (lf 15435874383) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 8486285992611741450374) (lf 14027432133) (lf 3178773)) (node (lf 927837191354318982) (lf 35737416572945) (lf 123709622509769) (lf 3277149)) (node (lf 118209782145171) (lf 101717107974297) (lf 1062977070777794724) (lf 12080873524)) (node (lf 10625756950164884619280) (lf 1614019) (lf 69826438324327) (lf 105565330604086))) (node (node (node (lf 22541129293829) (lf 125358687682646) (lf 22541129293829) (lf 22541129293829)) (lf 101716168335497) (lf 1712209) (lf 3227941)) (node (lf 1543675923) (lf 106114751766673) (lf 8389304397) (lf 3244399)) (node (lf 119307280507029) (lf 1400987) (lf 130857454854342) (lf 11544100904)) (node (lf 29139809902627) (lf 125907840311429) (lf 62129655382064) (lf 12885549120))) (node (node (node (lf 110511187435657) (lf 15436071014) (lf 110511187435657) (lf 110511187435657)) (lf 130304007577771) (lf 132505178546321) (lf 3244349)) (node (lf 46732801155093) (lf 1482805) (lf 123160269275294) (lf 13422878792)) (node (lf 10671579283) (lf 11732696719070564040734) (lf 1080992019110461608) (lf 11275321384)) (node (lf 99517413531813) (lf 44535120453641) (lf 69826438225983) (lf 1597524)))) (node (node (node (node (lf 1335431) (lf 126457259802696) (lf 1335431) (lf 1335431)) (lf 10847144907794660253730) (lf 876635) (lf 3350935)) (node (lf 385041) (lf 12819243183) (lf 47834259308566) (lf 3260747)) (node (lf 47832446984211) (lf 34088551858198) (lf 106993846205060452603936802) (lf 10201194520)) (node (lf 12819095703) (lf 141300197695665) (lf 132507057823917) (lf 13087703092))) (node (node (node (lf 10000375941) (lf 1015887) (lf 10000375941) (lf 10000375941)) (lf 26940786663461) (lf 13758931085) (lf 3277079)) (node (lf 5435957257) (lf 11215908654132681310224) (lf 123159866687688) (lf 3277151)) (node (lf 7896026202252887867526) (lf 106115288703145) (lf 1892455) (lf 1597596)) (node (lf 2617548835) (lf 55530505183301) (lf 110621361574202983892762670) (lf 12214460470))) (node (node (node (lf 22541666230281) (lf 14362329174) (lf 22541666230281) (lf 22541666230281)) (lf 8560081976655523119240) (lf 62128917192777) (lf 3260711)) (node (lf 5570224147) (lf 132504104607913) (lf 53332690034775) (lf 3252619)) (node (lf 119309428007061) (lf 173731159212093) (lf 1071984270166769830) (lf 11274838056)) (node (lf 55528894308389) (lf 1630279) (lf 9445818464107210014928) (lf 123158187999296))) (node (node (lf 7379382255801213173892) (lf 130304007577765) (lf 5839167571) (lf 3211583)) (node (lf 99516071190675) (lf 32988906012708) (lf 6510338081) (lf 14362402902)) (node (lf 10537353364) (lf 106115691372719) (lf 7449976939) (lf 1409091)) (node (lf 125906229469349) (lf 40136872591368) (lf 69826371108926) (lf 15033983072)))) (node (node (node (node (lf 873787397950718084) (lf 688207) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059377319) (lf 13826097346) (lf 3326217)) (node (lf 1302673) (lf 12819226791) (lf 119311441649815) (lf 3211601)) (node (lf 10256777044239291965458) (lf 101717107859607) (lf 59930162274341) (lf 123155503644696)) (node (lf 35736342749209) (lf 140750441922736) (lf 130307430383788) (lf 12080283700))) (node (node (node (lf 13221666949) (lf 14362001492) (lf 13221666949) (lf 13221666949)) (lf 216195324652584968) (lf 663631) (lf 3178785)) (node (lf 2951695242168969035784) (lf 106114751783085) (lf 745555) (lf 3228003)) (node (lf 18143619768329) (lf 864792845495992488) (lf 61029808136231) (lf 1278036)) (node (lf 3422871587) (lf 55531042086981) (lf 1974385) (lf 123157516910646))) (node (node (node (lf 9740205143287027277828) (lf 15033401440) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 163830319898658) (lf 101553310987325458780586000) (lf 3178801)) (node (lf 10403111059) (lf 8855234388183685070992) (lf 69825498701855) (lf 1278087)) (node (lf 972878684850667668) (lf 35738356211743) (lf 128108608659625) (lf 13892911144)) (node (lf 10773348921001831055364) (lf 12027736550504854511682) (lf 9445818464106941382832) (lf 12885917760))) (node (node (lf 147339658502148) (lf 1062946280693907620) (lf 5839151123) (lf 3350935)) (node (lf 99516071190661) (lf 101716973625493) (lf 141302345490641) (lf 16107233392)) (node (lf 1302559) (lf 864796144030826654) (lf 495455339820105770) (lf 1695916)) (node (lf 125905692565637) (lf 128106595147913) (lf 17248813248) (lf 15436636262))))) (node (node (node (node (node (lf 548883) (lf 1032259) (lf 548883) (lf 548883)) (lf 30239321546787) (lf 7969930299079227113608) (lf 3227907)) (node (lf 95118293049477) (lf 3288719399) (lf 5704818709) (lf 3227975)) (node (lf 17044108140563) (lf 101167217803412) (lf 140752589619408) (lf 11543969816)) (node (lf 4228112407) (lf 35738221944865) (lf 68727060930661) (lf 15436447846))) (node (node (node (lf 2483200005) (lf 15034081376) (lf 2483200005) (lf 2483200005)) (lf 127005875298467) (lf 630853) (lf 3260687)) (node (lf 1433759) (lf 35737416622121) (lf 118761685827734) (lf 3178845)) (node (lf 118208171548823) (lf 104465886920854) (lf 130307766132933) (lf 10201579544)) (node (lf 53330676293657) (lf 581699) (lf 69826572574823) (lf 131953475846196))) (node (node (node (lf 1368199) (lf 1015892) (lf 1368199) (lf 1368199)) (lf 97318121824421) (lf 1695943) (lf 3326241)) (node (lf 14027202705) (lf 106114751766697) (lf 6510256205) (lf 3309933)) (node (lf 17593863929864) (lf 12819194011) (lf 495452590436827174) (lf 16107405424)) (node (lf 11476983971) (lf 125907840344261) (lf 62129789829200) (lf 12885450816))) (node (node (node (lf 110511187370117) (lf 15301853284) (lf 110511187370117) (lf 110511187370117)) (lf 95669055742114) (lf 132506252353741) (lf 3277107)) (node (lf 46732801122323) (lf 3691405347) (lf 105784551419033653416149022) (lf 12886007872)) (node (lf 155037179559963) (lf 69823216672799) (lf 132506789388457) (lf 126455112319016)) (node (lf 99517413499043) (lf 1646665) (lf 6577340466) (lf 1597519)))) (node (node (node (node (lf 1335429) (lf 117661166649416) (lf 1335429) (lf 1335429)) (lf 56628540153895) (lf 8560262142083443753096) (lf 3293443)) (node (lf 918820095555379332) (lf 7449468967) (lf 52232641372183) (lf 3162443)) (node (lf 47830836387863) (lf 30239992635415) (lf 7181492323) (lf 10201096216)) (node (lf 10671579287) (lf 35738154827808) (lf 13429734148749317144652) (lf 100067638165556))) (node (node (node (lf 9463472261) (lf 15436734566) (lf 9463472261) (lf 9463472261)) (lf 8486322024707362447494) (lf 15906513101) (lf 3227925)) (node (lf 1187857) (lf 62126769446953) (lf 123709622509721) (lf 3162463)) (node (lf 118209782210711) (lf 106115288719529) (lf 127558718357668) (lf 12215091254)) (node (lf 10625756967207516225560) (lf 1630403) (lf 69826438324271) (lf 12214362166))) (node (node (node (lf 22541666164741) (lf 126458199326806) (lf 22541666164741) (lf 22541666164741)) (lf 128105521225897) (lf 53331750395977) (lf 3309861)) (node (lf 3422724115) (lf 132504104607917) (lf 1567305452923551820) (lf 3260783)) (node (lf 119307280507017) (lf 12752076954) (lf 130857454854310) (lf 98967321215016)) (node (lf 55528088969251) (lf 918844288368394372) (lf 141303419347177) (lf 13893107776))) (node (node (node (lf 110512261177481) (lf 16107143280) (lf 110512261177481) (lf 110512261177481)) (lf 95119232770189) (lf 132506252353681) (lf 3277117)) (node (lf 46732801122309) (lf 33538661834789) (lf 122609909481630) (lf 1105999)) (node (lf 86871888846994) (lf 12953575607) (lf 1049465172316979368) (lf 12081004596)) (node (lf 95119098552453) (lf 44535120437257) (lf 8523726942) (lf 14362001475)))) (node (node (node (node (lf 1335443) (lf 131954818023496) (lf 1335443) (lf 1335443)) (lf 10847144912193109418018) (lf 12175328519692063703106) (lf 3178761)) (node (lf 385055) (lf 16040468655) (lf 51682885550102) (lf 3293515)) (node (lf 47832447049751) (lf 30239925518358) (lf 1876069) (lf 13892780056)) (node (lf 14966579351) (lf 106115624272048) (lf 132507057627309) (lf 109963242962996))) (node (node (node (lf 11074117765) (lf 1695868) (lf 11074117765) (lf 11074117765)) (lf 22542605918217) (lf 15906480269) (lf 3293463)) (node (lf 3288604689) (lf 11216124826914795094032) (lf 119311374549144) (lf 3318163)) (node (lf 1253401) (lf 106115288703129) (lf 61029808365639) (lf 13423050824)) (node (lf 2885984291) (lf 55531042054213) (lf 131957436235982) (lf 13893025846))) (node (node (node (lf 40133852274697) (lf 125359358771296) (lf 40133852274697) (lf 40133852274697)) (lf 8560118005452542083208) (lf 53331750363153) (lf 3309863)) (node (lf 3025491222364862709779) (lf 132503030800529) (lf 69825498701915) (lf 3187075)) (node (lf 119309428007049) (lf 173731159187508) (lf 130857387475110) (lf 13087604776)) (node (lf 55528088969221) (lf 56630687899719) (lf 9445818464107210014896) (lf 125357211287616))) (node (node (lf 7379454313395251101828) (lf 130304007577741) (lf 6107603027) (lf 3277119)) (node (lf 99516339626131) (lf 32988906012692) (lf 53332689952801) (lf 15033491552)) (node (lf 10537353356) (lf 106115691372703) (lf 7315742819) (lf 1597612)) (node (lf 125905424130181) (lf 43985364631560) (lf 141303419248833) (lf 15301640259)))) (node (node (node (node (lf 1089541) (lf 1695828) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 1679437) (lf 3244301)) (node (lf 1433745) (lf 16040452263) (lf 122609976533143) (lf 3260753)) (node (lf 87421443301523) (lf 855785096552431766) (lf 59380406698052) (lf 125354526933016)) (node (lf 53328528793625) (lf 1153027620231119024) (lf 1957999) (lf 117659824472116))) (node (node (node (lf 13221798021) (lf 15033172052) (lf 13221798021) (lf 13221798021)) (lf 26391030841380) (lf 647239) (lf 3211553)) (node (lf 9731940489) (lf 132503030849709) (lf 6376087635) (lf 3309923)) (node (lf 18143619751945) (lf 864792845495992472) (lf 60480052543558) (lf 14362574934)) (node (lf 6644097059) (lf 55531042021381) (lf 62129856946257) (lf 125356540198966))) (node (node (node (lf 9740205152083120300036) (lf 15033417824) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 163834346455083) (lf 101553901283135817486237712) (lf 3211569)) (node (lf 84672462880915) (lf 8855301943827497287824) (lf 69825364451415) (lf 11275395112)) (node (lf 7969822186296669536392) (lf 69823350956087) (lf 132506789404873) (lf 11274977320)) (node (lf 10773348927598900822020) (lf 127008023060679) (lf 9445818463007429755056) (lf 12885934144))) (node (node (lf 86321394720901) (lf 1062946280693907596) (lf 6107586579) (lf 3178821)) (node (lf 99516339626117) (lf 12349513892) (lf 123709958062288) (lf 1106044)) (node (lf 2214846487) (lf 1581121) (lf 1941613) (lf 1409108)) (node (lf 125906229436549) (lf 128107668906181) (lf 3162371) (lf 16107044931))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x298c3ea83590f9e1f2453484d314c129a6280815514cf05ec532c08d0839298e3ea835905c21b9c3e48313062a27a41028251009601c43e5888314c317cc3ef488389a6140428184af089a220c3e94a5f8bde134c2504a5d865e0e5a52dc36f06620e6a52cc33114af0dbc1cb4a558252128a4bec97d02c5294e0228047063d24d60ea893494a3251c3eb4a4f80e2058a526c0ed05ed292e0ea88629493098c00e4a478b2a14ca4d1c5f7073a0d6446f85f108de268a522c0ed1121290e1a083a0948304142554a3f89ca137c46146058c0a026231ec63d013128f610381c0947717c451cc59f0aad28de10589b6946b002428a8a3388f2179a0d5c099035618f631086d70c7924d649a87f89463083c2d385448dd71bac378841c945f1944325c6d90c9512a61ef84a8945b04140ae4a2b834a26da514c55b0a5127060b4834f04c609ac4e08172944f0aa4158836b1297252c04c4a258da2189a511c48f0a8528860e5888e943f07543c24a1d85c2229250dc91904fd28661708312942f02040b94a1586b217cc38088de87a70eb41e94a1386b20e72508c0450086249436d4a0f83aa24f2506c2e1113d282e3e787c9083914b60f8852c920b0c8c1908125120928261ac859f0be1281e0828492940b0f7c2a684a90b3e22da1bac37706ea02b2501c3591149280602380490aa90b0616982c093ff01ac06449fd889611142ee49fb88ea12524fcc4550b9927de025823c93eb159429449f3820a27c626984a493df07844f6c26304f527ae13181c893d3072c0f081ef111e007407089e782d605d24f2c2d713c701bc12c49e18abe153a26ac47b09aa12424efc08102f5277636b85ff00111a0636a868093b704440a149d980e209624ebc4550b95275608481428c371b5430d49d3866a0c1a4e8c3510fbd273e34c8416939b075412249cb840a0c9a4e4c2e1062d271e22b83f6938b03840a349c381da051a4e0c0f901e600724dfc3b7091126f6038840a9377143c288888a93730f7c2a649b7821a042444949b583aa223a4c3c3b7130d26ce22a83f89363161c4c049af840a090a4d6c111062926ae1b989a982d20d3a4d3c3d70a85269616682bd0159220e24783f6856b0ad444180989347167c2ed49a18c4602624cfc3d7133b142429f499b811a0a024ccc0990d361b5c310499784420c824cac1f513270cd417f499183f60c124c7c4350a6126362ac852a931704b419249898d26105a4c3c5090a3d261609484a6930713d40a04981876e14924bfc205047d25f6025824492f7069c0a049798a4617842444977876e235a4bac129064525ce1ac832092e3016c0a3496f8ad214aa4b6c12906660c8a4b5c0e102f525a6046817a92cf03b4244496581da0be24b1c359054a0e5a4b0c21906411a56356860d882e183434a495f811a0a0a4aec05b0285256e1e5852e92b304a4192495787be156c2a94955841e08fa4a9c34f031e05ba4a8c20f0481253e07682fa929b0cdc17f436d81320db44a5c6270da219da4a4c5870bd518b600480f10bfe1b5c316494783fa07a400e494586be0e22347c2c30159127e24f8406858b0b6416280ac8c03180434784169287179c241851e928304a4477493f8b4e13642fa493d8a12148249dc6d90c0524e61f2856307c124de1af85a710f924d61d68530926702cc058838c926315d42bd851e8327064c276492f88ea124a496c3f5016a0fc2495c0ed12530bdc493c5e509112496259815a9233098448c48eb866a23aa491c5a70b8d24861ef84aa923f1a4420b491d83ea0c0a48dc1690335244e0b48171122602b248cc1690159245e1af8872922b0dec1914913857609ea46fc37111bd244626c85f2921f0aec056490d843a0de418f490b88d212cc283490984b2070c12d490786de0c8a482c21d0159240e1a887249203098c13e48ff86a21e2a47ec2cb03e2096a47dc1e504ad23e60f3830491ef079c17f48f583da0b2c12d48f38442095a478c6350d131b4434448ef87be129a476c1ed05fd23ae16381ed04b523a610c832491cf142429148e5803a238e1d683af0815238613d827d086e023a46fc3730159237610c831e91b71114223840c85830b04056463783c60bfa308c6110c6d2366206840b085a0f4a46bc475091123561ef855291a703d418048d1858e07b419a8250919f233c16382cb0fb5233e3b982d50f11233619d82c704a1232e0f687848fdb1fb400e48c988d21032463c6f3103e02b232dc6d10cb523162b4833903ea095a32ac6d10ca9230e04c84170c461b6434848c186420c940ca8132917f15742a748bd831e037409848bb855e22e62d385c8916f134c2f748b58442154a459c20f0a8122c60fa82fe915f026402f86210dae185a456c5410bc60c5a455c68d0c2b026430a862a9153071c11848a7859e0e72452c20f0625228e1d88488914316540fd852a913f075417a489d88ea179a44dc1470096032244cc1a70715225e07d8300912b020414148938012026430186d90c45182600486090c0d224617082f6911f0b8417c488d81c20c12445c009082e222630386d50d25221e19d83a0910b026415b88838c421b5c32e4881868e09fa43fc56104420962302c6230c4a181430486030c660024103811890fb083c2a0887b8bc60c4a43cc111092921de10885a90a8121d624985e50629) (q (ReplayFast.packedGroup 6 0x72c22387e905da220c1ac83651382021c45e827104c600740b5817501b212ac41184b708ea235c4b785e70a3620aa45ec7e90e2e1edc2238449069e05ac45e801d09560724411820502220c5a4e0c233106610ec20c817702f60a0c0b5857f0b36040c01e89470b4e20bc2ae852e9287250c2f0851b12cd26c622c80570b9a02dc4e1488385c218ae18983150be217cc4d68109138115ce3018008852b18ac01680c705da0a541ce83970bee0d042b987b1110629e40f781e104de00740b5834e8ae70b8411982ed018e00b414a8573003200443f387111012200408180ed0a7205ec0ba888f010205a40e580ad050a098413e857f128e167c2d382a3043e1ff24a3c5c90b8e02ec15a462b805a031c1768295072e251c3158340928f13243de462b926a15ce17689e911050a5653d88de805b031c14a802d14b21eda03dc4ff104d00b617087e508761fa4222844913da140c27f85f7096612bc41d88331016208c23a85390bce28f43ae857306b20d941cb815502f605d403d808702d60074131802d0c5609f40e58947136220aa315c57f04f2072426284cd040a29ac18b8459022a18ac04c402d81de074c02983b9005915ce3ae847505c2179c41987e5088e10ec2258313114a17cc2f88205040e20bc26f85a30aa215cc28b85150d7a1b54532c69314a3133420b4a3d889211144f684ff0a0617dc41984b3101620ec257882305c21fa419d89e9072e0d6418983150be617c4102848f0b4e094c128882f0aba012c4158a1b876e0fd24f6c4c9104d0a560638a5905290fa62d385f0852b031c14a839d072e0cec52885f707d1244e1d585e68a730d9c18a81890be50fa61f48a1b0f6220243ab89ed0a72223c070817502d202b413082e110021d5c4898367050a223c07380ef0fce0e8c48c82f484bf097c51e4919898a13342f4848514d624642f349ed8102277c510828287d327b41f4857f0f622994539817b0396038453782f915021efa1f4c4cd098a15fc1708a6907461f9c40088090eae17ac1f480e101de039c179848502f605d42f3827102d202b4142891306ce29ac48cc62b01320ac405a82448c5718ac312867d0daa1a6430384170a2600221f4ca6910121f9c1d783a305c215fc44781cb03a6073448c8271069e05a4056828512260d9c535844d07d213fc26984ef0bde167c1518205062e041425343e98fce0e8c25984af0fc61fc423a83e911ad29ae2e385cd0b460ac446143e988b20fa404c84950c4a04543044a6994ca29cc510817a93db15fc4ef8a6901c205540a5844d085e13f420e87b1099a131417089ed111e0e8c1d787e7100220243ab81cd03aa128c3f885c708ea169c2d185e7082e145434986d50d7929a604089df02a60322528c0c7052a0e742fc8a71126b13243fa4913862617c4102859f054514e60e58934852b0a54063449b890e1492168c1550a010a5646f808113be05dc07080f3110215fc0408a69039629ac17c87b10bc6251c29087be818f1cc43e48539052a1f3c373891314ca05dc0b482bf05da0b4426487d5093617ec063449b815a0aec14983450641031e16480c7068a140c28384ef09360c8a168c7cf0dce244c3e48a6502ee05a415f87db083a05ac152834d0bf613243ea82d1089a10bc2e6899b0b0e294214ac913052a0d6429c86e70f9e0dec3ef82bf015a17ec06385f309a6140c53b4a818bc61482489c9130dce1f3c3e482ed14fa1cc253fc12d064529f64418a6514f129ee0408a6914f305ec0bb803b02d6040a2ffc02b001207742ff86d70c91244e39889130dce1f3c3e484c90faa286c532817702d2107421785fb05a129d62908a678bc60be2489c6e70f9e1f2453887308a731cc43d685390e1a03b43e787c914ce299437387cf0f920bb40bd817702d205ac081803b007a223c489828104c202b420e80c70871244e37387cf0f9209b453787d703aa1d4c164891294cf1c3407686e70f9e1f24176888f0396220e4418a65123205ec0bb816b02061074018842f0191270614781b5098a133427386b30d621b5436c86070ca61a44004841703a616b410a45398f5a14e43e487cf14ca1f3c3738a670f92270415f817b02ee03841a685fb083a29d453bc4c90fa929d63e7888f03960a0421782d18a0e140c25784ee857f0b4415f80ac94e329c450d4a49820a081418b4a1b9492299450d8176949302044ef827f01e603e45244a6785c21b9c3e787c914ea29cc0e58a6705f129d637387c913d929ce532891982ee246413d49ed8102277c07080f301f2223c00e81cb13d929c62cb841c94cf0384533488392be107229cc5390f5a0a5437387cf0f92220c05680810592277c0bb875301c20d1c44781cb03aa0a043eb8a6f8b321072441c19114ca05da3e6c4d30be514e63d684c90faa1334262888306b20b843e687c706260c5410281050fbe17ec2f985f10b7a134c2cf828f14c214e43a988a50fb229b42ba857b12861f5c2ac854e94db105c2d986910db21b2a530c4b308d213fa29cc539095e129229cc59f040a1b9c3e787c90fa60f8423a85e70a721f642b08550910713243ea8a610ea60d641708313062a1f7c2f984d30a02140c25984af089a1f2c3e9848f11060fc411b8487111d29ae04089df14d228860708a2094d305dc1a3827a94c705ac06f46618cc21b443214a618992) (ReplayFast.packedGroup 6 0x82c4a149478d6a139a4a1c207136d24e621f88ab07b924d6297852b08660f3a48fc09d05b92466040827a920b0aac2c188c291fb081418b810502b609340ae48e38be60e2c1c481830976139c05b86150d71236613181e104320722462c36f06620e5c4d2812506452026163833b072d201616785f7073920061a3839304fd127e24f84fe8ffb01b423680c88ff30b8c17286088feb05a41bd834e80c7018c06442bd857a0b343f6462989ae13644e7860d0c52184c28685e68fe31d942c387688fdb237c4d480ac8fd30b8418a47e7903e098c00887e380321b5a3e4c26104c6107405647b18072023a3cac9dd0c1219244c4858d03b91dde13f827b0b2a006c0088202803b1bf400e47578dee1e5239ac6ff0eed1c4636d87108de71b943ab46dd8dce1cd236cc6e30db11b5e37987ec8dab1bd436b46d18df61b52367c6dd0da11b0e37c86ce8d7f1c0436146bd8dbe1afa35dc6e10d791ade37686ba8c47111c311467d8dde19f21d7c049075d0e8e37483a28b77011c2dd43e5888e0f921f0c44707c10f8e22383e2883b1bc435b43dd887e0f721edc43f07b50f6621f83d887bb0e9c1ee43db874e0f6a1ecc3a707b1006e00d841c8023004420e40198032107200ec80100391e563fa801c8eef201400e47118e2200723abc7b100391cd63e4801c8db31e5400e46d78fe2007236ac7fd00391b4639a801c8d9f1fe400e46c39012007235fc75700391af63bb801c8d771f8c00e46b78fd2007233ec7e700390ebe1d7801c87470e8c00e441b883600721d6c3ad0039184e33e86128cf719f433d46738cfa19ca32cc67d0cb1191e33e86468c7719f431d46398cfa18e230ec67d0c39105e35b841681331adc04c40098d6e0022322c6b70c891a2e35b868a8c171b4430546af8da21b3a34fc6d10d3d199e36a86668ca71b54329464d8daa1932319c6d50c6518be36a862e8d0f1b5434346258db21892332c6d90cc91aa636c891e8ae71b642b946a58db21b0a351c6d90d5119ae36c866a8c431b5c31046978dae1aba28ac6bf0a29199e35e85148ccb1aec28a44818d4a1202314c6a30901105e34b841685d7199c17546258cca0baa04cc6290131188631080988c1f189404c40098c1e0022305c60b0011184e30980089153156c5024889855e289a441c33312091a662218a6c8d270eac4dd469191c62362315c56b13c914b62ae852c8c470ebc49c46078ace23f2301c071118912061d484808a2b0eac28a445f887a117a1e1c3a5078516ce22185b28b6b110c2da44e9888213a2273c44109cd0f161d283c487830e941e0445d887a1172230c43d08c10f3e1d683ce80ef010c03b4073808601ca03ac04300e911c6222847088e711142394133808a04ca098c045026116ee14c88a8845f011c117422d808e08b2115c047045508c6023823089db112427643d1875a0f422dbc44b0b6d16e622585b889df112427743e5875e0f921f0c3af07c114e622585ba87c70ebc1f14135808a04d203cc04300f1064e224819280f71124222807a852b169c063c5090a8100b6016873b0a72031c1b78397065e0e7414a802d0e521d2c38180ed0e721ccc18486930c0e1d1a29cc02d052a031c176872f0e661ce438182e101da223c29c83410e520e5c0e981cd06b2237c1898315015e28da29cc02d0e96031c14a87030c061d1c170853901da223c17b87390e6613242f4888306ca08cc17087390e66250c4a387430b3e168c2d385ed12961d14348855d0db2188c04c89b10e6e189c4dc873e8c4f11d408884928c0703b444782e10e9614e417087390e6613243a085f70c560e7214ac0c714b200b40638603052918161ef89bc8c071cbc17085390c0a1d1c31387290c06039c07782e10e721ccc34c82f50bd607342c180091112252a34cc0e701de0b8417989190552082c11f460385c214e426482f7111e1d040e681d305c21ce439984c5099a17a44e0836514d6113430180090d32168c2d389348d3317bc2e484d3046a13fc18b84af022a1cfa301c6130c0619f436c86990c46252c04c85a3056217224e0c2e10be222942d18935938224d2313c2e106760e5c1ac88df06260c540358205020a094451081588c0b0b8429c87390e6604dc4f687290c4e03bc07386050d260e724d1ca25013124ee004893b0c6118161ac88df06260c54057820b0c09189e44781d50e8616544d1862693db0cec1d086938bee189e2648740852b1d2c016c02d0c4e1c5c07687e508760a5418480c706de0e741cb832f0eba20ec26488270bee20cc303c607117a160c2f4894b05ee0bec34989e985ca0b8c0e98608917b17c42e482a91179181e2d185ab0b4e181c4e0c6d50d26252e2628a508c0f03b43038653126a179417282e312ce002410b804f0056090249ac6bd0c0e0be40e981cd03aa28d245ec5ef0b92062c158894b06d119de01d81028c4f0a54184802d018e0bb41b78a7d073a0e5c00c80110fce1c4419781030eae05ec0ba808102d202b41a68285101224d42fb8801117a17c42f7818b06d219dc36886270132015415889c30172172a45ec59f0b4e0a8c11487fc852b00b406382ed052a10ec3f287b70e2e0b84076888f099220ec29c88bd06820e5c315c3590c5522f614a87b705c200b438b80c701da1f9421d888f0992209c22484450a0620ec29c85f709fe))) (q (q (ReplayFast.packedGroup 6 0x2d965b28490985b0f5c248492b876e24aa615c2e105e930a617089ac984f074417a49058566162c4824c25834a0512611c20b040e224a610c2370285307e5ca89a0983b179424a4c1b8b0a073c4454c1987ae27ea60bc5870b9130560a18c1381ca03ac2b94c1181ca050a607c4c5118530365ad81449817083c604c35f1431300e1708c030711301e2f5842b180b130c4c44c03862608d417a4c0186b20e5a5ffc1a911852ff615681a9071d2fee17d82f501d21fe25fcc9a10c1e15cc3fc80e305ed2fde54082f497eb161c5074547840a151a5f9c1d50a492fc60ea823e97df038417d4bed89be2aa25f5c36106c6230a5f4c5830bd52f9e48285ea97cb16ac2d188c297c70bec4f482f6924711544914be1840a15125efc05908b22f6a5eec0cd02312f6e1eb83f6933b169c4ce499f8b4e267a5ecc0290c592f5e113832697ab072c1824bd388aa13ea5e8c4a70942065c06c8130979f0f5c2a24bcd86420d642fa4bbb977614a25e5c47509212f261b082ab07192ac62c08ab0978f0eec3fc4bc581a60462575caeb13412f0e08284a29783178429f4bbf8476051a5dec5e5128529ee26084c714f52eee01f83ce97730f5c29f4bb7834e0e325dac2d307412ece56b835494cf03b45334bb18bda13ea5d7c35f07d12eb61ae8bab83420e2a5d4c3170626182c0c3863502352e9e0708162974b15cc34283d89747119421c42678532099a5d0c02b12cd1a3e0ec82f884cf071c13342d785ae1a3a5cfc2e106be0c52533c1d514ce2e6a5cec3d90d0e26225cdc1d50a4522ae2a0853f041a22ac1ec440f88d2103a5ccc32d064913864c484e10c1d2e5e087810b11252e5617382e90ae52e4e107824297230d7c2f94b8f89b217ba54cc491153217ba5c6c2cf07410a7e14f822a971707ec5234b8983f607fc0f58b84970f07fc35d4b858e5626f435d4b778e8a03fc5bb4b838e5e03fc3794b8181ee0c125bfc57b0bcd2df628184010a012dee0488b7981ee05ea5bbc74501ee1b425bac2cd11292dce23c848896e303fc07b86d696df0a3c145823e96db077c1204b6b85161a625b4c50b0a3d2d9e4ae817f12e12d962f085429633277458c45a5855216925b1c23f040a0c8233ec0f701fe19f25b0c9890a1a18225afc73311852d76167802c96b70c441214b5995762d5e086814096ab0ac457d4b538a162a7c2d182a904ba15f25a8c2a706c20e225a7c08702f52d362af8b4b844e153a5a4c29111852d1e1df81d712f11b1e2c784170d8d2d1615c8242968702dc0a34b418ffe230a59fc2ad167b068c1c74b3b833e04340a24b3980b60fd259bc1bb0bcd2cd62d185f08d2b1a542674b338e8203dc07f87569663016c1fb4b2f8172173256ec32915ba0bfc0ff81fb03d61aec07b872a965b04ec1204b2b83f61dc257ac50d15e92ca623c80d6964f156c2954b25958e230a591c77b0eea230a590c0e111452c7e41487f71185144e28985e6963b2b44445465d8cba0ae24a1c31312860c5258dc9dd048a2c6632481de962f068c3074b15809e075c1224b13848a06d41214b11851e090a587c21704852c3604684388b4b16942e446cb8d9616d2585c5890b0214744e7861308f22c260728488960f17242e6828f1333266422e4b05906e006c00880190e691f8e40f87e296070ec42984b0188d2140a57fc2a507392bf6082832295f70d9c1b289a095f3075453a4af78ff2262257ac1cf0a412bce19482fe95e3061c0a04aef85c60b940e9860915292bb61c78aeb8cd60d5a56dc05515b529c62e68a7108b62682356c4bb15a21ab2574c23f0046090a573c0f701fe1c42572c5730c1226842d2898895c70a2c2f84ae180b6090256fc5110a852b76194830095b7068c0a3443d887a110c2e54ad9809e051a56bc0090ce12b5621e844109f52b4e027802b04892b4621384888d5b183435684d08d4f12ec31089a30d4e1ad427388d7084e1342567c02b159b15cc3284acb8be62b2625d84e6958f0ea41d284889507156c5414ac58d62139a561c19d03120502560c4d902392afe23a8479127724ec08e4abd8c42268433f857308f2122421383c2957706040c185f2957318f40d84ab7888611042f749138752244a538c5cd0b92114c5384ab58b5617c2557c75d155d2ace0fc8306956316244c44aaf8022006c00c86bc955b0d642f84aab8ca6085a554c5a70bdd2a9e0c78176954b036c0814aa389f6170c2fa4aa18b02142c2904391864a0e441934a9f8b4616042e449f5878e27d2514c3c714511f8e00887e2953b0e841cd837713492a6e1028105064d252e008894a95330f542cf854c952f137408e4a9586c20d8c3074a938c021a6a4e0c79b13812a460828142951f0c84192819501b204ca546c7b70036004400c86f295170a740e1822c95130a741164a8783f60bfa542c54d14fa154a541c3df12ae153453ec29f0b7129ee07380ef111529e61db852294ef130426389ce94e711342814a718b461aa2537c3d507e129b63078a6b8d0e0f6a534c20f14b314242a14a51876e25e251ec44d0b9928de26b84dd118528d602a8a27834a051a512c05b048928160a3814100aa26da4f6c04f0481279623c810901ad26a600889a89383006c00c80110db126f607b83009377134c4d8c3d5094526a600c801b0d75252e00d80190d9d1f8e00d87e29287) (ReplayFast.packedGroup 6 0xaf413d81e7039609fc2bf837f19ae1e4c3cc87a30f3a17ac26284cd06a619bc550860c99af00544478cd695af2aac00a8263057a3434675827b03ce1ddc0e58cfe955733ac4b549f38f3a26043cb487988ea21e227bc9f30be50a5e14b85b88843108427b8cb910dd13de210801504c633ac674828104fe079c0f0876b10de0afc0b487f51a2203840b9442184c633ac67481b315ae13dc4f7827f04f615fc0e581e7106a1ea443288730ed60abc122823f127a2fcc2e685c9084202d42d5835f15562a5227bc84709ee21ca583c5730d3a117227bcad719d60a9458381e703c2070c27b8d1906b20d7c3e28321064e0d140a5817a9a3334641528b0703962b5c0f38245087a08fc0d9838d126617c42d585a710061ea468d8217111e1fa407780e702fe308a68dc6571576026268cc2a5160e07843b54b0795ae098c67582810afe21cc583876b121e34340b4886b069e345e2d38aac960f200c41a85cd0b9216ac2d3886b03920814113824315d21f1405a835f06260c641c68b9502fe268256bc7dd09ef00541318ceb19d206cc1bf82bd13de09ec0f3827b039609fc2bf884710061ea4432876b1a0a2fcc2f18c41077e0be41aa80e715ad10862f982af071a2fc412285cd01722aec1f7842109ee2c1a68accef0f4d344e1a88c029a231ea443289b50f89343e1a887ac9a1b086c4f547f18fe233f2685c1cb19f1342615e82bf0ea61da4683c3511291243e00a89ef0592243a682c27f04f615fc0e5852094971da452587a69a071d9449e87669a0333dc3ed4cff8f4e223c3e14cfb87d233ea67ec3510bd533ee3ef8c610f5533e63b2876b0ed231c43b34cf799ee1f62605c8710f4e302c3ed4cf78f222fd43eb4c0b90d2302c3e14cf58ed21db41f4876699d307a4674828099e71e9c157874e99e333bc3c7874f12aa1e92676cced071933be1a8838899db069c1c489030e1133ae046801a8eef09fc2cb877699d3166400d4ce78f4e0fa43d24ce58f461efc4308c0b0fad338e2c38524938f01644e34ce18166051a629c0ed0d1e314c17c4cdf81d62d1a66ec66f06a5336e08580d68777016c5128241127a149457a82a9077615cc328821692c7169c1f489630b91336607081cb060d332617f830101fe33243b848818ee21f1444088050f7a13243dc4cd7805a1ee2440c771059e1b943db88df010205dc4408597151933561db8c5499a705a40b94b2b96560c12668c0870505333e2f982910bdd333633983529997072c5b74cc981ee079c3794cc781ea279a662c9a30c6a0472661c86706be1efa660c35117f532fe0e981cd0c1118f631e81ac997b079c0fc873493d707844f54cbb85c2083c18b4cb98b2e2c1265bc33b196b01ac0ac4629922618a2612c05518491ab656386ac9967015c4e34b9d874e2e7255fc3a9157d236e07288da989b111c22585508c53110431448bd956e22f25f3c2b317cd2af65638abc960f10f458346a788821a9a356c4410d592b962218ae4876b0e941da4be588862f925dec3a91779138622084e0947f110451f4a37888228da24fc4ad093d01a60fb8068973b11045ce4bb5865e2ed2619c559186530de1d28c4c968320c45a04b5f8e722d7a4a0c4b1128107962ae81e4986b165c61b49e58ab630d246dc2e913c900ce01988da98f715a463d49f58b2627d2573c0fb15cd26a63be89a88a93011c2a447b1886a1ec2311c0490c450f9602483e487c701241f14cb182f605d4043816b0d7d329641d80111949103e259840e995f071c1164cad855e08fa60fc055009e307a53cc50914f132ae070815e995303f40f98302994f0eec0ec8522994b20ec00d80190d7d328e64a884c97830f5c239cbc1092901a62b483cb00d211cc2994ca18442327264fc36f064123562b188d4973b136426b8b9c976b0e6c5da8374993b15742a94c9b8bc2228c2974c5383a2314a460cc8111810f8602483e0993308741bc8320992f04cc1914c958b4e2e3a649c12d0955115e22b84fa992305ac0bc4c8f8a12269a646cc57180d322e22b83f8876b0ed41dd888a99130c940ca8320990f06642554c858e4a1c241a8870c9907064c2554c778e8603fc63b4c81808a011c192406980d20f2c2044c7f84420c92099c0dd026531f61b085b10be131ee0348c7983ee096a239c42f08e531de36180f70e8531d61ac85f298e71a6c22f43d388660f4a5e6c4d9052a169c1028bcc87330dbc1cc4c718b0e24f2637c4dd0be500ce20c8445088e00cc2024c6d82560c8a635c07104b531a6037825a98cf069c4b84133831e04ca1fdc54f07f6155a632c227064901de03b816098c7057401881608a9315241f1403380660f4a062c253018a095a0f2c1f703ca0ebc2a9494b8e76252a630c35118bf0abc1c445558ac60f7c2aa429b85360a740e4498f886e263a62ec1eb05fd316e19b88d29843308418b4c5983aa0b9407182f898af16142f54c558912178428f4c538a3a2c2c23b848898a308141284b618a162d82627c5a70a8131364ee867f078123ce19988f298970ccc092816098930ccc0b14c47876e24a2622c28b050e1502621c22106660c82620c5e3113d30fe17a85e30a4530f60e88608987715644504c3985aa0cd41294c378596257a08fc11f02b130d64ab829f137130ce2ca81f10a5530c605980b50b9930be05a80b109f5)) (q (ReplayFast.packedGroup 6 0x1654415883b0bd60d443e785f7104e1324261875d05c2286418b835906ca18a428585e701aa1484487848102221fc2314c41910661df465c8595105615fc2f5894b04da0d3c0b582e10996132426183510f9e1d743f2843b139e243c49e82f9105e1a640668d0d0bde107400f8628921f1f940e881d90c2604243f8c8090e2d16de06683168adf0cac17f43fd8ac23132136c77d106620dc13683fd13fa1fc413882630f9e20dc2bf856f19fa1e6a2b7c4190b6d0ff641b88330b2a20ac1fe857f0b9e15bc3b6883290d30ba408483168adf14d4224856f09362df4413476d8ad6202c4c3881e87fb1064419882f10d21674138826d106e21b42e7876d07fa1f3a3b6c57f0bd609c413184190ed921b622584470a9921a62ca855904ce31323f8c5f70fdb126c413476d86a21e6c2dbc94b02ee05ec0b580ff0839126e264881e887b0444255882287fb10641ce834702ee252a1fdc8611946215a1b6cc89193202b213ac015015a05a40ba415382962b5c5558d0d19d6054c13a81e70fe205ea13ac5bd0296126c56b8aab1a1a098c6758ce908421e3c3d1874f0f221eac2c3835f19e609d41408a3d07f5054e0a5849b15ae2aac686801504c633ac00d81530f4e33fc4aa415383ce09ec14081c9054a165c10287c30ed221c43ed835f1a321c8c07d817a829700541318ceb19d2108400d841f0fda0c243fa890f12aa16dc436815302960a9450781e705fe0c1414083fd03920cb4070857f015e08141b68863108a21a443887db0a120d841b184c50a8216b45a0436d8bd6172421e829106da169c3ec88430ff60d8c68d436d8fbe1c9c1b6838315e11d9e3b6876711721da2507c42104c61fb400a8ceb00361fd44aa85b702a633a44878a0f002a098c6758ce908421fb43fa890f003625540a58bf5054a2fbc5254bf58eca34243a74bef83960a042bf8d291a3e17ac2e483510b4e1eaa507ccf917ea34045f78a0f0f452fd668087a717df0d445f7817a941f31c43d2414b802a098c675801b0fda1fd44aa886d06b209ec0e181e706420c9c0bd800f002e052c0814955857e165c13f486d99d6098c3f687f5121e006c210801519d216dc0a9895503ce0a042bf842f0bf6283c4318845099221b442d4a0f941e219c424886d0992217a507c3e910c2210c264886d10b125565078cf912aa15fc13f82a517ea1f643ef83e90fb52fd668e8d14941f072c525827b17ea3484694495599f2255468e886310d2283c3d3415386de054a4aac7d919f61f6a3f6c01b084200541318ceb19d2255415e89ef04fe09ec2bf85970396079c0bd80e10fda1f0c69387be8fdb340c3f6888f0f451fb64da893d0f49054e1318ceb002a0af413d81e70386006c13f842f001e005c1cb82a30fda03240bd815302052556675895519fe243a4aacc0b19d6098c210801b12aa335c15283590ea6348c2cb828103ce33bc3a74cd784c627bc13f85971a45302e4aa801b002a098c6758ce9069e05a448787530ea21db41af8bf504fe09ec2cb8d0a97eb0afc67a495584c600541198bf519ae33944aa834f02d2072415f81e71815335e5fa801b0842098c6758ce904fe09ec2cb81cb03ce1f6c68387a692ab2fd4119801b04c633ac67482a519ae33c4140859702f621a43e180fb14962552678c2a506b210840e581e719e21f644aa87ac99e308cc6784cd7802a0a945fa801b001e098c675801719ae0a040e581e7020634b40b98169057d335e15283590b2e1f6c43487c30e46083c68c4bf58466335c5fa4ce5852608ba5fac01504c633ac6748bf51a52347c67281d50f1e2ebc3d54ce599ca219a5fac26319d633a42108bf504fe15fc67b82af19fa34aa5fac26319d633a421082a51a5634bc3eb8bf50fb134be2108ceb04c633a41528d2b0b7a341a696c86912aa1f0a695c7a512aa1e3a694c1cb04f60af43eb81d50f21349e63887c092ff0a944bf4d2581f60c1a691c35919e9348668f8c6107d21eaa68fc86103aa1e9268ec37f19f631843d2486d8a06141c26984ef0be612b4424886d130e206a68cc38d063204f412149f383ae0efc671427595563434675826304ea0ff400d842f07f7126c0f38d110842072c2c383fb13e50ff613d81c905260b7a1fdc42109362aac0e181e70f3a1eac2fd84c90be21e842cf83fb0a0d09d61318ceb084234442c3849b15ae2aac686809f003616e420f842f04ea09ec0e581c303ce153c2ab89f307fa032213ac0af04ea07240bd82051a321fc43c74d199a321fc43ce4d1990f6161c18c8d1d1a320e9428f4d1d8fe21eaa68cc2af0be2346468dc4c517c934660bf838c9a23126c56b8aab1a1a098c6758ce90f46335e0f383050fe30bfc07d834289372b5c555842104c633ac67487f10936072c0ea87d706a2330c66b449b84c633ac674842115ae344424d8d0786a230ac3e18d070f7d126e1318ceb19d22aac3eb8d110fb6108456b87ad0fa2161c24d888e9a2334341768ceb04c600543bb82bf19ff05a40bb47f19556343456b826319d633a417684210ea61d441a887f10eee0a944a2876c8fe334343f84cd784f60a941c44bd798820bec243852295af003c13182270392079c675801702ee05ec081834b044e2f5c0a58320955733ac1318015001e005c15e827b03ce2aac462810302f52aae56b8aab04c633ac00a8ce90842) (ReplayFast.packedGroup 6 0x8140d98227047e090c57487b705de01544db831693fb003441d85bd088e10642bf859b0b92169c417876d150a08142ad89fd04852a4e38b834d10762d040b58b7d060a207c07f8171083a07241028b4b0486016c02a8a930afe0a043be4a93906e003426687e5087613242e485cd098a11742d18a9296970a9413d877c968310644a549e9801a16f437880a9014210643e4808701fe0a0c4c8859a90db1364497483382d6252a1fec0e705ed0bae0aa82fe84db1074115c08701f205ea0e3c1c7045509361fe89ad104500ce0828496801b112c222800d106609b42ea85d900661df40068833088a112c13685d905961d7441b85d5107617dc3e784f1049a1c5c15287e508760bac1c78b51071217ac59f842b15762a5430a89a10d72207c26286a90aee15d42c285ef1056139c23a85e711421e6c2fec9e9129d0bae0068833088a112c13685d9059617542fb87cf049a1c5c41b841906a21e6c4a58bef0686207c2258445001a20cc2ea85f70f9e1764165875d10760a943f2844708761124175882310da20bc63e85fd020a1284256880b00b625740a28abb03462c4c51ecc13134117f6224844709550bae18485f70f9e0d443cd82cb0eba0a94223844b08ea17f440588a110560bac2a6882e85d7111c2228b150a12179c51e823f0486073c02582eb0812033c4514a3d84120bac06780d3028617a411b893c85d71f9430582ea8bfb016c1218205189a20bc1eb83f507620edc5c5882a849b20dc2258445001a20cc13685d50bb20a9405580a9014210642fe85f70f9e20ec5fa84af0966207c411880b147a0b6c5a087b706fa25141a8894b0f3601d41264b418896111400688330baa17dc3e7875d0142176405582db10760a9420c8c27129629043cd8c0b105e31345a58205047e072c5a04c0b898a11d41eb8c0b0921309e20c83510f36252c1968bee98171f9421d85eb071213342f6853f0aee14243634a3d889611140068833147a17625fac445089213fa2fec77d106609b40068445089617642ea82cf0bf92fc60908324806700cc2fe4b7d8c521df25a0c75d001a20cc0558205045a26345f8882a84db09b441b47ed8c520c122e8c1fd03d210721ccc27d0506021c3e4426d8efa09b41cc879b06a220cc3f685d116820bec077881e968307640e9882b0ace1d72362c4c5103d17461a8883b19fa10ac5fa87b710662d04278800d0fca1bc422380a90142112420c8b7d05ee0bec2f182e305ca1fe40e580090d8a1b3432b85d1082a12ec2c7894b199e17bc0ea85b30eba084c13e82830ad6150c043880b07ae1f2464988228ba31acc3f2843b0ba12df61a88cfd085620cc3f2843b088a112440f80e701da131438b84ff095e208c5be89890d8e1fe461386088ba326242ba8b7d0be217bc1b184e689371fe417a43998efa1064136883309361edc5fa894b0ba2264441585e917aa0e625fac7e5087620ec1af89450be617c42f5838b0aea0a2c21584bb157602dc46145d184da126c1bf80fb01ee03fc20e81e7001a20cc37880a901422fbc3e48343059609f224dc8330936209c00686f101520284222844908321df44a58bef17ea0bf407b80ff0f92174413e4bf5860a2fbc0fc81e7083a05ac555834f0636037a5f7c30101ee03fc47b841c96fb15dc2ba8585105615942ac880b177220ba5a0c445089217462e8850295fb0cb41804aab84de05ca134c20f063101d613481e703f201d41a74a41865a225a51ec2cb0ef928ae0f78cd0941f07bc01a828293a707b44e949fd80b6202a4aac48d0a8523ae102820f0eda20ba470c02d103d1db6223844b0aad0ff6223844914820c52136c7cf07fa09b2314c1e703f210722eecafd02810ff64198445001a112c2fb83fc8b9f0cc4094890687fb00cc2ed4399927a20bc2af880b1302207a006c837001a20cc2e7881f02df111422484c90a06209a006c833001a05bc2fb826d904e126c41b416f888a112c2ee8033859e1df2006c83b106600340b7877d19721f3c415857f0fca111c21d844515ea09b4284893d18fa147c0eb83b10936209c40f8987090e202c01984ad081212cc411804b0e2e050c56d8b9684db21b4417424d81f60c120b7c8330b2a1df2006c8330efa32e4006802f8afe17aa006c8330eba1df4006859510560ff441782cb0afe1114225893d005e1db42ee407582d61072017c26d0eba20cc3be82cb039609ec00680a10b9e095401788e100ea1e6c61c890f01ab05c418240758eba072c419877d059600342e782550096094c2ca882b07fa20bc2bf85091972147c015826d00ea1edc3f2843b06a2074417980d50f9e08442fb833b104e1c5c0a18a2b028d01d61fe882f0b2a20ac165857f00ea173c2f5893d0396094c197832b0f9e0d443cd40758596111422585dd0ad617ac050816f0f3607b4195830704a200c403a80fb11c105be1a887cf065e0e62006c8330efa1654415875d0afe0034165844b088a17742b0876d105d00363ae88330efa09b4314879b0b9e165416581ed0152028413d824d11c20034017816f11d6243a126c1ed105615fc2238445010e207c1e98993121e05ac0b8841d060e086c126882f0812261c405490f815602a41a7837d0fe30cac4764629840a20cc3be8cb90eba0b2c2bf85eb06a21f3c24080d50f6d12061978a5681ab15fc419877d1972)))) (q (q (q (ReplayFast.packedGroup 6 0xe2247dc0110032006c36148eb97d22992470c21911f501060fb807f0081237e03680ac918b0abc4eb48c1866631fa27ec5d709fa1762449c57516d5220e07986dc9103240c38646238aae188c2a7483b8fa20d444234837820a26ea419c0110032006c36a482f8032004400d8756905722043e148278032006c00886d0904703840a1481f844e2302405c35105ed1fb60c381448fcb08143e7c359063d1ede50f874c89d312ec27447b18afe14aa1b6c2af071d0036006836c84eb003413a4153801a054a0a5c00d02951e6e0068d108efb003456b42c1801a0b023bbc00d0eed1db60068ce888430034210475d801a2ed216bc00d05ad1cee0068a9c802300340084019801a006238bc00d13490af600682bc8037003400d46f1801a23121bac00d06e91b160068a148cf3003444142bf801a0afa162c00d058918a600688de815b003405645d190d60d443ec459b9a1e1f12225c19309491126046827b007605ea223c8ff0ee511162cc81fd079a14ca21ec74906a21cc221dc9d110e51076076897a883300341608393025e0c7a1ffc78b0b2a21ba1ddc42309f50e661db896686fb29344a785e5037212240158bf905662cf216fc2b30719093605a85ca845f06a40b7c2b3071d00360068836815319cc1aa40a1840a041418f40758c261a32006c00d0f9e01d437880a10f361df416388e0814300343e78075066a1cec050830701ee03fc31b841c814301d4050841903c607b40f98b7b0839023e163802c80f70cbc18f402f8012193c0ed400d801a00bc117882a801b00bc00685bd0832166c1bf83510f361df439d807503da1bc405480a117020c1407f87c9121e05c4140402f80ea00bc3db82df06a21e6c3f8877c805f0dfc03a86f10152028401783510f361df439d81f5132223b407b80ff0f92107448781710392092c13d402f80ea05bc0fa824d00f60a943be802f00ea1bc405480a108320a0c13e8a0f0f922e04047407580ea1d72126c16f045e093441542df82de08bc41580750eba09b619588b0845f2524006416f8f3620ec136835f06c60d843db82df105e33f441d800d0b16160c0b7800d0fca10ec554838f097624120b7c37f0fca10ec0b7822e84db1e6c41d800d00ea1d741f4882f05be1edc2f58a190b0e0814136882a85bf003403a875d088e088464e8949105509b62ae8c4c82df00342de8445089217ec28140ab836a224a03ac00d106e05bc3db826d0f9e0abc03a879b06a201ee4a2883a80eb1df40508233001a16f4055826d05be05bc03d807501521064314894b13d20df41a7426d8efa0e6403d826d0fda1e6a1ccc07b04da1e6c31483990de2028405487c9083203fc4a5439984da1e6c0b787b700ea111c224834f06b223ac17f8319066e041421e871686d303fc043817884db05bc3db82e1001a01d411984470156112422588eb062e286441d810506b212ac1a78823038e155c41785a71552123c2a2416f8832252c0b787cf06de01ec03a86f1015202841a7877d0f92021c03a817682df05bc00682af06fe20dc2de87e508761114224883b0bf617ac2c5858307120e3c5a883630a0608be41384c317fd05be0508233001a16f4055837f05be0abc03d883708320d444a5877d0f362904314871713d227f413e407b906e106403d822f00ea0d443e7877d12961bc440f816f005a05dc1c9826b069d08be3cd8075083208bc0ba894a845f1064136407b906e003420c807b0b0e20ac3be822f0f362644136c0f7129508be41b800d00f6162c13680cb0fca32fc117426d801a20dc5f487e508761b144c4422f80ea20dc006807b0b162fa43f284470876112417a82fb0bca0b8407087b701be324c082812110461c5c07484930ff212ec4c4407b8bd620da03acb4100ea1e6c0b583990efa20ec1bf80750f3620dc378807b054a238203dc07b00ea1e6c1b487b705c200340b5822f0b9a09b43f28447087611240d988eb062e2ba41218313020a02d425583ba845f01d43cd83690f6e0b8441b800d02d601ec11987e50de2111c21d80ab01520284224857f0b0e20ac2e8822b0f9210740d981c911d608bc18b8ae904860c4c5938105101612ac02c83bb90462bec08a857286d301d43cd816b07320dbc1b44399906e003411985bd0de202ac05480a10f9e0b7c67e857f0b0e20ac3be85d107310da641d8837061200340b5807b046616f43f2843b015602841bf833107360e5c2fc82a505ba13c4191812910460eec41785a707d22aa445e85cb0316137c2c58583082e180433c869b06d202541468bcf08b90eee190822704d901d6006807b01f608cc2de80ab01420d2c1dd8337072e0c1c03a82dc877700343e782af00f603ec1828a4103961edc475823e849b26443be407b906e003438b87e508761064549879b07fe01ec3be81cb1076252c0b585d1105631646718a8115ea29d421380e901da15cc61b83bb144a2d5412643ff906e01ec006877d0b0e20ac20c88330ba101ee3be8717001a106441d834d06962a4c3cd823300f60a941578b4b04fa1f3c2bf894b02d6021c20e839703920d041848227117a169c417407b906e00341a680a113fa0a043b68587105614ac29880390f6205ac20e81c9040a090c02d880b07fe207c264807a8edb20dc006841910761f9421d85eb0b92169c2d5894b105e05ac043876d083a) (ReplayFast.packedGroup 6 0x20fc23a892f09ca1d043ea88f100831f541998309026e010446c875680831bdc3f98233003e31141b085ed0082215c28485e70a820b8c1728d2280830f2c020806905ae31ea622c82507160e2415280b718f618f442b85091889321e6438d2b11b21d0467bc0f919ed236646c87829a570ccc25a807102b1349e1ac85ed17c20c7a691c5730ca2084a643c333096223a41f18c870e82349c67bc0f30ead21b6199893f10da0c1c65ac1e303e61b5a49fc307122b078c0f986d4921b0ccc44b833315fa18dc67247e5892217842f987e50a8523762d68b8e8c5733dc0c9833300fe18ac0228129024204940a784b5107a210c26c85f315520d64422856b05ae096c48486d70cf200dc3fe462b99ee064c03f8d23096220f4421873d0666243448a88c7196a2d0410c88dd0c560d6449f88449a4733dc39e807f07c633dc0c984b5066623a45a08c8699ef33dc2588ca31a5213644fe8d229a5313244294d23832601c41998d2318160562691cc7511b933de03f83e3096a04a467b8d229a4f03e46434d23832612d463a896c990f04a41998c8106460c9414e815900d6321c0564d2189ea0e2a545c32d15fa03d407e86d711ee1dfa0c9c19300fe0cb418082ff029a2e6454583229a3f165468ec2bf05052a261928a890645340e264886a995f0a6465741938326309e3ea881f8fba13243e8419380fe207c3d0885d0e820d4442f876310b204dc0c9883f1096209463e83510bd610ac3f9830908ea131425a8d0309ca346c2f68c27055a0e3c05880b9105e09142e581d510b627d442b4c2798fa346c54a88c30c7a143c1c785e70a821fe411a8c269a370e241c582ad0c79340e1a884c50be617bc49783631a05064e42c885f18fa209424581290962238c1f1835906460554255819302e9207e667881f1a331ea468ac4c90f39207e40f8d118ed613243af4d0f980e33ee3198bdc903f01fc67d884900fe207c67d8d0b861204dc683422f99fa2d4411785ee9a130e9c1d487ef09b21242683c843108e20f440e87eb107613646798bab171e132c26184931a0716b4680c6a90c622f7267dc4c90f16052c649cb4b17df25a4582481f9926132403f8bff09620f8c0a58b4b103e2fba67cc5f319ef134c2554cd1816218f246fc04311bd285e009816b142e02b2311c2a10c4509660f581ff0db901fe03f8cd104b133d6429886d108d096612c807f065a319457e8ce581ea03f43674cd1829a2bf24fec105125d0966520807f84b201fc39849eb92e61f4a03fc2590faa1f7c03f89eb0fa613641998221064a041449787d093d70ccc1108129131631944fe86dc84b327ac3a089eb00fe334412c84b506660884094898b18ca1d5c4fec0f900ca05624f5c07f13d627f43d54c8981f21b624fec33313fa25cc3cf49eb80fe27ac12c89fd096925ce110897312210966199822100e2158c12c82a512e60e224f5c43b00fe27f464489fd0666088425a877f13d60c940388563024223cc0f786d699130ccc1108535061204dc25a83e700e2158c672825905760b242a98049191202b2679c5e508fa0bdc17a81d3039a18b203fc07f0fa201fc3ea868b89921f7203fc07f107e217c66887410f421d8c5a888250a6a0c2409b868b096a212c1f38cf3071e0e2c1568363152a29b43198bdd13f533ce5a88825026e2aec31e80af0f0620bc046817b02ee05545aa4cf181de1822345c763104a0c2409b848b025212c4408868b07161e0c1ac81530646055459e8b4f0ead1a2e5a88abb0c7a0ab402c80b91626090c1fb821707ba1a2c32b4cd18f4223c61a8885c80ff14d4184813700fe0f9c25888f10f261e643d5874f0f3e1e7426c847519d224bc1ed86850d1a18e45e28ceb034206a46688b5114d933ae1dd84c10d512f165c789110af60d8c5e285e691e301fc25883e70a6a0c2409b8ceb087a1d2c39e8bab11e21cfa675c07f09620f9c29a8309026e33ac5428cef90e613244244a85975633bc41e881d0fd61d7c42384d916a233f42f784c3099615d4542869899df1324478885299d72fd41a8815316962cf45f748f189b233a449783db11e22f725d5c36317552f765ee811901a60bda674c4d9179529b621f8a6c99cb1e043ba877b09b211d4497849107b61a14346863919a20eec26086a9171e24442bd83630bce335e172811899a30e0c488407f80fe333e651873c845f130c2658575045e1a62651c4c90e9132660e7860880ff01fc649c77f02a62d0459e8c7f82f6313604386d6984f03bc17d407f896a04a403f815518ca302e2648b4a80ff01fc0a98bff89921e2a5fac8ff0edd01fe59e84b502522b5c26486ff0e6a01fc0568169160a02240b9407f80fe05ea5f7cb4f0e692ed63a783510ed529ee0ea83b70a462944285850d14f52e2e264873496fb08842b0855296f7333c34c85ee96ab05a464080ad069608a41904b4b81e603e439a4b4981e603e436a4b4181e603e436b4b3d8242298a56bc229153b0de4193481f825a037c0c98c92889704b422580de802f005c40f449d87aa12741fb804b02b12a4e01e852e921f004400d890e845f0db462f822f118a2fa40d08b48950b08bc4614a6582d202b2030c0f900c2056a50ac05907ed27f609488c093d3132443949d192720fda4ddc969079d23ae26288ea934b0f1c297490f80321c42481c35b0556)) (q (ReplayFast.packedGroup 6 0xbd417d82e305ca2f62020c041109218ac020c061066601fc021806b00820884006404180c201041998069029203d4090815c829301a4030807f00e20f8c4c2804b008221b40a48859107e2044425885707ae286a0a4c07100d6019402181490666053c36882190019053e26c83330fca1adc0c9862311d1052603283330daa23a40a4893e80ff0104030833300d2204c03f814f0ac622d447981e303e60eba0a7c33310262a74416814f107e2044425885702c603844bb414f866620b44b9816301f61cfa03fc07f00d201841998041102632041fd83e50816174421f885710b621640a785a7018e0814128800d05921e0a21fc43f11c2136419986910dee2f3442246f786662f34264886e8d232aa443145d188160ccc2b586f70d2207cc12d43fb866604a44e5898511d217420c9c0fb0e6d01fe1f1806900c20ccc0208813130a064c42c883f1022212c1eb89fb020a057c474807e832701a4030833307c62614640804107f621b40c9843f11b22386520874491b323745e6881690db0ccc45843fb8666204c1fd86f704b624240f989150da2237435b481381ea04840af46f798960b5a1fdc3330ace0fec430884f1086205426c83b7125e235c0828caa87f7159c19983fb087e1bdc39b8333189203d44368125191e0b5c409486d973208146474813840a09440e58a7919691bde19980fb145a057c311c10510d910fe39f833301f628b449f43fb90262132020c06100d210fc0208a8b0c461d0411086f7066627ac624812507f633da311c2210dee0ccc032806b064a04840928757015a188c4b04041887e1e8442e883f10b21f5463e8351104a018419980690e82238442583e508ea236427289fd008220424fec4e5061204dc1eb89fd13f6012c0828bdd07ee349c31a838b0172268a4fec3d702c2041424a85e5174e0bda020c07113d6049437b8333008233dc10c83fb87f61e0a020c07113d604941998a2d008127ae199816091b30ccc3f2892f10220414038815f11b233da21fc061066601a421f89eb0e621f64030806911c227f43e9443f80c201a421f8a8b066625cc225443f999e2f1403080691a32112c26c8333045a34243f28c7f00e2302c0828cf5092e0d4421f8c7a98170ccc4748c0a98ff2064622c4c91019302e0af8c0b16812f16030806911c2333a4f5ca8b13d527f626c87d113fa0ccc26c87e50f9601c40b04a9d844215740f288f2951708841998129130a262c4748c63075d2a1607986c291c30ccc4e580f31509102e03883330ad2238420583cb11ca04840b04a85866604a44e5898511d203e41d74a2d824203cc0af48139026237626c87e587ae00ce01987e4905f0de4056406180c21d043c1815319ee20ba416c32d0252272c2538c6501ea174607e83ae80c301842e887d08efb30bc12145d18d160186030822f999e08bc5a081530efd08be2648a9d181508b6681884280c301846884223978a33aa030cafd061204dc116848b09b23424030872d0e72328c21e877d0e910186116822300d2346409b83090ba2122c68484d900c204144978493107633ca030c48b1a1213641848137105a2a14030881d045e211a030c4c914c60182416ca6311b917462458d0909b220b43d28d0310d617443beccfd0bde2eac67985751a1e124a116cccf044608b4225cd29107908b60348129089608b403084c90ef923c662085228efb1dfc3be8c7e80c32b5c37f878b0efa018246ecad717ea0d443be86ff00c31cd4043806119a602b2116c129045a1e1a111c22311ba14d43a08cf702961e0a46ec7410f0620be4b4882e8447088c622822300d223c44e587d309b21f444e587d3145a24ba111ccfb11e201a41848137044623745458a0701f6328a111c5350252129c192832315120f8c111837b11be058267dc8f100d20c2409b89cb11ba33ec545ca8b0f3933ee57e8a0691bb14d446e8d070ebd23762648d2911ba1daa4e5c12902b923c64e588f10fa1321e2148c3691e3272c196879d139623c43af4c7b89b2132c2618c7d0bde2eac2d688c303520e3c4f4c0bb09f523c64e588f10a6a1cf45a0814b0efd23c64e588f1025214d468548f191e2272c39e48f1939614d40348309026e1dfc683822d829623c44f4822d064d3116398853501f203cc36e814b0ee5281e26487a89397328c26489cb0a6a2d2c0a5878a9397272c345422d845a029c27684a493d30dec1bc88df02b5272e4f484d908ea281c4e548dd99d210fc26c892f09163424488836306c2311426384c118f630bc46e88c298f71364121853d0bdd272e4f4832d09921ea4264876b026e0c24674843f09b224bc034891106b231140ad804b1396090a622c363055a0e0467d8a9493d334a465189e90a6a04a426480a706f60c9c1168a9d88421e2a4f4c0690a6a23c4622806713d2112c09484a711be0ebc111829b064d27a6034853511e2112c0948a9d00ce27a44c283af03860dec19349e980ce04a403484a713d2237a622c069153b04a40ad49e9875e088c54e48f187c62612034c069109201a4315c9e910bd0fee0f0825105760b24056419387f6218a034c0690c56064c19988f101ea053c17f48f18c56064c0348333029b0534181414f83c607cc3ab414d83da1e0a03fc0fd0ead01a6315807f10b2064c3d08c87020a04a40908125029a053c1f2884b096a) (ReplayFast.packedGroup 6 0x10744e1805f122a0be40e88a2d06c62afc1cc4a2d81da0be40e88915083a0e646378abe8733259c28d85e680bf179417182e50732259c1df85730c3218c402f8093158230ba511c5f10aea26224fec4d70be527ae1d483a50fd6259c387486d884e21b24f4c35907022d8a4e8c1d514ea1494290802916c2316407387188157009c3f480cd015501060208cef10bd272e07e81ff060d0cf607a80fd0d7d05360708bd4829305244fd40ab87120e2c50c80b7050e02aa0a4c68507b5010619e87d500821ef40a4885d104a04dc3a0882d0f420ce407d814c905b0d7c1a887e9105a3022181c0f5060525ce0df85e6905b0e241c58287016e05fc31e433d8292010419e87b90fa2211c39e882d06a21a2e3ce89610efd0cf6020833c88170ce407d830703da1e0219ec68b067a102a4b0c339127f07b4692433d99462ffc19e893f01f2328c5ff8b4f127f08640a98b8a92130ce4469863712121b3c0f982fe922b03bc34749098672225a458c3391161110e0738b728883110c22085f4920301940f7825491e707bc0f086f291d31e3c19c8637060232a407a86f2829305243ea876300821ef442e843f0f421d0407d878311c3054c18281f913ce1d5a0c9c35f0d22064a46cc3d716c913de27b87e8905b0d7c6908b9090272f942f844f581fa2aca225c1e70d9d10fe1af8d12876b098405642eb841e151445683d51785031e10780c68293052440f422f83ce24020a4cccf089608bc07d81490e9a08640a9884d0d79053e0eb882c8293122c11780fb05d60d7c0a4813709ea20740a78813108217cc269843f101a2f5426b84d306be0ed418a810509490ed62f182e705d22a042f885230aea0ed20a7c14f108513d611782eb029204dc245814f01f60d7c5c884d309ea10fc68144f58916053c27a84c9103123161218ae900b913d626e844109a60d7c24584f506260c6417481050be2046c251863507aa271c1828ccb134513d610584f491070c140f58b86887f0f7c2548105087d13d627a84f3071a0ab411c89d088970bac19ec821089508be68882eb0082052419e835f045e1e746898846845f281c5cf8105045e0572315c631023510fe18c820514750bae020843e843303cc10c414985d605243a042eb8292333a0a8c99103f60baa0a4c1510faa01043de876306be052442e87831a261e8407d830703f2079c4de875682a3054468845d189921daa24ec0f901e61af20a8c151103d0fee07c888282a3054402085d082a3052444b81508433048c5314151903e0544258821884b301d41ed42199222112a0a8c04102a21ee43ce883b180505460208151081612d40a48219140d08b62668be48433132463f8c030fd22864401883517ea04141028a7b045e054c432821910de0ffc2ac8529131a154c01f862a84331154462849d14710546020815107ce12c44888259109d0546020843f096a122c09b83fb045905260aa814900820cf40a88218916b0ef4436c42b0a490a7e2a9854d03860a7a42cc0b90c791a4610785f304d221ec51142198f06298c0a9884d0ead064e1af820f114a17cc134887d05ce0ba40c485b1023618c431a82190ae50526020833d0292064a111c0b713d1064e0a8815514c6064c36e81530ee5064e4268772829301040c9875106be24440c9876109621d64020833d0ea205240aa82230a6a1d6c3aa875f06be1d945ea83b70a4a148c21584c10a16143443d89890be20a3c32982148447064c02087510d220cf20c9c1490a6a010409b81930916136425a83e710b20d7c1b183610f5e1ed43dc8475125e33a41ed8a6d0d0a1a340d48639044521664888192909b07e4182484b8b3e08142a8482189b22e42409c9910efd064e020815102aa064c1af8a630ee21bde0a98b4f0de5064e020833d0dee064a311cb950625064e3118155026e064c25a883d109a0f9c18287ef1042072c40982ad054e1e045c881f903ce137436a860f1342032c319811b062a178c5ca882d877e148a409c38d047e09140d081a90416183c30d805d00422d1a0c9c62302a2055425883050326204c3bf81e714c61b5a409c30503f21dfa0c9c305102620b40f38b910326298c35b41938882072c42583b70a460eac0c9484b94c61b0a416c1cb0f0a1dec3ba877903262e42409c305006e05ea408c785076e1de237bc0410c461a460aa8991060a07fc0f5878102a205545c884d3095618ae53183ae8c4705543dd87b909621ecc59587bf0f6a1ebc2f98bd50327137426b83b70a46142c26384f50be21aa41c68b6f055a26820a4c041029213640c987d917221f020c9c14909b2010419e815102aa188c3d687d108ea17cc497830d14c6064c3eb85090bcd188e0a48041122217461af843f8f72102e26487c4829301040a881490fb2213c3e084b106be0f8c67c41498082052412c87cb09621f4a12cc13704b212c43dd814f0ec109663d98759029f0d7c1fd414980820cf40a8815507ce12d40a487d114c6064c0a787d683270964182414987ce0f8c020814903261d441af8cf883270104205835f0325102e020813703260fee10788a504d221f443d854305d217cc22185b1074e137408d86310c6a2e5410cc9a3055a2ba20c9c7b90f7e053e1db8bd511cd05264c8830503fe07ac35d8c8301bd01fe4c8874c80d3310417a82fb194e0b8c172862c80c3))) (q (q (ReplayFast.packedGroup 6 0x1dac432886f0e4a1ea415785a7065a0a542e58205089a26744ac8852933b26741ea8475133e206425984050762239c66c8488982f305c67d4d0781f6057260bcd070b4e343c6888d1b182e1e8a68dc32d0895344660b871e9a1f0e041f4444b92f62bf452088d305fe03f4225872a9a1703ec3a34cfb9a0e33ec68585eb0b0e29043a14d0b92921c7a683c7a70e46340e520874699f725243d14cf98b32270267bc3b718aa147c07280eb16c133be2d18be50d5204343288cef062933d604689c081a70674069416f8ff22fe458b816e8297052c5a5816300ca2d464f387348bfb0e2c5a885fd162d33ce0b5817699df0c64173821499db1ca43a68c891516309451d4625967e2d444d08625037206f41204ceb91421dc2674c72f0ee2054c60c81f905fa30943794b778e8a2ddc3c34cd78e5a332e0a98cb5974e31fa656c1830c792c5e0ce8b16961f2c4c58745d18ba21d22625c153189532ae0ba817b02d6021c00e4ca98b820e22644ca8b060931de3a1878502a631dc18281f9184a1b0a641c3a50756147a63fc15302f605d4043816b0db131ee1578a9f17d531be02d82428bfb17f45264c6980561fe2577cb3f149a2bbc4a74c4b952e0c140fc8c250039309e1578cad048a08344ccc05500b626625bbc14b16ee0c140fc86d1184b3244046801898331cbc5c08b830609302e49b87c4980705fc0554bfb96a20e2c0c18d1a97b32fa433f4bcd870605125e2c105025230644294b498e7e054c5a44bc38ad60b5c5df821d04a52efe2b582d718d202b25bec4af07c22df25dbc4b300e223240af812907c92eae07d816294b30f94464465588a228fa019c50907ae11d418485e70066296463e82e30c6a1954109403388ea0c2401985e713f6139466b4b5593be2d540ba4ba781e632225c5c09503592dce0f1873496cb12bc4c2493f8e6e24fc3bc48c98ad62322595c743127e1e1257bc3a7075614fa576c47518592b061eb85a717da172c2e4853f084a116428788c288e71f941eb85ed08e52a8e3f283d70bda151251dca3b03da078c0f986ba94771d340fc81e70d7924ce05b88e185162212069c1a31341017e069878306fe034c02f87a10e82054c59988e090430d0c1804399841616ca08ec1eb0a55034e1bf805f140e0dfc02f80d309922b045768b2b034e072c401883507160e342608aa301c20394075830715ee20842638485073217cc26e8a3b126604740a24aa3834e13041c681471266131c1cc85f309ba2a8a595c0d315822bb40e5830501c2069c5df8bb695db0dfc02081ba9583034c2648ac106be2bb457bc7c506561daa576c0d309920dfc57b81cb00be0c1407081a715aa069c1b18361146a051c4d0823b15d92bde1bf80410e4900e601c83ce95cb0c14545832b0ee21cbc0a98b8117052b6657383049583072c17f40d386fe034a54dc30105fe2a2c01d88ed0c6e2e12516c0eb15b125ee38183010a261c1a44cc1fd1a3d107609684a481a7010402f8a0701a6107426486a186be1e2c3e281ed06561d2418381530ba303dc07f87348a27054c573441d837613240d38233100620d41c584c7098224442f9838d0732137455180b3028e051407580e5090a0476289835681a7010402f8a07113206ec2e884c9034e0d841b1835f100620d43e284c709822a6c5fe838f06da2a5446186150c661a8420e8a2d09f6206426c8ac10a16148c243848312f6179c069811c958321bc3c5886508bf1594450441d898e10744b8845e95370d641c083570cde268c02a8c25153608f244cc04100be06ec2e88bb7054e0ab444c84410be613744d1866f09920d5a559c1f303c6007254bc0f7152d2a8e2208a3a952f03fc00e4a8b8e521d340a980f701fe1af2279c0d30bcd10762428ad51342130426384f3151617bc0a28241083a230c609857b037a179a545c6150d42221402d845e8a2719b433786330c12183408e82e70a2528ee5718884947315942ec4a2d80b6319c24383f887330e34159839880bf017c61349d1851a15024d2c61d0d41227633683548fcf114c57246ab985e051233fc2f7098a2bda268c6090d56134220ec3a7000e33a408e4399871a204c26e8aa283bb142c2be405f8082017c38c883f0fd6207441d8847034e0e3c39e82a51756226467e8a2d0afe072c3bf827d12be1f9a02fc04100be0e6438e88250fe6217407682f70bca0b8c17284c5099a0bec4b38cfd005614743fc89dd131219242ba81dd0be22cfc54a43998376132440184c7083906ee264872480bf0bb4020888106a210f422380ed10ba200c41a81a712f6051c02f82ef004606ec1af831319da24cc33f41bb834e03b40a38351100620d402f802305de072c4bd82ed13a20d8c1b08a23176a0e6443281bb00ae31fc5828569134906ee1b18a950c6619340ee80050376227408e4a23804603b40ea805500b6073455e49d186a2072c07681a7028e200c1768ced054a08ec1cc8865160a16644af43ef844222fa02fc0ed0982069c0a3897b111e0be426383ef00be274402a804f0ff22a5451143fd85ca0ff2516c35f034e0bd417d8bfb05c60b940748a950ae602cc11186311582051220ec1a713862264526894f083a0e3c1af823b00be0fba33fc1b5050e26da1f7c5e505c60b944b380250ae62774318867f07860fbc1f584fb19d22a5a1ccc1a701da) (ReplayFast.packedGroup 6 0x52e003801d10de00bc39283e902950ea618381ed0f150db6259836c829721ac3c581ed0672343418380fd01ea1cd2017c725106a200c119805f06fe0d641af836106c61f144b6833310a6265c435890d0f5200bc47f843d0702052c56084b3103100be2d3847506c60d841af805f09e2144c07780e707520acc54a87f90c1214442f3401d800e08cc01787ff07de1e9c1a88cfd003a03b417b85e505c60b9417d89670a3a17fa00ec02f0039028623980a1154519fe2f685751a0224ba24cc5f100be13c424c83890516238a24cc5f30be20e241c584e512650fbe3b3802f805e0d4442c802f06a20fbc09b80ed05ee17942668ab7129e27ac2448be9005619fa1f7c36306c20d7c0178351000e0fbc67e84990afe161c3b887c1198607c43d7c55d0a550fbe1a8836106c60d6424c83ef0c731c3c62187fa87df0d641a88cfd0b0e0d841b18499156e13145f484cd06be273c5f38beb0c720e3c05c8bdd0b96167c2f6892f07de0ccc4b68997109d0fbe39083ef0e3d1556383896d0f01126626284cd0b4e2bdc55b8be7093105be171816e8a2711d417b82fb0bc60b8c172854104262b3c244402f800e20c42898ab70be617c4266859f0b4616ac16f893701ca03ac3d7879319ce28fc3cf802f040a08843c7831906260b9c4db402f8f2608cc2aa88bf0f2e1e8c1db85871302147c286802e8f5f20c455b85130be613342f885a30b560b7c49b80e107d2001c1198941133207d43d749998a2620c42f984cd0be2168c2d582df156e223449b47af956e17cc26685f10b4616ac16f893701d603941f487af133a1fdc4cc499d8b56161c6418999898a33ba3d7c7af0f7e161c262848716c2147a4a0c23306560c1c0f68a3b0f0e1dd41108a3f13161e0249bcac309762c9216fc1a305bd184608289fa8a27001c418835f06b20dfc2fd805f126e1e4c396876f0f1e18441c083830a261e941108327020a05040708c7e8a27169c2894611899a2adc1b18be90c2213141c781a317d524de1af89370ee21cbc0f68153183124de119890586562a6a418c007120a20c242cc8590be1241648488bb8e5a332c3b74859995217aa418c0070e061d6e384870703da054c56c436d80e22eaa003c05f09e20db4003876b10de0abc32c838d0eb603b40ce81a30f3717c42f985ab0d4d1d6e3b5805f0cb20abc1c6883509e20fa42f88abb10d616ac66889cd0f35196641a880306c20d8c2fe80ed15de2b6c1c18a95145a270c3fc8a2305f117f63a48725093b1e2c210c4211925001e1b68351000e1da441887ff0cb217f424e465986da001c3ff88310ed20d44577849d86da001c00ec7230e8e1e240a9865901f203cc00e4007800e31843aa875b06a21334262838907162aec5f3400786a2001c3aa875b093a03b417b85e5099a2f645d0894e8c2317ac2628904893b001c382874d0e52054c557808d093a05ea24cc05f09e2169c1d4c38f10b2172a003c36306c20d4400380ed0bd62adc2c1858b167e13145924007855e0d8c1b0835f06a2017c27885eb156e160c2c5838f19a2131442c85cb0b4e17b458786510cae1aa430883a70752001c1d2870f0f5e1fec08c83f909321f844a087ee86db0db43d487cd8f161d240a985d117dd1e6e43282af071a20d402f84f10be22aec2d5885919a21734122857f039614c459383b107f220621b6c36d117119660a98caa88972fec2f9436d8ada112c1b6837f0bf6017c27882af0f362adc32c8517055e0d7c1b083630f9a0e0c51688bb0486091458981df145e085a45dc4cd055e2664430c5e90b991f361b18361099a2fa459f84c5164a2d7c59180e1132231fa3cdc37f0bf62adc26688610f361f343d14861855e196402f47cd899a31dc3cdc2af126d112e225856d99da1d3a225c36d06fe17ec02f82af0ada112c32cc5f30712134c2f4899c8897145c1af844b0e121e943b7872d0f3632d2225c44b117515b6157836d06fe17ec02f8ab7099a15b443087a30b0e2a7c32c87cd1339218626682af156e0dfc2fd805f10c217cc269899d0b0e31da4ceca730b9921861578861126f2a7c32c48618e3e330c19682ff039627a232cc36106be0abc2c38c8315ea173426289cf0cb2085c12180b518f515b62f589450b0e1efc3d188610e3e1d0c3c2832d01f62d521b6c05f09e20db42b689370ed6200c41a886f133a1ea24cfc6c10b2126762d382af0b92172c21283e9155231f41b18999184e2c4c0e5899d07062714182499d967e28f43534937917224dc3a7874d03f6322249bc5a7055e2adc1f4836106c62bdc26685c90b0617a459f8c0e8adb0db41bf85fb0ada1da441887ff0f4e1c8c0c98d030f8515b62b68937175e1d4249bc9370f1e22ee3b88ce9150d15b62b6874f0e0a0cb4543874c8adb169c02f82af0a272aa42e584d314e5112e225832d0e0e1c0c289899086db15b41b6805f09e21dac401883510ca21bc15785a719be0a542e585c9041210941f48aa906c6309c25d8b0a86db0db445cc7a70ecf1e24625874686db0db43b38c770f451d9e29a85871172343c3b348b98b0e22ea1b6c9490eca17ac62f836d0b06162c1b08363098a068c58f456d8ada22e43b58c0b10dd22e64ce88b90ed220c43ff81930f8522e62d3894911720e042f848b98b0e22e24cec7650fee20a40c987be8adb14d42b6805f182e)) (q (ReplayFast.packedGroup 6 0x24c42f9844103260e3445a842b0846147c1fc823710f50d5e25784a506ae041433783190d5e0e6238ac4f10c7211040c98d13012e198437bc5f30d33134c53046618e6e1e5c3bc80fb02a6279c5a786b6812f17c426685f3076e24c426280970bd2320a04bc5f10d42025c1c6c4410d42137c272860d16d61a643218b8b0719064e0c983a714d118e6220844a8c0b1f1439787990ee21bdc3c745f58e1617d4034871509e21c9441687030eb61c1204bcaa3012e1a622fac70b06fe08cc1a18725087e25ec38442b7876e26041798c548067018403484f1006620a443287550c710ace145860480670acc017806100d213c431c82ed0fca0adc3a4876b066600cc5fa81531696279c2fa8bb70e6a21ac40c8065178a0562019c389054a1dac37f802f00660de41bd80ad08de27fc040878a80671dac199802f12da24cc4cb88530066206215bc6a106a206b62f8838907160a2c05b8abb056e19840d647e58f321ede24e87488f330d443db46398566018403484f10fca1e6431c8cd717e91f9668d82b380c201a427887150e4a0acc3aac3510c731a842258498856725a438441198026002c388406180c201a61bf804100be1c62030c06900c21c7c420802f0e861e140a988fb011a26740bd83c915090186034837f056618e403088bb02322fd2030c63900d20acc1af83590eaa1fac3dc88470f3a17ac2c3884512661d7c0ea806111e11d561af802f0eaa1dc43978153151a02344ce817b079203cc3794755805e0d643aa87a9126619643b5475591760d6449984f10bd616342c28ab7098a1d543db86df0e52054c557808d133a05ec1e480f308351ede0ea8bd68eab0d841b18b230e9a1edc15688d48c7301a4159851386be346c48142b38e3200bc3838703121e054c046899d079233cc388406980d21c7c420802f0e861e1447d808d133a05ec07c83d080d30dfc575806917ea321445d811986a20aca034caeb06be01a438587b30f721e3c3da87c50ee20edc0178443098a1cbc26688f10eaa1d443dd8a8d043223cc61a406995d60d6408c87190fd620343ce80690ebe0ccc4b68997107a210c28487e480d30754034411995d6266c1ac811910321ea432c876b066625b44cb8853006700cc435411986b21a841b0836306be315c2f58ab7099a131445d83fd0c7211d428987550fc21aa4342863107b6046424a475588ea0edc4bb80ef0842179c17885228a2711d41fe8ab70a1224342f387e105c6273c33f861301de053c2894639956e13c44078aa3075618e43aa83a517352a8e55b86a9158a2dea478c1d511e1203e29a83e315462d944074aa38a1229e465381d503a21e543aa896d0fdd266e01787250e0e17ac381857f121e02344ce83d1007e00f4551899a95d70d7c5758d1b12d31c1c3818153121e2b9c4b44aeb8e16240e3b8872f0def03ec66386f68fcb0f5c48187e495b313343634acf8a7a0c621ddc3bb18e613ea560c0e117c5224e2f5842b0976224a551c34d02f12a4e0468176951f05141c6810f054e0ab434dc6210d361182539c6250bcd28f61a88a3c94b3143c29f49cd8222273251eccc1197e038c5f14a2f82a62dc44c849e9960a32e44af49cd983a26b24e2c359064604145e6499d88ce165c586484b822217c442583189333054c5b8498b86f620ba4a0c03f075923561b0836311aa0e3a499c4b3066601c44b6899714b1019e2b280670796103a092c1251235151e1ac83d713f62bb408285ed0a8e0c7a486c3d715da240e2f6853e8beb17d41108c4900d6003247fc1f316e5238e3998a3f0e7d235666882449133163428f484f84420c9a41ac3a50756148c3fb483183da0c12411c9fb028a016c02a8a6c8fff0c1454989348f83161c2668cf68f3704b45314185830a17ca350c5bd000d18161c58389016e32b2055c2f301550aae2b182aa8beb12cc5be442187562d82006cc81001910661ca84188753054c658437d86722caa16fc00b11310aae2588604853303ec5d3424b866e34920e3c299038d08ae11586f284930b9417b416f8b92172c212845c803b011409780ac800f017c2788007003a21bc01782ab01da05bc16f85f315861e6a0b7c83510060d641af836106c61f143a4816f020a0df447f8381160a0c8c193822104960924435895f0b4e15fc2e4437d81da0df20b7c0ed0282050c1c182f7129e008c0b742ab803a00bc43788351006001c3d486a105be0ea43e2842101d60aac08889ad10ea2e5427285f10b562682155c803106a1ea4350842101d61f0416f82ab021a04e45e48aea8557200c1f4842101d608cc18c8315040a0b9c5ca85f50ca20aac10a47c18716240c069813908e72e5418a442185be017c278879b033a2d5a1d4c007003a21bc01786a1026e0cac210886b04420c9408284730bea122c54783a88beb0e340ce82df00be17cc429886b09e2235440c85f110d6167c2d588bf12721a9c432813f143511ce152878b03da0944183804b10451086003801d10de1a841f4414b94760c1a017c01d10de001c1bf872502961ea401788ff0567108421e402f805e20d440182b30f8a0fbe5cf838b1122300c61542b3906a00bc1f7886b0e4a017c278833304420e241c582b3055611cc429863d030605fc4974473895e04a44c58c6518c61cd21f7c05f09e2169c2fa83890716060c15982ab0c79) (ReplayFast.packedGroup 6 0x75432c8a6714ea17c42f984830aea1ab2049cbf50142001c11983510e5a054c04987970456080c01d8c7e8457054c371837f026e08cc1a2805f04560d641af878f138226742cb895f07920afc63686d8845708ac2cb89c0845717c42cf81530dc6017c11587a5024a038461286d9010e0a0c66982be845711a4371855f0bb20afc0b481eb99ea05da092c5f10be631f42d6837c812702841a887a3099a1e4c02f84f10d420edc02d84c507f20d5c55b85f30be224c4354869d0d62118404981a3151e139a050c37f000e04945fa81eb01422ed40f8823706a208ac21e423785661cb20f5c007024a2fd40f583510e5a054c11b82b30f2e016c1b685590f4a31f41ab85f30be216b41be80e1184a1b640438cd305bd0df655b8adb099a24da1b6c05b0b2a291c1d883f907ea11341ea83570be2167c2ec82a50486081429e85510f490d5e1bf813704660d141af89c50f1d0ace0a98565148e0f2c1e380190db108de0928bf503d60d44396815306fe04dc1198345000e165402f81cb03fa1b640b582b3046e17c42cf83570f2e016c5128387028e0514070810514c50d5e2348a38846f05ac1ac8237069e03841378c90856709cc0bb423786b20d7c1c185dd0f1d07ae0928bf5000e017c27887490f5203b456d81eb0456206402d89710cb206741c385f10be62c44353422b82a6159452383cb078e006439a41eb81da072c17c85e512ce0ec44ce8b04824b049400381eb03f632242b388a083d71d34395856703ea0c1407b80ff0d7608ac08e414d93ea2c12092c007029a04944fa89a8829b04940038779029a07ac115c593135105361c08383144a05344b841eb80b604943bd87750e5608cc1bf81370be208ac0e581ff03d62e2417e8a2504822dbc35d8343055a0e1c3cd8a2d028a1e0423a8b97037a25ca115c1250f1617cc2f8877b0eea001c182898d01c22ddc56d8ac3097631f42d684cd11850496003845f132203840038c3b16ee0bb428b822b0e72049439b422b932203840038c3b16ee07ec176851702a62e0407f867d0d6e049602d897118fa0e0c1c380d30be228941218b130c9614f40ef83b907e901fe458872901f601fa050cbb517ea159c2ca81f105960a0c5238039886a00e2033cbbb0a5500be2fe80a1056601840178513117500be1af80a100ce00bc030803300d2131426685eb024a08dc3b8872f0f76054c10c822a846f0d643508237095e04a419383570a9226121abc129064e011c2578517094a15fc55b84d309d617bc2cf857509fa1b1c15f8774846f1e0439f823716922d3a092c35f06da1ecc23a86a1156e00cc28b836d0fc21b1c2bb85e705c60d7c1b1867f0bde134c03480610e6e1de4376857f07fa0d6427883570ab220542a08125057e0df41568235152a33c417d437d86c20d8c1c788d50c7a072c05783b504f90db655b836106c61a8403484f106da0e9c1d283f1125a1a6a1b6c47507fa2adc35080330a2e01a427886c70aee179c48682e306da0ab454a8cf117c50db61fe836106c60d7c1c788d519a2074c5668b0e86af15fc55b836306be0d6403080330ef21f8437687370cfe17bc269812506ae02bc4ef8ac115290d5e0a980ad04c214ac294834f03fa05ac1d640a1814200bc030803300d21b7c394874d02a62abc4ce8435079a0eb4079817a80cf01a4030802f00ce1bda159cab700d213c4225406780ce0d7c01780330aca00bc03080331176346c67541ad82a61b42033c06100d200cc0178067098a13342f581ad06be0d6425986a1046e0acc3b8872f02a6086437942b3956e145c09488a9064e081415986c7074e0eac2a187fa856715d44f885ee846f1e0439f8b4902a6279c36a41ad805e018403481ad074e1a645e541ad956e0d8c1af806100d219fc34c85ee8143028411986a100d213c40d640a180d20184017835f014200cc2b386a1156e08dc3b8859503e20b2c52382b30e5e30d41418087079d0ace0f8859512dd08de1ac893306b20ccc4cb8517098a13342f582b3046e1552159c33314a6181c0358678846f1dd43bc87870d8e15dc2a340a186b21f14199896d1266265c4298819014221aa030c7030d421c8c01980690e0e1b6c0a9890f133a02341e68cf3083500ce01982370ebe1cf438c837f00c220ec34540618066211c11b806100d213c442c81ac846f00cc03487190e7a207403084f106fe112c3bf883b0f3a03ec0a9819393ce213436b409788d215ac2ec403380c201a404b80330eca219438f82b306a20df43d14033812e00cc3df871f0e86219421f87a301f61e140a989e7169e1b0a04bc23700c200cc0c985f500d200bc04b876b0e921e2c165836d10320d5c435856112c21ea46048153040a2d2c4f389010e690db63c5874906da01c43d487e902a604145a5892486af261c53c857f03960a0c043815316962d4204bc2b306a200bc2788357012e19842b688bb06db01c42b5833906da23d4395435786a214241ab856d071a12cc2b580711192103c1ea83b10a86239c10281cb04ae095419c82cb0edd0e363cb8339127d0d5e2f48986856713c422085f30be20acc1c4423780c200cc0c985f50ea21ed4350837f0932166c47441938bea01a4302802f0e2a064c40c85f30d3200ba0c9c5f10be613c41db8931005e1f9438a88030882064c31c86a109a60d5c42983b70be2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2462f885b1051e16bc18c81111545007604280a1003a167421b8176803b02140038093003a1d3404880ff03e60c12048c177010a001c00e874d0126028402f813702ea038407b86bb002a02441ac85f30be2134c2cf801b08ce10d427f8131012e15ac06a82d706f61dc206ac4ad0f02035402589da82631e141a5877881ab12b4204878107aa2732048c01514761d3402f834f003609942338083015a0bfc572832b06be2e4426984ff0336041409a8315095a1794098401d8126007407f817901fe00dc182401d8126035407080f70d76024400e8176812302843c281cb038607144bc834f10220d642f881250b3e27843c3401d81aa024c07b86bb002a038456d80a10f0a337c55b805f06fe00741ac85f1024a167c3c3829b0122020c4d4409186b208cc04880ad05b6119c1bd85d90ee2157c5de81319022122200ec0d5012603dc35d801501c208cc1bf8137069e006c133826501060bfc0568343064e041400e819702821e041c189fb0be204941ea859f063a1e1a06ac0a10466024c09b817906fe0c141008015038a0d3c180801b0686020c3fa882e810b001c06a80850b2e252a06fcac311c1022e66f84cd00be13c4350836304e209fc279408581aa1d240038093026e037c39481ed05960a0c13e826102e2022c098801302da02b4042894a8117022c4a541718e520b2c04981ed04fa098414180a10e86017c09b81710262004c4a58085015a0c1407080d9032a0d642f8859f012e0d2c39b41958e5207b454d8ae51722134c0cd41718e520b2c0f68a0f0609037e06a874901421d0c26687330e72001c049805f026e337c06f81710262032c06d80dd02da08dc1d883b70e6e11a40ca8439129506562348013057e1d244a58085015a098413e81cb032a0d641bc82a10be61cbc2ec84d30abe13fc3a284ad0d221cfa0cac28504660dfc1808343064e2b5c1028745047e24f41c082ad0b0a17cc47184d3095a10720b8c09300be05c44a58467032a213206fc0a10e86337c26687330e72024c02f81371296119c10181310196037c11b83b1087108de26284210a46306c28f40df826e024c39c80a10e861ccc4a582030262032c009805f08ce337c11984cd086a021403980df01c2036413885f30be20494269859f046e1d141db87370abe24842ec84090e7e0afc1ea819b06f62734397427195b6337c1af836306c20e0c0a083491989037e1bf822b0602037c18d834284570acc1a7420380be119c04981f901160c140cac03d087105c60fc8035060904c608088f90d9d035600380930142017c0a981710afe165c5828271026205a40b5801111f61bac55782bf1476035413d822b0f92038423780c900de335435b413182ee024c10183590be6134c2f882731476054c1b483a301421b0c1d786bd156e020454d830515ca0cac0708131032a12ac41988d7135a04441df8b9502820c6414780d282631bac2cf8359075e04dc0568131053a12ac2ab88330da227340888ace84e3165c2bf81530126028426284cd04e205ac00888fb075e337c1ab85f10b3e09e40bd80e1024a335436886b70abe15321abc1690b2e1bac15f816b02a600441d180a111f605942bf809300be13c43508363070609e413f8d050a3e1f24243846f113509fe55b85e30bc2142c28484211546039466d427984f20352138c23301260dfc09b820302ee09e404082ff0dd6262c1a14203869e09c40bb41eb869e2aac182417182a6001c04980a1040605c413f816902d607ac51d86bd186a0b2c13e88950dd61f2213fc15300be0da413f85f10b3e09cc51d888d0d7a1b0c16580970d6e0d2e2f48cd484ff054c1af8175151603dc4828b828407054c2e8820302d205ac0f58734840705e40468b0482e3054c049805f02e20d641af836306c20e041c1820301c205d40b4816b03d61bcc13f8045008e0c9a13fc15302ea05ac1d78169046604dc1d682bf045609fc13e8081039601cc512823f0d6e08142348407064e12b40994203945a2adc11981530126028402f8adb0282051c4b8810500960a8c101816903d60ebc36186b708d20d2436a8cc5095a11e4451840686932b1c5cb85e915e9080e151815306d2080c1a742a381ee298a101c3af0de61adc1938469008e32bc1d6855f081105c604980a100be0dfc09b85f30be2134c2cf82a3024a05c4101827381ee3092101c36902a61b0c368820306d208cc0a9817706920d2c13982bf05fe1fd41a143498102054c1d787c904de0c761a482ff0aae066c18e834286970ebc13e81cb0a9a29442af86b682e317c42cf815300be05a40b581eb0da213340b882038dd628044ce855f07a105c60b481eb02d617c42cf85f309a608cc15f820302e209fc3e4846f0192176427f840300f10ace1378304854703840ba80a102d6054c049816903d61b0c26683a301d603942f88ab7090e08de26289310842262464c85228407054c0b5816903d60e8c1d782bf0836080a115c9df0f91080e0b485f10b3e17cc269823306fe0d341a58305060209fc0e5834301022dbc05682a3040a08a418e823f16ee12ac15685ad147e20ca0f5c00b010e07e468e40938126017c1bf800717ea2ed40f58351087a32e40a982cb14561cd40b58a93003107ae5fa803f8e5a054c4e0899d186a00fc36c816b03d5024e050805f09e2024c43287a901da) (ReplayFast.packedGroup 6 0xe841cd82d30c5106b616d81ad069205ea1d1c2d507390d2e076834b12550b6e3908843003a1f645bb87a50df621ac3a28787005a0d2416d43998a360e3624185e686fb02c41fb437988b60ac42e6436d82ea0e5c0c782c084b701c419d825a86d3052c4c4435787420e6c1668628835b03cc07c81ac863b0e6c18e83a0869b019463c4349811a209a195c365156902563138349062e0b9c1958095055206c45748b950c7d0d26146820706572ae415880550172050c2e685cb1826160c2f686ca830704340a080d3030621d218ec37305890c6e1df860885b705dc1a682bc85af052c66042b381d625e2139c20f07ae23644d384d50a8a136c2f185110a1e21ec18b8291022a09ca14ec5770bcd09260718248812f0ff404b427f888e054c1fd827e853703b44a785e914e909fe0a9817b02ea021c0b586dc84f701c42b1825684f312f42f3427585520ac44d141238246129a139c9c711862684227857300a60fda03bcc6300ed046e18b8313030e046a138c6e704db1b8c1a886fe84cb16a4106854484b3016411ec2b1048508e62cc8a0a8457072c467825a8417044423a84950c4e0c5c4d68207041e082c0c58a6d07b6015460a86848407083c13480c7062e0a4460f420185620aa446141f396e21cf20f5c5f30be20e242f585c11125071626c849680c3018438c41c386be0fba0e0c5a114b106fe07687d0837b11d40de84df1312222c343811507b612520dec475125e124408a82588373124c248811714d9068e2d3820f033a2aa441b8544833b169c10788ac819f033c2f34195876e25e407380ef027d06060e1832082f306243f4417183021fb20b6c5871081052e0ec8c3c827f131c2608487014104d627086268267004c00580150d7504c65358988824b0f6c4fd40df898a14242878ad90bd5024e58084b70a01007600e809310e503561a283228127007404987ab003a132442f80ed06fe10ec4038839099a1d2c4a7892900560ec45ec88710f1a267465240d383022bc204bc4c51115020e5ca80830bcd01be16b806e812700743c6874b194a054c046809316f21afa049c0ff1099024607f808b83fe0c12042c2910b91020e0df831680bf30640a9872e807f33841c7401d956e0074350803f07120e2c05b819d00be02143d4808b01da0a9c041408580be007401f838b033a0e2405b8ab70bd617c426284cd051615d40498b2480bf1f3400e803f071606741c480b7054a2adc35085eb0be21314266857f051615d45928b5f01c20394075848702f605d40b5805f164608bc4c88087163e1af41d1823680bf08cc442403f86c60d84042808b007e024404981a306c60d84045801d099a13142f58ab700be13c45638b25162e268c62b85770aea1ad42f78ac908ea235c2f3809701be1d3a048c36306c202140458ab701260242045cab7003a1ea440180ed129e293449482e30056025c5fc8b17071e02cc4e1403f803a17ac26684c5010a0d841b18ab7000e017c278808b0346024c5638b25162e268c2bb85750d6a17bc564847511ae179c04b803f0edd025e634894e81270384076872d18fe1dba045c01d0bd615fc0428ab7071e024415280e101da1cb43b781531456309436c408581160d841b1835f000e007404281a30f9a17ac26284cd0afe024c0f682cb045e1fc460c40938ee22c8c1368c570f09021655b808b04660d841b1835f06b2001c00e86a1071e024c152888501c202bc0598085028a17ac082857f012e1cac3b882a30656052a04bc1ed060e0a0c13e832b0456098439786e514c9022e55b80970f9a007426684c50bd60bb435080d501c20394075813f090a04941c28361162e034c352808a824b1ca43a6817b011a2aba045c08b0b1e104c2bb86090bce06f40dc823c81ab017c04b87cd003a133426285eb01aa0d841b182ed09e22c944d18c570aee15d435a85ef159211d446b85e701be1d3454589910ec9037e1b08b170d02037c4ae8143004a0f0a06fc36306be04f40858624812f007406a8ab7012d035659f8cec812f007402f800706b20e3c152809301c202142f58485090e133426280eb01ca0d841b184f10d4222144d1862113421ad43608097028a08ec11c80a10b1e15dc2ba85ef0a82208c27340a18842148a04bc0e105da041409d808b012e1dd439587850ae60a8c18281b3170d025e4c88c7681170d8c1af842114e502163a4878b011607ac06e8084812700741c782a5000e0504082808b156e024600e84cd0bd60e3c0a380b306c20d8c3508885152a28b44b8823b04721a042628b2518ae15dc2bc8abd0786249c0e0408b8e921e2c1518085997a27a2041c5f101be17ca037c06f01910076042872b010a001c00e878b02d605a40b280930142017c04180e101fe04c435d8469002a022c3a68a3b05ae15ac048877106be2e442f884d30b3e13fc04b83d301a902461958bc28117017c050813108d20f9c3c284cd0eea13c43508adb011617cc2f8812509a62b0c25d859f0f0e13fc5a684ad0ee21e040488a6d1399022e55b838304e2050423c84c50115020e0bd816b0126017c4d48467086a020c04486bb04ea04cc1bc813503c60c1209ac09306fe04dc41041338d7602843c284cd0eea2adc049805f06fe04dc182830103c628ec0e180730686337c1938133093e204409880e5046d0076042801d0f15)) (q (ReplayFast.packedGroup 6 0x285c1a38757123207bc0fc87770bf115363a0815310ba0dfc59987a10a9700b441f42bd857a13841358cfe824709c4091408b81fa022a2a4c32d1395151e00e883e80870884021832500962a4229dc1050fd111c62d383d717c211c229cc459127102ae199822104f5024e04980aa8a6b110c07784208017002c5ae42db80160b6a1b6c00b06d90d5e0058356863b002c18e452d80162502047c00b011d01be005806e8a47002c5df451380162f0a20cc00b08310b0600582c089fb002c3ae44f380161cea270c00b0e2d0eb600583ac89b7002c47242bd80160af220dc00b0835135600586f0805b002c016437580160dd225ec00b0cf10afe00582be858b002c16244a9801618a2056c00b015912961ec8ade82db05b4422449f8f5a20ac39744998e22007436b44718b4e2f0408287cf07d106b63d781ac84f709ec0d64461909606b222fc84f0359113e4cb81ac889732840d644418a6a2a2221fca9d03590a7e14f81ac802f005c0d64437917e06b2155c2ab035910d646081ac884714d46574413895206b2201cd0d0359100664e81ac83cb07940d643fb987606b21f2cc3303590f8e4dc81ac87bf27940d643c9931a06b21daca9903590ece51481ac875f2c9c0d64349950606b2185c52d03590b464ab81ac856f23bc0d64225844a06b2114c2290359087e10f81ac8533152c0d6421b843606b2113c227035909c61ef81ac844308840d6426d8ac206b2118c55d0359070e2b181ac82ff156c0d641518abe06b2098c5350b75046629a8230814b155c0d640a38aa206b204dc54f035902562a981ac80a315340d640498a6a0f92023c5350a71011629a83e2808721fc0d640158ab206b2009c5350ae1002e00a800b002609c402886e30dde1ba4021826d03861afa021c0150016004c367809b014a028c463827100a21b8c1e4804501c21bbc3748701008e025444780130016040c02183590fd228642f981b509a612ec28084af09661bd4376847511ae04541dc8b1c808701441e48045012a004c00581030dce010c00a839d07360a940aa8507089a1aec45386ff10c21bf2023c0130016005435f83c9012a0144009800b008a040c37380430dc6012402381190b3e16b42d185750df61bf42a8890b0ab21bb415b86f8823317c42f7835909a60b441cd409584e20144371804501c2223c0e580130016040c37382e1079200542fb86ff0e021bf435d84cd08261b7c4da81cd03a6131404a84790886179c08c82710dd21bbc4c484170d5214543408a1d041e0f0c12c8afa8233029402480470a1e16e41a4409583a6073413886e90dde32fc2b989890b46160c2f885c70b9202ec57d404588461b82021c6e704e2014437182e10792010c37480150016011400982f705ea03840e586cf0dae29141fe86db1422056419d86df141a32fc37c86bb137602542fb88a7148e0d642ac8a1d0359025600a801300161b5c37486ef0dfa23ac37f409382fe0e2a028c09b014a028c46383c904e2012402280930dea014400e86db095e128c2698b910e01014613883c90dce0144070840301360c04182833503961b7c04a84d30bde1b142cf83b5035a2aa410786fd047e17dc57f409581260fec37a40518016004c00a86bf0dce005413883c901261bd404a811902620d642f98b5907921bd4024804509a6128c25686ed09e21bbc37482710be22b2435886b50d72191c0a881b11346051c14780510c45054635883c90dea012402284d3094612b4376859f09761ba43778057028e02e41fc83b30d5216b41da86fa8263024c37a8049008a04c4255413388b2171a098c3c904e2024c37a84d30bde04c437684ad02660e6c19a86df02a206b40d186fd100a1b820a8c04511dd04ce25680450bee1bf42d388ef0df504c61e485ef0b3e17cc00a80930dea025408c8049008e04c42fb86fd0b4e0d22098c271073a0e6c15283350dbe016c5ad895c812b010c02284af066e0582049c0150026002c04986dd003a1b6c02180450d9e2b9c0ad8403003a1b6c01981510265024e00a800b00261afc1e4800b00260054367827105da0a6408c81110dfe189c269848b01361ba437784df012617dc37e809507ce1f0425b86f909fe265423886df086225ac4ae40958792002c00980150d9e09c417682990232044437f80930bee133431384df08ea125404a8130812709c400a81190c4e137c26984750222125424583c90a02024c28184b708020f9c26681318dfa09c408880a50092011c09885f106161bec2dc8550812b09c431384bb09a61bb41d786fd08ea044424a837f09e21ba437786ff0e02133427281310be20d9418586fb0ac61b7c04a8822861722b4185853b0bcd04c637486ef0b46169c098442382f6023437542998086005402286e305320cdc0ac441d847e02cc1204413808e010c466440f866e0c02201c0150016004c35f43fb8092011425543ef80b625421e9c1a50d550f4649e802b0a3d0f3e074868e879b04340cf81408793005400580130eae1b5c26486fe876b012402385568693155c37d427184e21b92017c01d005d09c602280470e020054009800b064e0dbc36e8359064a1bbc1a4813700822e6419984f104e2112c36f4349808a011c00a801300160c9c1b786dd014a028c04d834902310ebe2fb8b008693007446341ad8f0e06b43a242db8676) (ReplayFast.packedGroup 6 0x12d626c891106be346425a85ef0d8e207c19b8718891b13642f78911061a122c6848d19096a0d7c26584c30dea1234378c5e70de215ec1ed86870bb91bd618b853d07b61a1433586f70c1d1b1e26c811107a6125c26c830d06ca0d9c53686f50a7a1bca25acccf07ce122c25a86fb09b21b1c4238627125e1c940828d068d8f132436346fb8df6136419b833509f206ee31381ba89f31364488830d091634241b3875f0e32016c0888143028a0f4c249831709f211f41fc80290d1d1bee488835f103d1be619b83968def15d42a7c3530bd507de0fb854e8b6715d42d9465d8bea1972136c5b30aea148437b876504da218a37bc231002a1da2186c5e5061a124a379c6f3062d1bd626c85e10de21242379c9550bcd1bc629b8b8e80ff01fc5fa422389b2088c3be46ef86761bb616a83968447136411146eb86be024a374c2ad17251b9e2ab84fc8a8f05042a381428dcb1ccc08881830282050c058866117ca0d942f846bf8be617c418a85a3031218344a3467d8f1e332439745498bd6161417a8c3f178e1a4a252c32f0442327a018c78d00621d2a239c1d301d2223a061c111021a17042cd8687094902fe06180bf081111265ca8473062604241038572885f0cec03587e9143204141028cb714420942018c2bd075232940a9808d02ee05ac0b486bf00761124018828304c210bc06480ac869b075c4f642c399be0b0c11f81cf10d208f4260867d0b9a1f9c2e442c3858608f466f82a904762a841a6813f0982131c1e68200858708f466f8b3b0586090c0e782a90b3630542fb423d80aa08f21a6c47901ca2b4426083cd0c290b0e59d824504820aa415882070b363044347429988d215620fac2990bb104662c38c5480cb155c5c6400f83ea0ce40078065069a152412b82c302311b8e015802905f50c0e19c830287131d2c00e87270f1a054c1d480f901e61afa153cbad17fa1704153835b071110fe39e8a2f0efd0136158804d048910d621a8121087d064e0c9877e8dc307ec1d746df86b20dcc25485f108de167c36846db86520d5a36ac20f022222b2368c2bf0bb5064e0c9873c8d971b5c0b5873c8d8f064c3bf46c388d21032360c46f0081022e19b88d30116317436b455b8ad6156a068c14b0a320b942f380d105ed15765a0855c8327054c5b881928abb054c0ba817b02d63132251c42b0aea188a114c4b302520b4413884a30452157235ec12906620584036837512e91a2634486b487830f04357c6810bb91ab62cf80508a8f02c433043698a8e0da2049c547012514d62a3853484e7151c13941bd8a8e06f204bc547012d09d62a382748d57151c55842018a8e080206fc54701bd04fe2a3813e846f151c11b46a98a8e222a050c54701411a9e2a38b168d3b151c51144218a8e10820d5c547035518f62a3863c8d37151c62942b58a8e0ad234cc54719191a562a38a768d27151c603468f8a8e308a345c54717f119fe2a388aa8cfb151c58546798a8e29c2330c547157119662a389428c7f151c55e46398a8e2a52314c54715f518962a388c28c47151c36346218a8e1a5230ac5471649105e2a384168c03151c300460d8a8e1832307c5470d51181e2a389ce8c0b151c30a45f98a8e268a2fbc547134102662a380988beb151c31045dd8a8e26222e0c5470c1d16ee2a38a048b5f151c3ca45a98a8e22222cec5470d25166e2a389b68b27151c457458f8ff2227221bc221086d029e053891e8af315fc491430f8bc60c3c2a1440788d6101a2b8c5470eea122462a8479085608dc3c542038a8e04440c18203028515b602a8143028e041405b8325935e0c922b1c0fb003a03fc07b81530e211586383801d0ee5157e0fa88ca860707d4181455d896213ac05688df08d610322adc4690bbd071e0e380a28ab312cc283408585120212005c37f001506562a38194811f0dfc04745058a8e29ea037c09d00dd13d62b584f4824712c409144f189e217e225ac4f1096912e627884b889db13c427640418a0a010227fc4ff0081140e28180408a03140402045078a0e0102257c4af008112b62568040896712cc020446f88de0102235c46b008111a6234804089d713ac020446788ce0102231c4630081155e2fb80408aab09c404a455383e206b22a3cab7107113d616a854c89372b542658c0486e30074423436986d21b1a164c5f10bde0d9451f425d97c632fc077849a80d30cdc27a404190be20fc020885b0d421f5442e87830e8201a43d081dd857a00b2034c7830e82054c034885d0082216c41f85470ec6133435087d5104a1fcc1768329166626443de88570656161c4a48af506a61314337865b0c1a09742d181dc80d320fc020885b0bf21e0c35083570fa9010616480410faa04dc034885e80830b241b880410f410dc63c182cf066e2e341b8839680830b2409b883f0f06217442f804100d2002a164c83f0e3a00743c187d5059e1d0441f885d02a6002c3d08b33059205ec3c18153010e00643ab42c98f06054c2cb808d12be05cc0fc816b0ead0aee16482bb0159152e0f689928a8f1d043c185470faa054c2a9854b0f41154e3c18b3313a5152e42e87830faa0b1c2a5454786fe151c020871c81270b8461582f701260c522a8c56b18d5078e0f1821b04da30e22a7c56912b5153619d89d886e31d04254837306e2054c040854d02e6))) (q (q (ReplayFast.packedGroup 6 0x1e14638801681b300d401d80c505da040c06c890681bb01b429b809e8183155c1cd409f8e56325c0ba406d806a072c3bf80c50eea0b4c25986bd0e9a1e0406085570f161e243c680dd072e0a94053806d05ba0a4c18f812112fa00d401d81810d7501b623a84b3013e01b40b08b2102c503761ac83750be617c405784df09ca08b2060c4b30d7a0e6c1bb837509de0e8a01ac0c506de00d4190832304ce03741a7403586420c8c13389530a7a0c8413380c50ede0c8c1cd83970526041410280350e9a1524070817b02ea03040c780ac806b0e5c169836d0582040c01a8aa68a930a943bf80c506fe0c243ba8ae9047e07343c584c50992155c1a787890f1a059426685490bd622f417785a316521aa22a4c5830bd2025a29ecaf3018914de1b780c4880f08840e1840689f3155c2ad4429885210941fc44bd818a0dfc18483e90b4e2aa40c588bd0b92171c14482b581760ad2255c2c5073911b629f8543051e084a062c78d08da1dcc3bf8447005d0036199823104422fc400681e50189124e17a8c3f17ee0b8c17286e3190d1236019878c88d7323c2358bb888db11b43bf42a383860a8a236c76f0ac22904395440b846a1722037c46d00dd101e197837706ea0b044f141998ad606620b0c0ad11be101c0b083d50c2108765a0873c833301c425986c282530ccc205821d096204a4022822112b104a6246840b025212ac0cc84ed092512d6017874a843b1234205812906660584038806b12b2087411084b50159124e246840b02520ccc2578959043a088424980ad085e12d60cc804514a9124e0358160891b25b4205c2d30fa62154205879f091a12463e9835110a5102e205873e891b00bc41e446b851e348a217c07109660582169c2d309f9103e0358c5085a7103c16983930979103e1998a5687a717ac2c2854901a21a4a1dac845000e21c21d1c46b00810c3600e88448547086c2aa419d8446155c0ce84690a06134c151819308ea2f2c1ea85f30bde0c342cf85e70a6e054402842a38446155c0ce84690a06134c2ac8309063a0d0463a81bc833b088c2ab819d101a0a8c0c8879700161de2151c80d091612dc1d18712833b0a8c0ce4191866e03ec1cd83a102ea064416243a38c4e134c28042a38446155c0c9848b063a0cdc25b85010a0e134c23786270d8a229c383419d89160f84111855706120c740ce8557068212dc0de8507038f11bc254419d8aae0c74245833b033a140428384d308de17bc362859f114e0e743bf82c50ba62bb40e389aa833b155c0ce809d08de13bc281419d8aae0c742548155073a1bd40ba4055814a1c0c08880550e5a1fa41b38365033a1cf20dec557074506e62f5842907890676170811108ea259c07689fb111e050c0a0802b18420fac058859280ab02943818055003a1cf202ac72b014a1c0c398874905da1ccc111819d0bd60d4c336866f0ce2191402a87430372152c39440558e6204444c8899501c21ca40a18141030601540d841b982222bd40dc81cb03ae0c1430480e105d230820dcc52110da1784285860d09be124a0cec7310afe06743a385570dbe229a0cec1110e62161c2c581bd0e8603844ca81430dca1ca402a805b08f6137c195819d037106f62c3874313221caa07ec4b3149d02963a480a50e5a04dc07e873106be1cac0be83390e521a4439e803307f6001a0bec137150e00ca07ec223014a1cb40be833705461d1c39e84cd076a0d641cb82a5081e03f407a86cf0bd231743a18a9f0b92169c0de43b584460294396817d066e0a8c3a3873d099a0dfc39985f30be2137c2d182c9999a181a0dec0a50e5a1ccc07080fd01ea235c36781b318ba1d0c4bb83bf03790a8e2ab8b8d0e5505f6052872d026e088c0be8731066e0a8c3a38557063a1cc2151c72d066e25243a1830118ba33920bec73306be07ac4a2838b0be216c455d80b70c79029639980a50e5205f4398843d0dd505f639582c710120d6421784a8814b1d2439e8475014a0b8439982230be2179c2f7835f0e56134c398800b005a1d1c15284cd0b961724226857709fe0b2425984590e6d029617080a5041e22942f686f30bc214dc24840a585c21ccc0528743136a1cf448a80e70e9213342438236814b1ccc3a480a50e6210f41af81ea814b088c39e859f0e920b8439582a308ea0dfc2ab802d0e8e0a94270832b02fa02940bf809b076a08142f683128547088c3a4873d0e5611d41518747000e1cc401682a509c205f419580a5096605fc28082bd89a60ed2052c73309160f8439b80a5040a272412c823f022a32fc2e042a3802a16542ea846908ce019a136c747057a1e22111c0a3038a0b84488836506ce0d7c26c826d0fba211c497831108ea0f4c26c8bcb12260d6426384c105461894246886f0dde088c3b5448d8b7a0964278876b06760e6a1e9cb7f171d0a8e3788b8e84db028c26481bb8e7a1dfc0a9855c81470714170891312220d941b384d9054617bc2cf81bb0e3204441e986c71392124c24b809909f208142f0847b07aa14f432b86d30466132c051821517ca06d413641bb89b206ea151c4d90e4a189c42341c589b2071431389111a320d7c1ac8bcb125e123408283110fba1d2439282a304961be407d833711fe072c0ac82a513ee1daa0e2cd19108e12d437b8719022212340e246f7912e1cf237ac1690589) (ReplayFast.packedGroup 6 0x84013824081bb0ba42db407f899a01fa062c2ed001e03843b9801d018a123203fc509029e041c11b406d801e01b42b08339046603843958307137a28ea036c335001e0384180400f899201b40898121001e0bb41bf807f0f12005c3b8877506a61334262866d0cde265430687850a16046406e838c801f1e340958707001e01fc3c480170ee21dbc26684c502260dfc03682330eea0584069836502ca08b461880a3138505962e482b50b8d05861708c290d7d04ae3b780170ee201fc3c4888f001e1334262811305c201b43c6812b02ab0e6462a412b802e1dc417081cb067608cc3ba878502561de40b081650fd20d641b3815482cb06d400b87710eea0c4435f88d7022a17fa0b0c313062e0d640c38155872e0a942e685c908b208b2095c56900e210bc52482568243003c2f5411380da003c2f585610ee624245fa407f80da08cc3c681130ee6158400e802f00fe00ca089c78d00da155c16a80db873a0d642f984d3038e140a06bc2c5142503163b780a78e56279c4414085854a090a036c00f002e1dc4264872b010a01b43c485eb014e1dbc22385570f1a06743c084af01b6141a053c4c90e56021409b806d0f1203ec048877313ce1e3444180328123155c0c84085801e005c3b8874d0e56132426684c500da1e243ba87070ac200742ab831d0f1a0d042f5819d05da1e0406283530f0a19bc33480910c1a1a5c01a859f0b5a005404d83e3040a1de449a81cb15c101b600b87710e9a003c3ba806d0e0e00740428be90b4a029c1a9866f0cd2035c08680d302860c5402782e705d2277206bc2750bf2173461880b9028d029e170847312ca073461085bb0b36028e05b8b2e810b003c00b8771099a13143ba84170ce2028c4da8084814700742a7406d801e005c3b8874d0e56132426684c50eea01b43c28cd513e6046457c8af50ef2120c3b784b30146177435480dd0eea105c36985dd0d0e1cac3b780fb0ef216f400b877102ea05940b480d7020a044c08a815d02b608041ec833711be17245348773050a001c2da40a38b7a2a840e5824b0ee6001c3c6406d801e005c3b884c90e561334262806d0ede22440518446810b005c3b8888f039a074c17087750bba00dc3548681041e28742218317010a061c1e182591645028e3a680170ee2223c0e681d303960b842de87750146029c09085c90b8e0a9411a844d06260c5c1ac81870b520e5c2f78155024b134c27f41218b461e32081c631056208d42fb811b022e0c5a053c17b131e26a2051c2e10a2e177401b86a90d02041c22183c319360f9c009400f802e1dc40518707001e161c3c280a70ede01b639580fb198e220a007c1030b0a1e142ba878901461c1c2bf80170ee20484036800f0ede0b84405877306761e3455686ec801f159c08e800f06061aea036c1030b0a01b4090c4c90e9a1e3408185850f0a15d42bb84150f12028c383857f002e1dc42f785f109a60d7c3b9855702421de423484b30081048600b87710be20d7c3b9855706ce0d942f784d31166005409084750f0200d425786b5094201042fc83d5089a2852090c489076214a2083c2e91465040e3c480a30e0e1dd43c684c5099a188c28b80330ee6040c3a68b470992155c14c8779102226fc23c823682071e3405184c50eea1334311851700661dcc383833b119e1e242648557074103762f282e705d20c6c24440a381ba131405140dd8b0615d43c4878d026e15842f784c909a6155c28180db88ce26a2051c4cd026e158400e857f0eea036c3a680a30f12188c46784c90aae13e43bc834b0ede0cd41d040a381b61d3400b87710f1a1dd4266860d0d6a161c03683e915520d941b380a30992139a06dc0170ee21e343ba84cd0c1a1ad42ee86870c1e036c2c3832b0f0a028c06e85f1006a28d431440dd8f0216f42d385bf07ba0d2459887788147007409b80a30222060c2a340db8eea005c3b884cd0bba1a1c3c48623099203144bb81110406049206cc2e70c521962062c781168e145c09b85610aae15c44088469095a141a036c0170ee21e142bf806d0ede029e17085e905ed01b62af81ac806b17bc2f8836709cd005e3ba80c50efe005c197832906621d343b78707006a1e2c262806d013e13342ee85830f1213242ab409f81da17a45f1406d8efe031400b83290ede0cc438380ed0f161314197874d006a0dfc1848775099a13242ab87890f1a22f42f58af9097a168c2d585dd0ca600dc01ec2e305de1fe410b89ec806f0be40e68cbf0cce28ca01ac77f002e0314194876f06621c1c076832f0e9a00d43c28a1f14ea0bec2f4878a806b1dfc00b80c506621c1c197874d0f160dbc3c689a909920e741528035144a1de423189f50a06141c05384ad09dd00d6152877f002e0314194876f06621c1c01a841f01da1cac262832f0e9a1dd40e581d3039a263c0bd817701b605a408182c5007a1e2429785c9097a05fc2e685a30b561de422c86a90c2a041c4ae403581da15fc2f482f7129e17940e58b0312cd005e062836f018a005c38382d30e9a00d40e58397054a2d8a00bc137002e1de401a81cb018a0e6c1cb82a5144a1d3412382c1063e1064095809f147619da00bc01717fe1dfa00bc0c506de00d400b818114fe1aec01b803b02f61caa00bc06d006a072c06280dd007603643b7853701821e243c58b89170a)) (q (ReplayFast.packedGroup 6 0x2bdc00f81370ae6013c26584c30b3902160258084827b21bc2648844815b21f410788ad030e16f409d81cb015904ee11f841d05121972056c00f027a207c090800f0b2a21f41ac820f115a041400f82cf04fa04ec0dc8b75015a1eaa09dc33718b601a447b813a8373007c4a6872c827b04f440f81b900161cf20dcc1210b2a0b3c13e887d06b2083c456810516ea00c4056c5ef09a60984056413d824216543ee82cf0e92257c582404f809e0a24081413b875a14c209cc08b0f390486063886509922102027c9d7048617242e580b5084a23142c886a50c31007e20c86d5024204f41078869115a2bdc459854510fa0434288813b0512119c1ec805b07de072c027801f07fe04e45818c8a82730a24086813918ce1972027c20f115a106457b86d502421514434810d1166144443e813b0512119c1ec83ef00b604f428b804f037226cc01582b4824310642278121027a145c1078869115a2bdc459854510fa1444027c20f02760a24086824b07b21a1434685730c0a013c0108b4284970a24086820f07de06e409c865d070a25c20dcc05b016e02ec4b883f90042184c4ee86830c92077c07682f3037104861078121115a2bdc459887d047a092c086851100b631bc09c814705521982227c46d089d007e20c820f047a16f409e8233003e092a236c419041e08f42de813d0466092c57b801f87ce31bc1f780130552072c49a801f0569092e107823d10d22bdc4598545115a144409d83d9021a0aa4125444f841e1064401884710de00743ee88b30aae1444434887d0a8a0d6457f813a827b04f422744678d0a1a342b98605004228d2090c2af041e048457b823d15d20ad2227c0c710c904f620c820f089e04f44348af7116621f44568545047a1444088810d02760e0415482750b82166c3218687009e00841ec824112e200ac4d981b0827b1064227820f018e1fdc43488b310fa22b42a285110a1e0444086813b07020a24233846d034a04f404c8663168911b624d86870c120f64010897088cf1f5c43e820f10d21fdc4598511115a04442a2813b054a0d6443184538aae0e72227c20f10d22bdc45980c7115a1514288850f022204342f5813b089e037c420444f885608042628840827731bc5748ba4827304ec09c8021181a0a242cd4431854a31ba20cc4190862113c39287090e1e114c170820f19760bdc06688b30042144406f862c88a70b841078cbb05ee0334459802117d2144431684cd012d113e384830904660d04440800f0e060d5c2ab8a1d19761c9c3918359020a2aa41cb84d3123613820eec1dd001d10c6119830908620d0c063871f088f2a1c0074431841e1c9406388b30a8a106438c85e3114a083c18b818706b2143c28885e105da1c3c22384310e25112606e8ba8888f0f5c1078317098a133430786010c62192408d8001019a12241f581df12a110c62f183170e1e0f9c26284cd0c1e1a141ec81150d522ba41528201073a155c391442f9322003a20cc72509921c62203c8b705d50f160778b468787018438643a3880e113a1cdc597001d0e662bf83390a610e36476800e83ff07fc0bf895a83f307e4007436198fa0d840f5438791ee003a1beccfd0b16160c55484bb0c410a2e2e6828b0b8d0db62ca800e84b71b4400741f18ad207c412d434b9552169c22a845b08a6136426e867f0a1e28dc5ce8264867307ec007409587aa02520a4c11118260522191c6e1001d0c860f4800e863f1c6c00e883c863b07c400740ad923602b2149c0b906f90a162598284804b115430786250d0a0f7449683f70166009414984c904690c6e2888209189d0b76523800e85b313cc00742c781d6039421042c589a6113428142b5841e22cc45685110b350a4e2c389f8850b1e74133c01d0e11095e167800e84a3016c50d853907f106de0db81da84971a1c2e04247858e003a11ac3a50d5e0f12108c05707ee02e40a2420387ae30b424b847b021e18920e7c4d70bdd06a625d84fa834306840d485f6838f0f5c29f828f08da348c32b847d013212540c48c2c838b0a444e841b5907a088c3dc419d89a6140a0c8c78f038a1e7a0c7c4590b99060e34d818181da3352071c2f301c61484265842082cf0cd418041638d52181c46d863b02cd03160cf8367018904ce25981628187083c0638a6910d20f6434284490ae62e5414881cf062e1074061412b8bd616142c682f501a2146413c85dc801f003c3c5412190ee08441ad887a81270e1c1c28092818b04340c284dd0319029e23485da8143007401940918a760562044c25100d701ac254406d8afe149c35685c6802f0b64064400f8efe0224007841f1351003e3c68775001e01b43b780e701de18240488789002e1dc439586b305c2121426484c50bce17742bb857b0bd600d40ce84468123005c3b8806d0ede003c39580ed0e0e039c07782e101c21dd43c684cd02f6024417a80890c1215cc24284c9098a17a42f385dd0af617bc2f889a909a618a421884ff096604cc3bc4089801e1cac070817502d605ec0d986bb011226a2048c4cd01ce03bc17984c517d21aa42428b3680db003c070806d014e1e12036c00f090e003c0488027039601b43a680c50eea133411b872b01ca092c3834091818a003c09084c519c6133426487890e56024438380eb01ca0282090c487001d044e44c82368043) (ReplayFast.packedGroup 6 0xa0e16f800e85030f94007415382a6003a13ec445001d09de3bb800e84e73414007426f8eda003a135c4e1001d09a6400800e805b00b4007426393de003a130c95f001d0936468800e849709bc007423b84ee003a117c26b001d021e043800e8413098c00741fd8502003a046c08d001d07ee2cc800e83df09f400741ed8506003a0f0c1e1001d079e0f3800e83bf07f400741b98596003a0d5c2cd001d068e4528269020a26c4187417989aa003a0b7c60f0d52197c1048541083a08fc5b782b880ff0edc03f415d81ca2752044c0890e8d04f64e683d508c104e619a838c824308bc00741038616003a06ec1ed001d0226044872301ba003c08187a713a6054c54b40818102003a081c845011e21ba06ec30d0fb5035e418800e8113022419d80c7876a1f6a044c0c701f61e9c1da87db05a61f0c17080e105f2072c06b83591432081404483b5119d035e1da80cd0fb5031e1da87db05a61f0c0638091801e2024035c35900d60242063c0c70f4d023e047800e819b202400740c791a62acc18340c1851e0a4450c40b7831605e205ac1ef001d02c62d38000815b18044cf40938aae134c27580d70be5022e62d8734810b06ac058804f816e090a018c3a70756150a00fc8a7001d000600085e311650006027808509a6031c43e8031003e0004257820f062e04142f788670116024c3ef833718ba0cf40ae409389a617bc018874b001e158c1d4408b909221041af808b0fa1021600f804f000212bc175403180621eac00f804f000212bc203405d85c2284c45240318062007c0278001095e122c09b820f10fa0d6457b88b305d6144426984eb037217bc438805d0fbe155c255405d86fe10ea018c01f026e083c018887d06ba024c2a24031803e013c00084af0346008601887de80030004042820f015a090c15788530552090400f813715ee22cc45685e30a2204540818573004200ac46b805d0fa102b6042804f003e04dc10780ad0a8a03042e583ed118a26940b740ad8002021415787dd00bb007c000808510a60a9443e8359072e0cdc43987a9146232ec2478aa880030214027801f026e083c43e88b30a8a22b42f185e1030e02b400080dd04ea18d402e83d70236033405a405d90fa083c45681870182151400f8137009e037415485f50c2e1814346823b054a0d6402e83d90042123c4478aa9072e0cdc3d540dd818217242e5858b07da11744d288c481830ac412640b587d6122441e4001803e083c09b808510fa15144568187012622cc28885e3018e090412182a5056209d4154800f0b8218d432680b5023600040ef802d107902d610780850a8a090c154887d115a061c15885c1048202b4459851115ee031c00f8115091e32fc30485ef004200ac46b813910cd02b6107801f026e021443e8545115a061c04988b30a222bdc02787d3179e045424785ef015a16a412140ad8b5217242e58ae90b1602d4583409386b60abc2e58243016a0fb404988c4810b0c24056808510fa031c66187d6810b021400f80c10f4e003c6858990818302b4060804f003e048425980dc8243083c5e787cb10fa0d7c40d40dd815a03040908049009e11a42b28405076203743e8887d06be212206ec20f08ea22cc244802101ba1314266859c815b0304042804f003e083c0fd8557027a0a64056413d809e0214060813d03f7007c027820f179e205c3d384b3066e22cc2f18317020a342c0ae413d827a007a060c08510a21e7c43e80c10fa60d7c42a41e9857e003a060c01f009e21f41ac8337018102160908049010a003c42887ef009e007c09b820f143a22cc1ac851103720d443e98557114d06e617082f51122074c2244085837222cc284808483730ed43ed81a1908a04ee007826d005902160d08085027621020d0c04f041e155c65d88b30a8a123c2f787df03422122042c20f179e013c00f800f0b2a04ec40684b308d2159420680850bbd04ee0078a1d06b222cc1078bcf009e007c0d088a7027506861d5835101bd04ee14c87ca8243013c00f820f10a621bc09d81210fb904f619b806580ca003a09dc557179e0a6440c4121922e21f2056c79f179e1e5a04cc1930f39024e30d85c0809f083c4568af71166151443e81870a22013c1ad809304e604542478099055e0ab41c285f50775026657482430c1230bc2e0409390fa013c45985110bc6083c45681870a8a031c57b801f026e02641ad835f030e083c04981210bf2181435a86350d1a02b408d83d9019a0fb444883810485024e049838315d20a9c17b80dd0c1102661ad835f041e02641c281a1047e2ba432581de8133083c09085f90132181435a86350c9e1a34056811b07b200041f68b6c82431ba405a8059015a1a241ec40ad89d213ea027c1211166178c43e820f115a061c00f8137001e013c0e581fb03d207f411f813b04ea18d4056811b0196033444786d8815b061c11185a8809f02b409088b30a2221f410788ad030e15140638af7003e04dc09e81b9044604542d4823f15d2013c58c41b9846606e414482b10c0a1a341ec83e708aa004c3d885c6809f22cc287887d041e22b40c38545018e2bdc00f8137009e04540dc8289056208ec302824b0d1a1b241ec84550b8e10a42c8424b899616a40e782008373275c2e583d908b61a3430e88c4809f074c459850f0a22178c43e820f018e)))) (q (q (q (ReplayFast.packedGroup 6 0x69a166c57f063a14aa0cbc4a7032e13b2165c16b0db90ad617d82f501de0b8c354429781de098417d41e18b361fa40698546816b078405a86dc84ff03fc07b86dc833703e407986dc82ef0dec0b4819a806f05dc01b4081810200da043c087006d03e607c803681ff03fc01b40f381e600da07bc0f7006d05a60b4803682d705ac01b42798a120f42136c36515c5037e1d580de84c309fc21e4249874a0f02114c17f0451086612b826c830b0d9c0c241eb865e0e8a0dfc2d509f106ee0a981be814302245254033814200ca017c02f0065069e01987d082a70074019412386a200dc24e8351059900fe0d3803f037600cc00e8725006e0dfc0a980211696028401781230e6a08642488b3d0595069e0d38032837700fc3d441a7800e0082085c6a1004100fe26480338042211c0858841006600fc04c410b821609e43f5884703760fa40f5410b8fd6211c0dd810b013209243af831d04f216f409b835f0f72069c1be8437006e004414b8260834f04dc0d38037071e0044152826183f6098213cc37f018e1fac42381bb02160264124875f026e00dc1b6831d03720984008424986c22cfc51e86a70c720e2a0ddc351087e1e72085c1bb00c102ce06b82b5006d00fe00e87eb007e0d4416f403f826e27ac13c835118ae00742f182e305c217ac2c6803f0c4212ec010835105f603a42f5894906c217cc2f7836301662cfc34540b386a20d8417d80e90492007416b868b0d9a1a9c2d9838f0166124c0a2810b127500fe1a885eb05c6315c12481d503b20bc416b85af097600841b085f3007e18e213cc351003a0bd462b85eb0b1a146413c862085ff0dfc0ee42fd8aae11bc049850282e705cc01b417b82f600da0bac175006d02363ed836d006e023450542f390a60b2e11187c483bb077401b408d878e02345d14211811a00da0e3c2cd0fb9042e1eb8c8f08d6071c085821081ab117c06a42c98fae028442042ab85961f2a151c31f0fa50a26254801e850f1eb43dc86a10f85092e3828c8914760bf401b816b0496097612e8752849705cc040824b09520d3a12ec01d0ebd03ee07d8036842f0b4c3e240b7816e2aec5e941c5992a214a0cec1c5031605920c1c3cd05c20be41e781830d36074405c819d0b36068e2c98142833b069461889c282fb0694618814682df0734103888f165a2722080c3cb055500f6258803c80430404010416183aa310461f8c5705f60bd429086e305c60b942c680970c59048e0438cd3050504061c4884881a30aa410b40bb8b46009205cc0c10b920a1c1448a1880db0ec4537806c814f0344249407f8c0a1ae201fc6a7007d01561b683c8806f00dc39e400f848e003a01bc037014e16f43a580070e621cb43a4807f0e6602ec3a18add06722654217872f129a328c39480e100aa1c0c195873f06921cdc02d897102ba2aec33082b10172289458983f900562c6205dc4cd0b0e25242648353098a19bc34f860d16d2168c54f83b70b8e02ec22e403d838601c4151812309b500de01b8749014e1d2c2de8007011e1cc201bcca30e92029c3a585bd000e133403f87330e52032c080870301da13140b0816f0bba194c04f8af9117a00dc2d5803c82df160c2d188bc806f00dc2ee416185c20cac0b08473111e0734610859b062208f2080c749014e328c2de874b000e1cc403f81790e5e00b402a826b03561cfc2758127095e14042098077872a01da065c3fd098a13345f4825d0bb9029e05387471946032c2ab835909521d2c237819d0be5032e12b8452814f029c39687470e62032c03f8290814f1d1c3a48101061a029a080c2f3087903d6076894f0bd22be2052ccdf12ca163c4a7407f8e9201fc39880a506a212d2052c4c900fe1cc400e870301ea1cfc080872f014a1d2a080c72d00fe1cc400e8703065a05f43a540f58e5a01fc398801d0e0603d468d872e81eb01fc398801d0e0612bc08080f512121ca2080c4d317221d2a07ac1a306be1d2a065c0a10e95029e25a873080ff1ccc1bf874906161cb43a580a7066a0ca419b87290e5e1c0c058800100aa16b406584c5094601fc06140cb8bd6133426282c8814f029c3a4874b099201944b18746814f0c2c3968749014e1d1c2c380ca814f0c2c39680a70197111c3a140a781ea1c0c2de857f0e921d2c185872d06fe1ccc28485850b1a095c0808167060e1ca40e581f903ce337c53c86cf0e6e032c0b78c010be227f42cf8557014d040638187490a1216f4185872d06fe1ccc26282ff039603740fc82510e520404065816e85ff0bfc39640f58afe0c2c396806904ae0c3c07a81210d9d0c3e185872d00d20c1c0f38c5b0d9d0c2e185808f0e910c2e185830f02f21c0a187c30b06121d243a5872906fe1ccc262830d0e8e169c45e8583099a027c2ee430d80161d22185c7490e961ca439780b100161d1a179c00b0e790bae16a832f0085030e061820f06990b7e12482d70d310b3e1bf82e1093d04a609487ba859b0dc439242cb8e26007440642bf81121da2008c01b00210aee3d687b9003a1c2a159c13f12f109461df82b280230064008849883e30edc128400f83e2003a15cccf9001d0ad64cc800e82fb05f400742af8db6003a034c069001d0ab615d800e854f154c00742998806003a005c00b001d0a461fd800e851f0d5c00742398472003a02fc05f001d) (ReplayFast.packedGroup 6 0x72c0ce41b781861c9408f87a90f8a27ac0db8155823e03b40ed82e102a906de3d482e10d35030e061802100661d4c48481b7119e0afc124839b00210926090822b84fe04ca10ec0dd060e18dc13f41b78042030c01982ed023e06dc12840c38042030c10bc2bf01b7095c2ab80da8187008401982ed0186047c0dbc9490b0e1314266802b86a6047c64180210cda19bc326860d0a162a845b485a30afa00ac0db40c38ed6030c3b380210ed6091c0b38335072e17441ac83e9053107962cf825a833b0cec12380cd06b212a42078a18832f1f1c5f288bc832b11641fc418f895208641ce4163823e00840c68b1500b6257408481e4829f047c01085a7127a102c14a414b8562063a099c17b02ea021c165412b823e00842c385090b4e0fa40ce8aa881fb008408f82e1079e142409584c3099617a449e80e30a3e07441248c370b5a04244c185ee816b0afc05a875f034e0cec12b821d04d902d626480438086211a03ac1970941010e010803300861dac3ee81390f51010e3b582bf0042047c01988cf026601d41f383b70982110c05a84b913d61f7424f832f0e4a053c07688d7008629442638853008a0da42d68a5e816b1f74169849e80eb04cc0108033057e047c0a587dd0e4a03b424f832f05d627ac05a82d90a1203f42c782f90bce074417d847900e9052e10b87dc8267008401988cf057e047c170891502660edc0ca844303a2053c2bf814b13d61824336872506aa24aa0a7c11f1906053a0a5c11f032a072c3ee833b072e0c2c0f6413385c2047c0108915006604cc4f5872501da2934062888f098e13040e8835502c619b42858107029504ce010803304a20cec40c80710ad608ac09942518042093601987dc843b12a404082c904c6087210ac5f70b8215cc329821510d1092e31485f2833f0f8c53e855480d301a40cf85ba84370f7449c868518262d9a061c557066a0a3a018c20f0062030a0e1c11f078a039c09f41338042047c0ca8133103106ce1b2859283530cd412540e98b0e130c53a808b81d20c5a034ca35098e130430a859b18422a8202bc725009701a419b83870115008e3b5833502ce211c0d980e101ba091c40183cd0046086c12682530096070c4ed828b1031008e1e684c1098e142443b805702fa09e412885810046289c30a41a3842210e20bec17d034a166c0d1417d828204242cd860902fa116c0d486aa814b0754052433d83da0cce1088b04865b1d7c16987b883470f340d1414f8982131c0a740d5820a035202bc3b7130e13044d985810b12015c312428b876e115426089b307e2015c1ee89390d0e1aac145418381da060a05ac3bf03b2239a055c33304422fc405a80aa863f17a41e9431797ee038c53a430f81f62bf217ac0f705e90c3604087fc807f00fc40f430382c22a940bd42418f7230a404c41f190a612b440c81f1108d034602d8a2501a20902163c257148504662c38119058e147a177c2ef0bcd0bf61cd843884bb097438242f581fe12620edca8112c9053e1db8cd50a4a147c5b480270a1a14d4300864903b5044e2f08479029e044a178c36f0581047e08f87d71082219463b82ff0f450b26040817a84db0e5c136826a8583091c52e427b805a09ac1c9826d82d208ba048c33b0121087e07682e10416016c4ed41ff8c7e166c4ae41eb85fa12a20f2c68f04860636136865c830b0d9c55d8185031a0c6459a84e3040e1aa20afc547157605020adc605045a1ae401a4159847a0ac41038b1a82a705ac0b9411f86fe0b2401040418aae0102080c1530fa503e602d89b2812b021c07c817a807b1dac40c88650ad200f42aa8853012a01c421a8603108e1f143d481010966003c3ee81231122100407083d50c22056a080c569023d02563b588190ad2155404a8852807b21943b58819040a08843e2803d10a604040ac82210f8a086c0ff87a9001e07943ee415984421f1410d820502be01c425981ff007e1ea43ee833b1392041410f815882bf08843e2820502031c940888101038d00f610d88650ad216f401e815f038d04064e489950f5100f6080803c83cb048c17082f701c223f204ac72502a61f740f587c5108e025443c411f80e2180c01f87dd0676153413d82c103ca03cc08f421f81f203cc39a41ff860607fc39a415f82be1ea419a85d11239057e39282210f8a087c10289c90222214c2dc83e280d7033416987c5111e038419d806a82670b4c3e2888f01c20cec03881330446214c258815f020a2724102828f09ea13c207ec86500661f7417880fd05ea124c4a782e1042e1c9207ec7dd048e03f417084810f8903f63ee81cb10320bdc07e88468617020425442fb848e072c40c84f10ad6094c10282fb072e0d641bb8a190f890bee10288190a46144c10f87c50a12150c11183d881fb03841238a4d0e4a221c19d855109e203f2178c86500661f74423892b188e1c9407082d3067602443e242df82d605d216bc4ef0081032e06587528543054c03041e98ed600043e240478542011a008c0111415072610481c883771f5c1db85870f8e046426684c516d2147c30385350ce60d4c4a44161810200da065c1610e1a032c3eb81d503760bea0b0c7dd026e1f1c06581610fad032e06587dd0fb600843e38517034e00b42f581e9098a128c2f8816906b208be01b822f069d032e3e387dd0196)) (q (ReplayFast.packedGroup 6 0x10bc00440338352111c00440318a2e002200bc05307e9002600b81a7002e1fac00b88470086005c018875f001201a2018c2f10061002608f800903aa130c019808b15f100ce00484cb0986005c08f8585063e17a405385dc806301a400b884700861ee4019813700120084111883d01fa0f9c02284b917a200c2019c0170f7200cc3af804300ca2114048879d02ce078c0f94091802e010c3dc8033108e00c400b811f00121ee401082e1079e031407082f705f2074426184cb0bd2038400b87b900420024111883d026e02441f384b917a213dc1ea836519660852048c0090042024408481410fd2050c0d281b28123005c08f8421186e147a032c017108e00240108223023e161c4a484c301320b8403280b9079e03a407181d102f901a600b80988087005c38c8179002e010c38c40658042002408f858708aa130c05c84cb016e02ec2e340438086005c004875f016a0b6c2de84f08087005c3dc8033802e026408f81d5111e0384018c01700c9008e108801a802f008c00b82508047005c40180310042002400b8023008600cc0348725014a1ea41948023002e21bc12b8a5680d3008c00b886f04ae00c408f800900860cc41cb837501021ff440c85050f5203ec0bd404b8c6602ac304403180460084019849f0096005c01080330012008c021811f014a1ea40628cdf10de095c1118853066601a426384c1146a058c0c68031103205440488869047e10840e58273060a08242e84091840a1552034c017004200cc0048023008602943d480e117aa039400480170046010c08f8cdf027d012e00b87250096008c00b80210066127c08f80090122010a011c021002e093401180690b7a005c00484f109fa1daa011c021002e00cc3ee8023002e200a011c009023e01a404b80170f8a1dac0c187a902ce008c2e840698042005c01987dd00d202842de8017001213c415787a880d3008408f8009012e337c00b88030f8a1304062832b0586081c05980e505d201a2059c2070012047c34786090d560de204bc021002e00cc3ee80170e4a05e404b40ab840e0b9c08d40a9866e03ec18040a38f1e0cdc33e40a1823e07541e280a105ca039c17c40a18012008408f883509822a8400b803305660ef430380a90569025e00b802100661f7439287c50096005c2de8009004213c401987dd05b61dac08f809183aa070c4da4087815e204a015c2190059005e2648009823e00ac00b81a7001205e43dc809903aa223c070806582f6018e10887e28013047c0158017034e1fac0108719108e0464422816d029e2bd404c81d518b22fcc550852110da18842f184bb079e17cc0048573186e195c0a5862901a100ae00b875f034e00ac19689090f3a01060488a21033900ae00b875f0e3201043ce81a705e21ee40158021108e1fac019811f00c62114095829900d60384032406b82f605d404386ca80cb0b841e7888f03a20192031c2470aae0a24237808100c60c0a032c0b903c230c405181468083005c059402b8042005c42381a702da06f43738359048207ac41e40178042019400b811f005600cc02080c30f2203ec0bd8211003608aa020c0410042047c01584cd00ca00cc00b87c70b0a01ac0ea8261052e227c171809680d7005c01080330f22010408f857f005613343e380a103ae146428e8113046e033c2444065804200cc00b87c7023e00ac1e18041099a0194063806b07620edc3e584690022084417e40a18456079c090897f039101ae66f8113161208da032c11f099a25242c380aa8083008400b824c803f07e407f8304802f0084019806b01de028400b813b1171005e010855700ca007c144835908de020400b85f302ae134c02040a181de047c015806b02321d9c050872301ea22e208cc0db004103be0358021023e00ac26680330b0e252464180ab95ea131406180ab19b9030e5f9848715f102ae010811f0cb62d4c306406b80d602ac437855700ca0ccc144846f002e055c28340ab80d6047c015802100661c9466f880310de029412b855701560ccc3d4839d0512127c1ac80af0cb2178c1398209068e17440b9406b823e00ac010803300d6075441a8aa1014a1c940bc87c5023e075401089b5141a0cac17080e701de0d54336866f0c12196c286825e814b029408f406b80d6012e02587a880d701ac055c36f0f520ca41cb833304d605a401b406b90061c943e2806b0666047c0bd80ab01c2335440c406b804200ac08f832b0162337c035881901570ccc010802b065602c401980ab02f603840af40ab823e0414086811103e20adc429406b8b0216241db805b143605741fc85c508b22c4c10d8609026900ae0108133018600cc01587910ea601ac467802c80d7008409980c3006600ac3c88753023e06ec09589490f961314266806b0f5a02ac1e1829b0232146c24182ee80d7047c0618021006600ac3c88133129201ac0aac261078504ce0158250811f066c099406b8042047c061803300561e4417087c70d360552015c021042e008403580c3006600ac0ee874e80df06ac1358169095208ba015c11f00d6161c01084cd098a2524019808f005501ae061811f00d60afc3d482570aae1dac443872501da06dc0c0818f1032020403741b7900615fc21581bf10320edc528848903a2076423b847909a101ae3b582f1018606dc3d487c500d6) (ReplayFast.packedGroup 6 0x17f4170805b149a11cc0b7815d1765001625784eb024e01dc2804003806200941bf8019007a1ee4423875f101a020c42280710006001420a84110b062cd40a584cf0d4618a2002c029026e0cac170803506ce01f43178059000a0734078888e806b00a409b832b05c228643f48207022e016403e402980a6074c122888f009a00a41fc84510b8617c42f7862909be1a8c2674003826e0cac17087eb107a12bc01a800309ee0d9c03e8059000a012a02cc7eb01ca18242f3847f011e058c3128059032901f630f86410b8206bc02c84590562052c05e858b00f9000e19582e10006014c0e98245111e013401484f706ce18a449c860501ce0fcc35c85e70b8617bc25f84e6806b10542c185a3166a052c01a836700fd023e20f87e280e31d7c3dc87eb06821c64239816f011e09b2018c019007a00943c787a90f2e1d3c01881370f3a1e4c1bf80830f4e009e038847501c60d4c336866f0cd603ac01380d90c16179c08a80e5062a160c0a58628804f133401384c50296031430640e3899a17ac5f484c50c1e105c303802701d6184c071810681d70b9c10382590c520c4a013c3b900a6235c1fc80270b8a0912038c0eb06a619b433486870d2e0f7400b804b000a041c072841500e103ae266832b0bd62fa426285dd0c1e181c34386b107ba00d400b85bf07ee0164314824b0c0a062418a82e90309036617382e90c15005e1dc8016810700542ab825701420e7450485d6806300f43d480190f2e00943c7874f0e121e7402d815d0f260dfc02a87a7065601ac088862713b6051427280eb00621982035c05b02ba01ac1a9866d0cd61a1c1ee8b3916620ee422c80d90c1101ae26685eb17d213142ee860d0d0e1ad41ee80350b7e2cc202ac557058d006601e802507ce04d400c81a700d600bc3d687c7019601543e9808302a901ae0d387910f1e0a140038469024a2e4200cc03d004a040c00c806b0f6d047e104817480d70dfc0ee87b900da04ec0e58173111e0384035401980321ea204ec55708d2095c05085de80331d3c3c9879d09660dfc1f380550f3e02743d384cd00320d4c336866f0ce61a1c1ed8bcb09be139430382750b06168c2e440198f3a13343c984b3026a0f9c2f584c517d215fc2ee868707b62f2c26984ff08c604ec0598173003214b204ec557013a0a22081c02506fe00f41a08103023e211c40187250f8a1dac17083e700aa082c429411f86fe0a3c02a827b0f721c6441e8c2906b209b2081c13507ce1e743c787930e12020c02a879e807b00f4010406184ce1e4201ec03d00c2069c08f80070fba1e44057c02d055a05a401b80390476040a030c03d00c1023e1ac84a90fd217c405780c10b3501c62d1803480c30dfc12381ad016a059c09f818e807b0084012803d00c200bc0388299011d00be091802e80e3069c1f3814305420f0c15d87c701061f4c0a381a902f901860d381430f2200740308007030202840388469033206e40fa8254807b0f9c01e408388ea0444313813d13f613941b283db0a8e1a140758083029100f61bf823302fa091c05080b5011200f40b3813f805a1f8a099c065033d03f60b980fc80ab04d409983e3025605cc11280550b7103163148b34816f03ec0214087812e0292015c37f00550096012802080db02d43f1405785c203b40628473111e28d40e6818d06ca1962012c025034e015c01f40678fba0194003405780ca001c40f4025804a06d426482f2804b009404380670f8a015c42388030afe03140328767033e130440c84550b8e17342d180b70ed6037403640b781f2109c1004087804a019c04380568117037409f4087829a01940bf817d10321d9c053876b076203e2033c4c9032600960d981910916066c01287c50f522064423880300ce13c443784c1016e0cac582841f010e2bfc4eb86790aea02b2043c359010e12a2012cd1505fe1fac3dc880d00ce211426184cb016e1154195808b0049019e00a825700ce03d40688211039605cc447841b01c2054a0d9c0b5031e13243f141ad8302091c0ce8102833705f40cd4191832206d417f82f280cf0054033419f826a067a0d4c0a1028606040cf80fc81a303440cec03903d9066e09a8271053e04ea0c7c0b51609027604e855708de0b5a036c14300d9026604c808880db04fc03680ce82b313c41d04009859a0022018c03102b100f6018803c831b00c40ff408d811a0022036c06d0011060e0ef800883030c74004400f801e00220bfc3390011040e081800882fb0a9c00440ad806202b20bac26f001105ce190800882db0e64004416785720022006c00d0011058e018823480ab01540044157886e00220a8c2290011053e01884a2829b0c8c004414783ee00220a1c231001105062258008827f06b4004413b875e002209ac17f001104ce1ef800882570b440044015802a002208fc281001104761d98008823708e4004406780ce002208cc14d0011044e3ff800882130a0c00440ff823a002207ec935001103d613e800881df27d400440e995ba0022073c0310cc90396018866681c700c428a40d185ba0022067c52f0011030e2b2800881770f2c00440b583f60022059c529001102ae2958008814f14c400440a58a660022050c36d001102662b38008812f0f1c00440918ad20022045c5a30b06171a034c2270391019614880088087))) (q (q (ReplayFast.packedGroup 6 0xc0038005008a169c00b872510320f5c5e083e90a8a04140888359040a01ec3e24017800a011403180030b4e001c3cb874f0e122f04088878f065e11c2002c01d0052011c00b80050ec20104094400580060014032876a800b001c1bf80670ebe00b40d5800504d5019e00180659a2e033200bc01d008e00a41bf8065002e1daa032c0030b4e0dfc0318725108e03b42f783e909760d640c584e705821ac43e2866b06aa2242031c24703020dfc016806d00c607b2023c003003a0afc2ab80a104ae0114032876101320cec2eb8047073d019615f8557095e0a2404986c0808b0afc12b801d0aae00641ce836f00a900a601580030e9e091c0c085a706fe0fa4554835903160b043c7836502ca15fc014402b80321d3a014c1ed0422270200ec021000600a42d385bd09e2007401581c505b6173c0f4402b808a0bfc5034029808a0074503802b0f6d007600180450052019c2de84f10b4e2bdc50381cf061213f4032845512460bfc2e587250ed60ac415480ed00b603e418d8b6712ba170421483b9157e1fe400e406780ce00a4022801900ca0bfc392886f0ed603b44ae81050006095c1b78333073a09dc211839080cf281c0224019800e0062032c00705fe206202bc003185a17845dc40458006015c003880d008a0cc446e85cf107901160018007101a1fac02284b90e321f8c20f8075107a0f5c5c784d9196616c42d6820280bf05cc055401981120b5400c4057800600a409b8057000e0dfc3ce8847101a1fac3dc875f143a083c00085ed06ce0d942d684c30996021422b86248053015c1a0802904ae13c4147402982b2028401440578006001c12380190b7a0fa42788a128033060404480990031014e00180a1030207bc09882528097012c001404d81720592025c74f01621e3a003c04b0152001c02640158162003e0bc87c4800f012c0bc804b06fe001c05181dd0f71001e003804b001e0054010800301621e9c0158844801f0dfc00780170e9d012e003804b01d2014c176801511720084001817f0162017a029c17f02723222025c04b009b001c199818f160a118c04b84388097001c01b82ff00a5005e0ee875e802b030c04e4007800e02a40018007002a04dc1bf800f0096005c40187a90ed61f140f4820f143a32ec0608187010a013443780b10b420dac33d8694809b167c0508257018617642268bb10041012e0038a5b09e20cc412b8397061a0dd200bc4c9002b05e4001800f0ebe00543dc801710890056001800f06fe16f405082570186127c3af80010b3e176423287e2800f001c00a84c9000603a400f81390f8a00c43b5801710dd00c60bf80a1018603fc052803d07590056001800700620dbc17884c910061dac4398119002a21ba018c0070062200c39287a90f8a012c3b580570041012e0068b0480631324003401781620082003c1930006001c3f5836f05e200843af87e301de211400ac4f10b4e0d2c57f85ca800f1ee43f5879d108e1c641bf80070ebe1f8c006c181012202d40434007800611cc0b7820f0002287465d88690182061c2cd85730c12069433a849b0b5a0daa001c003000e0c3c003800301d2000c0bf830500d2009a003c021000600c4006804b000e00bc00b4007834e1e4401f8007002a025402680fd0db2014607982de809b0054142815108d21e7c27f84750579012e0188179000500c601080310542000c02581a70fba1e441e180ed009a1f2c0578753068a016c4ae802d020a0a94192404d80060a843c881a7078603b426287c7061201343a98345011a13342b6805101a6065c02cc09f0b061772028c4c50be217cc2d5822d0312057a026c003034e0f0c1108157028204ac2cf83d5020217c44fd835901a9012e001804b06de129401d803700a20a840ee403782ce00dc4e0403b80da1f8c01bc21100de05ec01b81ed00762a92025c03100a6012c15081dd02ce01344e0405380da1f8c026c09708c6068a018c03f0062000c1b784a5009a13243d480518e4a20643b580ed00b625740828327040a2b8412181cb054a063c19e404d807e000c252836f0062211c40687190ebe1f8c20f804d002a13c44228aff098603e44fc8ad30b06058a026c21101ea03f436b816b006d00c601884c90097063c08e8b04807b02ec0c180a4806304d43f18097016a02ca014c28f00de0e5c254808104d20582013c2f504fd007e07b804280070084001801f108e019c0bf833300de063c0f6401f8006007c012c17f00bd007e0018029004a007c0c9806502fe001c05b8343060a0e1c13f401f832600c409a80150ece33b4054817f06fe0bb4182801f01c203dc563803d004e1c4a01ecac7098a0cac0af810d022201ac0ad86b7047a00d610281c88063064c0bf80ab019e10cc1d880310266044a018c17f060a038446b88328053000c09c808b01ba050c06784331212004200ec29d0159006605080d0802f09840654003804200f401280190006069c00b802f0f5a1f1c3ee80cb0f961d4c1708261005a0f0c15280ed00b6087c4b2824312ba2d9c0ae8cbf06221acc5654017834e1e443c787970e9e0074003835f002a2e442f8859f002e00a424583e100a100a63c9809b040a0c4c18c82e9172a06243154017802a005c1ea8050800700c41bf8003005207743e24029807a0064018800305fe1dac40c880306fe) (ReplayFast.packedGroup 5 0x5cc104802303f90026004800d0db200bc010400d800200143c887dd00121b741308007000600140b987c70bd6131406f814f006a1502004c0950001001e00281a680030084001800500020a8406385a70bf617bc26980070f2205fc004825d103e0c140588027117a05b400d842d0a05002600180050542001c3c8817f0002031c2d385f10bde062c119821d0ade0a1c1b2816501ae15fc0048027049e0482003c0050006069c00081c7018e0f0c26685a705421f1c262800704ba02c402c88bc800f000c00281810466069c1e180ed0002031c2d382a10be217ec2f780d309a6132400382bb02360044006821103da140415684b7025e05da003ca450bd20132000c001000a05fc050801f008600c401380a70072047a000c00500060f0c0d382a100c203b400587dd000e097400082a30092235c1d8800f055625c41eb82930025003e0508469018600f42048073017e0c0a000c005034e0a8403083c300161f74076800704ba0d14000856d0026003c1554013800603b44b88b670cc200b41068430801f001400180a1018600f402f86dd025a1102003c005000e1f72005c005103d00060028003034e0f0c03080ed05760b8415087c7067e0be4005800f04ba00041078a1d08e605bc2d8836703c216ec34e804e801f16f404c81b900a5002e002803e800f06e40164005800a03a401080070f8a000c00580b1000a001c09c876a800f000c00a8007016200940024007800e001406d8766800f003c00a82330016000c2de8005000e05fc00985790155002e002817f05da001c45c80a104ae002a00ac0150152001200ac0330009003e0038c448017067405340058042007400280290016000c00a87a910de095c2ab800f00ba000a005c029000a0074001800b0162005c0bc8018802f002c11981790095002e1bf800b0342000c1bf855704ae005c1ce82cf1406127a005c0030f4e155c050825714b60e743c784a906e6002c0004029800a0074014802b000e1c943d48819006e000c02d85a715ee0f5c5ed805717be07041328654806f000c1bf8725000e206402d85a70be22aa40b8884713862b2435a86b904ea191c2e58459036100ae00e8007046621bc2ab8257073a01541bb837508de0204064810900f1005e2ab8257002e0e72014c03705fe00ea00cc2ff0f71005e050855706b20ddc1ba85f1001711bc0f24005800a005c00580030b4e001c033875907ae0fa45e0854506221d441988470801700ac00c876b057e0064005875e802f000c003800506fe01142d38af7002e1dac3ac87050be20f5c5f68bc1177207042a28111021e1444146821302ca19442c5860e802f)) (q (ReplayFast.packedGroup 1 0x2001c0070006042c00440038042001400580090fba1e442de85fb000e000c2d3802d054a2aa416285ca8013002402880008013002400280c70142) (ReplayFast.packedGroup 0 0x1804301f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h3 h14 h22 h28 h44 h46 h52 h58 h59 h60 h64 h80 h93 h94 h106 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u110 := (R u46 Z2329 46)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4096,(R u1 Z5 1),(R u1 Z5 1)⟩,Z913,Z1861,Z3318⟩,⟨Z287,(R Z1127 u94 94),Z2086,Z3635⟩,⟨(R Z488 u106 106),(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R Z2484 u80 80) u110 110),(R Z3938 u127 127)⟩,⟨(R u7 Z713 7),Z1608,Z2754,(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4116,(R u1 Z37 1),(R u1 Z37 1)⟩,Z952,(R u37 Z1906 37),Z3382⟩,⟨(R u71 Z322 71),(R u71 Z1175 71),(R (R Z2217 u105 105) u123 123),Z3696⟩,⟨Z522,(R (R Z1389 u89 89) u123 123),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3955⟩,⟨Z768,(R (R Z1658 u80 80) u94 94),Z2807,Z4027⟩⟩,⟨⟨⟨Z87,(R Z4134 u106 106),Z87,Z87⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 (R u7 Z1973 7) 37),Z3471⟩,⟨(R u71 Z363 71),Z1213,(R u46 Z2330 46),Z3810⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1444 u124 124),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3973 u14 14)⟩,⟨(R Z833 u145 145),Z1734,Z2863,Z4045⟩⟩,⟨⟨⟨Z178,Z4153,Z178,Z178⟩,(R u93 Z1051 93),Z2035,Z3548⟩,⟨Z440,(R u57 Z1239 57),Z2395,(R Z3902 u22 22)⟩,⟨(R Z597 u80 80),Z1562,Z2680,Z3991⟩,⟨Z891,Z1813,(R u57 Z2926 57),Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4102 u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z921,Z1867,Z3322⟩,⟨Z291,(R u7 Z1137 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3647⟩,⟨Z496,Z1341,(R u57 Z2490 57),Z3942⟩,⟨(R u7 Z723 7),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2765,(R Z4013 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4120,(R u1 Z44 1),(R u1 Z44 1)⟩,Z961,(R u37 Z1911 37),Z3388⟩,⟨(R u71 Z331 71),Z1189,(R Z2221 u123 123),Z3743⟩,⟨Z529,Z1421,(R (R Z2588 u113 113) u122 122),(R Z3960 u14 14)⟩,⟨Z778,(R u37 (R u1 Z1677 1) 37),Z2813,(R Z4032 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4139 u106 106) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z998,(R u101 (R u71 Z1999 71) 101),Z3488⟩,⟨(R Z386 u80 80),Z1220,(R u46 Z2341 46),Z3817⟩,⟨Z574,(R u125 (R u93 Z1488 93) 125),Z2630,(R (R Z3978 u14 14) u126 126)⟩,⟨(R (R Z859 u89 89) u113 113),Z1751,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4066⟩⟩,⟨⟨⟨Z183,Z4158,Z183,Z183⟩,Z1103,Z2054,Z3598⟩,⟨Z454,(R u57 Z1251 57),Z2408,Z3913⟩,⟨(R u93 Z628 93),(R Z1574 u29 29),Z2689,Z3995⟩,⟨Z897,Z1819,(R u46 Z3178 46),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4107,(R u65 Z23 65),(R u65 Z23 65)⟩,Z935,(R u37 Z1876 37),Z3326⟩,⟨(R Z296 u69 69),(R u7 Z1149 7),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3663⟩,⟨Z503,Z1358,(R u57 Z2503 57),Z3947⟩,⟨(R u71 Z745 71),Z1639,(R Z2778 u22 22),Z4019⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4124,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R u101 Z1935 101),Z3424⟩,⟨(R u7 Z339 7),Z1201,Z2258,Z3752⟩,⟨Z540,Z1426,(R (R Z2592 u113 113) u122 122),(R Z3965 u14 14)⟩,⟨(R Z782 u14 14),Z1712,Z2824,Z4037⟩⟩,⟨⟨⟨Z156,Z4143,Z156,Z156⟩,Z1017,Z2023,Z3500⟩,⟨(R u1 Z396 1),Z1224,(R u46 (R Z2353 u14 14) 46),Z3823⟩,⟨Z582,Z1513,(R Z2643 u113 113),Z3982⟩,⟨Z873,(R Z1762 u106 106),Z2903,(R Z4070 u106 106)⟩⟩,⟨⟨⟨Z187,(R Z4164 u127 127),Z187,Z187⟩,Z1112,Z2060,Z3603⟩,⟨(R Z462 u14 14),Z1296,Z2435,Z3920⟩,⟨Z683,(R u93 Z1581 93),(R Z2698 u124 124),(R Z4000 u22 22)⟩,⟨Z903,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4112 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,Z945,(R u101 Z1889 101),Z3352⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u71 Z1167 71),(R (R Z2196 u59 59) u171 171),Z3670⟩,⟨(R Z514 u3 3),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2548,(R Z3951 u106 106)⟩,⟨(R u71 Z751 71),(R Z1654 u94 94),Z2798,Z4023⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4130 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,Z976,(R Z1957 u110 110),Z3430⟩,⟨(R u7 Z343 7),(R Z1206 u22 22),(R (R Z2275 u106 106) u124 124),Z3757⟩,⟨Z547,Z1434,Z2607,(R Z3969 u14 14)⟩,⟨(R u1 Z819 1),Z1727,(R (R Z2856 u117 117) u127 127),(R Z4041 u106 106)⟩⟩,⟨⟨⟨Z160,Z4148,Z160,Z160⟩,Z1021,Z2030,Z3506⟩,⟨(R u65 Z415 65),Z1228,Z2388,Z3868⟩,⟨(R Z593 u80 80),Z1553,Z2674,Z3987⟩,⟨Z884,(R Z1787 u3 3),Z2908,Z4074⟩⟩,⟨⟨Z191,Z1121,(R u57 Z2074 57),Z3611⟩,⟨Z477,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u46 Z2450 46),Z3928⟩,⟨(R (R Z703 u94 94) u110 110),(R u93 Z1590 93),(R u37 Z2710 37),(R Z4005 u22 22)⟩,⟨Z907,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z3311 u124 124) u126 126) u127 127),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4099 u126 126),(R u1 Z6 1),(R u1 Z6 1)⟩,Z914,Z1864,Z3319⟩,⟨Z288,(R Z1128 u94 94),(R u46 Z2122 46),Z3641⟩,⟨(R Z490 u106 106),(R (R Z1338 u89 89) u122 122),(R (R Z2485 u80 80) u110 110),(R Z3939 u14 14)⟩,⟨(R u7 Z714 7),Z1609,Z2755,(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4117,(R u1 Z38 1),(R u1 Z38 1)⟩,Z954,(R u46 (R u37 Z1907 37) 46),Z3384⟩,⟨(R u71 Z327 71),Z1177,(R Z2218 u105 105),Z3703⟩,⟨Z523,(R (R Z1390 u89 89) u123 123),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3956⟩,⟨Z775,Z1659,Z2808,Z4028⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4135 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u37 (R u7 Z1974 7) 37),Z3472⟩,⟨(R u71 Z364 71),Z1215,(R u46 Z2332 46),Z3811⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1445 u124 124),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3974 u14 14)⟩,⟨(R u65 Z840 65),Z1735,Z2869,Z4046⟩⟩,⟨⟨⟨Z179,Z4154,Z179,Z179⟩,(R u93 Z1054 93),Z2048,Z3550⟩,⟨Z443,(R u57 Z1244 57),Z2398,Z3904⟩,⟨(R Z598 u80 80),Z1563,Z2683,Z3992⟩,⟨Z892,Z1814,(R u57 Z2927 57),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4104,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,Z1868,Z3323⟩,⟨Z292,(R u7 Z1139 7),Z2170,Z3649⟩,⟨Z497,Z1352,(R u57 Z2493 57),Z3943⟩,⟨(R u7 Z725 7),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2767,(R (R Z4015 u22 22) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4121,(R u1 Z45 1),(R u1 Z45 1)⟩,Z964,(R u46 (R u37 Z1913 37) 46),Z3390⟩,⟨(R u71 Z332 71),Z1191,(R (R Z2222 u105 105) u123 123),Z3745⟩,⟨Z531,Z1422,(R (R Z2589 u113 113) u122 122),(R (R Z3961 u14 14) u22 22)⟩,⟨(R Z779 u14 14),(R u37 (R u1 Z1678 1) 37),Z2815,(R Z4033 u127 127)⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,Z1001,(R u101 (R u71 Z2000 71) 101),Z3489⟩,⟨Z387,Z1221,(R u46 Z2343 46),Z3820⟩,⟨Z575,(R u125 (R u93 Z1489 93) 125),Z2639,(R (R Z3979 u14 14) u127 127)⟩,⟨Z864,Z1754,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4067⟩⟩,⟨⟨⟨Z184,(R Z4160 u126 126),Z184,Z184⟩,Z1105,Z2055,Z3599⟩,⟨Z455,(R Z1256 u29 29),Z2415,Z3914⟩,⟨(R u93 Z631 93),(R Z1577 u29 29),Z2692,(R Z3997 u126 126)⟩,⟨Z899,Z1822,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z4085 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4108,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z938 u3 3),(R u37 Z1883 37),Z3327⟩,⟨(R u7 Z304 7),(R u71 Z1161 71),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3665⟩,⟨Z505,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2506 57),Z3948⟩,⟨(R u71 Z746 71),Z1641,Z2791,Z4020⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4125,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,(R u101 Z1937 101),Z3425⟩,⟨(R u7 Z340 7),Z1202,Z2267,Z3753⟩,⟨Z541,Z1428,(R Z2593 u122 122),(R Z3966 u14 14)⟩,⟨Z811,Z1723,Z2829,Z4038⟩⟩,⟨⟨⟨Z157,(R Z4145 u126 126),Z157,Z157⟩,Z1018,Z2025,Z3501⟩,⟨(R u1 Z401 1),Z1225,Z2382,Z3824⟩,⟨Z586,(R (R (R Z1521 u14 14) u22 22) u29 29),(R (R Z2644 u113 113) u123 123),Z3984⟩,⟨Z878,(R Z1763 u106 106),Z2904,Z4071⟩⟩,⟨⟨⟨Z188,(R (R Z4167 u126 126) u127 127),Z188,Z188⟩,Z1114,Z2061,Z3604⟩,⟨Z467,Z1305,(R u46 Z2437 46),(R Z3922 u106 106)⟩,⟨(R (R Z699 u80 80) u94 94),(R u93 Z1582 93),(R Z2699 u124 124),(R Z4002 u22 22)⟩,⟨Z904,(R (R Z1841 u52 52) u164 164),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4113 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,Z947,(R u101 Z1890 101),Z3353⟩,⟨(R u71 Z319 71),(R u71 Z1169 71),Z2203,Z3689⟩,⟨(R Z515 u3 3),Z1373,Z2551,Z3952⟩,⟨(R Z754 u80 80),(R (R Z1655 u80 80) u94 94),(R (R Z2800 u117 117) u126 126),Z4024⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4131 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,Z982,Z1958,Z3449⟩,⟨(R u7 Z344 7),Z1209,(R u46 (R u37 Z2278 37) 46),Z3767⟩,⟨Z548,Z1437,Z2610,(R Z3970 u14 14)⟩,⟨(R u1 Z821 1),Z1728,(R (R Z2858 u117 117) u127 127),Z4042⟩⟩,⟨⟨⟨Z161,Z4149,Z161,Z161⟩,Z1022,Z2031,Z3522⟩,⟨(R u65 Z418 65),Z1229,Z2389,Z3896⟩,⟨(R Z594 u80 80),Z1558,Z2676,Z3988⟩,⟨(R Z885 u22 22),(R Z1788 u3 3),Z2909,Z4075⟩⟩,⟨⟨Z247,(R Z1123 u94 94),(R u57 Z2076 57),Z3612⟩,⟨Z478,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3930⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R u93 Z1591 93),(R u37 Z2712 37),(R Z4006 u22 22)⟩,⟨Z908,Z1852,(R (R (R Z3312 u124 124) u126 126) u127 127),Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4100 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,Z917,Z1865,Z3320⟩,⟨Z289,Z1129,(R u46 Z2124 46),Z3644⟩,⟨Z493,(R (R (R Z1339 u89 89) u94 94) u122 122),(R Z2486 u80 80),Z3940⟩,⟨(R u7 Z720 7),Z1614,Z2758,(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4118,(R u1 Z39 1),(R u1 Z39 1)⟩,Z956,(R u37 Z1908 37),Z3385⟩,⟨(R u71 Z328 71),Z1182,(R (R Z2219 u105 105) u123 123),Z3706⟩,⟨Z525,(R (R Z1391 u89 89) u123 123),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3958 u126 126)⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),Z2810,Z4029⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4136 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 (R u71 Z1988 71) 101),Z3473⟩,⟨(R u71 Z366 71),Z1217,(R u46 Z2335 46),Z3813⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1446 u124 124),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3975 u14 14)⟩,⟨(R u65 Z843 65),Z1737,Z2875,(R Z4048 u126 126)⟩⟩,⟨⟨⟨Z181,(R Z4156 u126 126),Z181,Z181⟩,(R u93 Z1060 93),Z2049,Z3555⟩,⟨Z444,(R u57 Z1245 57),Z2401,Z3906⟩,⟨Z599,Z1571,Z2685,Z3993⟩,⟨Z894,Z1817,(R u57 Z2928 57),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4105 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,Z1869,Z3324⟩,⟨Z293,(R u7 Z1146 7),Z2185,Z3651⟩,⟨Z499,Z1353,(R u57 Z2497 57),Z3945⟩,⟨(R Z728 u143 143),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2770,(R (R Z4016 u22 22) u127 127)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4122,(R Z61 u130 130),(R Z61 u130 130)⟩,Z966,(R u101 Z1932 101),Z3412⟩,⟨(R u71 (R Z333 u69 69) 71),Z1199,Z2254,Z3746⟩,⟨Z535,Z1423,(R Z2590 u113 113),(R Z3962 u14 14)⟩,⟨(R Z780 u14 14),(R u101 (R u65 Z1692 65) 101),Z2817,Z4035⟩⟩,⟨⟨⟨Z153,Z4141,Z153,Z153⟩,Z1004,Z2011,Z3491⟩,⟨(R u1 Z389 1),Z1222,(R u46 Z2346 46),Z3821⟩,⟨Z576,(R u125 (R u93 Z1493 93) 125),(R (R Z2641 u113 113) u123 123),(R Z3980 u22 22)⟩,⟨Z866,Z1757,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4068⟩⟩,⟨⟨⟨Z185,(R Z4161 u127 127),Z185,Z185⟩,Z1106,Z2056,Z3601⟩,⟨Z456,Z1288,(R (R Z2432 u109 109) u127 127),Z3916⟩,⟨(R u93 Z637 93),(R Z1579 u29 29),(R Z2695 u124 124),(R Z3998 u127 127)⟩,⟨Z901,Z1825,Z3231,(R Z4086 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4109,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z940 u3 3),(R u37 Z1885 37),Z3328⟩,⟨(R u7 Z305 7),(R u71 Z1163 71),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3666⟩,⟨Z509,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2511,Z3949⟩,⟨(R u71 Z748 71),Z1650,Z2792,Z4021⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4128 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,Z971,(R u101 Z1938 101),Z3427⟩,⟨(R u7 Z341 7),(R Z1203 u22 22),(R (R Z2270 u106 106) u124 124),Z3754⟩,⟨Z543,Z1431,Z2594,(R Z3967 u14 14)⟩,⟨(R u1 Z814 1),Z1724,Z2832,Z4039⟩⟩,⟨⟨⟨Z158,(R Z4146 u127 127),Z158,Z158⟩,Z1019,Z2028,Z3503⟩,⟨(R u1 Z402 1),Z1226,Z2383,Z3854⟩,⟨Z588,(R (R (R Z1524 u14 14) u22 22) u29 29),(R Z2645 u123 123),Z3985⟩,⟨Z879,Z1765,Z2906,Z4072⟩⟩,⟨⟨Z189,Z1115,(R u57 Z2067 57),Z3608⟩,⟨Z469,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u46 Z2439 46),Z3924⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z1584,(R u37 Z2703 37),(R Z4003 u22 22)⟩,⟨Z905,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z3235 u61 61) u64 64) u191 191),Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4114 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z948,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3359⟩,⟨(R u71 Z320 71),(R u71 Z1172 71),Z2205,Z3690⟩,⟨(R Z519 u3 3),Z1375,Z2560,Z3953⟩,⟨Z764,(R (R Z1656 u80 80) u94 94),(R (R Z2804 u117 117) u126 126),(R Z4025 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4132 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z991 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),Z3469⟩,⟨(R Z360 u136 136),Z1210,(R u46 (R u37 Z2281 37) 46),Z3769⟩,⟨Z551,(R Z1442 u124 124),Z2613,(R (R Z3971 u14 14) u106 106)⟩,⟨(R u1 Z825 1),Z1729,Z2859,Z4043⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4151 u126 126),(R Z163 u3 3),(R Z163 u3 3)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),Z2033,Z3545⟩,⟨(R u65 Z424 65),Z1231,Z2392,(R Z3898 u14 14)⟩,⟨(R Z595 u80 80),Z1559,Z2677,Z3989⟩,⟨(R Z887 u22 22),(R Z1791 u3 3),Z2910,(R Z4077 u126 126)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),(R Z1124 u94 94),(R u57 Z2080 57),Z3613⟩,⟨Z480,Z1328,Z2469,Z3932⟩,⟨Z705,(R Z1604 u127 127),(R (R Z2722 u61 61) u181 181),(R Z4007 u22 22)⟩,⟨Z909,Z1854,(R (R (R Z3313 u124 124) u126 126) u127 127),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4101 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,Z919,Z1866,Z3321⟩,⟨Z290,(R u7 Z1135 7),(R u46 Z2135 46),Z3645⟩,⟨Z494,(R (R Z1340 u94 94) u122 122),(R (R Z2487 u80 80) u110 110),(R Z3941 u22 22)⟩,⟨(R u7 Z722 7),Z1620,Z2764,(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4119,(R u1 Z43 1),(R u1 Z43 1)⟩,Z958,(R u46 (R u37 Z1910 37) 46),Z3386⟩,⟨(R u71 Z330 71),Z1187,(R (R Z2220 u105 105) u123 123),Z3742⟩,⟨Z526,(R (R Z1393 u89 89) u123 123),Z2579,(R Z3959 u127 127)⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),Z2811,Z4030⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4138 u106 106) u126 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z997,(R u101 (R u71 Z1997 71) 101),Z3475⟩,⟨(R u71 Z370 71),Z1219,(R u46 Z2340 46),Z3816⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u93 Z1487 93),(R (R Z2620 u59 59) u179 179),(R Z3976 u14 14)⟩,⟨(R u65 Z849 65),Z1750,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4065⟩⟩,⟨⟨⟨Z182,(R Z4157 u127 127),Z182,Z182⟩,(R (R Z1072 u69 69) u117 117),Z2051,Z3559⟩,⟨Z450,(R u57 Z1250 57),Z2404,Z3910⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1572,Z2686,Z3994⟩,⟨Z895,Z1818,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4106,(R u65 Z22 65),(R u65 Z22 65)⟩,Z926,Z1870,Z3325⟩,⟨(R Z295 u69 69),(R u7 Z1148 7),Z2188,Z3661⟩,⟨Z500,Z1355,(R u57 Z2499 57),Z3946⟩,⟨(R u71 Z742 71),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2776 u22 22),Z4017⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4123,(R u65 Z62 65),(R u65 Z62 65)⟩,Z968,(R u101 Z1934 101),Z3415⟩,⟨Z334,Z1200,Z2256,Z3750⟩,⟨Z538,Z1425,(R (R Z2591 u113 113) u122 122),(R Z3963 u14 14)⟩,⟨(R Z781 u14 14),(R u101 (R u65 Z1698 65) 101),Z2821,Z4036⟩⟩,⟨⟨⟨Z155,Z4142,Z155,Z155⟩,Z1014,Z2022,Z3495⟩,⟨(R u1 Z395 1),Z1223,(R u46 (R Z2351 u14 14) 46),Z3822⟩,⟨Z581,(R (R u93 (R Z1494 u89 89) 93) u94 94),(R (R Z2642 u113 113) u123 123),Z3981⟩,⟨Z868,(R Z1760 u106 106),Z2896,Z4069⟩⟩,⟨⟨⟨Z186,(R Z4163 u126 126),Z186,Z186⟩,Z1108,Z2057,Z3602⟩,⟨Z460,Z1293,(R (R Z2434 u109 109) u127 127),Z3919⟩,⟨(R (R Z647 u69 69) u109 109),(R u93 Z1580 93),(R Z2697 u124 124),(R Z3999 u22 22)⟩,⟨Z902,Z1831,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4110,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z943 u3 3),(R u37 (R Z1888 u5 5) 37),Z3351⟩,⟨(R u7 Z314 7),(R u71 Z1165 71),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3668⟩,⟨Z512,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2541,Z3950⟩,⟨(R u71 Z749 71),(R (R Z1653 u80 80) u94 94),Z2795,Z4022⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4129 u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,Z973,(R u101 Z1941 101),Z3428⟩,⟨(R u7 Z342 7),(R Z1205 u22 22),(R (R Z2273 u106 106) u124 124),Z3756⟩,⟨Z546,Z1432,Z2606,(R Z3968 u14 14)⟩,⟨(R u1 Z817 1),Z1726,(R (R Z2853 u117 117) u127 127),Z4040⟩⟩,⟨⟨⟨Z159,Z4147,Z159,Z159⟩,Z1020,Z2029,Z3505⟩,⟨(R Z410 u137 137),Z1227,Z2385,Z3866⟩,⟨Z592,(R (R (R Z1525 u14 14) u22 22) u29 29),(R (R Z2646 u113 113) u123 123),Z3986⟩,⟨Z880,Z1773,Z2907,Z4073⟩⟩,⟨⟨Z190,Z1118,(R u57 Z2070 57),Z3610⟩,⟨Z472,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2444,Z3926⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z1585,(R u37 Z2706 37),(R Z4004 u22 22)⟩,⟨Z906,(R (R (R Z1843 u44 44) u52 52) u164 164),Z3310,Z4091⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4115 u106 106),Z35,Z35⟩,Z950,Z1905,Z3375⟩,⟨(R u71 Z321 71),(R u71 Z1174 71),Z2214,Z3692⟩,⟨Z520,(R Z1388 u89 89),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3954⟩,⟨Z765,(R Z1657 u80 80),Z2806,Z4026⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4133 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 (R u7 Z1971 7) 37),Z3470⟩,⟨(R u71 Z361 71),Z1212,(R u37 Z2287 37),Z3773⟩,⟨Z557,(R Z1443 u124 124),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3972 u14 14)⟩,⟨(R u1 Z827 1),Z1732,Z2862,Z4044⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4152 u127 127),(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2034,Z3546⟩,⟨(R (R Z436 u89 89) u105 105),Z1233,Z2394,Z3900⟩,⟨Z596,Z1560,Z2679,(R Z3990 u106 106)⟩,⟨(R Z889 u22 22),Z1799,Z2911,(R Z4078 u127 127)⟩⟩,⟨⟨Z284,(R Z1126 u94 94),(R u57 Z2083 57),Z3632⟩,⟨Z483,(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R Z2483 u80 80) u110 110),(R Z3936 u126 126)⟩,⟨(R u7 Z710 7),Z1606,Z2753,(R (R Z4008 u22 22) u106 106)⟩,⟨Z910,Z1858,Z3317,Z4095⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
