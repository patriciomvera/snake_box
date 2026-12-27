import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2465584 : Store4 := (node (node (node (node (node (lf 286725) (lf 3691405331) (lf 7315693645) (lf 105565330604086)) (node (lf 29138736029701) (lf 103915996946589) (lf 140754468700348) (lf 29138736029701)) (node (lf 14966579355) (lf 13758931077) (lf 3227943) (lf 14966579355)) (node (lf 6912532515) (lf 14832738461) (lf 3359079) (lf 6912532515))) (node (node (lf 13221798021) (lf 34638307581975) (lf 1135037413930598572) (lf 1835104)) (node (lf 3691192343) (lf 34638576148527) (lf 141304359002305) (lf 3691192343)) (node (lf 88521357631641) (lf 14027432133) (lf 3424565) (lf 88521357631641)) (node (lf 1400875) (lf 12986944728738600517712) (lf 3449251) (lf 1400875))) (node (node (lf 9887797112474236461060) (lf 12953526455) (lf 139654017663150) (lf 9887797112474236461060)) (node (lf 7969822190145161576584) (lf 105015911309487) (lf 3350935) (lf 7969822190145161576584)) (node (lf 8265006124671624741008) (lf 1810629) (lf 3473729) (lf 8265006124671624741008)) (node (lf 1351139264859291684) (lf 1603336999258325028) (lf 85772107743256) (lf 1351139264859291684))) (node (node (lf 11879456905) (lf 106115557187765) (lf 8389615723) (lf 11879456905)) (node (lf 8117414155484147122316) (lf 106115691421881) (lf 3293455) (lf 8117414155484147122316)) (node (lf 3557072901) (lf 68725987057755) (lf 3178833) (lf 3557072901)) (node (lf 12819243183) (lf 15638257893) (lf 139648446742556) (lf 12819243183)))) (node (node (node (lf 872488965) (lf 169328347856932) (lf 7315497005) (lf 126456051843126)) (node (lf 10537345173) (lf 9298023808194401697948) (lf 69826438225983) (lf 10537345173)) (node (lf 35736342749213) (lf 181426532859980) (lf 3457321) (lf 35736342749213)) (node (lf 56628540203047) (lf 6510338139) (lf 3162479) (lf 56628540203047))) (node (node (lf 1677795333) (lf 105015777091751) (lf 1957999) (lf 2080894)) (node (lf 100615985504407) (lf 69823216705567) (lf 17249050817) (lf 100615985504407)) (node (lf 123708011454623) (lf 15906480325) (lf 3359031) (lf 123708011454623)) (node (lf 10994736874783114616866) (lf 12986944727638820388896) (lf 3391869) (lf 10994736874783114616866))) (node (node (lf 112711552966797) (lf 12416622745) (lf 24696946768) (lf 112711552966797)) (node (lf 50031738724379) (lf 140200551866527) (lf 3514795) (lf 50031738724379)) (node (lf 11208532131) (lf 120960776175764) (lf 3178821) (lf 11208532131)) (node (lf 130304007577765) (lf 128108474179749) (lf 138548666662936) (lf 130304007577765))) (node (node (lf 14027202705) (lf 103916399665325) (lf 8523833435) (lf 14027202705)) (node (lf 6375612447) (lf 106115557171361) (lf 3178773) (lf 6375612447)) (node (lf 55528894341157) (lf 53332555702301) (lf 3359067) (lf 55528894341157)) (node (lf 12819226791) (lf 7449960491) (lf 125355869110316) (lf 12819226791)))) (node (node (node (lf 4630683653) (lf 169328347742228) (lf 68726792233005) (lf 1523770)) (node (lf 10537312389) (lf 35738356244527) (lf 1720444884026638398) (lf 10537312389)) (node (lf 53328528777241) (lf 6241787981) (lf 3244331) (lf 53328528777241)) (node (lf 127005875364007) (lf 8523604059) (lf 3375473) (lf 127005875364007))) (node (node (lf 9664798852) (lf 104465954168998) (lf 7449927727) (lf 139653010145376)) (node (lf 10330320810210796666888) (lf 106115691405487) (lf 3162371) (lf 10330320810210796666888)) (node (lf 106113677893777) (lf 1712209) (lf 3522871) (lf 106113677893777)) (node (lf 129204227498147) (lf 9445746396616225063072) (lf 3506557) (lf 129204227498147))) (node (node (lf 11678236816) (lf 11585104751532957909018) (lf 203417839222834) (lf 11678236816)) (node (lf 10604478619) (lf 9371810785588483047582) (lf 3211529) (lf 10604478619)) (node (lf 1351717) (lf 6510288921) (lf 3227975) (lf 1351717)) (node (lf 8707709974640019669132) (lf 129757741613220) (lf 100066027552796) (lf 8707709974640019669132))) (node (node (lf 1812127763) (lf 139100906021037) (lf 1711436586065690716) (lf 1812127763)) (node (lf 6375858207) (lf 9445602264933595545776) (lf 3490073) (lf 6375858207)) (node (lf 125906229436579) (lf 12839492372788972978204) (lf 3440993) (lf 125906229436579)) (node (lf 106114751766673) (lf 16040943787) (lf 105565196386356) (lf 106114751766673)))) (node (node (node (lf 13221568645) (lf 103366442524820) (lf 139104127590605) (lf 125357211287616)) (node (lf 30238247673875) (lf 35738356211743) (lf 1153061708313116862) (lf 30238247673875)) (node (lf 53328528744465) (lf 7315497029) (lf 3457325) (lf 53328528744465)) (node (lf 19864535076) (lf 1843297) (lf 3482023) (lf 19864535076))) (node (node (lf 24740957921293) (lf 106115288719541) (lf 140203773485287) (lf 138553901154406)) (node (lf 6789122479188201341064) (lf 106115691372703) (lf 3252619) (lf 6789122479188201341064)) (node (lf 123708011454617) (lf 123709085556881) (lf 3522875) (lf 123708011454617)) (node (lf 1053944579064422562) (lf 6913024035) (lf 3408255) (lf 1053944579064422562))) (node (node (lf 10035389081661512712200) (lf 104466222637210) (lf 17181769912) (lf 10035389081661512712200)) (node (lf 10478164982626875768844) (lf 175926223028256) (lf 3162383) (lf 10478164982626875768844)) (node (lf 29140078338083) (lf 6376104027) (lf 3260747) (lf 29140078338083)) (node (lf 4228243495) (lf 15973810407) (lf 123155772080156) (lf 4228243495))) (node (node (lf 29138736029715) (lf 139101174472885) (lf 208915598770268) (lf 29138736029715)) (node (lf 12819112095) (lf 1613893) (lf 3440927) (lf 12819112095)) (node (lf 125906229436549) (lf 139103322218701) (lf 3391845) (lf 125906229436549)) (node (lf 3557187619) (lf 8389501035) (lf 126455917625396) (lf 3557187619))))) (node (node (node (node (lf 141839281831940) (lf 3959840803) (lf 7315693613) (lf 1490998)) (node (lf 29139004465157) (lf 139100905971885) (lf 1153060608667254972) (lf 29139004465157)) (node (lf 12819095703) (lf 15369543813) (lf 3309863) (lf 12819095703)) (node (lf 3691372583) (lf 16980353181) (lf 3424615) (lf 3691372583))) (node (node (lf 7231862348606289805445) (lf 1396149973036711974) (lf 1067481769849749676) (lf 1867876)) (node (lf 30238650327059) (lf 34638576148511) (lf 17249067233) (lf 30238650327059)) (node (lf 106113677910173) (lf 15906513101) (lf 3473717) (lf 106113677910173)) (node (lf 32438747504683) (lf 12986944728738600517664) (lf 3187075) (lf 32438747504683))) (node (node (lf 9887797121270329483268) (lf 12416639129) (lf 202317522370640) (lf 9887797121270329483268)) (node (lf 7969822190145161560200) (lf 105015911309471) (lf 3416479) (lf 7969822190145161560200)) (node (lf 1335331) (lf 1810581) (lf 3506497) (lf 1335331)) (node (lf 1351139264859242508) (lf 1603340847750348836) (lf 100065759117336) (lf 1351139264859242508))) (node (node (lf 14026940553) (lf 106115557187757) (lf 8389615707) (lf 14026940553)) (node (lf 8117414157133615890572) (lf 141300197744829) (lf 3326223) (lf 8117414157133615890572)) (node (lf 6778429477) (lf 53332555816989) (lf 3244369) (lf 6778429477)) (node (lf 11745452199) (lf 15638249700) (lf 100067101294636) (lf 11745452199)))) (node (node (node (lf 2483101701) (lf 169328347856916) (lf 68726792429645) (lf 138550679928886)) (node (lf 99516071190661) (lf 9298023808194401632412) (lf 1720444884832075870) (lf 99516071190661)) (node (lf 35736342749209) (lf 1925325) (lf 3522857) (lf 35736342749209)) (node (lf 10847144912193109418018) (lf 69825498701915) (lf 3285391) (lf 10847144912193109418018))) (node (node (lf 1677860873) (lf 105015777091735) (lf 7449960551) (lf 125359358771296)) (node (lf 10604445847) (lf 69823216672815) (lf 141304224555201) (lf 10604445847)) (node (lf 88521223381137) (lf 13758931085) (lf 3408183) (lf 88521223381137)) (node (lf 10994736881380318601250) (lf 9445746397716005191888) (lf 3416479) (lf 10994736881380318601250))) (node (node (lf 148437157003280) (lf 12953526425) (lf 1007715) (lf 148437157003280)) (node (lf 50029859659795) (lf 140200551833775) (lf 3547567) (lf 50029859659795)) (node (lf 11476967587) (lf 188022797303878) (lf 3195205) (lf 11476967587)) (node (lf 130303739076749) (lf 129757943210180) (lf 139648178307096) (lf 130303739076749))) (node (node (lf 7674638256168252833928) (lf 103916399665309) (lf 8523833403) (lf 7674638256168252833928)) (node (lf 6375596059) (lf 141300197728441) (lf 3375385) (lf 6375596059)) (node (lf 55528894275589) (lf 68725987057693) (lf 3277149) (lf 55528894275589)) (node (lf 16040452263) (lf 7181459499) (lf 126455380754476) (lf 16040452263)))) (node (node (node (lf 4630814725) (lf 103916265447573) (lf 139104127639781) (lf 123157785346106)) (node (lf 12147990677) (lf 35738356244511) (lf 140754603065566) (lf 12147990677)) (node (lf 35736342732817) (lf 7315529805) (lf 3309867) (lf 35736342732817)) (node (lf 100067236438178) (lf 140202833862815) (lf 3408241) (lf 100067236438178))) (node (node (lf 10201669764) (lf 104465954168982) (lf 8523735087) (lf 126459138850916)) (node (lf 10330573015638421454868) (lf 106115691405471) (lf 3187075) (lf 10330573015638421454868)) (node (lf 123705863938193) (lf 6510223437) (lf 3359035) (lf 123705863938193)) (node (lf 129205167038635) (lf 6913040483) (lf 3539325) (lf 129205167038635))) (node (node (lf 1140957193) (lf 11585104749883086422042) (lf 17248887001) (lf 1140957193)) (node (lf 12483543195) (lf 1581121) (lf 3227913) (lf 12483543195)) (node (lf 3020202019) (lf 1843417) (lf 3162443) (lf 3020202019)) (node (lf 8707709976289488437388) (lf 1892455) (lf 102265050841116) (lf 8707709976289488437388))) (node (node (lf 10109040946669330530323) (lf 139100906021021) (lf 208915598884972) (lf 10109040946669330530323)) (node (lf 86441664369572614550798358) (lf 9445602264933595545760) (lf 3244315) (lf 86441664369572614550798358)) (node (lf 99517413499013) (lf 15101305037) (lf 3490145) (lf 99517413499013)) (node (lf 105564995960976) (lf 130857723322538) (lf 1474612) (lf 105564995960976)))) (node (node (node (lf 11074117765) (lf 101167217803412) (lf 139104127590573) (lf 126456722931776)) (node (lf 1677910035) (lf 69823350956087) (lf 140203706269886) (lf 1677910035)) (node (lf 53330676293657) (lf 5167947789) (lf 3522861) (lf 53330676293657)) (node (lf 162730271342600) (lf 53332690051153) (lf 3539313) (lf 162730271342600))) (node (node (lf 24740957888517) (lf 101717107974297) (lf 140203773485231) (lf 139654889193596)) (node (lf 7969714099905612644488) (lf 140200686117047) (lf 3285391) (lf 7969714099905612644488)) (node (lf 123708011454609) (lf 15034097868) (lf 3375425) (lf 123708011454609)) (node (lf 1417261) (lf 1876069) (lf 3441023) (lf 1417261))) (node (node (lf 9731940489) (lf 855787295844155546) (lf 17181638840) (lf 9731940489)) (node (lf 8117288054694580748428) (lf 175926223028256) (lf 3211535) (lf 8117288054694580748428)) (node (lf 3557138469) (lf 6376087579) (lf 3293515) (lf 3557138469)) (node (lf 7449468967) (lf 130857454854310) (lf 125354795368476) (lf 7449468967))) (node (node (lf 29139004465171) (lf 106115557073053) (lf 141304224522429) (lf 29139004465171)) (node (lf 14966595743) (lf 55530505150469) (lf 3178785) (lf 14966595743)) (node (lf 1026915284114751620) (lf 123709890863261) (lf 3424613) (lf 1026915284114751620)) (node (lf 3557187603) (lf 59930565189677) (lf 138550545711156) (lf 3557187603))))) (node (node (node (node (lf 1335429) (lf 3959840787) (lf 8389501005) (lf 123157516910646)) (node (lf 10182728842672787832836) (lf 139100905971869) (lf 139104060407996) (lf 10182728842672787832836)) (node (lf 1318945) (lf 125358017388676) (lf 3408169) (lf 1318945)) (node (lf 6912598055) (lf 139103053652125) (lf 3457383) (lf 6912598055))) (node (node (lf 1122313) (lf 1396149973036711958) (lf 1135037413930401964) (lf 1884262)) (node (lf 3691175955) (lf 69823216705591) (lf 17249067201) (lf 3691175955)) (node (lf 123705863954589) (lf 14027432077) (lf 3506485) (lf 123705863954589)) (node (lf 32438613270563) (lf 12986944728738600452128) (lf 3219847) (lf 32438613270563))) (node (node (lf 95118293082253) (lf 106115288703129) (lf 24696963180) (lf 95118293082253)) (node (lf 32437673631771) (lf 140200551866551) (lf 3449251) (lf 32437673631771)) (node (lf 2886000675) (lf 1613973) (lf 3522881) (lf 2886000675)) (node (lf 130303739125925) (lf 130307766132933) (lf 1245208) (lf 130303739125925))) (node (node (lf 11879587985) (lf 106115557187741) (lf 8389615675) (lf 11879587985)) (node (lf 2214846491) (lf 106115691389089) (lf 3457297) (lf 2214846491)) (node (lf 6778298373) (lf 68725718605853) (lf 3342673) (lf 6778298373)) (node (lf 12819226795) (lf 7449976939) (lf 1409068) (lf 12819226795)))) (node (node (node (lf 1409392645) (lf 1387137825643986964) (lf 68726792429613) (lf 139650191573046)) (node (lf 10268876933) (lf 1564735) (lf 1720444884832075838) (lf 10268876933)) (node (lf 53330676293663) (lf 1917132) (lf 3162411) (lf 53330676293663)) (node (lf 100617059360931) (lf 8523620447) (lf 3309935) (lf 100617059360931))) (node (node (lf 1188963496839159812) (lf 105015642742935) (lf 8523735147) (lf 126458870415456)) (node (lf 12215107735) (lf 69823216672799) (lf 17248821441) (lf 12215107735)) (node (lf 106113677893785) (lf 15906611405) (lf 3424567) (lf 106113677893785)) (node (lf 102816082665643) (lf 8302034753247350751392) (lf 3441021) (lf 102816082665643))) (node (node (lf 1302673) (lf 864792845495992472) (lf 1007667) (lf 1302673)) (node (lf 10404368998033204142098) (lf 140200551833759) (lf 3383707) (lf 10404368998033204142098)) (node (lf 11476983971) (lf 188022797303830) (lf 3227973) (lf 11476983971)) (node (lf 6936768500368374268044) (lf 129757943210148) (lf 94568469331996) (lf 6936768500368374268044))) (node (node (lf 1543675923) (lf 139100906021045) (lf 8255135803) (lf 1543675923)) (node (lf 4228112407) (lf 141300197728417) (lf 3408153) (lf 4228112407)) (node (lf 99517413499043) (lf 68725718491165) (lf 3318163) (lf 99517413499043)) (node (lf 16040583343) (lf 16040960235) (lf 138550008840236) (lf 16040583343)))) (node (node (node (lf 10000343173) (lf 846777897163456660) (lf 130307900350637) (lf 1572928)) (node (lf 12147925125) (lf 69823350956091) (lf 140754603065534) (lf 12147925125)) (node (lf 53330676293661) (lf 5436448781) (lf 3391789) (lf 53330676293661)) (node (lf 126455515504802) (lf 15034212510) (lf 3441009) (lf 126455515504802))) (node (node (lf 1155085) (lf 101167352037526) (lf 69826438324271) (lf 138553766936676)) (node (lf 10330573015638421438472) (lf 140200686117051) (lf 3195139) (lf 10330573015638421438472)) (node (lf 123708011454621) (lf 6510223377) (lf 3391803) (lf 123708011454621)) (node (lf 129205167022243) (lf 7181475939) (lf 3359103) (lf 129205167022243))) (node (node (lf 5435957261) (lf 105015911211163) (lf 17248886969) (lf 5435957261)) (node (lf 1286173) (lf 175926223028256) (lf 3178765) (lf 1286173)) (node (lf 3557072931) (lf 1777817) (lf 3195211) (lf 3557072931)) (node (lf 3154468903) (lf 1612349146651181094) (lf 105563585773596) (lf 3154468903))) (node (node (lf 1220629) (lf 106115557138605) (lf 208915598884956) (lf 1220629)) (node (lf 10805829787) (lf 9445602264933595480224) (lf 3391773) (lf 10805829787)) (node (lf 125906229502117) (lf 16980386013) (lf 3514795) (lf 125906229502117)) (node (lf 3691421747) (lf 1941613) (lf 123157382692916) (lf 3691421747)))) (node (node (node (lf 13221601413) (lf 103366241058964) (lf 130307497500845) (lf 138551351017536)) (node (lf 30238650343447) (lf 69823350956079) (lf 17249067261) (lf 30238650343447)) (node (lf 53330676293649) (lf 7315628109) (lf 3375413) (lf 53330676293649)) (node (lf 19864535048) (lf 53332690018385) (lf 3359091) (lf 19864535048))) (node (node (lf 42333143932933) (lf 12416639157) (lf 140203773452463) (lf 42333143932933)) (node (lf 7969822190145161576596) (lf 140200686117039) (lf 3293443) (lf 7969822190145161576596)) (node (lf 7084274890716363292816) (lf 14027423888) (lf 3408193) (lf 7084274890716363292816)) (node (lf 59926403964965) (lf 1603340847750594628) (lf 3473791) (lf 59926403964965))) (node (node (lf 14026940557) (lf 103366643761306) (lf 15571026104) (lf 14026940557)) (node (lf 8117414157133615939732) (lf 175926223028256) (lf 3244303) (lf 8117414157133615939732)) (node (lf 3020201989) (lf 12765696389844770185242) (lf 3342667) (lf 3020201989)) (node (lf 7449600047) (lf 15571148966) (lf 126454307012636) (lf 7449600047))) (node (node (lf 15944596496389) (lf 139101174472877) (lf 140754468831452) (lf 15944596496389)) (node (lf 10671579287) (lf 178125984538628) (lf 3359011) (lf 10671579287)) (node (lf 1368103) (lf 139103322218653) (lf 3457381) (lf 1368103)) (node (lf 3959873587) (lf 68726792478765) (lf 139650057355316) (lf 3959873587))))) (node (node (node (node (lf 1327236) (lf 1482805) (lf 8389500973) (lf 125356540198966)) (node (lf 99516339658901) (lf 139100905906333) (lf 2089087) (lf 99516339658901)) (node (lf 18144022470681) (lf 21878325319) (lf 3424553) (lf 18144022470681)) (node (lf 6912663591) (lf 1826911) (lf 3539303) (lf 6912663591))) (node (node (lf 1140924421) (lf 1396146124410372118) (lf 1135037413527748780) (lf 2064508)) (node (lf 3691241495) (lf 69823216705583) (lf 17249050849) (lf 3691241495)) (node (lf 123705863954585) (lf 14832738501) (lf 3522869) (lf 123705863954585)) (node (lf 58827831877675) (lf 12986944728738332016672) (lf 3375485) (lf 58827831877675))) (node (node (lf 95118293049477) (lf 12953526453) (lf 24696963152) (lf 95118293049477)) (node (lf 32437539397651) (lf 140200551866543) (lf 3482023) (lf 32437539397651)) (node (lf 87650737709102135901454371) (lf 14832836757) (lf 3547567) (lf 87650737709102135901454371)) (node (lf 130303739125901) (lf 130307766132901) (lf 125354526933016) (lf 130303739125901))) (node (node (lf 14027071633) (lf 139101174472891) (lf 8523833451) (lf 14027071633)) (node (lf 4228128799) (lf 141300197744801) (lf 3358995) (lf 4228128799)) (node (lf 29140078338053) (lf 68725987057741) (lf 3359063) (lf 29140078338053)) (node (lf 16040452267) (lf 7315742763) (lf 123156845821996) (lf 16040452267)))) (node (node (node (lf 4630618117) (lf 1387137825643986964) (lf 59930162339885) (lf 105565599039546)) (node (lf 12147957909) (lf 35738356244535) (lf 1720444884831944766) (lf 12147957909)) (node (lf 35736342732825) (lf 5436448837) (lf 3195179) (lf 35736342732825)) (node (lf 127005875298467) (lf 69825498701855) (lf 3342703) (lf 127005875298467))) (node (node (lf 84122371432581) (lf 855785096552431766) (lf 8523735143) (lf 138553498501216)) (node (lf 1253401) (lf 106115691405495) (lf 1157564759124213952) (lf 1253401)) (node (lf 123705863938201) (lf 8707854109071898083468) (lf 3473719) (lf 123705863938201)) (node (lf 102815948431523) (lf 9445746397716005191840) (lf 3473789) (lf 102815948431523))) (node (node (lf 1433745) (lf 11585104751532957909034) (lf 811059) (lf 1433745)) (node (lf 102815008792731) (lf 9371810785588751483038) (lf 3178761) (lf 102815008792731)) (node (lf 93469629776035) (lf 1777753) (lf 3293509) (lf 93469629776035)) (node (lf 8707709976289488486540) (lf 127558718357668) (lf 98966515908636) (lf 8707709976289488486540))) (node (node (lf 1812111379) (lf 103916399599773) (lf 2072701) (lf 1812111379)) (node (lf 6375596055) (lf 7121298999747529801888) (lf 3424537) (lf 6375596055)) (node (lf 125905692565667) (lf 12839366271999406604316) (lf 3408225) (lf 125905692565667)) (node (lf 106114751783085) (lf 15906726059) (lf 100067638165556) (lf 106114751783085)))) (node (node (node (lf 11074084997) (lf 103366442524836) (lf 139104127639725) (lf 123158187999296)) (node (lf 1237015) (lf 35738356211759) (lf 140754602934462) (lf 1237015)) (node (lf 35736342700049) (lf 6241755205) (lf 3440941) (lf 35736342700049)) (node (lf 126456052433063) (lf 17047478430) (lf 3457393) (lf 126456052433063))) (node (node (lf 15944059559941) (lf 104465886920854) (lf 13503584176538450182190) (lf 139653278580836)) (node (lf 101715631349909) (lf 106115691372719) (lf 3227907) (lf 101715631349909)) (node (lf 123705863905425) (lf 1513262256791060496) (lf 3440955) (lf 123705863905425)) (node (lf 1053937981860438178) (lf 6778806307) (lf 3383707) (lf 1053937981860438178))) (node (node (lf 2214731785) (lf 104466222637226) (lf 17181769944) (lf 2214731785)) (node (lf 10478164982626875818004) (lf 21475369022) (lf 3244301) (lf 10478164982626875818004)) (node (lf 6778298403) (lf 15101272217) (lf 3244363) (lf 6778298403)) (node (lf 7449468971) (lf 131407277777063) (lf 1277980) (lf 7449468971))) (node (node (lf 15944596496403) (lf 106115557138589) (lf 1711436586065690716) (lf 15944596496403)) (node (lf 10805829783) (lf 9445602263833815416992) (lf 3490077) (lf 10805829783)) (node (lf 125905692565637) (lf 15101304989) (lf 3375461) (lf 125905692565637)) (node (lf 3959857203) (lf 7315742821) (lf 125356405981236) (lf 3959857203)))) (node (node (node (lf 11074183301) (lf 1499191) (lf 139104127393965) (lf 139650862661696)) (node (lf 2080579607) (lf 69823350956063) (lf 141304359002337) (lf 2080579607)) (node (lf 87046200935750735069642768) (lf 100344827939109294114897932) (lf 3391797) (lf 87046200935750735069642768)) (node (lf 19864518664) (lf 53332287299617) (lf 3252619) (lf 19864518664))) (node (node (lf 42334217805837) (lf 106115288719513) (lf 131407344877742) (lf 42334217805837)) (node (lf 7969822186296669536392) (lf 140200686117023) (lf 3326211) (lf 7969822186296669536392)) (node (lf 8265006124671624773776) (lf 1777861) (lf 3440961) (lf 8265006124671624773776)) (node (lf 1351104630041640972) (lf 1603340847750594596) (lf 3539327) (lf 1351104630041640972))) (node (node (lf 10805715081) (lf 104466155389082) (lf 8523849851) (lf 10805715081)) (node (lf 8117414157133615939724) (lf 21475368992) (lf 3260687) (lf 8117414157133615939724)) (node (lf 6778363941) (lf 1810525) (lf 3539277) (lf 6778363941)) (node (lf 11879702695) (lf 15973802150) (lf 138548935098396) (lf 11879702695))) (node (node (lf 29139004497941) (lf 139101174472861) (lf 140754468831420) (lf 29139004497941)) (node (lf 12819095707) (lf 15369609413) (lf 3211559) (lf 12819095707)) (node (lf 3691307043) (lf 16980353229) (lf 3539301) (lf 3691307043)) (node (lf 3691405347) (lf 8389501029) (lf 102266795671606) (lf 3691405347))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18f60c4843107a9 0xf5431fc44f0445 0x52c0034641830e 0x4cc09280508c87) (w 0x9bc12a81ce8c8b 0x191e2d5851e84ab 0x12fe00184c1097d 0x1482324c46508e5)) (q (w 0xdd423e464b898a 0x12dc2cf85568c9b 0xc32327c0030612 0x132c2a2465186fe) (w 0x194e0fa820a8a8b 0x15f232ac1f70411 0x196629186578b32 0xc25bc4b9096d))) (q (q (w 0x184416286028973 0x136a32dc1f703ea 0xc02584b50b4a 0x197e2d0853e8cbb) (w 0x14ec294c5b70a51 0x16062db85808cc3 0x198e0b9816d000d 0xd5422d46658436)) (q (w 0x16a2334c2430ccf 0x19b629e866b8b56 0x74c0e7814b0371 0x19be0fb820a8373) (w 0xb62338c64b0b59 0x58c10446738236 0x19de0b482088ceb 0xe8a33cc15b0411)))) (q (q (q (w 0x1304271467b86d6 0xd7c23c44c18096 0x19f6135821c89c7 0x114233fc0930439) (w 0x142228c4cd0b3a 0x23c10d4137826e 0x147c2d584ec8b3b 0x149e26585268d03)) (q (w 0x1a0e0b88179000d 0xc32342c5b70a75 0x168429646878832 0x1212344c5bb0a5b) (w 0x1a1a345c41b0706 0x43c16f46878826 0x13342b3834c8d1b 0x1a3e2db85b4899b))) (q (q (w 0x45416d46918aee 0x1a56341821a8d27 0x862265c4cb0a61 0x16842c1453184f2) (w 0x16d634285b48b07 0x5d410b4685891a 0x1a6634785908d2f 0x164a34dc4450916)) (q (w 0xd141e8469d8cd6 0x1a8629e82de8d3f 0x16a62d485ab0add 0xd5422e46a38746) (w 0x15ca353c2490d4b 0x19b416f45738aea 0x1aae19f83ce8d53 0xc2426d85a50aa9))))) (q (q (q (q (w 0x10c421586ad8096 0xd1e1a384808d5f 0x872358c10101a1 0x16d416d46b38d06) (w 0x1ade1f084568d6b 0xb5a35cc23d08b5 0x16842bd46858d0a 0x1aee13a82168af7)) (q (w 0x14f2287c5a50a1d 0x106c23f46bd8c8e 0x14562d585148837 0x164c2bcc5ab0af1) (w 0x14662cc85188d7f 0x131c29146c18b5e 0x78407c80508d87 0xace15980508d8b))) (q (q (w 0x16ba363c1f50419 0x1b0423946c98b32 0x119423a46c18386 0x117c20684728d97) (w 0x130e26186a08d9b 0x147a350c28f05a9 0x147e10884c38986 0x87227ac5ab09e9)) (q (w 0x1b4614186cf82da 0x962369c1e500a1 0xabc11946d584e6 0xaf415f80508daf) (w 0x1b6e34785a68db3 0x93c0be81a1029d 0xdf424046dd8446 0x70c1f381aa8dbf)))) (q (q (q (w 0x103423c41bf837e 0x1b86163825687cf 0x1202371c2c50465 0x1b9e1c186e584e6) (w 0x96412e80f90da5 0xe3424746d381ea 0xac615882b28dd3 0xace16382c900a1)) (q (w 0xc32375c49d0901 0x1bbe20b86ed883e 0x1bce1c186f1890a 0x95a264c4c909ed) (w 0x155418444f78582 0x1bd621784428aab 0x96227bc1ad09ed 0x14437bc0cf0586))) (q (q (w 0x113423a44f789ee 0x1bee15282248df3 0x123a37ec6590411 0x11ac12746ff889a) (w 0x1c0e1d983d48e03 0x190614d842f0c81 0x11040f681e704ad 0x117c239470587da)) (q (w 0x1c2619a84488e0f 0x1242385c3b3077d 0xc22386c42f071a 0xb5a2a9c4b30aa6) (w 0x2a4028470f8536 0x12c42d184e88e23 0x142042c003010a 0x158419b44e980ca)))))) (q (q (q (q (q (w 0x12ce02584d90966 0x159a2b0c2af04b1 0x1aa423945678b6e 0x3f406847138236) (w 0x61c0cc471584be 0xefc22584728e2f 0x1c6e33682d68e33 0x1c76232828f08e6)) (q (w 0x88a38fc1630785 0x49c09b4721830e 0x11dc22583be824f 0x131c2d6857d026f) (w 0x13162908523098a 0x13c2290c65f09dd 0x3f406944f18aea 0x74e02481d28aeb))) (q (q (w 0x12ee18484bb0ab1 0x5740cf45598ad6 0x9f4254848282bb 0x1c8e012819e8907) (w 0xc22392c5790a09 0x197c28345578aae 0x1c9e0cf82dd0cbf 0x67a283c5a10a0d)) (q (w 0x131c284465f8cbe 0x742394c717098f 0x14b4390472b8092 0x404069452d8a7e) (w 0x1cbe04982188e5b 0x862398c659041d 0x92c3334733811e 0x1cde34080b48e6b)))) (q (q (q (w 0x13ba26dc4db0095 0xffc23944ef8b42 0x15f6364857c8b43 0x1b260f881ef00a1) (w 0x112239cc0a10449 0x1cf6239873b8d3a 0x1b1a284c6c30a11 0x26432e46c382c6)) (q (w 0x7d4104473f813a 0x1d0e33087388e83 0x1d1614781fd05aa 0x11dc3a3c57d077d) (w 0x89a3a4c44d089e 0x1c941df474b83ea 0x67a38bc3b30e2e 0x12bc22d472582c6))) (q (q (w 0x1d3e134821c8e9b 0xc22330c66105b1 0xdac23a455d8aba 0x134a3a9c4650ea3) (w 0x167c2a644d38b3e 0x168c25880028a9b 0x11409580e28963 0x1d5e22f848e8eab)) (q (w 0x6da1a5c3890695 0xb34028438987e2 0x7d433c47598596 0x1d2426282088eb7) (w 0xae415b80508ebb 0x8342848198856f 0x1d7e0fa87208a13 0x137a3b0c1630bd1))))) (q (q (q (q (w 0x117c23a44df8b16 0x1d8e21c84948b17 0x12c26c85a309f5 0x1d960d9825689f7) (w 0x19c4108476784de 0xc25b84f28ed3 0x6c40a740cd819a 0x13ce0d78256896f)) (q (w 0x1dae1df844f0419 0x1b123b6c44f077d 0x16dc29946c580ca 0x14e62a385388a67) (w 0x12e225ac4b50005 0x1dbe0fd81f902c2 0xd3226fc4df0095 0x10bc38147718142))) (q (q (w 0xe260f383888ee7 0xa37dc1fd0df5 0x13740254003897a 0x136626c804a897b) (w 0x162025c4e10095 0x139c039405989ca 0x3ce27c80f280e7 0xc220a3c4fd028d)) (q (w 0x157c18f43098ab6 0xd762b4835c863f 0x51a039c5b700e5 0x16dc1ae41478b6e) (w 0x13762cc858486bb 0x162270c5990b2d 0x16ac29a40598b32 0x139e2a3851a89cb)))) (q (q (q (w 0x143227cc5470a15 0x168c2c444fd8b46 0x13662d184d88a17 0x12d2286c5a50a95) (w 0x16942aa44b58b4a 0x14d62cf85508a37 0x153a280c59f0a01 0x15b400145478ada)) (q (w 0x12e2b6804a8007 0x13da184c56d0611 0x6cc18644f784de 0x153e0fa82228a97) (w 0x96a2a8c1f50449 0x7c41588051019e 0x95a0f7c26303de 0xb0c12d4555858a))) (q (q (w 0x7ec25c42c3819e 0x714011455b83f2 0xb1412f41c5838e 0x9bc02281cc838f) (w 0x15a607e80ac8abf 0x8622b6c43907b1 0x88a2c2c279048e 0x2d22c4c1fd0306)) (q (w 0x141c2ca45218a42 0x16660bf873e8b2f 0x185a2cfc1a30cb9 0x16222d1c4a9094e) (w 0x60c2cc42a18542 0xc28981a88b13 0x166619986ac8007 0x19e22d2c16d042d))))))) (q (q (q (q (q (q (w 0x12322d5c53d0c8e 0x60c21982230d12 0xe601c81c28b6f 0x51a0cdc0290335) (w 0x2d20a3c1a50772 0xc1a08cc02b0232 0x1232183c4bd0a6a 0x10b428d4535885e)) (q (w 0xb5c2da85348eeb 0x1dde23582950b6b 0xf641ee81eb0881 0x1de611e82168883) (w 0x11723bdc46b0a69 0xf841e6477d847a 0x1e0623586e88eff 0x176235fc6bf0889))) (q (q (w 0x2aa3c1c11b021e 0x1e1611882350206 0x1ba23c3c15f077d 0xc323c4c46b052a) (w 0xa7c25e478b8826 0x56c28f478d853a 0x14ec34784908f1f 0x1e4e261866e8f23)) (q (w 0x11623b0c15b0ec1 0x153426b47958482 0x5f404b823689af 0xbcc15c86c88f2f) (w 0x154c26a42b985ee 0x1e6606382528aa7 0x8223cdc4290929 0x104c242479d8d7a)))) (q (q (q (w 0x1a6634c84448f3f 0xefa34dc42f0d35 0x122a1fbc3f7076a 0x10a41ed47a1885e) (w 0xa9c219848c8f47 0xccc3ba47a588d6 0x123a3bac449088a 0xb5a074c0e701d2)) (q (w 0xa142e647a78522 0xa5416b47a98506 0x1dd419a84da8f57 0x5440cc47758892) (w 0x45c05a47ad82fa 0x8e410b47af8056 0x55e0ab83be8f63 0x1ece15682ab09b5))) (q (q (w 0x6723dac2a30449 0x1eb41ed47978f2e 0xa40b2819e87b7 0x1ede08b84bc8f5b) (w 0x162611185890449 0x1ee60a9817f0331 0x12e40aec02902b9 0xedc0ab47bb8f72)) (q (w 0xede202847082af 0x179a2acc55906dd 0xb7a2ecc5d90502 0x55425a47bd822e) (w 0x5d435d47bf89b6 0x1f0614e82d68d77 0x2760fe809d0f69 0xa4c16c80e504a1))))) (q (q (q (q (w 0xbdc0f886d881cb 0xed43c341f185e6 0x1ed62328712876b 0xa9439086890ef5) (w 0x1a2439c477b83fa 0x1f0e15281fd0f02 0x1abe19a83330d5d 0x35a3e2c449088a)) (q (w 0x86a3e3c0c5020e 0x9d40f847c9847a 0x1f2e203873c83e3 0xf643e6c1eb0325) (w 0x9dc10c47cf87ba 0x1f4e20687868fa3 0x8223dac3ff0f69 0x58c3eac4730ce2))) (q (q (w 0xe3424547d787fe 0x195c2d784728fb3 0x1f763e9840d0fb7 0x1c1c34ec69d0889) (w 0x7c612381f08fbf 0x174a3f0c43b0929 0x1aa423c45d384ee 0x7fc10084b48d53)) (q (w 0x27c04d865c83ff 0x1f8e0da814e8137 0x1c421dac3fb0769 0xadc11882330322) (w 0x1f405a43fb847e 0x5843df407d8052 0x7d414d82248e23 0x1f96120845a8f7f)))) (q (q (q (w 0x8320dbc14d036d 0x78c0db416b82d6 0xb7c0058520836f 0x11ca005c0810a3e) (w 0xb6216dc2db0cda 0x1f9e14c8521821a 0x116a32fc65f05bd 0x11ee11e821908f6)) (q (w 0x1fa61ba84a70901 0x2ca344c6890a69 0x105c32847eb8222 0x1c3a3f6c47f0902) (w 0x115a3f7c29b0a5a 0xf4c1f147f186a6 0x1fd608d82de8fe7 0x111233ac1f50ce9))) (q (q (w 0x133429d47f78806 0x1c2a3fcc3510ce6 0xcfc1e547fb82c6 0x166619a85988ffb) (w 0x19023ffc4690915 0x16fc2de84cb09ba 0xa6c22585350c83 0x1c8422685349003)) (q (w 0x161c2c184cb0b76 0x10bc400818707aa 0x161e2a282d68b07 0x47416f48018b7e) (w 0x201614384849007 0x135626c84d50081 0x1dd42cc831d0741 0x10cc21684690d5a)))))) (q (q (q (q (q (w 0x1244374810d023a 0x15c42ca85bb05ba 0x14fc16b45718a7e 0x201e0c782368eeb) (w 0x1cd2404c2750f61 0xdac354480b894a 0x203e2268470901b 0xe82408c45f0b41)) (q (w 0x8221d0c4710b52 0x16a629e844d0c8e 0x1d5a33dc1110cf5 0x1a8c23a48138d1e) (w 0x20561fa86a88d47 0x1dbe108876f0415 0x205e219842d0d59 0x11ca40cc45f0f41))) (q (q (w 0xd3240dc3f908c2 0xa7c356409f813e 0x58c0cc434d853a 0x1cee39d8478903b) (w 0x1fea40fc3b30fb9 0x1db4104482187fe 0x141432385791047 0x20961ff81630e4a)) (q (w 0x156a413c0ab046d 0x20a610882090102 0x160a39bc7370421 0xf8422e482b8536) (w 0x11cc336870e905b 0x1ab2417c45f07fe 0xb7c3f38297023a 0xffc1e147e785ae)))) (q (q (q (w 0x82439485229063 0x15143f3472983ea 0x166c1b0836708c2 0x1cf6224873b0e7a) (w 0x11cc18e83610aad 0x101423c483388ea 0x118c23a483586ce 0x2f241cc361106f)) (q (w 0x11e241dc12d0112 0x2241a4483d86c2 0x1fbe0fa87ee907f 0x14d421783ff0d31) (w 0x210e22684729083 0x19fa0ffc1ff044d 0x128c22b467f8502 0x1a6634c848c908b))) (q (q (w 0x1fc2423c3ff0d51 0x5fc32e47f1895a 0xff4239465d8306 0x48c028446188c2) (w 0x113c1e048498262 0x1ec10543c18412 0x140628084bc9097 0xbf2426c11305bd)) (q (w 0x20da258c4b10a92 0x10bc1ea483786ca 0x7ec03c820c909f 0x5c410b420d82c6) (w 0x7940f4814e90a3 0x3d607a84e883cb 0xf2c429c021000d 0xf640c783ed0efe))))) (q (q (q (q (w 0x21561f083dd0882 0x191c335880f0411 0x1d4622f8750901f 0x1daa42bc36b0d45) (w 0x54060476b8af6 0xc40604015817a 0x1bd41ce848a8183 0x13842d3868f085e)) (q (w 0x3f4055439d8b5e 0x1bd6140821481fb 0x1ecc26d838f091d 0x216e1ff870a90b3) (w 0x1f7a42ec26b0431 0xa943c0485f87fe 0x210622f88408f03 0x97a430c4070e0d))) (q (q (w 0x3f4119486387e2 0x219e04a800690cb 0x100c0b487310e15 0x21a6141847e8e63) (w 0x122a435c2c50929 0x40c118486d88be 0x19ac23c4235846a 0x5a4201870a90df)) (q (w 0x99c432856090e3 0x219615782308ac3 0x21ba2b0c2af0ac1 0xfd423c486f880e) (w 0x1986330854e90e7 0x21d605083510fd5 0xd2a43bc41708fd 0x5340ca434b8ace)))) (q (q (q (w 0xa4408e84bc90f3 0x1a148c2d705be 0x134369487b808e 0x51e10181468da7) (w 0x1fe20f8c4a503e1 0xe342b847f9871a 0x108418584268ae3 0x10860be87a28617)) (q (w 0x47a213c6ff0e41 0x55425c411f89f6 0xd4c3f244fb82c2 0x21c42e47a3895a) (w 0x21fe1b3847890fb 0x204c29d440b8816 0xa6c30348138ce6 0xfbc12b48818c6e))) (q (q (w 0x123c0ee848a9107 0x10340af86c0910b 0x222621786be910f 0x156a340c6810421) (w 0x1be4105488b8106 0x88a446c6470cd6 0x128c302488f854a 0x128c30b460d8c1a)) (q (w 0xcb424048918c3e 0x1af433a432d88fe 0x43c28f489385ae 0x1fbc30c489580fe) (w 0x225e2fb86070c66 0xc3244cc6e90c09 0x5b433f489b883a 0x73c191833a913b)))))))) (q (q (q (q (q (q (q (w 0x227e158804500d6 0x180a173c26f05ce 0xf7431286230e2e 0x5440a4816f07ea) (w 0xacc022855f039e 0x6bc13782e7095e 0xb9e22c80050066 0x227a379c26f0de5)) (q (w 0x9bc173824d05ca 0xcc379889d035e 0x216c31b42e5800a 0x14f434785790e1a) (w 0x204a173c2dd0a76 0xb9c3104813871a 0x41431386150c4a 0x11419d82e780d6))) (q (q (w 0x6bc2af816f02a2 0xcec19182e68677 0x5440a4816f07ba 0x144022855f039e) (w 0x155416182af0582 0x14137803305ca 0xb0e14686f3035e 0x7940f681cb07e5)) (q (w 0x97407f84f705a2 0x11418682b10566 0x1260d7826f0092 0xf7a0e5c3ed07bd) (w 0x7b615981e58e0a 0x188c30188930c29 0x79416282e58be6 0xc8c027806b1092)))) (q (q (q (w 0xf8c0e5830d03da 0x73c0e683c70292 0x1413782c30066 0x124146889d035e) (w 0xce20a889a800b 0x7bc146889d05c9 0x1ae0198005035e 0x7920f6c45f0dd1)) (q (w 0x8a40a742c3831e 0x12bc16183e308b2 0x724019806b0aaa 0x6bc0f786f304de) (w 0x7b4314406b800a 0xb5c29d868f0c4e 0x8220a7c28d0c42 0x17cc29e86470cb6))) (q (q (w 0x1bcc44e814f05ae 0x1ac0e88151051a 0x18541378049035e 0x13cc0d7800503de) (w 0x8ac2b4400584de 0x14403080bb0186 0x1ae07f86c503c2 0x19a42aa82af095d)) (q (w 0x117412584ae829f 0xd540f283e308ae 0x18d438b86388393 0x203c29e41ef8c16) (w 0x1c5c2fc422b85ae 0x7bc11585f70bde 0xe0418681cb0c2a 0xacc15a875506be))))) (q (q (q (q (w 0x5440a4814f0392 0x73c0e683f50066 0x974146804900d6 0x14044835504ae) (w 0x1bcc44e81af04de 0x14d43488820800b 0x187c30c861b08be 0x14d2035c5f10c3a)) (q (w 0x15e4410863708be 0xb5c29d853d0d1e 0x21042fd414f8c4e 0x18940a785fd0bee) (w 0x21143f8806b051a 0x1ae146835307c6 0x73c0e6814903c9 0x1a4028414f835e))) (q (q (w 0x53c36281e1075a 0x95c12e80ff072e 0xad41264069835e 0x116c32280e30112) (w 0xd4c25182c7058a 0xcc0e8414f86ee 0x1a403541c982de 0x22741bb86f3029e)) (q (w 0xd4c12b80490392 0x1613781af000a 0x217a024c381065d 0xd5c1d64069885e) (w 0x53e120886480d7 0x1c620e4c45f0d09 0x148c32586570b5a 0xb741cf84488397)))) (q (q (q (w 0x73e444870a839b 0x78616b866d0d99 0x7be20186bf10e1 0x1b7a115c4a30729) (w 0x1bf43fd42b3894e 0x196432a42c382c6 0x80404c822685cb 0x85e12382168403)) (q (w 0x89e130824710a1 0x1c3c173c66d0e0d 0xe7e0ad81c08677 0xefa1d6c1151019) (w 0x43c3a245358dfa 0x7d414d82228aab 0x15a61fa87068abf 0x13022f8c1fd111d))) (q (q (w 0x24c33e45f7823a 0x186e0ba874e8bfb 0x1a4a322c26d0431 0x8ec10c4659851e) (w 0x19f60ad82108cb7 0x106a342c23b0435 0x16ac16b441b84e2 0x64e0a681928b57)) (q (w 0x1f7a348c24908b5 0x1b1621786bf880e 0x1b3604782490d29 0x1b7e3fa866d0d95) (w 0x196a344c6890ebd 0x14040c546f3810e 0x1c1644582108a03 0xbba385c0d501a1)))))) (q (q (q (q (q (w 0x19d211fc23f025a 0x101c23942ef8a4e 0x10141b684788e2f 0x1d56232871686db) (w 0x12fe03c8081097d 0x1bca3f8c26704ad 0x129c22d46f3850a 0xe9a406c3570ff7)) (q (w 0xb7a188c3a30622 0x12bc35b43a78f3a 0x24418083488f3b 0x208617f830c901f) (w 0x11f2420c0330799 0x18c2422c349078a 0x2244318c4ad094a 0x21460c787849093))) (q (q (w 0x203a0e5c1cb0411 0x106423e480f8702 0x1e2c326485f86fe 0x20841e7488990be) (w 0x223e16282369117 0xbf2448c43907bd 0xe1424244d789ae 0xe163b2830d083e)) (q (w 0x30a34ec69d08e5 0x13c09f402f805e 0x20fe1c1883e827f 0x14244dc27108fd) (w 0xa5c16b412b8256 0x1f6e1ff87da913f 0x70a450c74708e5 0xf4201fc409007e)))) (q (q (q (w 0xe0c4024409882a 0x228e0b98006900b 0x229632a86bd0f55 0x229e14a88010f11) (w 0x2182454c45f10ad 0x22ae104864b0b5a 0xa7c08e84bd0ab6 0x56c3e082d705be)) (q (w 0x5c0268030915b 0x21f410d82cf115f 0x5c018487d810e 0x2e602680f90172) (w 0x82235ac6b50f11 0x12f2382c4fb0e0a 0x212084c1090226 0x2e410d406d80da))) (q (q (w 0xe3408a8856810b 0x78c0ca40b988be 0x95a089c23704ae 0x95a0a6c237029a) (w 0x656160822f03c6 0x44a117c11505bd 0x15c08f4113829a 0x47e0f1887880af)) (q (w 0x4aa0a6c2570462 0x4fc16741218242 0xe3440c40f981f2 0x4fe18c84b08257) (w 0x142006c00d037d 0x2fc05e819500be 0x6fe2038478832b 0xb7a3c4c36b1119))))) (q (q (q (q (w 0x212a084c7c10212 0x424382c70503f6 0x1d42084c5270a8a 0x10a424848198b66) (w 0x206608488189097 0x1af410848578c72 0x139c00682108d7b 0x2182000c0010a4e)) (q (w 0x136c28780010b66 0x60ad82df023a 0x1212006c86f0a79 0x9cc1c1883f078a) (w 0x111c19a878c823b 0x191c270870d0e0a 0x14ec29e85410d1e 0x175c217811505be))) (q (q (w 0x184208ec11d0c4a 0xf8c08e8335914e 0x82208ec2430d4a 0x14f434786470dfe) (w 0x173a352c2d90a76 0x4742f9470d8d26 0x8b4441830c823b 0x12140ca832903ca)) (q (w 0x2241c1883f0dee 0x20720cac2730486 0xa34283823102fa 0x45416f86a50a7e) (w 0xe3431181630bae 0xd540ca8243105a 0x229208ec355023a 0x47419a419582c6)))) (q (q (q (w 0x20642ed411d8be6 0x474257422d8c6a 0x30a08ec6150cd2 0xb3c07c804f0062) (w 0x1c0a482350462 0x191410d83490042 0x1bcc121808f08f6 0x12bc1aa811d0043)) (q (w 0x3e6121835508b6 0x476226844b0a69 0x7ba07cc0f90c41 0x3e431441ef885e) (w 0xa6c14a85fe81f3 0x14a43478426859f 0xf1e1e3847e884f 0xf741ec81490f99))) (q (q (w 0x7600e830487bb 0x1912182c10d0bed 0x9c02c447b8492 0x1660c385f0804f) (w 0x14d6043824910b9 0xa6c21786410921 0x93c03880028bef 0x14a429986fb04a2)) (q (w 0x10b429d815502c2 0x16ac3d588a50b6e 0x1c6235829b03ea 0xa6c2c385bf0ead) (w 0x1916124874c8c83 0x1e4416e46f38bf6 0x3fc06842dd885e 0x1104209877e8def))))))) (q (q (q (q (q (q (w 0x22623a6c3e107ba 0x20123c8c53b0d1e 0x3e430147cd8dde 0x16540e68570900b) (w 0xf0c2bf857b0a8a 0xc343cf87610bd2 0xfd419487cd0b56 0xe0c13982f9090a)) (q (w 0x7360fa829b107e 0x1a942f5874d0ec1 0x45429d838d084e 0xa6c2d585cd05ae) (w 0x1bdc12e442783ea 0x1bb4242457184ae 0x9c42b881b30ca2 0x12320e6c1cd084e))) (q (q (w 0xa6c2c385bf00e2 0x20140e6861108d6 0x11ea038c35501f2 0x7a40f241cd811e) (w 0xfbc12e80ff05a2 0x17dc21185f91106 0x1f3424286870652 0x17bc41f838304e6)) (q (w 0xdc01340ff839a 0xda440b85570972 0x2940538599074a 0x119c234843302fe) (w 0x1ba42488223044a 0x14a434785730dfe 0x14ec2a08543022a 0xa6c07f870d0b9e)))) (q (q (q (w 0x9e0e685ef071a 0xa0c36888a30429 0x1c40138334806f 0x7b2013c35501f2) (w 0x1b2038c60b1002 0x7d4104865302c2 0x1efc2af817f00db 0x14ec29e85290c8e)) (q (w 0x3e4057807105ae 0x22b2038c0d5004e 0x152a000c5e30002 0x9bc0038257101e) (w 0x19ac38b40a5800a 0x2942f180010a7a 0xa74167860b08be 0xa3414d8295053e))) (q (q (w 0x9c1aa80f900e2 0x182c40c85d08003 0x1b43ce885680e3 0x19d40bf875f045a) (w 0x14a432387bf0abe 0x2bc16b853b0a7a 0x9c000807106aa 0x4038829b01f2)) (q (w 0x2262000c02701f2 0x117c29a82cf1002 0x1c3c036c60b0bde 0x1c6013800101f2) (w 0x1c429d868f03d9 0x3e4036829b0de6 0x1b6000802706aa 0x45422f879105b1))))) (q (q (q (q (w 0x178c00682de80e3 0x1c4167821904d2 0x23c124811506d6 0x1c630585ef0ba2) (w 0x14ec34781ed0de5 0x1b4038829b0e1e 0x9c1aa80f90002 0x9e0d785708003)) (q (w 0x1852036c42907bd 0x1be439040018002 0x11c42be871e80e3 0x160c31640a787fe) (w 0x18aa07fc29b105a 0x185c14d874d1126 0x18143f7862d0c0a 0x796000861701f2))) (q (q (w 0x7a6382864b0ee9 0xc741ac85570ab2 0x1c1c2c5848d07ca 0x19042c385b30b7e) (w 0x79431781ed88be 0x185c07c86050536 0x1c8c05f41e58002 0x14a428386fb012e)) (q (w 0x1eac0af853b0a7e 0x179c12480ff0c56 0x9240e68613006e 0x185c07c860506aa) (w 0x40f285f5011e 0x40f285f50c8a 0x564104400186aa 0x431440378ab6)))) (q (q (q (w 0x3e60458006817f 0x21e33180870de9 0x3fe18b831d0785 0x566234838b091d) (w 0x12341c7843509bd 0x15ac25d8467091e 0x12120acc15906e2 0x1af416a41cd883e)) (q (w 0x5641d141e582b6 0x15cc29d868f0622 0x8f410c41598a86 0x89600484d48447) (w 0x88c3bc801f0c85 0x8b6308826d04ae 0x1a5a12ec1a10381 0x1084246429f84d2))) (q (q (w 0xb3e294868f0be2 0x73a168c3b30f0d 0xf8a16ac15f0806 0x5c06181270322) (w 0x524003808b02f2 0x22e1ab82310efa 0x8c2188c08f0f91 0x1c027818f10fa)) (q (w 0x4bc06180170062 0x189a18bc31106ae 0x20b219ac3570ff6 0xf8c22e436986ae) (w 0x5ec00b80c286e3 0x5e0c8818f024e 0x2c20f9c1ad03e5 0x14fc27785070f2e)))))) (q (q (q (q (q (w 0x2c608b87bd0056 0x1dfa08bc4050d51 0x1de21d2c3e107b6 0x17a42ed82810cc6) (w 0x182c045831087b7 0x17ec124828d0536 0x42e08587b68117 0x116a188c1730e9d)) (q (w 0xdf437243ef8486 0x109e14d88928843 0x18ca21ac82b0bf1 0x8f43fd44678eee) (w 0x18e419d860888d3 0xace14282b288f7 0xcda248c71b10c1 0x137e22284470626))) (q (q (w 0x82a068c0d110c5 0x78c0c9453583f6 0x76195801c8327 0x8920f1c2730709) (w 0xaac2db422580a6 0x21608180848557 0x40e14682950459 0x1232116c35706e1)) (q (w 0xd7c23a85a70d1e 0x49c061806300d6 0xb0402883970852 0x8c411a83df051a) (w 0xc5c33180170516 0x11bc24382d3045a 0x23c10d821908be 0x171436685c506ae)))) (q (q (q (w 0x171424382d30002 0x8b61a9846880d7 0x18d433182d50bd9 0x203404786cd0436) (w 0x8d624382d3017e 0x164c22585790f0d 0xf7c21487f70d32 0x22c2f680170806)) (q (w 0x86c25786350cc6 0x23c33483550d9a 0x8d424382d30c72 0x5e103806b0b8a) (w 0x5c40683550041 0x5e2e2848705a6 0x17a2010c29b0c05 0x180c41784910cca))) (q (q (w 0x5c34a808f0042 0x200bc5c5011e 0x121c1698017066a 0x9242e240018b8a) (w 0x1ae1a283ce802f 0x1f8c1f981eb032d 0x5c000408b836a 0x5e04880068003)) (q (w 0xffc22787470e0d 0x2fa0dac45f0fae 0x58c0da41eb86ae 0x8d60528714836b) (w 0xb061198231023e 0x49c028808d005d 0x40da85f2824f 0xa3416085e8862f))))) (q (q (q (q (w 0x10bc2da86110d7e 0xf4c44b824308ce 0x117c169848703d6 0x64409380068583) (w 0x8cc11880a9031e 0x1c142ac4127851a 0xe4420281918aae 0x19ac3ab87070b16)) (q (w 0x14ec29e868f0c8e 0x49c0e482d7085a 0xb4c05f83990486 0x22040f64127890e) (w 0x2fc1cc81270c0e 0xb04319848705a6 0x121c16981eb062e 0x49e00085c50be6))) (q (q (w 0x2fc33484a70c4d 0x180a0e4c48705a6 0x17cc09381c9084e 0x181a0e4c0010b8a) (w 0x18d425386691056 0x121c16980bf024e 0x11120f6c5c50392 0x5f432683f500da)) (q (w 0x150429484e10a9e 0x7b431982d70a76 0x129c33488810c0e 0xb4c05f81270c6a) (w 0x42e285f3090e 0xfd41d2406d8392 0x141c24684290676 0x1c3c29d853f0d1e)))) (q (q (q (w 0x1792093c45f0536 0x8cc118811f046a 0x1ddc35f828d0c22 0xf4c22f842f0b6a) (w 0x121c16981eb0486 0x72441586028393 0x22220e4c6270b8a 0x2fc0e481ed894e)) (q (w 0x1714036848705a6 0x90c1b486248393 0x8d624382d3017e 0x15ac23a870506dd) (w 0x155c25d85b30c8e 0x10142c383910a7a 0xa6c320870f07f2 0xb0622f860908f6))) (q (q (w 0xf641ee83ed0efd 0xb0418bc3e10882 0x121c16980bf0732 0xcac18b86388657) (w 0x189218bc5f3090e 0xc5c253832b8d6e 0xb4c24380bf03d6 0x42e281c9046a)) (q (w 0x7a42ab400180da 0x20dc246831d07ca 0x16cc2df870708ea 0xd22036c45f0212) (w 0x1a32046c303011a 0xd2205fc3ff05ce 0x24c1bb87c910a6 0x78440985d88213))))))))) (q (q (q (q (q (q (q (q (w 0x1cbc1358611052a 0x4242eb41c98002 0x175a05fc353017e 0x18841a880b90392) (w 0x40578851017e 0x20bc30140b9847a 0x1a431285f30172 0x2e6135872e80d3)) (q (w 0x188a05fc0a10ff1 0xd22034c62700d2 0x6d40344109803a 0x29430840698c46) (w 0x38a0dac28d052a 0x1a431341c98122 0x13ec03c876e80d3 0x1ef43c681e19052))) (q (q (w 0x17920f4c5450a4e 0xa7c0f5c6250d8a 0x16d43124235847a 0x20b411a429f88be) (w 0x1a42f98353047a 0x101c362847a846b 0x254279800685cf 0x178c14682690c36)) (q (w 0xb9c312882b0b6a 0x8424842e788be 0x5d4035861a862f 0xc5c09385e280d7) (w 0x1ae17383e100d6 0x17bc126882d0869 0xd4c05782d300d6 0x1ae0348001046a)))) (q (q (q (w 0x20b43088295053d 0xd4c2f98069047a 0x1d0c387423580d6 0xa543bb860903fa) (w 0xa7c0938602853f 0x40358611046a 0xd643d0406b80d2 0xd342d985bf0b16)) (q (w 0x1f7c20283f903d2 0x49e217845f0f7a 0x206c20283590321 0x19ac3d087070b16) (w 0x14ec29e868f0c8e 0x1c12093c45f024e 0x2c429e878d0c8e 0x49c2ee807f0d1a))) (q (q (w 0x6d40f54191851a 0xd4c1cc80010322 0x6d622f85b48323 0x1b60da806d0bb9) (w 0x114099801701c5 0x17ac002826f09ee 0x12440368377036a 0x5e24388550322)) (q (w 0xe6414d81270c11 0x81c00b824d105a 0xb4c00080af00d6 0xb02093c35300d2) (w 0x20b41cc8127036a 0x1ac1038017049a 0x1a41698001015e 0x1e4066401786a6))))) (q (q (q (q (w 0x1d5c33780eb06b6 0x14cc347864704a2 0x14ec29e815502c2 0x1b406a82d7114a) (w 0x1b60fb829508be 0x54433585690efd 0xa5416b88a50a7a 0x400b861100da)) (q (w 0x175a00bc06b00d2 0x14f433586210ea2 0x2e2035c78305be 0x1ae03585f3047a) (w 0x18940f485bf0f41 0x215422f8621071a 0x16d4316406d890e 0x42a05cc81308be))) (q (q (w 0x149c3e082d903c2 0x10a424685bf0a8a 0x1b405c83e107b2 0x1882035c45f00d6) (w 0x1ac010806d9026 0x184414a806c8043 0x5c03480010042 0x861a88620802f)) (q (w 0x197a00bc0170c4d 0x16c06d406982be 0x10441fe855c80d7 0x180a05cc36100db) (w 0x8da066c29b0206 0x95c07e8883036e 0xe0c13986d5090a 0x40e44a85d681fb)))) (q (q (q (w 0x40c07ec1e301f9 0x17cc311860302c6 0xa6c14680af019a 0x42e0b488948207) (w 0x14fc04d84ef0165 0x1a3400580b102aa 0xa342eb807f112a 0x7b43c18021053a)) (q (w 0x3342f980af01fa 0xa6c301828d0206 0x400b82950c22 0x1e140a488668017) (w 0x2c611e87790446 0x2c430180bf0c41 0x2c613687e9015e 0x2fe087807f03c9))) (q (q (w 0x188c2eb810b0bc9 0x1fa413884210be6 0xac0ac40cd894e 0x46c33988950e4e) (w 0x188c3108163071a 0x334010846f0be6 0x1fc39b40218162 0x3f608d86b4819b)) (q (w 0xacc30185550bad 0x3f43104103845a 0x58c32a40fd8206 0x17cc0ca86228207) (w 0x4010861101fa 0x1792010c00b002e 0x106c2f985d7017e 0x212a05fc4a70842)))))) (q (q (q (q (q (w 0x14ec1f083d90d1e 0x46c16e86730c4a 0x2c405f8621071a 0x1adc3bb86248163) (w 0x188205fc4a706a6 0x2c430880bf114e 0x2c00b80010042 0x1d4403f87688017)) (q (w 0x863288480802f 0x178a01bc0370971 0x69438040b1800a 0xdec31740bf8406) (w 0x6040a340fd8bbe 0x57c0cc410b82a6 0xfc40f3843e824f 0x54e1f6830c828f))) (q (q (w 0xf0a0acc2c50461 0x7dc2ff41918afe 0xcc1e8419583ea 0x3600687f4836b) (w 0xde1058079006d 0x11e422683670aae 0x1d020dbc46108e6 0x2040db41e382d2)) (q (w 0x118c323866b0416 0x1fd4389853d089a 0x156c01b41b7880e 0x155c2318832806f) (w 0x5a4172887083cb 0x1b2c338866e83cf 0x7ae1b5800c83d3 0xa3c3a9866d0d25)))) (q (q (q (w 0x80e03f865283db 0x219a111c4150799 0xcc34f4027804e 0xdc0b38828845b) (w 0x59e11c8230806f 0x1542115c22b0935 0x52411840ef81de 0x8d620687188293)) (q (w 0x11fa11bc4611065 0x11943eb42738b46 0xd441c68770852b 0x93c0eb848c8537) (w 0x47c447429d854e 0x7dc33b411f838e 0x944075848e838f 0x1443d40eb8552))) (q (q (w 0x14e426586dc853f 0x56c39442a783fa 0xb062a685628567 0x175216cc1111151) (w 0xcfc35b42dd84d6 0xb9e03f887485cb 0x228218bc15b0331 0x72e0e5811d089e)) (q (w 0x62c17e85470a05 0x70c18d83c2863b 0x654104431b881e 0xffc0b181ca866b) (w 0x3021a6c60b0677 0x31c2cf4015802a 0x11ac1288701018a 0xd661b581be8183))))) (q (q (q (q (w 0x4da1b4c0790a69 0x33209bc5790cd6 0x57c11a40cd8222 0x15a11ac66b0af2) (w 0x11ca0ecc0e703b2 0x72205cc4750172 0xdbe00381c9808e 0x9421b8c78b08f9)) (q (w 0xf8c22c437b818a 0x16944338214870b 0x101c22442158cc6 0xe5e08d87448723) (w 0x9e2fe80270e9d 0x94a01bc037046d 0xabc11f423783ee 0x12a4240423f84ca))) (q (q (w 0x46c3c743a584ce 0xf4613e8876879b 0x19dc0b484030ed9 0xf96382855687c7) (w 0x72a1f1c57907c5 0xf920e5c169081a 0x19ac41b881b06da 0xfc629e83e58c8e)) (q (w 0x10220b5c08102d5 0xc9419e417582ea 0xcf61ec8624864b 0x65a1ecc3df0c49) (w 0xf84312419787a6 0xf8621c862487bf 0x18921fec43d0c49 0x63c31243d787ae)))) (q (q (q (w 0x10262b68624831f 0x1892207c77f0c49 0x1f3c31243fb87f6 0x108641686248823) (w 0x1892213c8070c49 0x2244312442d8882 0x10e63b18624886b 0x189221ec8510c49)) (q (w 0xf4c08943dd87ba 0x5361e9814c8227 0x1892045c3d30115 0xb9431242cf859e) (w 0x47e1e9811e85cb 0xe120a3c3d3028d 0x117c01b438587a6 0xf4e03f87ea806f))) (q (q (w 0xe8a21fc4530859 0x1742074c38f01d2 0x122058c5ff0162 0xf7c1e740498602) (w 0xc2e0dd830a871f 0x15c216cc38d05b1 0x13a2220c1af000a 0x3de17981df01ee)) (q (w 0x8205fc0bf0181 0x1024445402187a2 0x1aaa0efc3df07ba 0x92439944098d06) (w 0x83e262820e889b 0x19e200ac0a90029 0xb0419b44539086 0x12f2160c30f05fa))))))) (q (q (q (q (q (q (w 0xcde3dd819d0056 0x10560d9841503a1 0x103a107c749041d 0x90c061445987ea) (w 0xc4604a831088cf 0xa9a172c2e5071d 0xa9416742a7854a 0xf3603f83cc859f)) (q (w 0x1854234c00b0c51 0x10b41f683ca88f7 0x1e8c310442d867a 0x12363738610890f) (w 0x1882247c4ab0c41 0x129c31044918946 0x4d609a86208937 0x18821a9c3530c41))) (q (q (w 0x127c31044a3895a 0xd5e1ab8620893f 0x18821bac3750c41 0x4cc310437d86fa) (w 0x4be09786208267 0x18821bbc3770c41 0xdcc310437986f2 0xe4e1c9862086e7)) (q (w 0x188219cc3390c41 0x4a431041398272 0x49609286208253 0x188209dc13b0c41) (w 0xeac31043b18762 0xebe1d786208757 0x5021cac3990729 0xe6425741418732)))) (q (q (q (w 0x3ae23580ea8733 0x10fa14ec46b0539 0xdd4240443f894a 0x12ae1ab845a894f) (w 0x12b61d780670755 0x1802257c2790f61 0x12ee1f7845b0496 0x115a174c2e90761)) (q (w 0xdd41b844c586a6 0xd5c348437190be 0x2418a804289d3 0x10e28682fc8013) (w 0x13ce17e854d0aad 0x1a5200ac04d0029 0x4ec02844f7811e 0x1b6417845038252))) (q (q (w 0x4a6094813b0d92 0x7f4147852d05ad 0xb341c984968277 0x14361498520859b) (w 0x31e06380c90c9d 0x10dc17e85470b19 0x40608083948a43 0xd72296c2350a79)) (q (w 0x30406383650912 0x3c075881709aa 0x1f7c22780550f4a 0xed40ab831b0786) (w 0x57c3e587dd110e 0x1a3c299845f0806 0x306158825680ab 0x142036c06d10fd))))) (q (q (q (q (w 0xb0422442b18266 0xb0627086570786 0x84223ec37508f9 0x1ae2008c0130022) (w 0xac0ce401386a6 0xa0444e836e833b 0x1784124808686df 0x21e08d81150b96)) (q (w 0x1c12481730435 0x5b42ce40f981f2 0xdba07cc24901f2 0x172c08785e106ee) (w 0x21e082808701f2 0x1b1a07cc1650335 0x183a0b0c1610102 0x98416e41658ba6))) (q (q (w 0x123c240416582ca 0x18c0f9419b86ea 0x1074024872b03a6 0x11c0118415061a) (w 0x1e4a024c26f0606 0x1cc20e9c10f00fe 0x12441f741f383ee 0x1f6c1de42dd86ae)) (q (w 0xdbe1d983ff08ca 0x31606480c50d59 0x2a404780850465 0x1ea42ef40858476) (w 0xb661a882d88477 0xeba05fc1fd017d 0x1056097835706ee 0x16b4273857b00a9)))) (q (q (q (w 0x15640885a70b66 0x1f92244c4a30e69 0xf1c25744d586a6 0xf7c1e543c784f2) (w 0x14d60c3874a8797 0x55c258844f02d5 0x8342bc83bf0786 0x7941b3811682d7)) (q (w 0x191c33581e11036 0x45e08d87f50a7a 0x7e40fd8011027d 0x4610483c11046) (w 0x4209fc3ff02d5 0x3dc17840118af2 0x5ae24f885e81ef 0x18f40c482970c7d))) (q (q (w 0x110a0c4c5810a52 0xddc1d841e18736 0x7e623582a683cb 0x1ffa0fdc1250561) (w 0xd4c22d42a78716 0xe2e13e85e48563 0x8c21dfc71b08f1 0x62429d42318eb2)) (q (w 0x226c2f24189913e 0x110e29687f48783 0x14f4294866b00e1 0x3e439f40718a76) (w 0x179207cc221033a 0x8a421a419d84c6 0xb1405242218872 0x8a614682d6814b)))))) (q (q (q (q (q (w 0xab43d9865d03fd 0x98e1f6833c83ff 0x6061dc8181109d 0xab60fe82a50e01) (w 0x3f21dbc367076d 0x85207ec30d06f2 0x182a10ac24704ea 0x18521dcc5c9072e)) (q (w 0x9a40134215842a 0xd0e1a187c8804f 0x19fa21ac2490b39 0x10d42e044398cc6) (w 0x171a296c3ff075a 0x1722296c52d086a 0xefa296c52d086a 0xefe147813b08b2))) (q (q (w 0x17241df83430b85 0x18441af852d0d9a 0x10e43318215004e 0x189c1af86de8687) (w 0x103c3358872877f 0xa3c32c80710a7a 0x18441df834280e3 0x9e10a8663004e)) (q (w 0xd1a10ac13b0c21 0x91c2c2845b04f2 0x1a021a3c4a90687 0x1f9a1dfc2e700fe) (w 0x118405c846300da 0x9e01385e480db 0x1f5205cc16f0bc9 0x2c30c416f880e)))) (q (q (q (w 0x128c26244398c6e 0x5960b2821888b3 0x2418a835b0aa5 0x35c1d183a900a6) (w 0x13242b980b501b2 0x1792004c11109e2 0xadc178405382ea 0x3663e685e481af)) (q (w 0x11220bac50d0521 0xa0c2f242918806 0x8613e80208507 0x13da13ec8410bc9) (w 0x6d42f24245848a 0xade1c980ac836b 0x93c23b81bd0331 0x14bc272866b098e))) (q (q (w 0x7f40c387210a56 0x6401841bd88ca 0xec41a480bb00c6 0x18e1ab83770112) (w 0x179205dc0f101dd 0xabc0a640ef835a 0x1b5c13080f681e3 0x17920d6c2af10ca)) (q (w 0xa042f2427584ea 0x9be13785e48503 0x179213dc27b0bc9 0x5cc2f2417782ee) (w 0x5b60b685e482e7 0x1792134c2690bc9 0x6ec145427184e2 0x95612a85e48517))))) (q (q (q (q (w 0x1792157c41f0bc9 0x7442f242f1883a 0x6e60dc85e483a3 0x17920bdc1bb02f5) (w 0x6bc2f24287850e 0x11e02385e4835f 0x179218ac1bb0845 0x6ec212435b882e)) (q (w 0x6c60d885e48747 0x17920d9c1b30bc9 0x120c2f24045808a 0x105e3a785e48753) (w 0x179220ec7670bc9 0x6ec1c4441f8eca 0xe2636485e48377 0x17920e2c1c50bc9))) (q (q (w 0x7c42f244238d76 0x109640485e483e3 0x1792224c89d0bc9 0x142f240338066) (w 0x106e20d85e4800b 0x1792111c2230bc9 0x12dc2f244638d9e 0x120e37885e488ef)) (q (w 0x179214fc29f0bc9 0x1a2c2f241c98392 0xf461e885e4896f 0x1792116c22d0bc9) (w 0x11042f242b98572 0xc4618885e48883 0x1792024c0490bc9 0x7342f244c58fda)))) (q (q (q (w 0x21e04385e4839b 0x1792264c8690bc9 0x4a42f244e58dde 0x13de33185e48253) (w 0x1792052c0a50bc9 0x214c10e40218042 0xddc04984490692 0x214a286c3530502)) (q (w 0xdbc208452d82da 0xbe400383030872 0x187c0fc860086df 0x172c3a2860c83f3) (w 0x7e4297c00b010e 0x10e42d081f98b66 0x1154232836f04fa 0x105c10d87c90c22))) (q (q (w 0xd4c25183490a5a 0x11940fc847284fb 0x15c20fcc16d0946 0x17820d7c269035e) (w 0x1dcc42485cb0d1a 0x10f40be85810a8a 0x8f43c285a70b66 0x11941ff81f908e6)) (q (w 0x6d421c81af0c22 0x128c433834502da 0x7e430841b58a1a 0x6be0b681af0f92) (w 0x187c3008059059d 0x11e42d385290a5e 0x1f24308845508ca 0x1c0b983110436)))))))) (q (q (q (q (q (q (q (w 0x14c21c83ff035e 0xd7c1b98341061a 0x143425181b504fa 0x16627b87c880a7) (w 0x103c11182f10619 0x10e434181af87be 0x1a8429e866b0b42 0x18ec30684650276)) (q (w 0x128c24d800b010e 0xb3c2d3408780b2 0x18040d784390b42 0x187430f845f00b2) (w 0x115424d84a3010e 0x187c02c86010ef6 0x13dc10d84a3010e 0x21e251861480b3))) (q (q (w 0x2c31d808f00a5 0x16624d8059010e 0x18ec134844d00a5 0x164308800b0936) (w 0x1a029c4a30c2a 0x184402cc3110882 0x11a41238614810f 0x7c2029c0530562)) (q (w 0x124412382750252 0x1244158412980a6 0x5cc00341b580a6 0x7e6231821d03e3) (w 0x180a111c1290c29 0xb3e11e827d8276 0x1a32178c223036a 0x174430385a10cda)))) (q (q (q (w 0x16842e3436f8b86 0x14f4294866b0e72 0x7f414782d70a76 0xbc419581fd86de) (w 0x14341a9823d08ca 0x6d412482230922 0x1842043c08700a6 0x8f430580590aaa)) (q (w 0x21c2e4850d0bbe 0x129c11181b50492 0xdba043c0530922 0xb3c30a413b8276) (w 0x4a404382690c22 0x6d602984910562 0x8ec2ed83ff0e39 0x7f2111c2810ba2))) (q (q (w 0x15542e441fd88ca 0xcac11181fd0c16 0xd4c11e8615036a 0xa0430884e90562) (w 0x4a404382690506 0xee2029c0530922 0xd6c3284087893a 0xee414184c48253)) (q (w 0x86a043c053010e 0x21c047824909ee 0x132409486ea810f 0x162094c283093a) (w 0x6d6308805984d2 0xf7c1114087810e 0xc44208821d0c22 0x5ce003886702e6))))) (q (q (q (q (w 0x18420fec2690881 0x170408d81fd0e8a 0x5b422485d1086a 0xdba0b9c05302e6) (w 0x7f61cb846501aa 0x6bc0fe81ed0b85 0x14c0b6843503db 0x7b20b6c173010e)) (q (w 0x21c029817303e2 0x7c421a408782da 0x21e0da816d010e 0x1f2404a843d000d) (w 0x21c27b823d086a 0x1844232813a810f 0x7e204ac6110772 0x5b6140813b8126))) (q (q (w 0xdac34180710c05 0x14c31385d7012a 0x16409480870c22 0xdac3da83da80e3) (w 0xfe423c409580a6 0x14f42a1866b0012 0x46c42387f507b6 0x26a004c09500a6)) (q (w 0x2cc08c807d0862 0x14fc2c084ef0e06 0x177c31a87f50a76 0x171402980090236) (w 0x5f402c86110252 0x219c0a1822d00ea 0x8f427b87c90f0a 0xeb2004c08700e2)))) (q (q (q (w 0x17242e085c707fe 0x1f24116800906a2 0x4a4038805309ee 0x14b41a4400982da) (w 0x240478355086a 0x18a40298129004e 0x9d410b40098016 0x2627b80090c2a)) (q (w 0x1854013c4a90c4d 0x1660d883f280a7 0x14cc22883eb046d 0x2dc1d8407183ee) (w 0x25603f8788810f 0x1b205bc0090be5 0x1074186406d860a 0x4a60b1813e8233))) (q (q (w 0xbb40a4802f02f5 0x196c3e483fb05c6 0xb4c25d824b0012 0xcec2f9402f843e) (w 0x5261dd802f027f 0x5b61ef83dd05c9 0x4629e86470021 0x10b20b9c64707c5)) (q (w 0x124425541b1867e 0x10841ef81b0836b 0x7b624f847c8363 0x66a0f8c48f08f9) (w 0x40c30841fd8716 0x175c12387d08437 0x6aa111c5d70126 0x136403b83630f8e)))))) (q (q (q (q (q (w 0x152425884f309fa 0xbf40ed814507d2 0x49c3fb81c10072 0x100c3d6831b0786) (w 0x15e428a84f502be 0x138429f85070a7a 0xac203bc22f0a82 0x4d42eb422d848e)) (q (w 0x4ee09d85d6826b 0xfa049c0930bad 0x44117403f82b6 0x8de00280068023) (w 0x175a11dc287096d 0x11c011423d86ee 0x9d637385d684d3 0xc5a141c0050bad))) (q (q (w 0x9ec2eb4287830e 0xb8e04485d6859f 0xb961af836b0692 0x15cc07482a70f89) (w 0x16c41ce868f09c2 0xb9423885a70b5e 0xffc217845f05f2 0x122c0f0847081d3)) (q (w 0x15ec34785ad0b2a 0xecc07483bd0aee 0x3a6217845f07fe 0x374071829f0ae9) (w 0x224096883b04f6 0x3761af836b0bae 0x1a3c09581b10c45 0x11d4095c6290b4e)))) (q (q (q (w 0x18a422f840701ba 0x4ac23840dd8496 0x4ae125862908be 0x2b406d823f0ae9) (w 0xc4026806100b6 0x4b441d80c30032 0x175a00cc24b0112 0xd7c172801906d6)) (q (w 0x6406e812a8033 0x10d2018c46f0732 0x2f401780ad115e 0x113404782ed0186) (w 0x1d4107402f8496 0x149c33a8602809b 0x641ff84710b66 0x3a401785f308be))) (q (q (w 0x11bc1cc83bb0c52 0x58c026814880b7 0x3a401785f300b6 0xe6400c862907fe) (w 0x6601883bb08de 0x92c017c00b0c29 0x122400c86290cce 0x185200cc35508f6)) (q (w 0x18a400580530e6a 0x4bc2eb40198032 0x13618485128063 0x16e028818d0461) (w 0x312030c4c30cf1 0x2b612782510346 0x9440d480c90099 0x2ac213404d849e))))) (q (q (q (q (w 0x3161a981e4817b 0xfca064c2cb0fc1 0x56c0b740dd8326 0xc6418783a081d3) (w 0x38e07185d68257 0x52611a853d05ad 0x12e40d382050f31 0x19f20b7c4bd0d5a)) (q (w 0x3642eb418d80fe 0x6c640580188327 0x78618783130785 0x8ba0f2c0ef0dc1) (w 0x142c21b420f87e2 0x9ac2eb422f8a92 0x8fe13785d68463 0x8e40b380f70465))) (q (q (w 0x1260bb804881ef 0x7320b3c49f0c51 0x1274314417786fe 0xd6c1e0800b039b) (w 0x5de1388177061a 0x18442eb81d30b89 0xb0206cc17701b2 0x1ef426387f50f5a)) (q (w 0x8ce05780d882ef 0xe4c0be828d104d 0xddc1d7819905ae 0x41408d84c70a7e) (w 0x147c291864b0bae 0x93403a8211112a 0x81c005862908b6 0x111a128c2d3015e)))) (q (q (q (w 0x41406283310f36 0x1a3416f828d0bae 0x138429f87f505ae 0xf5a062c5230c96) (w 0x2ac44786b1023e 0x1a3429e8095059a 0xb1405284970bae 0x314337861110d6)) (q (w 0x116c126825102b6 0x2bc10382d308ae 0x31600580750c52 0x2542eb8091046d) (w 0x1e3c3c9853d0c22 0x124411bc11b0fea 0x2c3148075018a 0x31411b8352818b))) (q (q (w 0x9413440c580ea 0x141a780b5000e 0x13bc1af85d70692 0x14fc0a8888d012a) (w 0x3143fa851f0a7a 0x2d6308811b0f1e 0xb3443580d10619 0x9341bb8373058a)) (q (w 0xd4c24882b10692 0x2d4068c62905a6 0x31400580af040e 0x81c06840b58c22) (w 0x1844062800b015e 0x954197811881a3 0x19cc2d482da8233 0xfd40e28257051a))))))) (q (q (q (q (q (q (w 0x19c01181510232 0x3d4369814100be 0x1c02381c901c2 0x1408d80af05a6) (w 0x1fc2eb826f03ca 0x6dc00586290c22 0x8e05a80d1018a 0x17e29e866b0df1)) (q (w 0x7440a887f5074e 0x6cc0038047102a 0xd7c08d826f000a 0x182033c381061a) (w 0xd7c03387f500be 0x175c068811b0046 0x8e30880b500fe 0xddc02fc3530691))) (q (q (w 0x19e08b80c50bae 0x1fc0f4835f00bd 0x19c08b8023018a 0x17e149837a8047) (w 0xe440be85970331 0x1cb405287e302b6 0xec4198805d01b6 0xd1422b83c903f6)) (q (w 0x32402884ad000e 0xc0c1a08353059a 0x124441082b1049a 0x18a41698207015e) (w 0x1842033c0230016 0x175c358811f03a6 0xd0425680ab00ce 0x208406482cd00a2)))) (q (q (q (w 0x9341a980230656 0x18a431384910562 0xb4c05782070016 0x115c3f9822080cf) (w 0x81c158824d06a6 0x18a424882d3015e 0x2f400340ab8016 0xa240dc40b5858a)) (q (w 0x1fc02780650f1e 0xca400e85d7027a 0xec407d80b5020a 0xc0419383210756) (w 0x8c05587f3061a 0x81c158824d00ce 0x12441a9845705a6 0x2bc00586290c4e))) (q (q (w 0x7ec16580bc803b 0xeac07d801d000e 0xc9c18083210762 0x19c055830d0fe6) (w 0x12441588457049a 0x2bc10382d306a6 0x189c011800b0c52 0x175a00ec627022e)) (q (w 0x8e00e8233079a 0x127437286550c21 0x191c0ad80230706 0x7411982df0a7a) (w 0x8e08d800b0c52 0x1c7c0ab81d50639 0x6641cf831b05a2 0x131c28c86570f5a))))) (q (q (q (q (w 0x7b41fa823302b6 0x127c158824d043e 0x2c3148023003a 0x13e16980af040e) (w 0x634081848d0bad 0x127c119804f0a46 0x7400586290046 0x5ac3c5404f8c46)) (q (w 0x7401181ed009e 0xdc200ec00b0c52 0x742e24023893a 0x1961598602809f) (w 0xd5424e832b0cd2 0x740008629009e 0xa3c0c3866080cf 0x5b430881150c06))) (q (q (w 0x36420d85d70cd2 0x127401180670476 0x8e00e80010c52 0x1bc12980710351) (w 0x136c27d81550a1e 0x5d43d3820b0412 0x1a033c0e51006 0x119407440498092)) (q (w 0x18a038c1f700df 0x175c0978415056e 0x180c0c484b280c7 0x10a42228447080a) (w 0xb7c14680e7092a 0x14f42c982d7109a 0x4314849107ca 0x124416e8063003a)))) (q (q (q (w 0x189c00e80010c52 0x13c1ab832b0046 0x7400086290922 0x14fc2d6806c80c7) (w 0x16ac030864b052e 0x16a030c1f50eb6 0x5406180d300d6 0x10ec0cb81210486)) (q (w 0x2e40d7847700b2 0xb9404680071042 0x11cc36583f506be 0xd54044861108ca) (w 0x7dc0338062802b 0x1514293853308ca 0x18a400a85a70b66 0x18c027801d0002))) (q (q (w 0x5601186270c22 0x1bc02cc0230c4d 0x5600a861103ee 0x16e011875b0c15) (w 0x19ac02d840708a5 0x184301405b8c8e 0x184143860a80c3 0x77c011805b0a0a)) (q (w 0x74000862900c6 0x16c002804880b7 0x5402782d30112 0x1261aa80a4800b) (w 0x16e22284070c4d 0x149c1ea844f0cf1 0x16c2c8859b0b02 0xfbc210822b0852)))))) (q (q (q (q (q (w 0x2a40ac817d058a 0x1402482430dc6 0x18a4011804f002a 0x13c1aa801d0002) (w 0x161ac86268003 0x175c031820f00b1 0xd4c17440018002 0x17419240158562)) (q (w 0x12613082168047 0x6b200cc1b50031 0x7dc14a404f8472 0x1761b3812a80b3) (w 0x18a2030c4a50c51 0xb1431440638942 0x1ae15d862880cf 0x18a2036c2b50c51))) (q (q (w 0xaf4314406f87fa 0x23615f86288113 0x18a2052c2c90c51 0xf8431440a9858e) (w 0x2d624886288157 0x18a205ec3930c51 0x125431440c38932 0x32624b8628818b)) (q (w 0x175a068c4930c51 0x9dc2eb40cf819e 0x36e13f85d681b3 0x175a070c2850bad) (w 0xe0c2eb40e584ca 0x3ee09685d681eb 0x175a081c1310bad 0x11c2eb40918122)))) (q (q (q (w 0x11602285d6808f 0x175a08bc1230bad 0x4cc2eb411986fa 0x48609285d6823f) (w 0x175a091c2810bad 0x35414540df81be 0x30e21480c281ab 0x1202092c4290189)) (q (w 0x159c14d412b81ea 0xd640498164825b 0x8f41a4412f8eaa 0x1c2c12f413185c6) (w 0x22e04580068267 0x4f60b186fd0e3d 0x4aa0a0c04501bd 0xa8419b412b81b6))) (q (q (w 0x3220acc5290402 0x224028416580d6 0x15ec4114089811a 0x16cc2d6852702d7) (w 0x5ae325816a82db 0xa9405f82fb0159 0x24c09181f8817f 0x42608480e28247)) (q (w 0xf620bac0ef04ad 0x96206ec0ab01ba 0x1a067c23f019e 0x2a40ba4047808e) (w 0x29605280ce82eb 0x139c0e081a10265 0x2341ca41338b66 0x37a068c0d1018a))))) (q (q (q (q (w 0xe2406b40df8e5a 0x35e15c81170206 0x30a07bc06b01ed 0x1bc06240c3870e) (w 0x7c298417d80a2 0x1b4064418982f6 0x6a604482f4832f 0x140a0d6c06d0189)) (q (w 0x21c1a441af80de 0xe22043c3290646 0x6ce06482f5017a 0x33c1c441b580da) (w 0x33e11f813505ea 0x11e0718441008d 0x34e11e80d30281 0xe220a0c091000d))) (q (q (w 0x92c17b82f3011a 0x23603082cf01f6 0x35e167824101ad 0x3ee0aa881b0c9d) (w 0x95a0aac067083d 0x19a20dbc06d01ca 0x6bc0da41b9816a 0x6be318819d035a)) (q (w 0x892092c28d0249 0x7160cf81990306 0x620e4c33b0c45 0x76c02b40198492) (w 0x49c0cf844501ce 0x14f4282859305be 0x57c20682350292 0x39e00c85f280af)))) (q (q (q (w 0x10ac32741c98392 0xb5c0ec82de83a3 0x131c29f819f0332 0x182a0ccc5230c96) (w 0x38c08c80fd02aa 0x5d40528051008a 0x19d432a80750c22 0x1842022c1630422)) (q (w 0x58c32a8045047e 0xc405781630332 0x188c00485f30c2a 0x38424040458392) (w 0x1d40128466814b 0x78c108819f0c16 0x960af852709f2 0x57c01284030321))) (q (q (w 0x18440fb813c804b 0x59c23e827507ea 0xd5c09882f9004a 0x39c31180450062) (w 0xcec2e440258392 0x188c09185f3003a 0x742f940318c2a 0x4642e280a5008b)) (q (w 0x48c2f940af82ce 0x1854057803081cf 0x48c2fd4031804a 0x15e02b862281fb) (w 0x14f4308822904ad 0x1c28a84650296 0xd400d81c30d82 0x10340af80e3043a)))))))))) (q (q (q (q (q (w 0x15140bb401b8c46 0x57c32485b30b5e 0x97412b4035881a 0x14429e80a90a2a) (w 0x414090811f05be 0xd430882310036 0x8f4311840d02be 0x17cc01880570126)) (q (w 0x189c31186150676 0x6e0128615015e 0x137a012c07b00e5 0x13042b2858f086e) (w 0x138429f83f7109a 0x192c14b82990cae 0x1ca433a88930a46 0x494222403182c6))) (q (q (w 0x5ac29f859505ae 0x182c05a847d07ea 0x17cc01881b902c6 0x185431181c90036) (w 0x1142e240198032 0xa416085408063 0x57c03482df0056 0x188c01880090806)) (q (w 0x185400c85c5021e 0x18c40da40198036 0xe2406981a88037 0xd4c00d83af017a) (w 0x4d4167823d0c62 0x5f2018c0190037 0x37418683390112 0xec426a840d0586)))) (q (q (q (w 0x8f41a983af017a 0x189c01ac631026a 0xc4185862303ea 0x9740db40458032) (w 0xd40b581950a2e 0xc2c022860b081a 0x5a400c863109aa 0xc62f986230062)) (q (w 0xc401ac6310459 0xac41240318032 0x146c150809d09b6 0x3fc0d783650c22) (w 0xffc42d875d07ee 0x14a4291865702c6 0x1712022c6750a3a 0x1a600c80578362))) (q (q (w 0x17cc03480450c45 0x13543018019006a 0x188c0e580190c62 0xc400c80350be6) (w 0x2ac06240318c4e 0xfc0d380ac808b 0x47429b8517049e 0x1a6201815f02d6)) (q (w 0x6431882e1094d 0xe2c0d940738062 0x22601880190c62 0x21c04ec3ed0629) (w 0x3141ab81f106ea 0xc409c80890c62 0x129a043c01900e6 0xc400c86310716))))) (q (q (w 0xde40a982728113 0x7ca054c2d30902 0xce400a40ab80fe 0x1bc186805106f2) (w 0x31405e80ab008a 0x188c06d86110c62 0xc413c85f304ce 0x171406280a90032)) (w 0x643188073010e 0xac0890062 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15368462389),(1,32038231518424479794610180),(2,1711506403375816733),(4,1482796),(5,1040449),(6,4612122918173140164633),(8,3726679187790869331997),(9,140749770760288),(10,1026943323003142240),(11,38388006895661207014055961),(12,125357211500640),(13,869264003757867036),(14,4362510361),(16,140754468479020),(17,1712269),(18,124823546455278201533022227),(19,17248559228),(23,1572991),(25,15906676780),(26,106115019817056),(27,940927521831035333375305293849),(28,11068532857726914764817),(31,1351122222965956637),(33,216059135696900),(35,66497856896837420581224476),(36,106115422920868),(37,222654191878160),(38,427414925729758033690635877764886476111901),(39,1153027620029784245),(41,17247993920),(42,572025878931267629),(43,1581080),(44,68726255214645),(45,202327051845677),(46,37783433305411993647816773),(47,94905178138068790072827933),(48,17248559230),(49,141304224292990),(50,100062470774829),(51,105015911309438),(52,250082628462805361250619596816),(53,106115691372670),(54,106115691405438),(56,68723436593197),(57,1026925730817097824),(59,3726679187790332403737),(62,10330573015638689914885),(66,100617461948569),(69,71335294169250961680269415),(70,869278849178107932),(72,10000310300),(73,12147925020),(74,15385147560757058314265),(77,1697253590914048327684),(78,1076490618371932205),(79,1540282755513049113),(82,1153060607593193500),(83,4612235513113438879797),(88,6715348961458999623708),(90,17248010336),(91,426028),(92,125905155678252),(93,1396168114978594847),(95,3501389879884580791183245384953058223531991056),(96,869298094726267024),(97,1153025966668111967),(98,140753461821566),(99,32039338390617948640468996),(100,140752388079742),(102,29319697991322303774007304),(103,77378373754335459048521756),(104,1153052359443595361),(106,9298023808194400591901),(107,1153027619760209948),(108,106115557138460),(109,139101174472732),(111,67405731857687003958181916),(112,139100905971740),(114,106115557187612),(115,3490021404),(116,563017027187785773),(117,14094726672420039966751),(119,102816082649132),(120,7121289991998519304295),(121,126940679326662691903455254),(122,16980353052),(123,9445602263833748349054),(124,732891030958427868684901097495),(125,940872212109508202063984738308),(126,1134975279308308508),(127,1603336998922854436),(128,14966546529),(129,106113677795356),(132,68916889258307179504631836),(133,1860043274912636963),(137,7010609527556194615399),(139,106113677910044),(142,554002134572900388),(147,162734499274790),(148,126041880452179980406136857),(149,140754468479004),(150,1860056471602389017),(151,114854742080429155252961325),(153,943367740811685376044076138525),(154,106113677393948),(155,15385147566807594008612),(157,103366240075804),(158,486444289657053234),(159,12080619621),(160,10872856604),(163,16040419431),(164,563005483121098797),(166,7010609527556261994599),(167,106115422937254),(171,195720318328867),(172,1022627935137339113044399341593),(174,162730741014533),(176,1387138925356851205),(178,1153043563351040126),(181,1896074823529308196),(182,1715930838434488356),(183,3501383068919721812992287935694815067994456068),(185,229254952820781),(189,1026911435622481965),(192,196821105041443),(196,626466575771392427262114807853),(198,1387137825308385305),(199,100616522457190),(201,16978903068),(202,102266795630643),(203,1153043563351072894),(205,139101174464608),(206,106115557187628),(214,1153052359444095102),(216,1581209),(221,131403116462125),(222,37782732306601600415621165),(223,208915598639149),(226,89463314804299535508275213),(227,1387164214527172653),(229,68726255165485),(230,17249050750),(231,572016533216993316),(232,33551491928950893952778244),(240,1603336998117548068),(243,463926290916220973),(244,563000534916046868),(245,4612122903328390881305),(247,572013784303312941),(254,139101173710892),(255,767561210076245998276498817028),(256,1396146123604959251),(257,1387138925356883993),(262,1387164214124290067),(266,102261494128695),(269,169337273753653),(273,12953493532),(274,2804112281281264459785),(275,1031430430090764451),(278,140750441848928),(279,11990951162494266949678),(280,103916399665180),(282,229256563826733),(286,14831845404),(290,125907034874009),(305,130307900375142),(314,140754468429852),(318,100062470873147),(321,102815276302364),(328,202316918161453),(334,14094726672420039966767),(336,170428262178863),(341,572024226576744495),(342,1414200105942573098),(343,139104127393836),(344,17181376608),(345,56628540252205),(359,106115556016156),(362,69825901404205),(364,572025878662586393),(371,10330613560681330614297),(375,238051045859381),(387,459406197741830160),(388,222658218901580),(395,162731278049318),(397,13135432915899916853284),(399,130567973429475023482552332),(406,140754468577468),(410,1387210952025743396),(413,8389435445),(414,15973810278),(417,140754468479157),(419,16980123829),(421,1860039978525589574),(422,1135007168433930293),(425,1777760),(428,1711436584387452957),(430,15237560095721850101786),(436,169328347652115),(438,208915598516253),(442,16980353120),(450,140752790683751),(455,125907236061286),(456,202318528774189),(465,1135037413930401837),(466,139102986444987),(468,1139540462862344236),(470,563009333559304221),(471,9445732885817342558304),(472,9445723876418527690848),(474,195720251220013),(475,1711436586065600589),(479,3578916077418632683545),(483,77380587557302184426528949),(485,129757741613158),(488,1153060608599924780),(489,84628386437720248095547414),(494,127555563987046),(495,15638241382),(498,229256563433501),(499,1711436584656273453),(507,195720251220004),(516,127558718529717),(517,1711436584656314445),(519,129757741351014),(520,127555563962470),(529,1031430429889437740),(530,869295345544495148),(542,828762947690102886),(543,1157553761658871910),(544,103366643703852),(545,4612140935320428716057),(550,12617949337),(556,15570837600),(560,208915598762029),(577,139102986403884),(579,12953509984),(580,12953264224),(593,17248559200),(595,140754468438112),(599,1139516820879220900),(600,342311507113164804),(602,216056316706820),(604,218255339962372),(607,1842001386934575125),(611,3481897),(613,3547447),(614,227055460089878),(617,3252489),(619,147889414774788),(620,213858098855952),(622,3481959),(624,3481969),(625,208922041360492),(626,16980484140),(627,3547437),(631,3449113),(632,3514649),(635,12148056108),(636,3547433),(640,30829600855720030204313616),(643,3449129),(644,238718270591762452),(647,3219755),(650,3416365),(653,216061149134924),(656,311994441502579287808666877956),(659,3547445),(660,3383607),(665,3383611),(666,1396172513025105942),(686,224307486343244),(688,9334921798841802350744),(691,3383639),(700,3416421),(701,3449189),(708,93694038664124369998053380),(760,1396185707433091110),(792,141300197212256),(803,3416373),(804,208915598770235),(805,3449141),(811,3481957),(813,846777347407552660),(815,35736544083976),(821,3416445),(823,169328750534676),(829,106390084249006641569308697),(830,169328347815956),(833,15369412773),(834,824258248618221716),(836,4686022490505775341621),(838,175926222757913),(839,3383679),(845,572024230133948510),(846,68727664918636),(847,129757741351061),(849,37783433305411993916342304),(851,15570739353),(853,127558718529700),(855,4095641108457494028318),(857,125906699329684),(860,140751985369269),(865,1387164214258737172),(866,69827377815597),(870,15369412761),(875,869297544769233046),(877,3137917),(884,1720444884831969342),(893,1396185707433091094),(900,202317388062737),(904,1955562057739050041360),(910,563009331411771447),(914,162734499340296),(925,68726725247056),(926,4612172460518827106359),(927,16624427273292065200537604),(936,1711437685778554909),(937,1711436584387567645),(938,208915598368813),(941,169328482099245),(949,127250806195233414371901460),(957,69825901060151),(960,1720444883153936439),(970,140753059193015),(982,162734499110917),(983,10330573033780363296785),(985,1765480877145907216),(988,162731412267043),(993,572010482949873689),(996,100617461989524),(1001,1603350193599430701),(1004,1720444884832075873),(1010,140751985451191),(1011,96717976715812607380430903),(1016,1139516821349032106),(1018,175928370536473),(1019,202317522313261),(1022,129757943210201),(1035,4685972943763988004880),(1037,25502392427),(1039,563017030543646765),(1040,15705350341),(1048,1603350193599184932),(1050,208915598680141),(1052,208915598680155),(1054,1711436585126076507),(1058,77380587557302186238738580),(1059,563005484933062688),(1065,13221798050),(1068,970660447901533819813868453904),(1072,208915733127213),(1075,12148031637),(1078,1720444885033402462),(1080,1603338098971156525),(1090,1720444884831944751),(1091,563017030408970252),(1109,4686035973816061370404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2465584,get4 s2465584 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2465584 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x322018c32d0139 0x643188073002a 0xc6018847e802b 0x6400a86310561) (w 0x6609f8622802b 0x1f9c29e85790fa5 0x11cc41e840b0896 0x1132022c40d08c2)) (q (w 0x1be20683ad0462 0x1bc308871d0c05 0x543118009081a 0x70a037c0190c2a) (w 0x139c27c8299038a 0xeb42d981490666 0x57c20680450e7a 0x188c03785c30012))) (q (q (w 0x11600c8615002a 0x8c41b5813307cd 0x1a72033c40d00ce 0xf0c00782fd045e) (w 0x7040d381a30636 0x16cc2d684e70af6 0x1194324881f110e 0x2420680670c22)) (q (w 0x196c04280150c46 0x114047868502a2 0x42007c5c50032 0x3c313401182c6) (w 0x110c00e80e6801f 0x3c30a80150c46 0x46c42386228033 0x185400c801506d6)))) (q (q (q (w 0x7407e4019801e 0x135c02040458c3a 0x15e40e183c30636 0x14f401580290a2a) (w 0x46c20187f50cbe 0x188c022804182be 0x64007861d002a 0x7400485fa808b)) (q (w 0x1dc00c800f0c3a 0x188c00c861d008a 0x17ca007c00f002a 0x4600a86230022) (w 0x2400786150326 0x1c940b985048033 0x43419981dd044a 0xb7c14887f70386))) (q (q (w 0x14fc2ca851705ae 0x17cc0af840302d6 0x18543118019002a 0x292008c6150022) (w 0x3c00880f5039a 0x814236805e801f 0x12d428d84d90356 0xb426884cf0a1e)) (q (w 0x75c1f4803b028a 0x70c18d8127088a 0x141c27080390382 0x150429985150af2) (w 0x197c29d853d0a7e 0x100c08a815f05be 0x6400780150c46 0x10430a400f8c2a))))) (q (q (q (q (w 0x54311801900ee 0x4aa007c00f0c2a 0x80c301401180c6 0x3940a640198b8a) (w 0x10a43fb401d80da 0x16540f38611035a 0x17cc03088710af6 0xe12020c00f0c46)) (q (w 0x1840078041048e 0x440074041801e 0x4419d86268023 0xd72008c6230be6) (w 0x3240b7838706c6 0x1a4063828d0546 0xfc01c8537023a 0x5ac28b81c30076))) (q (q (w 0xed43dc851d03ea 0x195c26381270306 0x100c0b4875b0a46 0x3c03687f0808b) (w 0x13fc01284b480bf 0x31c280818b01da 0x131c093804500d2 0x69c0d1851d0a46)) (q (w 0x184410d81f7034a 0x70401d81a100be 0x145c01f80390386 0x10400a840302d6) (w 0x17cc008862302d2 0x12012c00f00c2 0x94201816902da 0x5431185f30022)))) (q (q (q (w 0x9e401880d0800b 0x3c11180048023 0x3c0088014804b 0x3c0308627000a) (w 0x75c01d8520800b 0x7040e183f70786 0xccc273857b0fee 0x1cec2d985ad0b26)) (q (w 0x941b58359046a 0x57c0208015000a 0x82002c6230806 0x14007801180c6) (w 0x17cc311833b0c4e 0x4dc1b38128801f 0x58c2cd85930a4e 0x13dc212401587fe))) (q (q (w 0x14004800e804b 0x3e06d819a800b 0xc600280bf0c45 0x3ca020c64b0ed5) (w 0x28c06581070176 0x12c18487b3005a 0x144c28784d30972 0xed401881ab0a22)) (q (w 0x14a426386570e4a 0x1474291818302fe 0x7d4284811d027a 0xfc29b80050eb6) (w 0x70c01d81c10072 0x100c0af80410a2e 0x1ee4258402d8c46 0x1ec28b84c7007e)))))) (q (q (q (q (q (w 0x5ac09e85230106 0x100c3ad81f5005a 0x1852016c62302be 0x3e002800b001e) (w 0x1842018c1cb0be5 0x5ac1d285bb0f02 0x100c313802d01ea 0x140af800b0c2a)) (q (w 0xd1c31340398c46 0x185401c85f30077 0x147201cc0050016 0xccc40b83070696) (w 0x1c2444282a9038e 0x1f6437486110522 0x15842ca85bb071a 0x1f941a7816b023a))) (q (q (w 0x189c02986030482 0x7bc01c815f0806 0x18540d886230be6 0x62201fc0050016) (w 0x180c0e784af087a 0x188c0af84030c4e 0x6c401f82470072 0xe6002800b0c2a)) (q (w 0xe4313802d001d 0xe4251822d0be6 0x3e002800b0c2a 0x128c1a987e50c05) (w 0x1400586150072 0x8b42f9400f801e 0x21643d68042805b 0x16c2e283330866)))) (q (q (q (w 0x138441883910e12 0x16bc34784f90af6 0x4bc2d385b30b5a 0x72c2f982470362) (w 0x57c00586150806 0x3c22f862308de 0xc43114039800a 0x63c0bd4031801e)) (q (w 0x53c1308219003e 0x180c02a86110092 0xe4311800f05aa 0x140058615048e) (w 0xcec007401f8062 0x7c251802d0c46 0x2e002800b0c2a 0x189a007c0ef0181))) (q (q (w 0x7e005819d0336 0xb630584e50751 0x3fc0f0803d063d 0xc026840105f6) (w 0xab4150809902fe 0x2c15286fb0be2 0x58c1fb800508d6 0xdd401640038c46)) (q (w 0xc308402d8c16 0x14a42998657003e 0x7d428e85230a4e 0x188c005802d0d86) (w 0x37a001c5c500fe 0x24400380230506 0x4d408483b1075e 0x128c001823d059e))))) (q (q (q (q (w 0x2dc005848706a6 0x2dc311833b0016 0x1401781b10016 0x16b4293876a8007) (w 0x188c1ff84710b66 0x120a00fc00508be 0x8e07a800b059e 0x16240ff815701f1)) (q (w 0x16b429585050af6 0x11c409b80790102 0x188c0b183ff003e 0x1422f81f50556) (w 0x21641fb851a805b 0x1474291868f0cae 0xc600180050c46 0xc201cc00b008d))) (q (q (w 0x7fa018c00508be 0x4a429585890142 0xb41b3800503ea 0x188c10681610006) (w 0xb41b083670062 0x58c22f81f50556 0x188c1ff80150e12 0x55a00ac003000a)) (q (w 0x1742d684b10af6 0x29c23880790102 0xc002845f003e 0x7e31183ff02c6) (w 0x45c081800f00a1 0xe3400f835f0072 0x54058814106a2 0xb3c31180590c22)))) (q (q (q (w 0x15c00180050016 0x3c09d85f2801f 0x3e313800b059e 0x188c0058025027d) (w 0xbc0118627001e 0x2c004400f800a 0x1d4417785b2802b 0x188c002800f0006)) (q (w 0xb9c09684ea803f 0x1b0c096851c8047 0xc31185c900fe 0x1401781b1001e) (w 0x862548020805b 0xc60058005005e 0x2c00f80210059 0x1400a85f3005e))) (q (q (w 0xabc1bf83a8803f 0xc34002802f0016 0xd32016c4a907a2 0x542f9801f0062) (w 0x5c31340158c46 0x17cc0b1800f0006 0x140178015004a 0x6c42e286230016)) (q (w 0xbc0168005005e 0x108c001c00b000a 0x2e3598002800b 0x914001400f8126) (w 0x5e118800a802b 0xa00fc3030005 0xbfc00140258792 0xc620c8002805b))))))) (q (q (q (q (q (q (w 0xa01cc1710005 0xf14001403d82f2 0x1061e78002807f 0xa021c4130005) (w 0x20840014045844e 0x1264228002808f 0xa025c6ab0005 0x1a0c001404d8ffa)) (q (w 0x1561c7800280a3 0xa02bc3df0005 0x1b340014059881e 0x17e204800280bb) (w 0xa031c3c70005 0x2e400140678796 0xce019800280d3 0xa000c0010005))) (q (q (w 0xe400340038d3e 0x7c01e8040800f 0x5e0498016807b 0x16401682630745) (w 0x1c02b800900aa 0x17ca003c057007a 0xf630a80018002 0xc601880430619)) (q (w 0x1061b487090e21 0x10e07a80db0909 0x164033806910a5 0x674220841080cf) (w 0x10419a406980ae 0x149c270829d01d6 0x16cc2d785330d1e 0x15c22c86490b4e)))) (q (q (q (w 0x654308803d07ea 0x1c03386270be6 0x106003803d00d2 0x1a602b83dd00b1) (w 0xe8c01683dd00a9 0x104034826300ae 0xf74025402d80ae 0x12e030804188ae)) (q (w 0x1c01e8057005a 0x10fc1f6804c805b 0x9043ca845d067a 0x22ac033404d80ae) (w 0x170c0fa805902a2 0x13401685c90be6 0xca02ac007007a 0x172422f805501d2))) (q (q (w 0x13401685c303ea 0x12c00385f3007a 0x15c003803d009a 0x1342548040800f) (w 0x115a016c00700ae 0xbc01e81cd00be 0x1e02b8007005a 0x15c0d886a70079)) (q (w 0x51c12d4007800e 0x13e40ac402d8202 0x6f42d385b30546 0xce00381870eaa) (w 0x1b5c08982eb02c9 0xf4c33d8097070e 0x7a4276856f0c22 0x1ac03f836b012a))))) (q (q (q (q (w 0x6ec0624041800e 0x12e130806d04ae 0x26a026c0a10a69 0x149c0c64055830a) (w 0x7600e800680af 0x14d202cc2b3000d 0x2843ec85bf0996 0x1c21785f30b8a)) (q (w 0x180c0c9862708be 0x8e01185c480bf 0x17e30185f300be 0xdc313805304e9) (w 0x1334308851d0b4e 0xe3405083510f86 0x180c2f982d30b8a 0x17cc301802300be))) (q (q (w 0x206c25f855c8047 0x184201bc66f1072 0xedc0c0803701e2 0x16f4293866b09ba) (w 0x1f6416785bf0b72 0x117c21785c505b2 0x8c12080210c4e 0x2182010c0070be6)) (q (w 0x1c217886d0db6 0x16fc02b8042806f 0x11ac34d87d907ea 0xdc31385610c22) (w 0x9042f985c5071a 0x1c21780210046 0xf94295804c8043 0x1a24308828d019e)))) (q (q (q (w 0x128c24386030ef6 0x7f431385f308be 0x8e2e28021000e 0x1c2f9848700c9) (w 0x14d2010c0210046 0x6c401040238a52 0x20e441a80fa8043 0x65a01bc20906d2)) (q (w 0xb603681ad005a 0x191c3358161006d 0x7d405085350a56 0x35c04685c50c06) (w 0x1c2f9802100c2 0x84030802c806f 0xdc313402d800e 0x6a01bc0210022))) (q (q (w 0x180a00dc0370042 0x17cc00d803780b2 0x7403886108087 0x6c01080430482) (w 0x4ac313401b8be6 0x6e00d802100c2 0x6200ec19d0059 0x18443a985b30a4e)) (q (w 0x17cc00d8037003a 0x1042f9401d8362 0x743f2834f0036 0x6c42e2802100c2) (w 0x56c1df8602803b 0x17cc31380110b8a 0x6c400e801b0042 0xf4c02a8316805b)))))) (q (q (q (q (q (w 0x13c426380290056 0x149429180cd0216 0x19f40ad86110a3a 0x189c03f80110ac2) (w 0x7400d85f30b8a 0xb43f2834f0482 0x6c4003802100c2 0x284011851c8023)) (q (w 0x1c2e286030032 0x44244801b0be6 0x88c008c011090e 0x4436280088033) (w 0xec008401b800e 0x76030801b8036 0xcc30880450095 0x6c00885c50012))) (q (q (w 0x7600c836b003a 0x44010c3430c4d 0x7403080208047 0x4200ec01b0022) (w 0x180c00d801d006a 0xb642e2401b8362 0x7601380198032 0x743ca80630c4d)) (q (w 0x54008801b0032 0x30c34e40158022 0x171408884070d46 0xd3c11c806b000a) (w 0x13c30884650fca 0x18407b80d906d6 0x8c008801b002a 0x160d8801500c2)))) (q (q (q (w 0x1600284870035 0xba007c0e1001d 0x1430a4011800a 0x24000c001002b) (w 0xe6c04f86ae8013 0x341c8805b06c2 0x14ec2a0856709c2 0x54004800f0fea)) (q (w 0x3c31380070002 0x7ac004400d8002 0x852006c015001a 0x1f2410e860304da) (w 0x1440038001002a 0x3e00686270002 0xe431380310005 0x4006800f10ce))) (q (q (w 0x1842001c5c506a2 0x4c00a801704fa 0x40018011016a 0x22c06a400d800e) (w 0x7c01f8025008e 0x19ac27183490016 0x11bc006868d0a7a 0x101c00a835308ae)) (q (w 0xc00880b50026 0x1400380090002 0x180c218873e8017 0x1f405987af088a) (w 0x14fc2a084ef09c2 0x24c0a1810f0d1a 0x101c005807510ce 0x5400880b50026))))) (q (q (q (w 0x1c00180090002 0xd940e8400d8b8a 0xdb40df815d088a 0x19ac28384e10402) (w 0x14f429f85410a52 0x101c34681870a76 0x50c05a86b90c06 0x4400588670126)) (q (w 0x2400a80030002 0x1714003800d069e 0xdd41098048800f 0x115c22d8627094e) (w 0x4400380b506a6 0xf2000c0030002 0x2800100ba 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h24 h28 h30 h36 h52 h56 h58 h59 h60 h64 h73 h100 h105 h107 h109
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u43 := (R (R (R Z4106 u36 36) u100 100) u107 107)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2465584 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z1251 57),(R u56 Z2765 56),Z4035⟩,⟨Z454,Z1543,(R (R Z3207 u122 122) u125 125),Z454⟩,⟨(R u71 Z746 71),(R u106 Z1756 106),Z3501,(R u71 Z746 71)⟩,⟨(R u20 Z921 20),(R u106 Z2373 106),Z3784,(R u20 Z921 20)⟩⟩,⟨⟨(R u65 Z71 65),Z1358,(R Z2801 u120 120),(R (R Z4107 u36 36) u100 100)⟩,⟨(R u43 Z503 43),Z1564,Z3294,(R u43 Z503 43)⟩,⟨Z785,(R u101 Z1932 101),Z3566,Z785⟩,⟨Z1023,(R Z2456 u64 64),Z3861,Z1023⟩⟩,⟨⟨(R Z269 u5 5),(R u124 Z1427 124),(R (R Z2856 u103 103) u120 120),(R Z269 u5 5)⟩,⟨Z597,Z1590,Z3328,Z597⟩,⟨Z809,(R u106 (R u105 Z2148 105) 106),Z3617,Z809⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z2565 u52 52) u58 58),Z3939,(R (R Z1098 u24 24) u30 30)⟩⟩,⟨⟨(R u71 Z366 71),Z1527,(R u57 Z3110 57),(R u71 Z366 71)⟩,⟨Z703,Z1633,Z3388,Z703⟩,⟨(R u20 Z878 20),Z2332,Z3689,(R u20 Z878 20)⟩,⟨(R u71 Z1163 71),(R u124 Z2675 124),Z3979,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u56 Z2769 56),Z4045⟩,⟨(R u106 Z479 106),Z1549,Z3231,(R u106 Z479 106)⟩,⟨Z761,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3512,Z761⟩,⟨Z935,(R u43 Z2383 43),Z3818,Z935⟩⟩,⟨⟨(R u20 Z155 20),Z1372,Z2806,(R (R Z4113 u36 36) u100 100)⟩,⟨Z525,Z1569,(R u124 Z3303 124),Z525⟩,⟨Z794,(R u101 Z1937 101),Z3572,Z794⟩,⟨(R Z1046 u5 5),(R Z2461 u64 64),Z3874,(R Z1046 u5 5)⟩⟩,⟨⟨Z293,(R u124 Z1436 124),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z293⟩,⟨Z609,Z1595,Z3337,Z609⟩,⟨(R u65 Z840 65),(R (R u106 Z2169 106) u122 122),Z3632,(R u65 Z840 65)⟩,⟨Z1115,Z2583,Z3958,Z1115⟩⟩,⟨⟨(R u71 Z370 71),Z1531,(R u57 Z3117 57),(R u71 Z370 71)⟩,⟨(R u7 Z714 7),Z1644,Z3412,(R u7 Z714 7)⟩,⟨Z882,Z2344,Z3733,Z882⟩,⟨(R u71 Z1172 71),(R u37 Z2716 37),Z4011,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2773,(R (R Z4053 u36 36) u100 100)⟩,⟨(R u106 Z484 106),Z1555,(R (R Z3236 u59 59) u64 64),(R u106 Z484 106)⟩,⟨Z771,(R u37 Z1907 37),Z3521,Z771⟩,⟨Z961,(R u43 Z2394 43),Z3826,Z961⟩⟩,⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R (R Z1389 u89 89) u123 123),(R u56 Z2813 56),Z4152⟩,⟨(R Z567 u28 28),Z1581,Z3317,(R Z567 u28 28)⟩,⟨Z798,Z2011,Z3579,Z798⟩,⟨Z1056,Z2487,Z3878,Z1056⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1470 u30 30),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1604,Z3352,(R (R (R Z647 u69 69) u73 73) u109 109)⟩,⟨Z864,(R u43 Z2230 43),Z3645,Z864⟩,⟨Z1127,(R (R Z2592 u113 113) u122 122),Z3963,Z1127⟩⟩,⟨⟨(R u1 Z398 1),Z1535,(R (R Z3179 u58 58) u64 64),(R u1 Z398 1)⟩,⟨(R u7 Z725 7),Z1654,Z3437,(R u7 Z725 7)⟩,⟨Z899,(R Z2354 u42 42),Z3760,Z899⟩,⟨Z1222,(R u101 Z2742 101),Z4019,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1337 u89 89) u122 122),Z2796,Z4073⟩,⟨Z496,Z1559,(R Z3262 u123 123),Z496⟩,⟨Z776,(R u37 Z1911 37),Z3531,Z776⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),Z2435,Z3830,(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩⟩,⟨⟨Z261,Z1421,Z2843,Z4160⟩,⟨Z593,Z1585,Z3322,Z593⟩,⟨Z803,Z2052,Z3596,Z803⟩,⟨(R Z1075 u69 69),(R u57 Z2503 57),Z3882,(R Z1075 u69 69)⟩⟩,⟨⟨(R Z360 u24 24),(R (R Z1496 u89 89) u125 125),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R Z360 u24 24)⟩,⟨(R Z678 u30 30),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3382,(R Z678 u30 30)⟩,⟨Z869,(R u37 Z2278 37),Z3666,Z869⟩,⟨(R u7 Z1146 7),(R (R (R Z2641 u99 99) u113 113) u123 123),Z3973,(R u7 Z1146 7)⟩⟩,⟨⟨Z443,Z1539,(R (R (R Z3184 u30 30) u58 58) u64 64),Z443⟩,⟨(R u71 Z739 71),Z1712,Z3463,(R u71 Z739 71)⟩,⟨Z910,Z2369,Z3776,Z910⟩,⟨(R u57 Z1244 57),(R u56 Z2755 56),Z4029,(R u57 Z1244 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u57 Z1253 57),(R u56 Z2766 56),(R (R Z4038 u36 36) u100 100)⟩,⟨Z457,Z1544,(R Z3208 u125 125),Z457⟩,⟨(R u71 Z748 71),(R u106 Z1758 106),Z3505,(R u71 Z748 71)⟩,⟨(R u20 Z922 20),(R u106 Z2374 106),Z3787,(R u20 Z922 20)⟩⟩,⟨⟨Z87,(R (R Z1363 u28 28) u59 59),(R Z2802 u120 120),(R (R Z4108 u36 36) u100 100)⟩,⟨Z505,Z1565,(R u124 Z3296 124),Z505⟩,⟨Z787,(R u101 Z1934 101),Z3568,Z787⟩,⟨Z1025,(R Z2458 u64 64),Z3866,Z1025⟩⟩,⟨⟨(R Z270 u5 5),(R u124 Z1430 124),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z270 u5 5)⟩,⟨Z598,Z1591,Z3331,Z598⟩,⟨Z811,(R u106 (R u105 Z2150 105) 106),Z3618,Z811⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z2567 u52 52) u58 58),Z3943,(R (R Z1102 u24 24) u30 30)⟩⟩,⟨⟨(R u71 Z367 71),Z1528,(R u57 Z3111 57),(R u71 Z367 71)⟩,⟨Z704,Z1636,Z3390,Z704⟩,⟨(R u20 Z879 20),Z2333,Z3691,(R u20 Z879 20)⟩,⟨(R u71 Z1167 71),(R (R (R Z2696 u84 84) u100 100) u120 120),Z4000,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2770,Z4048⟩,⟨Z480,Z1550,(R (R Z3232 u59 59) u64 64),Z480⟩,⟨Z764,(R u101 Z1892 101),Z3515,Z764⟩,⟨(R Z943 u3 3),Z2385,Z3823,(R Z943 u3 3)⟩⟩,⟨⟨(R u20 Z158 20),Z1373,(R u56 Z2807 56),Z4147⟩,⟨(R (R (R Z541 u67 67) u73 73) u107 107),Z1571,Z3306,(R (R (R Z541 u67 67) u73 73) u107 107)⟩,⟨Z795,(R u101 Z1938 101),Z3574,Z795⟩,⟨(R Z1049 u5 5),Z2482,Z3875,(R Z1049 u5 5)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u124 Z1439 124),(R u57 Z2923 57),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z612,Z1597,Z3339,Z612⟩,⟨(R u65 Z843 65),(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3633,(R u65 Z843 65)⟩,⟨Z1121,(R (R Z2588 u113 113) u122 122),Z3959,Z1121⟩⟩,⟨⟨Z386,Z1532,(R u57 Z3118 57),Z386⟩,⟨(R u7 Z720 7),Z1645,Z3432,(R u7 Z720 7)⟩,⟨Z884,Z2345,Z3746,Z884⟩,⟨(R u71 Z1174 71),(R u37 Z2719 37),Z4012,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1326,Z2784,Z4058⟩,⟨(R u106 Z485 106),Z1556,(R (R Z3258 u123 123) u125 125),(R u106 Z485 106)⟩,⟨Z772,(R u37 Z1908 37),Z3524,Z772⟩,⟨(R (R Z964 u67 67) u84 84),Z2418,Z3827,(R (R Z964 u67 67) u84 84)⟩⟩,⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R (R Z1390 u89 89) u123 123),(R u56 Z2815 56),Z4153⟩,⟨(R Z569 u28 28),Z1582,Z3318,(R Z569 u28 28)⟩,⟨Z799,(R u56 Z2025 56),Z3589,Z799⟩,⟨Z1058,(R u57 Z2490 57),Z3879,Z1058⟩⟩,⟨⟨(R u7 Z335 7),(R Z1472 u30 30),(R u124 Z3095 124),(R u7 Z335 7)⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1606,Z3353,(R (R (R Z651 u69 69) u73 73) u109 109)⟩,⟨(R u20 Z865 20),(R u124 (R u106 Z2261 106) 124),Z3661,(R u20 Z865 20)⟩,⟨Z1128,Z2594,Z3964,Z1128⟩⟩,⟨⟨(R Z410 u41 41),Z1536,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z410 u41 41)⟩,⟨Z728,Z1655,Z3445,Z728⟩,⟨Z907,(R u106 Z2366 106),Z3762,Z907⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z2748 u113 113) u125 125),(R (R Z4022 u36 36) u100 100),(R (R Z1233 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1338 u89 89) u122 122),Z2797,Z4074⟩,⟨(R u43 Z497 43),Z1560,(R (R Z3263 u123 123) u125 125),(R u43 Z497 43)⟩,⟨Z777,(R u37 Z1912 37),Z3534,Z777⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z2437,Z3832,(R (R (R u20 Z994 20) u28 28) u52 52)⟩⟩,⟨⟨Z264,Z1423,Z2847,Z4167⟩,⟨Z594,Z1586,Z3324,Z594⟩,⟨Z804,(R (R (R Z2058 u100 100) u103 103) u120 120),Z3614,Z804⟩,⟨Z1076,Z2541,Z3883,Z1076⟩⟩,⟨⟨(R u71 Z361 71),(R Z1497 u125 125),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u71 Z361 71)⟩,⟨Z700,(R (R (R Z1630 u24 24) u30 30) u64 64),Z3384,Z700⟩,⟨(R u20 Z875 20),(R u37 Z2291 37),Z3668,(R u20 Z875 20)⟩,⟨(R u7 Z1148 7),(R (R Z2642 u113 113) u123 123),Z3974,(R u7 Z1148 7)⟩⟩,⟨⟨Z446,Z1540,Z3200,Z446⟩,⟨(R u71 Z740 71),Z1731,Z3469,(R u71 Z740 71)⟩,⟨(R Z913 u84 84),Z2370,Z3778,(R Z913 u84 84)⟩,⟨(R u57 Z1245 57),Z2760,Z4032,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z1254 57),(R u56 Z2767 56),Z4043⟩,⟨(R Z462 u42 42),Z1545,(R (R Z3209 u122 122) u125 125),(R Z462 u42 42)⟩,⟨Z758,(R (R Z1761 u97 97) u100 100),Z3509,Z758⟩,⟨(R u20 Z924 20),Z2375,Z3789,(R u20 Z924 20)⟩⟩,⟨⟨Z141,(R (R Z1364 u28 28) u59 59),(R Z2803 u120 120),(R (R Z4109 u36 36) u100 100)⟩,⟨(R u43 Z509 43),Z1566,(R u124 Z3297 124),(R u43 Z509 43)⟩,⟨Z788,(R u101 Z1935 101),Z3569,Z788⟩,⟨Z1028,(R Z2459 u64 64),Z3868,Z1028⟩⟩,⟨⟨Z287,Z1432,(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z287⟩,⟨Z602,Z1592,Z3333,Z602⟩,⟨(R u1 Z823 1),(R u106 (R u105 Z2152 105) 106),Z3619,(R u1 Z823 1)⟩,⟨Z1109,Z2579,(R (R Z3948 u36 36) u100 100),Z1109⟩⟩,⟨⟨(R u71 Z368 71),Z1529,(R u57 Z3112 57),(R u71 Z368 71)⟩,⟨(R u7 Z707 7),Z1638,Z3395,(R u7 Z707 7)⟩,⟨(R u20 Z880 20),Z2339,Z3696,(R u20 Z880 20)⟩,⟨(R u71 Z1169 71),(R u37 Z2703 37),(R (R Z4005 u36 36) u100 100),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1312 u28 28) u58 58),Z2771,Z4049⟩,⟨(R u106 Z481 106),Z1553,(R (R Z3233 u59 59) u64 64),(R u106 Z481 106)⟩,⟨Z768,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109),Z3517,Z768⟩,⟨Z954,(R u43 Z2388 43),Z3824,Z954⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),Z1384,(R u56 Z2808 56),Z4148⟩,⟨(R (R (R Z545 u67 67) u73 73) u107 107),Z1572,(R u124 Z3309 124),(R (R (R Z545 u67 67) u73 73) u107 107)⟩,⟨Z796,(R u101 Z1939 101),Z3575,Z796⟩,⟨Z1051,Z2483,Z3876,Z1051⟩⟩,⟨⟨(R u71 Z320 71),(R Z1441 u84 84),(R u57 Z2925 57),(R u71 Z320 71)⟩,⟨(R Z621 u5 5),Z1598,Z3341,(R Z621 u5 5)⟩,⟨(R u65 Z849 65),(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3635,(R u65 Z849 65)⟩,⟨Z1123,(R (R Z2589 u113 113) u122 122),Z3961,Z1123⟩⟩,⟨⟨(R u1 Z389 1),Z1533,(R u57 Z3124 57),(R u1 Z389 1)⟩,⟨(R u7 Z722 7),Z1648,Z3433,(R u7 Z722 7)⟩,⟨Z895,Z2349,Z3756,Z895⟩,⟨(R u71 Z1175 71),(R u101 Z2729 101),Z4015,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1335 u89 89),Z2786,(R (R Z4067 u36 36) u100 100)⟩,⟨(R u106 Z486 106),Z1557,(R (R Z3259 u123 123) u125 125),(R u106 Z486 106)⟩,⟨Z774,(R u37 Z1909 37),Z3528,Z774⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z2430 u103 103) u107 107) u109 109),Z3828,(R (R Z966 u67 67) u84 84)⟩⟩,⟨⟨Z247,(R (R Z1391 u89 89) u123 123),Z2821,Z4156⟩,⟨(R Z572 u28 28),Z1583,Z3319,(R Z572 u28 28)⟩,⟨Z800,(R u56 Z2031 56),Z3591,Z800⟩,⟨Z1067,(R u57 Z2493 57),Z3880,Z1067⟩⟩,⟨⟨(R u7 Z338 7),Z1487,(R u124 Z3096 124),(R u7 Z338 7)⟩,⟨Z652,(R (R (R Z1627 u24 24) u28 28) u30 30),Z3372,Z652⟩,⟨(R u20 Z866 20),(R u124 (R u106 Z2265 106) 124),Z3663,(R u20 Z866 20)⟩,⟨(R u7 Z1141 7),(R (R Z2616 u52 52) u59 59),Z3965,(R u7 Z1141 7)⟩⟩,⟨⟨Z440,Z1537,(R (R (R Z3181 u30 30) u58 58) u64 64),Z440⟩,⟨(R u71 Z733 71),Z1656,Z3452,(R u71 Z733 71)⟩,⟨Z908,(R u106 Z2367 106),Z3763,Z908⟩,⟨(R u57 Z1239 57),Z2753,Z4027,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1339 u89 89) u122 122),Z2798,Z4077⟩,⟨Z499,Z1562,(R u124 Z3291 124),Z499⟩,⟨Z778,(R u37 Z1913 37),Z3563,Z778⟩,⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),Z2440,Z3833,(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩⟩,⟨⟨Z265,(R u124 Z1424 124),Z2850,Z265⟩,⟨Z595,Z1588,Z3325,Z595⟩,⟨Z805,(R (R (R Z2060 u100 100) u103 103) u120 120),Z3615,Z805⟩,⟨Z1083,(R (R Z2562 u52 52) u58 58),Z3884,Z1083⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z1498 u89 89) u125 125),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u71 Z364 71)⟩,⟨Z701,(R (R (R Z1631 u24 24) u28 28) u64 64),Z3385,Z701⟩,⟨(R u20 Z876 20),(R Z2299 u41 41),Z3670,(R u20 Z876 20)⟩,⟨(R u7 Z1149 7),(R (R (R Z2644 u99 99) u113 113) u123 123),Z3975,(R u7 Z1149 7)⟩⟩,⟨⟨Z451,Z1541,(R (R Z3205 u122 122) u125 125),Z451⟩,⟨(R u71 Z742 71),(R (R (R Z1734 u33 33) u36 36) u42 42),Z3477,(R u71 Z742 71)⟩,⟨Z917,Z2371,Z3780,Z917⟩,⟨(R u57 Z1248 57),Z2762,Z4033,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z1288,(R u56 Z2768 56),Z4044⟩,⟨Z478,Z1546,Z3211,Z478⟩,⟨Z759,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z3510,Z759⟩,⟨(R u20 Z926 20),Z2382,Z3792,(R u20 Z926 20)⟩⟩,⟨⟨(R u20 Z153 20),(R (R Z1365 u28 28) u59 59),(R Z2805 u120 120),(R (R Z4112 u36 36) u100 100)⟩,⟨(R u43 Z512 43),Z1568,(R u124 Z3302 124),(R u43 Z512 43)⟩,⟨Z791,(R u101 Z1936 101),Z3570,Z791⟩,⟨Z1032,(R Z2460 u64 64),Z3873,Z1032⟩⟩,⟨⟨Z290,(R u124 Z1433 124),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z290⟩,⟨Z605,Z1594,Z3335,Z605⟩,⟨Z833,(R u106 Z2156 106),Z3620,Z833⟩,⟨Z1112,Z2580,Z3954,Z1112⟩⟩,⟨⟨(R u71 Z369 71),Z1530,(R u57 Z3116 57),(R u71 Z369 71)⟩,⟨(R u7 Z713 7),Z1642,Z3401,(R u7 Z713 7)⟩,⟨Z881,Z2343,Z3716,Z881⟩,⟨(R u71 Z1171 71),(R u37 Z2710 37),Z4010,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1313 u30 30) u58 58),Z2772,Z4050⟩,⟨(R u106 Z482 106),Z1554,(R (R Z3234 u59 59) u64 64),(R u106 Z482 106)⟩,⟨Z770,(R u37 Z1906 37),Z3519,Z770⟩,⟨Z958,Z2392,Z3825,Z958⟩⟩,⟨⟨Z178,(R Z1388 u89 89),(R u56 Z2811 56),Z4151⟩,⟨Z546,Z1580,(R Z3314 u120 120),Z546⟩,⟨Z797,Z1957,Z3577,Z797⟩,⟨Z1054,Z2484,Z3877,Z1054⟩⟩,⟨⟨(R u71 Z321 71),(R Z1469 u30 30),(R u57 Z2927 57),(R u71 Z321 71)⟩,⟨Z628,Z1603,Z3351,Z628⟩,⟨(R (R Z859 u89 89) u113 113),Z2223,Z3639,(R (R Z859 u89 89) u113 113)⟩,⟨Z1126,(R (R Z2591 u113 113) u122 122),Z3962,Z1126⟩⟩,⟨⟨(R u1 Z392 1),Z1534,Z3158,(R u1 Z392 1)⟩,⟨(R u7 Z723 7),Z1653,Z3434,(R u7 Z723 7)⟩,⟨Z897,(R Z2351 u42 42),Z3759,Z897⟩,⟨Z1210,(R u101 Z2736 101),Z4017,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1336 u89 89) u122 122),Z2788,Z4072⟩,⟨Z493,Z1558,(R (R Z3260 u123 123) u125 125),Z493⟩,⟨Z775,(R u37 Z1910 37),Z3530,Z775⟩,⟨(R (R Z968 u67 67) u84 84),(R (R (R Z2434 u103 103) u107 107) u109 109),Z3829,(R (R Z968 u67 67) u84 84)⟩⟩,⟨⟨Z258,(R (R Z1393 u89 89) u123 123),(R Z2832 u39 39),Z4157⟩,⟨Z584,Z1584,Z3321,Z584⟩,⟨Z802,(R (R Z2033 u36 36) u39 39),Z3593,Z802⟩,⟨(R Z1072 u69 69),(R u57 Z2497 57),Z3881,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1495 u89 89) u125 125),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u7 Z339 7)⟩,⟨(R Z675 u30 30),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z3375,(R Z675 u30 30)⟩,⟨(R u20 Z868 20),(R u124 Z2268 124),Z3665,(R u20 Z868 20)⟩,⟨(R u7 Z1145 7),Z2627,(R (R Z3968 u36 36) u100 100),(R u7 Z1145 7)⟩⟩,⟨⟨Z441,Z1538,(R (R Z3183 u30 30) u58 58),Z441⟩,⟨(R u71 Z736 71),Z1658,Z3456,(R u71 Z736 71)⟩,⟨Z909,(R u106 Z2368 106),Z3775,Z909⟩,⟨(R u57 Z1242 57),(R u56 Z2754 56),Z4028,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1341,Z2799,Z4078⟩,⟨(R u43 Z500 43),Z1563,Z3293,(R u43 Z500 43)⟩,⟨Z780,Z1931,Z3564,Z780⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),Z2453,Z3854,(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩⟩,⟨⟨Z267,Z1426,(R (R Z2855 u103 103) u120 120),Z267⟩,⟨Z596,Z1589,Z3327,Z596⟩,⟨Z808,(R u106 (R u105 Z2145 105) 106),Z3616,Z808⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z2563 u52 52) u58 58),Z3886,(R (R Z1097 u24 24) u30 30)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1499 u89 89) u125 125),(R u57 Z3106 57),(R u71 Z365 71)⟩,⟨Z702,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z3386,Z702⟩,⟨(R u20 Z877 20),Z2329,Z3679,(R u20 Z877 20)⟩,⟨(R u71 Z1161 71),(R (R (R Z2646 u99 99) u113 113) u123 123),Z3978,(R u71 Z1161 71)⟩⟩,⟨⟨Z452,Z1542,(R (R Z3206 u122 122) u125 125),Z452⟩,⟨(R u71 Z745 71),(R u106 Z1755 106),Z3500,(R u71 Z745 71)⟩,⟨(R u20 Z919 20),(R u106 Z2372 106),Z3783,(R u20 Z919 20)⟩,⟨(R u57 Z1250 57),(R u56 Z2764 56),Z4034,(R u57 Z1250 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
