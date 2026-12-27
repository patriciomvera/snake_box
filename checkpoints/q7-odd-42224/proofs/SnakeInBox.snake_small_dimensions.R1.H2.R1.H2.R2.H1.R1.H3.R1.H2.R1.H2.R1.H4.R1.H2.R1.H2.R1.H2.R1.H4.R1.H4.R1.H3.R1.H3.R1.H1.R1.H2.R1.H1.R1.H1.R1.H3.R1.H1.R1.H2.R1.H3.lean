import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2229788 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131954818023496) (lf 286725) (lf 286725)) (lf 25841275035683) (lf 7315529805) (lf 508967238281003088)) (node (lf 1433759) (lf 1062944631225090188) (lf 123709622493337) (lf 1157564759124345024)) (node (lf 118208171548823) (lf 104465954168982) (lf 8265145767599913156766) (lf 3342687)) (node (lf 12819112095) (lf 106115691389089) (lf 7584161833) (lf 1597612))) (node (node (node (lf 13221568645) (lf 139652204838996) (lf 13221568645) (lf 13221568645)) (lf 100617059360931) (lf 1712335) (lf 9445818464107210014928)) (node (lf 14027071633) (lf 11745452199) (lf 53332555816989) (lf 3326217)) (node (lf 17593863946248) (lf 864792845361676440) (lf 123710025212065) (lf 1474695)) (node (lf 53328528777233) (lf 11953868503918762827780) (lf 15906726059) (lf 15033860192))) (node (node (lf 40134926016521) (lf 92919941079177) (lf 132506252353737) (lf 1040443)) (node (lf 46731190509573) (lf 11216124826914795094032) (lf 123709890978005) (lf 3227943)) (node (lf 10404368998033204142098) (lf 35738356211759) (lf 59380607778852) (lf 13087473688)) (node (lf 123705863938201) (lf 1646665) (lf 132507057627309) (lf 12885426234))) (node (node (lf 86321394720901) (lf 8560118009301034107016) (lf 5839044630) (lf 140754603065566)) (node (lf 7822230218758660702340) (lf 132503030800529) (lf 1826911) (lf 3227975)) (node (lf 121506840682637) (lf 140200686117023) (lf 860263) (lf 12080971816)) (node (lf 11476967587) (lf 8560262142083443753096) (lf 132507192090855) (lf 116561118134336)))) (node (node (node (node (lf 1335429) (lf 14228774996) (lf 1335429) (lf 1335429)) (lf 56628003282983) (lf 14832771277) (lf 508967238012370992)) (node (lf 3288473609) (lf 3288719399) (lf 1008925627905638552) (lf 3195139)) (node (lf 118209782210711) (lf 106115288719541) (lf 53332690051153) (lf 3211631)) (node (lf 14966579355) (lf 1153027620231119008) (lf 132506789404841) (lf 14362706006))) (node (node (node (lf 11074183301) (lf 138552827412566) (lf 11074183301) (lf 11074183301)) (lf 8486285992611741450374) (lf 1712209) (lf 9445818464106941382832)) (node (lf 1543675923) (lf 16040452263) (lf 53332555767885) (lf 3244303)) (node (lf 88520954929289) (lf 35738222026781) (lf 123709890896033) (lf 13422878792)) (node (lf 53330676293657) (lf 954875284611965122) (lf 7584194667) (lf 17047126142))) (node (node (lf 9740205152083120300036) (lf 101716168335497) (lf 8855378520966094717072) (lf 8389501021)) (node (lf 117108257235091) (lf 132503030849709) (lf 139103053766813) (lf 3178801)) (node (lf 120407060603027) (lf 69823350956063) (lf 60480119693350) (lf 131951596797976)) (node (lf 106113677861009) (lf 44535120453641) (lf 1957999) (lf 1695802))) (node (node (lf 95118293049477) (lf 96218878664867) (lf 122060287959238) (lf 140203706269886)) (node (lf 30238247673875) (lf 12148056213) (lf 69825498701911) (lf 3244363)) (node (lf 990879889489084556) (lf 1581121) (lf 62129454243913) (lf 13087604776)) (node (lf 2751766563) (lf 1679555) (lf 132507192058031) (lf 139650862661696)))) (node (node (node (node (lf 1335443) (lf 16107044943) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 13758931085) (lf 132507192107217)) (node (lf 5436219409) (lf 4228243499) (lf 6376104027) (lf 3260675)) (node (lf 7896026205551422750854) (lf 106115288719513) (lf 53332622934096) (lf 3342703)) (node (lf 35736342749213) (lf 1614019) (lf 131957033582760) (lf 1474618))) (node (node (node (lf 1368199) (lf 138553498501216) (lf 1368199) (lf 1368199)) (lf 22542605918217) (lf 53331750363153) (lf 1745077)) (node (lf 10403111059) (lf 35737416622121) (lf 53332555702301) (lf 3227925)) (node (lf 119309428007049) (lf 1423172670715281436) (lf 9445746397716005191840) (lf 16912539772)) (node (lf 88521357631641) (lf 56630687899719) (lf 68727060930637) (lf 12214460470))) (node (node (lf 110511187370117) (lf 101716168319113) (lf 6174711876) (lf 68726725247036)) (node (lf 99516339658901) (lf 106114751766697) (lf 123709890863261) (lf 3277117)) (node (lf 51129237069845) (lf 69823216672815) (lf 130857454854342) (lf 13087506460)) (node (lf 8265006124671624773784) (lf 128107668906183) (lf 69826572574823) (lf 15435874362))) (node (node (lf 253969) (lf 128654538793122) (lf 999917878962077846) (lf 141304358904033)) (node (lf 47832447000599) (lf 4161200166) (lf 105785658223678075989245982) (lf 3178833)) (node (lf 2214846487) (lf 35738221944865) (lf 57731273269289) (lf 117659019165736)) (node (lf 99517145063587) (lf 1925327) (lf 140203773452463) (lf 16107724912)))) (node (node (node (node (lf 2483101701) (lf 17047347326) (lf 2483101701) (lf 2483101701)) (lf 100616656707747) (lf 663631) (lf 141303419363505)) (node (lf 14026940557) (lf 7449600047) (lf 122060556427418) (lf 3350935)) (node (lf 18143619768329) (lf 101716973658265) (lf 53332488618016) (lf 10201653272)) (node (lf 53330676293663) (lf 5704851525) (lf 7449976939) (lf 1474639))) (node (node (node (lf 22541666164741) (lf 139653412798566) (lf 22541666164741) (lf 22541666164741)) (lf 468396903785332744) (lf 101553901350691461298487312) (lf 1024091)) (node (lf 46731190509587) (lf 62126769446953) (lf 68725718556701) (lf 3195163)) (node (lf 7969822186296669536392) (lf 1564735) (lf 7315431461) (lf 12080840728)) (node (lf 123705863954585) (lf 127008023060679) (lf 132507057873069) (lf 126456051843126))) (node (node (lf 110512261243017) (lf 8560118009301034123428) (lf 990910679573102740) (lf 8523735103)) (node (lf 99516339626117) (lf 132504104607917) (lf 8265136760400524181660) (lf 3277119)) (node (lf 51131384569877) (lf 106115691372719) (lf 1071984270166769830) (lf 131951865233436)) (node (lf 2617548835) (lf 7969930299079227113608) (lf 69826438291503) (lf 13087801408))) (node (node (lf 1302673) (lf 792728653582860428) (lf 123709622509769) (lf 141304224686273)) (node (lf 10256777044239291965458) (lf 105015777091751) (lf 140202833862815) (lf 3277149)) (node (lf 6375596055) (lf 292768064666468384) (lf 860233) (lf 139649252048936)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 1974385) (lf 116561655005256))))) (node (node (node (node (node (lf 141839281831940) (lf 138551887888456) (lf 141839281831940) (lf 141839281831940)) (lf 30239321546787) (lf 6241755205) (lf 508967238281003056)) (node (lf 927837191354318982) (lf 1062946280693858444) (lf 119311307448473) (lf 1157564758318907584)) (node (lf 118209782161559) (lf 101167352037526) (lf 9371954918371161129118) (lf 3178861)) (node (lf 14966595743) (lf 141300197744817) (lf 62129453998121) (lf 13423181896))) (node (node (node (lf 10000375941) (lf 123159664394326) (lf 10000375941) (lf 10000375941)) (lf 127005875298467) (lf 1695943) (lf 9445818464107210014896)) (node (lf 14027202705) (lf 12819226795) (lf 68725718605909) (lf 3244301)) (node (lf 17593863929864) (lf 4228358203) (lf 123710025113761) (lf 12214919222)) (node (lf 53330676293661) (lf 117111747322053) (lf 16040943787) (lf 15436513382))) (node (node (lf 40134926082057) (lf 128104447402149) (lf 123709085524113) (lf 876603)) (node (lf 10182728842672787832836) (lf 11216124835161333678096) (lf 139103322218715) (lf 3309863)) (node (lf 10404369013426501156891) (lf 35738356211743) (lf 1892455) (lf 109961363914776)) (node (lf 106113677893777) (lf 44535120453701) (lf 139104127393965) (lf 1597498))) (node (node (lf 95117487743109) (lf 32438747488291) (lf 51682885550102) (lf 140754603065534)) (node (lf 7822230220957885309060) (lf 132504104607889) (lf 53332690034775) (lf 3342663)) (node (lf 121506572181645) (lf 140200551833775) (lf 7047274569) (lf 100066832859176)) (node (lf 11476983971) (lf 876635) (lf 140203907735787) (lf 117660629778496)))) (node (node (node (node (lf 1597573) (lf 14362001487) (lf 1597573) (lf 1597573)) (lf 56628540153895) (lf 15906513101) (lf 508966138500743216)) (node (lf 5435957257) (lf 4228259887) (lf 977398781112287384) (lf 3219847)) (node (lf 6715326495144419672198) (lf 101717107974313) (lf 53332690051105) (lf 3244399)) (node (lf 12819095703) (lf 1153027620231053472) (lf 128108608430249) (lf 16912842876))) (node (node (node (lf 13221798021) (lf 139652339056726) (lf 13221798021) (lf 13221798021)) (lf 8486322024707295297670) (lf 62128917192781) (lf 9445818463007429755056)) (node (lf 1812127763) (lf 16040583343) (lf 68725987057749) (lf 3260687)) (node (lf 119307817394327) (lf 68723839311931) (lf 141302345441489) (lf 14228185172)) (node (lf 53330676293649) (lf 918844288368394372) (lf 8389501035) (lf 12214288438))) (node (node (lf 84122371432581) (lf 128105521160359) (lf 8855446076609906966672) (lf 8389500989)) (node (lf 99516339626131) (lf 106114751783081) (lf 123709890928845) (lf 3211569)) (node (lf 119857371906203) (lf 34638576148527) (lf 57181517430822) (lf 138548666662936)) (node (lf 123705863905425) (lf 468418346611163204) (lf 62129856929895) (lf 14227767354))) (node (node (lf 112711552966797) (lf 129204361732267) (lf 999917878962077846) (lf 141304359002353)) (node (lf 47830433718291) (lf 101167217803412) (lf 53332690001951) (lf 3260747)) (node (lf 990878240020267148) (lf 35738356260913) (lf 62129454243881) (lf 109962437656616)) (node (lf 2751766533) (lf 1794253) (lf 140203907735727) (lf 13423370312)))) (node (node (node (node (lf 1597587) (lf 16912449615) (lf 1597587) (lf 1597587)) (lf 10846928735012546469922) (lf 15906611405) (lf 132507192107185)) (node (lf 2951695242168969035784) (lf 7449468971) (lf 14967087323) (lf 3285391)) (node (lf 1253401) (lf 101717107875993) (lf 53332622934048) (lf 3252619)) (node (lf 53328528793629) (lf 1630403) (lf 128108541313192) (lf 12886376512))) (node (node (node (lf 1630343) (lf 139653010145376) (lf 1630343) (lf 1630343)) (lf 26940786663433) (lf 62128917192721) (lf 16913170612)) (node (lf 84672462880915) (lf 62125695688745) (lf 68725987057693) (lf 3211543)) (node (lf 6789122479188201341064) (lf 1423205656265465914) (lf 9445746397716005126304) (lf 17046757502)) (node (lf 106113677910173) (lf 1468220762757857351) (lf 8389501005) (lf 13893025846))) (node (node (lf 92919001391241) (lf 128105521160357) (lf 6174711828) (lf 16980484317)) (node (lf 117108525703317) (lf 97318390276241) (lf 139103322218653) (lf 3309885)) (node (lf 33537319477269) (lf 69823216672799) (lf 130857454854310) (lf 109961632350236)) (node (lf 8265006124671624741008) (lf 119310502125705) (lf 62129856897071) (lf 16107044922))) (node (node (lf 385055) (lf 95119232770189) (lf 122060220711062) (lf 141304358904001)) (node (lf 47832446984211) (lf 4161200150) (lf 123710025195735) (lf 3211601)) (node (lf 4228128799) (lf 292768064666468384) (lf 925801) (lf 123156577386536)) (node (lf 99517413499043) (lf 1794243) (lf 9372026984762366017742) (lf 16913031292)))) (node (node (node (node (lf 4630585349) (lf 117661971955796) (lf 4630585349) (lf 4630585349)) (lf 127004935774371) (lf 647239) (lf 132507191877809)) (node (lf 10805715081) (lf 11879702695) (lf 1810525) (lf 3178761)) (node (lf 18143619751945) (lf 106115288604825) (lf 123710025212121) (lf 10470088732)) (node (lf 35736342732825) (lf 46734143692805) (lf 7315742763) (lf 1695924))) (node (node (node (lf 40134925950981) (lf 138554572243056) (lf 40134925950981) (lf 40134925950981)) (lf 468400752277372936) (lf 132505178579145) (lf 1024059)) (node (lf 15944596496389) (lf 62125695639569) (lf 68725718491165) (lf 3326235)) (node (lf 7969822190145161576584) (lf 35738356244535) (lf 7248609348) (lf 100065759117336)) (node (lf 123708011454623) (lf 7896134315035445444742) (lf 139104127639725) (lf 131953610063926))) (node (node (lf 6198790635083801870468) (lf 8560081976655523119240) (lf 1761367) (lf 69826371108926)) (node (lf 117108525670533) (lf 132503030833297) (lf 9298167940976811344028) (lf 3350935)) (node (lf 3394471143134332141580) (lf 106115691372703) (lf 130857387475110) (lf 138548935098396)) (node (lf 2885984291) (lf 8560226109437932765320) (lf 110620845065368920025317422) (lf 109964048269376))) (node (node (lf 1433745) (lf 1062946280693907620) (lf 123709622509721) (lf 141304224555201)) (node (lf 100615582834835) (lf 105015642742935) (lf 140202699612375) (lf 3211615)) (node (lf 6375858207) (lf 35738289045536) (lf 860201) (lf 1474732)) (node (lf 99517413499013) (lf 1679437) (lf 62129856946257) (lf 117661166649416))))) (node (node (node (node (node (lf 1106053) (lf 139651399532616) (lf 1106053) (lf 1106053)) (lf 56627600613411) (lf 7315497029) (lf 4169459615997977296944)) (node (lf 1187857) (lf 1433647) (lf 123709622395033) (lf 1157563658807279808)) (node (lf 100615985488019) (lf 855785096552431766) (lf 9371950412022486253726) (lf 3195245)) (node (lf 10671579287) (lf 869299194036617376) (lf 7047028777) (lf 1409103))) (node (node (node (lf 11074117765) (lf 126458199326806) (lf 11074117765) (lf 11074117765)) (lf 127005875364007) (lf 1827023) (lf 8892402629997261095088)) (node (lf 7674638256168252833928) (lf 16040452267) (lf 51133398294557) (lf 3162383)) (node (lf 88520954929301) (lf 4094124075) (lf 141302345490593) (lf 1105978)) (node (lf 35736342700049) (lf 112713432342661) (lf 130857723322538) (lf 16107602032))) (node (node (lf 9740061028098951421956) (lf 101716705222823) (lf 132505178546321) (lf 745531)) (node (lf 86321931657363) (lf 97318524526761) (lf 123709890977949) (lf 3326247)) (node (lf 87421711769747) (lf 69823350956087) (lf 61029808136231) (lf 10201194520)) (node (lf 123705863938193) (lf 40136939708425) (lf 1135039063399416012) (lf 13422362682))) (node (node (lf 95118293082253) (lf 58827831861283) (lf 122610110881991) (lf 140754602934462)) (node (lf 1237015) (lf 101716973625493) (lf 69825498701915) (lf 3162443)) (node (lf 720662262378037388) (lf 140200551833759) (lf 7047274537) (lf 11274764328)) (node (lf 93469629776035) (lf 1486246157188972620) (lf 132507192090799) (lf 123158187999296)))) (node (node (node (node (lf 1204359) (lf 15033172047) (lf 1204359) (lf 1204359)) (lf 30239724199971) (lf 14832738501) (lf 132507192107241)) (node (lf 3288604689) (lf 7449485359) (lf 1008925627771322520) (lf 3227907)) (node (lf 7895918115861830975622) (lf 101717107974297) (lf 53332689952801) (lf 3285391)) (node (lf 14966841503) (lf 9445602264933327044768) (lf 132506789159081) (lf 17047060606))) (node (node (node (lf 1122439) (lf 126458870415456) (lf 1122439) (lf 1122439)) (lf 1384489) (lf 53331750395921) (lf 2072789)) (node (lf 14295127719955) (lf 8781505959783715651750) (lf 53332555767837) (lf 3293455)) (node (lf 101715631349897) (lf 68723570860061) (lf 123709622460577) (lf 14362402902)) (node (lf 87045020344130017658339344) (lf 954875284410613892) (lf 8389533805) (lf 13087719478))) (node (node (lf 92918464454789) (lf 97318121808009) (lf 1744981) (lf 8389369917)) (node (lf 117108525670547) (lf 132503030849705) (lf 123709890928797) (lf 3309873)) (node (lf 119857371898002) (lf 34638576148511) (lf 131407277777095) (lf 12080873500)) (node (lf 123708011454617) (lf 468414498119122952) (lf 69826572574827) (lf 14362001466))) (node (node (lf 918820095555379332) (lf 129204227498147) (lf 122060287959190) (lf 141304359002337)) (node (lf 30238650343447) (lf 1499191) (lf 69825364451415) (lf 3293515)) (node (lf 990879889489035404) (lf 35738356260897) (lf 7047274569) (lf 13892911144)) (node (lf 1315073083908046852) (lf 1925325) (lf 140203773485287) (lf 14228676692)))) (node (node (node (node (lf 1597603) (lf 16913129596) (lf 1597603) (lf 1597603)) (lf 10847144907794660253730) (lf 14832738445) (lf 141303419363561)) (node (lf 10805715085) (lf 4228243495) (lf 14832853147) (lf 3293443)) (node (lf 18143619768341) (lf 106115288703145) (lf 436900847076114464) (lf 3187075)) (node (lf 35736342749209) (lf 1613893) (lf 131957033337000) (lf 1597620))) (node (node (node (lf 1122313) (lf 131956831289446) (lf 1122313) (lf 1122313)) (lf 26940786647049) (lf 101553310987325458780586000) (lf 1040509)) (node (lf 1220629) (lf 62126769446959) (lf 68725718556749) (lf 3227927)) (node (lf 7969714099905612644488) (lf 1423205656064114716) (lf 9445746397715736690848) (lf 92369177608216)) (node (lf 123705863954589) (lf 1468229558850879559) (lf 13429788193594314408012) (lf 116560447045686))) (node (node (lf 110511187435657) (lf 128105521160329) (lf 5704810516) (lf 140754468831452)) (node (lf 99516071190661) (lf 132503030833321) (lf 121510330736797) (lf 3326269)) (node (lf 51129505521685) (lf 96114251527134608856825886) (lf 1071984270166769830) (lf 13892812828)) (node (lf 8265006124671490523280) (lf 114912455598217) (lf 69826572574767) (lf 16912449594))) (node (node (lf 1216014783430770704) (lf 97318390243469) (lf 123709622509781) (lf 141304358772929)) (node (lf 47832447049751) (lf 3691298838) (lf 140202833862875) (lf 3244369)) (node (lf 6375596059) (lf 35738289143856) (lf 7584161865) (lf 126455112319016)) (node (lf 99517413531813) (lf 1925315) (lf 8855513644349823500462) (lf 17047249022)))) (node (node (node (node (lf 4630683653) (lf 131955623329876) (lf 4630683653) (lf 4630683653)) (lf 100617059377319) (lf 778319) (lf 132507057856689)) (node (lf 14026940553) (lf 12819243183) (lf 53332555817045) (lf 3211529)) (node (lf 17593863946260) (lf 833265998702641304) (lf 123710025212113) (lf 11275395112)) (node (lf 53328528777241) (lf 5704884293) (lf 909419) (lf 14228553812))) (node (node (node (lf 22541666230281) (lf 139654083887216) (lf 22541666230281) (lf 22541666230281)) (lf 468400752277356552) (lf 132506252353741) (lf 1040491)) (node (lf 46731190542357) (lf 62126769446929) (lf 105181121531399715726917660) (lf 3178785)) (node (lf 7969822190145161560200) (lf 35738356244527) (lf 7248609316) (lf 10201022488)) (node (lf 88521223381137) (lf 8486430125394151096454) (lf 139104396091597) (lf 138550679928886))) (node (node (lf 1155085) (lf 8560118005452542083208) (lf 6308945990) (lf 141304358756543)) (node (lf 117110136348821) (lf 106114751733905) (lf 9298154428528259072156) (lf 3227973)) (node (lf 86322065875085) (lf 140200686117047) (lf 1908841) (lf 139648446742556)) (node (lf 23092294615075) (lf 8560262138234951729288) (lf 110621361578709332567638062) (lf 12885549120))) (node (node (lf 1302663) (lf 8707655931444491223180) (lf 119311441666201) (lf 141303419248833)) (node (lf 118207768879251) (lf 855785096552431766) (lf 140202699612319) (lf 3277151)) (node (lf 10805829787) (lf 35738154827808) (lf 7047028777) (lf 1409082)) (node (lf 810740302977712260) (lf 5436448837) (lf 62129856716849) (lf 123158724870216))))) (node (node (node (node (node (lf 1204357) (lf 14227767375) (lf 1204357) (lf 1204357)) (lf 30239724216359) (lf 7315628109) (lf 508967238280806448)) (node (lf 2214731785) (lf 3288719403) (lf 1008925627905638600) (lf 3187075)) (node (lf 118209782145171) (lf 104465886920854) (lf 1843297) (lf 3309933)) (node (lf 12819095707) (lf 1153027620231119024) (lf 132506789404873) (lf 14228488276))) (node (node (node (lf 13221601413) (lf 131955757547606) (lf 13221601413) (lf 13221601413)) (lf 6715398561535624495238) (lf 1958095) (lf 9445818464107209818288)) (node (lf 1204243) (lf 12819226791) (lf 68725718605853) (lf 3211535)) (node (lf 84122774184073) (lf 279256166205571098) (lf 123709890961617) (lf 12886007872)) (node (lf 53328528744465) (lf 117111478853765) (lf 1941613) (lf 16912908412))) (node (node (lf 9740205143287027277828) (lf 97318121824393) (lf 132506252353681) (lf 2072701)) (node (lf 99516071190675) (lf 106114751783085) (lf 121510733455517) (lf 3309867)) (node (lf 120407194837147) (lf 69823350956079) (lf 60480119693382) (lf 116558433779736)) (node (lf 123708011454621) (lf 57729796874311) (lf 1080994218401956012) (lf 647226))) (node (node (lf 112710479126669) (lf 1342130966965370923) (lf 122609976533143) (lf 1153061708313116862)) (node (lf 17044108140563) (lf 12416622757) (lf 53332690034719) (lf 3195211)) (node (lf 990879889489084564) (lf 864796144030826654) (lf 7584161895) (lf 105564391079976)) (node (lf 1351717) (lf 1695949) (lf 140203907735783) (lf 138551351017536)))) (node (node (node (node (lf 1335431) (lf 15435874383) (lf 1335431) (lf 1335431)) (lf 56628540137507) (lf 15906480325) (lf 141303419363565)) (node (lf 5436088337) (lf 3154468903) (lf 1794139) (lf 3252619)) (node (lf 7896026205551489900678) (lf 106115288719529) (lf 53332555735073) (lf 3309935)) (node (lf 1318945) (lf 1153027619828400288) (lf 131957033582792) (lf 12215287862))) (node (node (node (lf 1237127) (lf 131956428636256) (lf 1237127) (lf 1237127)) (lf 26940786663461) (lf 62128917192777) (lf 2072757)) (node (lf 10403094675) (lf 1450033) (lf 68725987057741) (lf 3326223)) (node (lf 119309428072601) (lf 68723839311901) (lf 9445746397716005191888) (lf 16107233392)) (node (lf 87046200935750735069642768) (lf 1630279) (lf 7584194637) (lf 109963377180726))) (node (node (lf 92919001325701) (lf 128104984289445) (lf 51132995510293) (lf 68726792364093)) (node (lf 86321931657349) (lf 132504104607919) (lf 139103322218701) (lf 3244349)) (node (lf 1286173) (lf 69823216705591) (lf 131407143297191) (lf 10469457948)) (node (lf 123708011454609) (lf 468418346611146760) (lf 62129856929839) (lf 15033172026))) (node (node (lf 918828892453707908) (lf 128654404575394) (lf 118761685827734) (lf 141304359002305)) (node (lf 47830836387863) (lf 34638307581975) (lf 105785658228184424664121374) (lf 3342667)) (node (lf 1302559) (lf 35738356162593) (lf 7047274537) (lf 116559507521576)) (node (lf 95119098552483) (lf 1794255) (lf 140203773485231) (lf 14362894422)))) (node (node (node (node (lf 873787397950718084) (lf 17046683727) (lf 873787397950718084) (lf 873787397950718084)) (lf 10847144912193109418018) (lf 15906480269) (lf 141303419363537)) (node (lf 11879456909) (lf 7449468967) (lf 14967070875) (lf 3326211)) (node (lf 13745439023113) (lf 106115288703129) (lf 53332622835744) (lf 3219847)) (node (lf 53328528793625) (lf 5167980613) (lf 1925227) (lf 13423247432))) (node (node (node (lf 22541129293829) (lf 138553901154406) (lf 22541129293829) (lf 22541129293829)) (lf 468400752277372964) (lf 101553901283135817486237712) (lf 1024107)) (node (lf 46730922074131) (lf 35737416572945) (lf 51132995575837) (lf 3277079)) (node (lf 7969822190145161576596) (lf 1423205656265465884) (lf 9445746396616225063072) (lf 11543969816)) (node (lf 106113677910169) (lf 1468229559387799623) (lf 139104396091627) (lf 123157516910646))) (node (node (lf 110512261177481) (lf 6789194545579406164104) (lf 50583239688212) (lf 2089087)) (node (lf 117108257235077) (lf 106114751766673) (lf 139103053652125) (lf 3244351)) (node (lf 51131384602653) (lf 96114251522628260181950494) (lf 127558852591782) (lf 117658213859356)) (node (lf 1335331) (lf 8560262142083443769540) (lf 69826438324327) (lf 17046683706))) (node (node (lf 1187975) (lf 130304007577741) (lf 119311441764505) (lf 141304224686305)) (node (lf 10256632915856673923090) (lf 34088551759894) (lf 140202833862871) (lf 3342673)) (node (lf 4228112407) (lf 35738289143840) (lf 7584161833) (lf 138549740404776)) (node (lf 95119098552453) (lf 1925339) (lf 9372026984762365821102) (lf 13422420040)))) (node (node (node (node (lf 4630814725) (lf 138552693194836) (lf 4630814725) (lf 4630814725)) (lf 127005875314855) (lf 909391) (lf 141303419314385)) (node (lf 11879587985) (lf 16040468655) (lf 68725987057755) (lf 3227913)) (node (lf 13745371906056) (lf 864792845495894168) (lf 141302345490653) (lf 1409159)) (node (lf 35736342732817) (lf 5704818693) (lf 16040960235) (lf 14362771542))) (node (node (node (lf 40133852274697) (lf 139654889193596) (lf 40133852274697) (lf 40133852274697)) (lf 97318121824421) (lf 132505178579089) (lf 1040475)) (node (lf 46730922074117) (lf 11215908654132681310224) (lf 105181121517887267174711324) (lf 3326245)) (node (lf 1269787) (lf 35738356244511) (lf 6979878948) (lf 105563317338136)) (node (lf 106113677893785) (lf 8486466157489704943750) (lf 139104396091565) (lf 139650191573046))) (node (node (lf 1207006482650996740) (lf 8560118009301034123400) (lf 6308945942) (lf 140203773386943)) (node (lf 7822230220957885309074) (lf 132504104607913) (lf 9298167940976408625308) (lf 3211591)) (node (lf 121506572230797) (lf 140200686117039) (lf 7584161895) (lf 11544100904)) (node (lf 11208532131) (lf 8560262142083443769480) (lf 110621361574202983892762670) (lf 13893107776))) (node (node (lf 1433735) (lf 1062946280693907596) (lf 123709622493385) (lf 1157564759124345056)) (node (lf 100615985504407) (lf 104465954168998) (lf 140202699579551) (lf 3318163)) (node (lf 10805829783) (lf 106115691389105) (lf 7584161865) (lf 12886310976)) (node (lf 1368103) (lf 6241787981) (lf 62129722499121) (lf 126457259802696))))))
set_option maxRecDepth 524288 in
private def p2229788 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x107c20a45f58f921f0a028c48300a1177e2b0853c83ab0e4c0ea45dd861e22ca2edc41f0bb910de20c843689e3107c2ed44ef883e177a224c41d09e110e620e84ee886b106421a4427883210e214fc427053d016e016805a88431084224444b8842112a086c02f021904460178110821700bc085410f805e043a114c0310451140e21385f4844f00c41134425884a140a1d4c39107510eae1c883aa8be7109c2f945f7884e17da282c4250a0914062128500877f0e4c1df43bb87260eea1dec3930779224601788909393233c33a84f911f7199c47d8532938f17442a449c58cea13dc29849c381e2117a4a9c3b912a51aae3558074938318244dfc5c90cd11a263448002937b013412b49bb84da09ea4dcc5c90a9126de2708668936b0e641e548b9813e22e24d9c107060126c627c85330c36199a4d7c2db0592020a43ec05510f91b9e13681e4882b0f942ed86e70e2e1c22037c05312fa04f420a802300dd26b60848300935700bc0188306935317ac31349a7820611aa4bcc7c912f126962f1866293471024209862693430c741c7499f8b92180235ec6bd00e9267610181dc835b01d40d686bd8d4a1c5435e499b928e1f3212ac25507b123ee21485c90c1111c61dc847086ab0d5447d80748d571c343554999863a0e1243ec44510f922262e08626875b0e441d647c38f8622243a749978b0e179c31444dd829e13724cac5e30b72189a4c9c8cf01060b1c1c54991806a0f7a4c7c3b908d126360c580b291970c0417f80ff1195262e07d81329313087417f4987892611a24c2c40d08120f5a4c1c35b06b2020a3ffc33910ed1dd63ff85850ada1dd23ffc7ff0ed522c616e88b093030d8c1b2808292ff040c09d497d80a602924bdc42f0c15137e01a823889b7137c1f584da92f31c94041497787421b7638986dc92eb03c408f497380b2097a4b8c0e9023d1a7e389869e92df18ec3e0496d8bce154245ac30f116925ae168838692d30c5417546ef8dde0f924b3c1ff060d259631787a8916f0c0c18082a7116d258e4aa883e92c315e44a5495f86760dda4aec7a912b725544acc62f107d255e19c830692ab18ec3eb495380b20f724a8c4ab08a5253e1dc8550929b03b4074868e92970e6429d4949885e0f3a44bc219112d251e07882f2928b0ec42a5494385ae0b1c0414857857e215c03a46a78d4e01d24a0c3b10a8d24fe0c4814c927b082c49b493b80ea1bc438a86a492730ca4447493786760bc249ac21f05fd24ce0d1837c926312b4229492f8246047401e868a925b10bc28c492b820e0c0a433c32910cd1ba637483e490cf066c1bb46e587ca219c372492983520472484c16b01622422492c4ad1249249e1cc8454924b0e6422b492382060c02490c0430245247e081891d86260c0248dc2af0709246616f862a922f04a412b49158b1a18aa375c21905fd1a4e1f286930dd5244e0ff854a922301ac141468b81d203b400186890d161a9c03a890f840e0d2c178490d8416152a485c2a103c609c2484c1850299241e021811e920b039408e49038c120f2c2e483af0ab52406081830290f70e1c1c7836110f523fe0e482dd06360e3247ec07506ae23ee355870d0db123e62a7825a91ef16dc31048f58bc21542479c0ff01050b36166808280a301441d383dc91e30b8c167808291df1114041429f813e0a7c04146878d0e1b941f248ed8206230a475c5d109d2196a474c2f305e203cc108820f0d1d07561df858b077507460e8807903a9239e2cc853a91cb0f3404583ca91c70ee423948e18c5e1ce246fc6e707c9237631787e691b70cac3a748d98cda235e27b866491ab0d3c3f448d383de0792468c6310edd233e1af83610105233612f81df04c1232e10e8082919307d416a8260918f0d9418048c586761e42461c3b908dd230610c8302917f0d7433148bd8ac214fa45dc01707220e4c1ee48b5843a22d245cc29d116f060404148b586b20bf2459c2cb043a097a458c2cb010522be1978650915b0ee42ab46b98e2e1ae2455c2d103ea0c5412b48a98906032409c48a7895a115a452c31906361e4a3f6c7ed002d213e3f58729109d228e3e18725002d1f9633687e491430c5c18c8766913f18bc318881e913b0b7c314489b8ba6172c44cc07507ca1a9c38b86e6912f0bfc181818b0219225625688938346144a448c1850162042a447c19b06f9223610f8556911712640c383669113134426283f88fff15bc3ff422b86ba08aa443c1c9071d221625c8452910701d402486a50e2a1a6a440c5a709361942357c6e30d3301d434c86ae90ff12cc289487d80ca029243dc1c3010521e616c838a90ef082c178422b86360d8416f808300a608aa43ac39508a921ce4358855100521c6141827f03c209c2437c1a906ed21b6223853290d718bc3cb486980ca0a0a433c6870e0616d2432c1a306ed218e18a83868d1f000c03a86890e2e1a9a346c0030d1e1a32430c07900f60d9a42fc39d10bb000c1f2868d0e261ba2115c25f04c2077c115485b888e0b84314485986360e3a160c0750582215e35287150d91215631d87c48b2707d42c948538ce219920dac1c5036a020a428c5eb0cc5213e0f881f9002d21362c4821f04bd212e1cc845087eb0fd400b484984161522423c0f108c1211610885d30a91210e07a84eb08bd210625084e30a25) (ReplayFast.packedGroup 6 0x8f401e828f8c8a0a3a32ec74b0faa285415c89390c8a17e41b486850a0e1a0415c88131472138432e84f710521acc22f89c301ca045c3de8967047528d628382b9091e13d451a8a3983d607a451c8a3b8b5e16a429c86ef0d2e02dc22a4a398572180c2e48669067227fc1bd84bd016e046c346823b052e1a5249dc6030c160a5c49d8434946b27ac3fa8237047a00f4147c8090b5e1ab437986a7086a0a3a404c60313e60a5c35344bd8c06182c50984bd08a5024e40a80150016004c38d407380e6024a38ec065119d105e404871c8127227c3ce407391c2024c51380730c5e105c32a49d9887a14ca04bc0970ca9171e2208532882f1e9404bc5bf0ef501ce320858100e602d405e85c70c5e1ea43a687a10f361c8432a816d0b4e28d420b8793012e17242cf86010fde10a427a85328b8f16042fc862f0e421e6c3d4874d0caa05b42d3841713b21e4c04b85c90b3e180c2e382af00ca233c1c540978cc622fc467831d012e0e3a51bc2b9146306a41be40738c5e160432a85a70f5201cc51a8793146e17245188602946f198445f84e10f421e3c27b89c30f3d28d62d382b90c161e84214853309ea28ce3bd85c30b761fba039c7a913b21e4c0398a31855e02ae1c7838b06ba0c72039c58113b21e4c4f487a90c16180c20c842b0b9222fc51985cf0d5a01cc05549d98b020ae44ec8a30946728cc0cb811d01da1e3a519c8cb141928c60d487a90f2a0ce433140938126289a517c20305ea045c11d4a2d83d214f2515c0cb01b2228a514c33912cd286601e8a18944f18bc3c8409381262382512c1a10a3121961948864944708dc00c823a94430ca44994a1f8d121a3435385cf0dd1024e3178092943b08f408d837a943710dc28c4a19834a048a3f4c66f0cf620ca3f2c7e50fd1285e20c841f0c11285619f81950f29284e1ff83fd08ad12f625e86f90d56173c3494a1183520802507c03902450cde1598295053208dc29c8602852710dc0a086f284c70cf41bd42018832107428b41418c861ab2055c58105260acc4f486df08aa1ae450786ef028202ac30186970a72098c10081dc85270acc021842f04760a3e14b8608815727a435c86ef0daa1604159845513ba114c0a086090c06143c29c811d046e0cdc055828f052a0c9a0a0c9e90d7211542c082b30dde1b544ee84530532174c149829705e20ed411b85390c160cdc284850f064e11740a0811c941f00e400f823c941b27a435386430d721ab2505c42b0952144235cc45308061152359c45508a6100c34986f9097905064f480ab01f21acc35c86ad028212a445383fd0a31055e0ab845294130abc11b40938c82282405a80bd016e02fc3cc87a914021d34337866d0cd60c843d087a503520ae40b681670ef60dec02e806906720cec19e833f01261e3c353868903ae1c4c0588300941328041b483210f5219b433587a10f4a06a415c811d01ca0dec19c833b06021e3a503c195140b0cfc1bb4a0385620cf41ba4a018f5219bc3c949ff856e06941bd49fd832a05e408e49fb8922114a4fcc1a7012700f415d8433012527ce4f58541073a1ab23b6c76d13e527de0fd82ea93eb16bc37449f38016005400986da933f169c4cf49f186b623c24f7c4370a2d27b6157838e81c302bc07049eb8b5214f24f4c49d08a51c76005871c93cf0e3c1c4835b1285279625284528fdb07fc07283068fbf1f7c3f6476980161da24f1c43713c31a1c37847ef8f361fba4efc59f0a051ece1cc83ce8e2f1ecc00a800b00261c5a4eec0bd126108a6153822893b7127425486ee93b3172430149d7885214ca4eac69513a71b841da49d1841615942a549cf8afa27361cc853e8f03002c3c049cb8852182a46fc5bf0ca9232e01e88b3834e048a3fac0430b0608f23f9c123023a00f44a647f1807208e2056c0e901591fbe00a801300161c4a3f6c0150026002c38a47eb93861f321cdc39b079d1f6621588988f5b05b40b480cb02991e5615c837a8f03005400988a28ed3005400986fe8e3b005438e4741840e1d023a8c4e10a251d06101894c8d5f106c35783b68223061405881108e67111c33885368e5f111c338862a8e5717b42d2472985a20c6c1c2472780aa1114052471f809a0292253c651094e12ec31b86e88e3b004c386422b86be08aa00bc72f002d1c6e39887688e331c643a047178e461d4238ac7270e2d1c4e39087148e1b1cac3f647058e5a1c4a37fc71b0e191bb639987048db71c7437f44238e3e1bb21fcc7290db5075621181d4872700cc1c943bf88460efa1ddc42307750ef621183bc876f106c1db43b588360ed21d9c41b0765005600a83f88017002c1fc401380260fe200bc7f1002d1da63f980168e831d0400b47518f5a005a38bc7d9002d1c563ca80168e271fbc00b470d8ea2005a382c7f5002d1bfe3b480168ddb1e0400b46db8fd6005a1f9c3f3002d0e4e1c9801687d30fa400b43918722005a34bc6db0d2d1b5636d86d48d8b1b6c36246bf8db61afa35dc6db0d751a8636d86a087cb1bfc1f240758dfe01d2001c6ff00051a4638686908d831c4c36046b58e261ad2358c7130d611b8638986e08d5b1c5c46f46898e2e1a22354c7170e091a9638a86a487cb1bb41f240758d5a01d2352c6a500e91a56354807480071a5400146918d22000a34bc69700051f0e18988ca882b)) (q (ReplayFast.packedGroup 6 0xac41a3837493f324e43258292927327143e5829312721f4c4fc86350ca21f5c25586710f9d27e64e282930f961cf4404c7c7145a193431b86390a76114c00e839d1011039e0ca80e693e328ac451806902d927b63e48a2b02da059c034806b114605243c049398f821cf43e382b90c0624e44f0c8750ca20df41ba86370c7212d40ca8299113124e639e87c10572182c3e3864d0c6e18e42288453003a0ff405b893893930e7c0f5853e938b18ec14949b1858608ea49cc6e9145a1a3243ac2b70feb06941be47b3832e03b4090471d8832107428846818832107c30043e3816a21d2149c05d00e5098e19c8376815711e429840738eee18bc3b0405d8af60a4c039881f0faa098c02e864101550d2e184838f13e20e22055c7e70e961cc440a8813107e02ac1a5807102de23c41f1828f071602fc3de8339073502ae3c582d901550d2e41f87e70e6220544098681016e02fc14787bd0e3a20c41a58085007a069c4678121071603c415788f1105208ec27f820b0cce179c41b434b87360ce41a5838b0d2a0abc517868c8d0320fc3f385f910260a3c3de871d1062232c34082af07160ce417882890d4a1d0636482c28e3b1cc440a868b0672233c4a3886d09ee20a2345c38b136223c2340c7e7051e1ef440988cb097a0e6c1a58a3887370bc43a082f280bb19043f3874b103e20fc1cd80b5017a1e9c3ad816d051e1ef4345805d0d0227ca345c731102a0abc1c5871d0f1501763d380bd0eb60a3c3de80b502da017405f80b71076204c517868d0d1627e43d9883087371d2c3f3883f0e6220541cd816f07c61e2c4a180aa87c71a04147811d0f7a05cc179439b907e20ec3f3874b103e0f8c15780ab05760acc15787e7107e204c4f68a0d06120e2c41887bd06720bc44a382f3046620a43a089c509ee11e4299880308520e6a1f1c81f0e9620ec41f83e3106220ec3f387b30e950a3e1ae828e8f671cc440a88130f161ecc04282d707160ce41ae87bd05e60bc425e87408f6727244c943e38f4e27a441f87f50fcd0a3e184838884c701cc3a5881f05261f5414783e304c601c40ca8a43147e1e2c05e875b016a05b403582af0bf224e441887b30a66265427a8092927302fc05b88130c861914526868d03d214fc1ce89e11435098e51f874b017e02dc4098a4b0e96098c41889390f6614ca49cc4e109ee20a422f89c301ca045c08a87bd047628a41bd42638e9602fc05b88130352098c1bd833906761ef4522803d146a04821f1c073103e0a4c147874b0faa28641f189fd032a290c320811d02460abc41f80ef046a08cc41489210a7e0e7449c851710621ecc27b85329273200c2fc8429086e265c37a883711f71b841d9854a87c701cc3ea864100e6207c3a58293051e204c3ea83e3106220fc50c87a70e6220543d9853311f60a1415889390eb6255c3c547b38852110440180430f65255e27c84f5010601943d648fb902628e21f1ca19141a0ac4131428f8e961f5441d82b912721d6c50a87a710260a3c05a816702da01743c5806507c620c451f874b017e02dc05a82b90e62205440988fb01060a14522803d034a08f411d812103ce07fc072895705d523ee27c818711f50f8e05f80b7057227e41318a44851f1d2c3ea883b10260f8c15c828f097b00e40f5823c851f249c50c82b91272285425e89eb051e08da25ec2b903d2191451d84bc94731a6451bc6430c8a1ae437743e3835228dc1918794852715ec1494325847a076411d429380e6207c3ea83e3107629043a58a39052602d405e875b02ce05b40b780710e62205419f819506ee1e2c035806500d2020c51f878b017a1d6c05f80b71076205440986711062190c3228325149a1a340eb81e903ba1c6c29e82050292004c2d3883704d61caa526c6f50dd2286c254845094370e741cc844f14350a4e038883b1026190441f86710ce620c43f3819713d227f449085130a2e0ffc1494a43867e06541bd4a398f4e1d2c51c8a43016e02fc41d88131482292e15b82b11489292629f8265148f0e742da4a439076290c41d88131482232c1588a0c947320ec3a58a39148602d43a58a47007a069c11e823b0242079c0ff80e505d629044abc36913fe255c18f4a47817e02dc4098a451482098e0d48262948b1a6434a868d03d214fc3218645073a1bba51cc83b1472290e4188671147d28e641d8813147229063f38673147d28e646581a906f60cf450643e380e61e9c03983e30f151a2e34a868b040e0bd251ac7ed04750f8e039874b103e1f541f187e7147228fc40a873102de250c33a86811062065c08e80b5017a1d6c0b68065119e0e141848a3494731f5451c8a3f8c8220fa51cc7e70faa204c33a883114720acc15d86950d4e283405b80bf0d1a07a451ec64512cd28e633a88310faa19143fa4a358f7a27ce1a682f28d03039407686810f79259e4f589f30b5e1ab2404c0b710b9039e05b80e702391fd640987f513d608dc11e81ff007a20242d786ad0d4e081c3de8309125f0d7417f47f5902607ac0f48a3b0c1610cc40986030c1610ac50f80b708a6143c497811d0f7a0394340c3090cbb0d7418043e380e61d2c3ea881f057224e43ad85f906d21a142838681142a204c51a865d0b2e0f8c4f58093147201ac27c87ac8cbb17e41b486850a0e1f543a58a150572204c32e87f5046e) (q (ReplayFast.packedGroup 6 0x287e20f8a1e94e7080453c43378aee0cda2e6c41f0b991f6620c87d8947f107451f4a2f801228ba44bc011112d0176116805c916f2a8c45b48ed88fa23b22b5c2b30ad524462e08910915b0b4c45648518ac6252a3f4c67310a11f962c38a728f931fa43f247818cf2237a0eac7c90f0100ce01981d4877f00cc1df43bd80660ef240cc81900162ac255bc56313992ad61d888049567169c3284ab19032005400986ec937b16ec32a4607811e023430348ad83ee26f206dc58b1159033606d80cd0e252abe0358870877700cc1dd49f1930626b404145698ad227c22a5c5630a952ab60838472886310c428b49458ac62512555c431079d2aa6274845c954f0c0c0c582fe89470e3c1c3835f09452a962628498954700bc0188302821b08741b182fe809b0b4c02681f704c102c6058810c90a30d7c4284aa18b5a157e2af853c953f17f42a44a9d8abe152254dc05904c12a6602b8260830b190c44c410d830a043254bc0d30906116254ac4f50cc92a4e2f0855a8447088c181402180420eb23b4c96f0fcd07f6003801103f91d563aa876895230ae41ba45598b160ee42ac4a8f87e61c141c9802f08e526ee2dc89ba94af295c17a4a8d843e0c0a545c1ff04ad2a2607d8302950f10bc2884a8586360b74165898301060c1607f8304950703ec4544a81820611dc2374a7f8b5a1942272c49b0ca9128625084e50a2129f618980ff027529ee09e817f027129e614585190a2602440bd86948d831b0434a4a77851a0a242a44a75850609e42dc82708947070c2514a738bc2253a538c5e10aa529b61d7845c92230b5448843498692289e51387d486930d242b987d2894706cc0414349869215ec3b2434986921f043be87eb14da157416a84a306160c643d5873d0ac21f4431a87d70bce25b44a783af108e1f32392c6310f95128e3be87eb03ea0cbc3a7855d04b20bac515821b0ac21f421a4ca6d0aba15842bd87d10eca1f243928a71094611141a48673119e198a251c2df094618a2538c5e7069129be18a879094db15e43e248ef932e299c4774a6b8112022c3054859837e216251ac35d07120e1c51a829e94d313dc338866094cf179c330818d0cc5021e04580870a2d29960a38498918f03fc4634a6387621172530c0bd08a5297e16a862294bb065c0904a5b8df610e252cc1a702411a3e10382030d1d295e118811e94ab06a4529c4ab0a2529461d88460949f047c526c0b7017e1a22525c0b7023d24e649c8120948b0ff444c4a4386ea0df43ff834103562262520c2b703560df251fc4eb09c622621a3c4e1068d28d60bf830093eb126c229456b8ad627d22eac2b50c6e22622e6c5d50b9a2262517c1f700d20a0c50dc2790b4209c250ac19d10fd27d62e986088ba317442a349f18ba225024f6c42f0a2d27862868608932718f44c949c58b5227d24c9c63f113102ee29f80350175243601a82af04ad1f6621987d88b0710bc2c1860881c706a41bd40df81be001c07148f385ba0e3a44bc30b112d15c61d88570913707e40f888a2868f0d1c33048898f5618ec3de47ff868606641bb47eb86561e42170c2a70552198a166c2e105991cae32087d481770e541ec4039807202ec09146bb8622260c17f8301044a23ca345c30d060503ae07780eb0d1d15c62b8890c8c9b0b6c21f88888b2717bc331457d841608ea1a3c5c90a8d0c7e16c838e85930aa4113428f873215f429d42758c16180c219842b113509ce1a78876815b15ec05641438ffa0ee441140e7835212ac28c845107fa10da056c9c50f22271439e83470526039c056877d0f96050c3e387c90e4a18d431b86390c921f5c22884530b66007405a80bd016e1bbc3a7869702da059c0eb806513e205144c9422185ae21a20a1c7c70c6a194431b86390fae12ac25a828f0f9e0f943d5822102861c3c3e985330852180430585c90566199c3ff84ee815b27143be89c50f960a4c39e82730c92114c0738451003a1f1c31c8637080a1bbc05b869703ae02d405e874f02ce05b434386f10c6a1f5c3e0887500ca27c40a285ad12f21f4c14280ad11321f3c0ca8a1a84e7271414986350fae18e431b873d01ce1f2c3e087c70ca212e425584b50f9e1bbc13987d3015a1df2139c2b913c2180a110c7c90e4a050c50a868a8287138414784f70fd61eaa073c9c50e7a1f2c3e382930c9a18dc31c864b08a6114405b80bf145a217a056c6bb138a1d3c3e0873d0f961f24392834704421eac13981f3063e02d405681d713921a5a056c0e7028602b2139c7c90e4a28ac4f6816d063e16e416485e304ea09cc22086230e56164a110c7c90e4a088451589ed02da178c03289810cc5255e27084f70fd508863e48725044221b44c08664844300443e4872509ee13e44ab810d06c608841834a2982e205e42894a19852e0a3411b4a1590da233a506c0ed13e527e62f1866090130f2c3fb431f82da0194175831f1302199433185eb12ad0b2629989950592255a055c4f701550d1e4e2873d0f960a4c1a3880909461f4a404c5ad101124e6177823a9013202431a86510fae12ac33a87ce894719cc1a4c6350fad0d1e49c89c50f821cf43e5829313f221d43e385ad0b5616cc3e983470c6a11443eb86390ce21ab43e786f30352286c229434790ea1f1c25584a30f9e19c43eb8347113206541a48376868f) (ReplayFast.packedGroup 6 0x2a8e5518b9a94bb03bc52e4b57865e2e320d7c419035d1b9620c86e4909300145ab45658aca21225b0c00f16c1254e23e8952958719cc5614b41861a2eb253cc1c914f12bae0688b4095b70c5c56d4ab98b7e2ae21d5c41107550a861508aea97a7014c12b4bd1873214ec2ff83ce979f160411d4bcd8c0618242008434979700bc084808297930af40cfc19f06f92f1e08a82f2978b066c05e811c978703445e0c2eb03ea1e2a5dfc3290fa92ef610f8b1893f727f44fd88988e5306943944bbb81ca11825c6c32b166a2dc45c6874e97730c945264bb7873215d429d4bab832a2eaa523c53f0b36291a581c01300162c0a5dac4cf0b8619525d2c5c30e2d05163ad80cb17490416082814501652a662c682cd1532020a5d9c05302792ec62d385de975f07c438d44b7896e1d7e1ce84508db71b6c0fa81f103f2108a36dc75f03f607cc36d4bad81f60c025d5c1a50d4d2e965d2875a97531ef41858776941f02fc5074ba7820e11b25d2c0d90e351616021858504792e8e31d873c97431e9c5cfc63b0f212e76152887097372a9c16682569733113c1cf888302452e5e343869a943f10ac50f4457873a115a5cac4a908561462486c123121a0dea325c64b14590106020868e97270c6406882eb03ea1e22492c2eb016a24925c8c0b505d52e3e0fa82ea971b0c640fa8ada971715842a34b8983560dec5c3c0910a312e16317879e950f13a4543442d83460cbc1bb44158fb213c420a8711085a1a625c1c6310ec127de31887a68dcb1004372446b81aa27da080c10108d52e0611d8a239446011a5bfc29705e12df619587aa96f71da45bcc62f0f252b960cc8ae48757009c1d54b778c5e2b8c3f345b18b620ed22a0c39d08a2101c2a042c98aae15440ef82c8835f023c0d74b63811a2d8a5bac2f105e603cc3474b73873e14fa5b8c78b06561df25b7c6590a9122a6189810315022d9446088a8940b06645024b6d816a249a454c8a901ae0e4a5b5c2af06f12aa61d88aa896d305dc22f4b67810e08ea5acc7cf0f4218ec5ac4b3786521e42395c72b0c5e2cda5b2c103027204dc04d88b696c7024428b4b6183de095c16282d301052d7e194874c96bb00140278b57058a07dc5adc21d04ad2d66317883096af013c0678b55026606c40414b5580a606f40994b2583622c925a9c6410f992d060628b408d170c0c10c8712845308a43454b518c6a1dda5a7c6410f952d364d782829697298c3cb426984d2079240cc3b10ea500b60168818969316f43f74b4790ca1e4238ac0c701aa1c524b1cb390c5e258c59c862f0e5718d43954b4581ca117a5a1c8ad0e252d060678712886306842184b3f8322067c34a4b3d8a260ffc24e86ac93ab106c4ea4b3b8c821df259cc7a9166f19043c84b358fd61e9a263c4c709aa1fba599c8ff163913fe27f8664923704cc01a891b047500c61ae8311006222fa594c00b002a2ca2598c49b0a25265e2228996950b087c54244ff89fe020a597c2e30c552cb627d8668965707240db808294bf162452f4b2980261c62593c341056a0dd2592c1bd01052c8e0808366964313140494b1f859a213258ec313163921f616d81bd10f9028e31080a30c4526b6041898113592c7655189810f85012e025813c9033015404144f389e6206258dc66d0cc12c662ad80330aa52c5e2c485e70aa922fe33788be962b0b7c1c34b138bfe14ea588c5730af22002587c16702d605fc04a81d2961b002c00980150e092c2e0ce8122931f11e44c74b098bce29a2583c66d0ce220ea4b6c58712d92c161d38458960700541fc4b018b7a10ec3104aff9302199433184ff146b17ac04148bf946a22fa018c02f00620bf2434c5a710d12bf62f3855295f71464248844891630ae41be43e787ce22c2251c3e709452b0e1f38ac2950b0f9c54249f187ce27c2477c3e711dd1aee1f386ba859b0f9c166434b87ce0d2a4f3c3e713cd002e1f3800a80270f9c009494387ce250a00ac3e70029260e1f3898291730f9c45c498187ce2602467c3e7119d1f0e1f387c2935f0f9c4d748b787ce22da478c3e711e121ee1f3887a84570f9c115408387ce020a0dac3e7036912560b2816d092a053257cc5ad0a792bde04e80a304bd2bd62bb853c95e7026c02d4a25875e0f321ffc51307fe145a3cdc33b06e90f9e1f3879a902b0af43fa4729857a0dea371c1ab057a0df234bc433144916c634b86e2897706fc39443e7902a18ec1f343f18b6219421f7c5b1097619421f3c3f107de0f9c0ea4af18d1e0bd2577c1bf07092bb6274845e8d831b0410b415782a6055a056c22d01592bae0f1822695d30cec4324ae7889e14fa40ac62f10292b960d5869895c712ac4254ae184160bda562c1f7158925a60fa896895bf11dc2344add81d20bd256dc0d105d52b6608c823a95af0ce41ba4ad584fe09e42d38ad383ce14f2568c7a505721d82567c34f05e12b3605b8452959712ac564c4530a7a02d40f382ea958f16dc32a4ac19582191c4444ac580d20a0a387c0750e1d2b0e1c7838905c6233a560c7bd157f18bc3c7425384a6188a35ec6ab0d6e03e2257c5b3095e19420d7c6bd035d2af60f981fb0e352aee1708306957317042dc8092956315cc3044a798636014c0994a59807a296250bc0bd1109225e00788968bab0af42ea493b942e24ea13aca1704e9)))) (q (q (ReplayFast.packedGroup 6 0x1cba1e2c0bd16d2066c40a845d111e0a2c0918455078a006c4588882892b19b433284e106d212541908b4506011256269866d0cc619942708721089a125422f864f01ca01ec5ef877b137a140a24ac4d30cda198c54a87210bc6147c3f741fb821218bc46241d18b460a94281410980c2022c19c83690f4e04240e885f90a4a07ec22f84e1092a141c4234495902a022c40987d50e560cf41b7c6990e02191421c41fb85da03941808307175207fc15c88b10b022b620e8c45b01160ce42268113107607ec1b78b0708be20c424484e1035219a423081210c2a185c2f383af006a07421b7c66504fb138422f41fb811620ec08482ed10260ce439580e502ee0c041838ba903fe15ec0fd86690cc613845838875106206a41ff851306fa127414588990c8623f20fdc5c90bce152441b41d187be20dc1d888028213022c04bc7bd06761f52030c061170a1cac03086d706760cfc19e833911b218bc3cc87a10352025c45886e30d3215cc3808109093a276c22489ed0b522e6429d4109925a144c56684490d7a04244f44097867223643d081a90f4a19ac04b4109824202fc44141078eb613444184061811620a43d386d706760cfc19e833906d2018428381a9020e17e4342827d0cc5041e19e833f067601840d4850701161ef44148339089a0da4089883b06de0df40848107092904260e884db0525041e045877710760cec3de882910260cfc19e8339055e0adc03a86a70f161c1c08480a7020e1af418381ff0af604745268a2d03d2291c0ee41098eee2af42bd889b060e0394084811d149a075c516871b0b4e07ea44dc89b00d201ac38d89bb03c6024c13d860f1659226e14182790b72242a24ac73115fe1994331807b09f6178c049806706fa0abc3c58ab910e10dbe409822d17b60c2c0868bcb010a0b041be427d8f7a1cc4458877717522f6c5ee86eb021a26b408385030e362ebc2d1859f06fa1e2c157806304f9018619c808b105220c427b86690b92235c58387bd10261134089889b031e066c0d2836f17561a9437880610eee0a4c2c0849b159a2f3435e80431772241a030c75b0e622f6c18586eb021a0424083871b028a26b4030849491371ef4458877717522f6c0728107023a2ebc5c848538d561bf44f48123089227b4441801b08a91b665f282ea8daf022c51340978cca138459880968d6b2e14414408b8c76022c3c84619883a05ca292c17702f6117a28fc43d0ce2198c2f5866509f2235c3d881b500ce1ccc5fa848a86af003c4514295836a1344436408b81161cac4aa408b8c76022a0b9c41b01f31174405408b8c320bb432383390e560da43e380f90f9e06a425581730692146452a84e102f6199433486850b92179c3e8854903fe0a5418388fd01ca022c0904173835228c4145817302f6294a0b9c4ab0e561b6207cc619067226ac323817301f20a1414c828b06ae0cbc1a48b710e9e0dac5ff87d286d719c43d88663152a019416d85e310e217040ea435793560d5c3e9857317fd0d5e22681130ce21ec446b86650cc62a5403c84470f9a13842f385e3111e11743e885f503aa0df43a783b100ce063c3e280ad17ea1d920b9c619067205cc0bb817b142e117c3a787cd11ae13dc33886690fa617241b587d311621d945ee830b0dd62f6c08681071796140c44d88a306fa167c2d18061055e09f43be40f98f8e186419c872b13560bb408988fd06ae02140d286d70d6a1ec43e982bd10a60d2407c87cd0c9e147c33485c917fd147e22684e10a4a147c27c845f015a020c0728765043a0c1a327c66509c213e422f808301ca2aea07cc45b09ee19a42e486090c06022c3278121159a03e2429c7c70fe91ec633886650cc613e451a46198c761ec4323833906d21f1c3d587cf06820d0c0d484ab0a3229542708853065e0d241e18619108f1a1433243c38852113408984890f9a03c4228884702420e541e183af006a0f643e246198e9e2dc4270834306721cac22d86650cd2183c30c85c90bce17ac2f187d110e201ac0ea8549091e0bbc10784491252293437d4853835212ac28c8a310c721144048863714891ec631d87b106721eac3e689c309c2214c4df8c0090a7270c27088528f630ce446b84f70ce219a42e48c0106560cf419f833b0f621fd43dd4c018fa61f1c3d5834106861fd41b5c36b06922ffe2d686028feb0fc431c86370baa1fd444c4bf5859a2fd2508ca1110192ff621c86fb0dfa1ab425a8bf88db30d5c5fc86d897f718e431b8899096a16cc3284bf98c7219442288637080a1a4a1f8c4b507e12fde31a881297eb015c0524b4d8af6114c075864f145907ee002806903f62d325f7cbef0f492fce19787a691930c642c688c897df19dc5f74bf18f460ee43cf4bc38eb61e9c18c8bc297df1d34269809697db0e64493815508a12fae31787a4919301644644923861a248a5f4c2f105e60844107894c97cf11cc448c8910931216e42d808297cb2af43c54b0581ae2c125f1c2b7033d01060158390807700ec020404b81ae012a5d7c1f9175d2f8631a87d497bf087c1834bdd861624d2546c30b151911c623c847097b70c2c1804bd988f20ef25ebc5ad176d2f5601683d8975b18bc3a645598f4615643cb4b9b8f3e1e8c3cb810308e12e363178b3692a7162c4a94b3d8812102c32a4415883e1052100c2011679) (ReplayFast.packedGroup 6 0x184494402f828600bc292851f01160fc42e387a1005e050c292808b07e2171c3d2861503361d340c7806115221d843d38721089a044c1b782950cda087c58c849509a6197c4c085330a62110c24545c785da0184089862f10761854548819b0eee185c44b814486df00bc292808b02860fc428f82ed00c21cac2b086190b8e02d430b87a5102a18541ba8195022a29dc3c8836f08bd185e317883b15221ddc5d48bc08b8f1494017808b0c320fc43918525005e022c30c83f10c5e1b5a1f8c51f0e560fc430a81950c3218e431b8439022a2ff422f44398d72249c37486ad0dc21bec1da843908b9022e28f8143005e018404587a1101a18bc4188615132a06540d2882d17f6179c1ba82b1177a1dca045c525028600bc030844d022619c430b808b052a179c330866309c20d8c2e380bd0e021c843d3874d11b2134c0da8733091629b44b647018ce2179c33084f50c5e1cc446c844704fa04545b588fd0c4d171e33885e70cc213842e3845d124e0ebc4b687968b8f19c42f3866109c218bc22e8927075e25b44014295906e18bc3d1408b8ce217e42928143005e0184395844d02261584045861906c61c0405e80bf052a18bc39087910e9a236426981b5010a1c442e34295817e02f40a186710ac2022c1b1802f0c32185c2fc80610e56113408987310faa1d6c46c8085052a1c4613e81150e2229dc1b942958e6206d433889f90b8e0a5459047118ac203bc07586990d4e1c4432186450d5a176c1ce854903b222f2380c5250ce200bc30c86170e0218bc391c7910a3e018443384568e0319c401786190c2e1b5e28f87d5118a115a30bc51f0e56044c30a818f032a186431c86370c2e117c22e81150d72249c4ca89d30dd1185e31c844d09c210e42e386fd09362fe2292c02f10161ad4292864f104d1496017880b132a209428f88230e5a050c2fc867111b226ac533807b0ff623bc4d78788828700bc0a1851f00c21e84411880d0f6e18bc07888310c2a06540d28bfb05ee0a241ba4143805e050c35a85250c5e1b5c3c745258dae1ef20a1c02f00c218540ca81a50c320dd40a189470e462fec3278995050a0ac43dd87b90ec619c42f38a670b12216a0a1c06106ea0abc017872d0c9e26545fd8827104a26ac142867111de1fea045c6650cc613842e4845f0fda1522017c0610286022c01787a50f4e15cc1bb818f033606a43a687a109a613dc336853316361954214899e805f00bc0a1872e805f022c0a184f70ce22c2453486650d6617ac0c580e5005e020c3d38bc50e9a06d4269886c8117050c04581430c8e231438086170e5d050e030862f0a4a0bb40a187310fea20ec5488777175204344d6807906ee0dd40c7819b03520abc3ad88310f1601940fa82790506168403385c48feb18bc0a185250d02147c41846818e6219c427b8b0914d223644fc88370b9217ac22385610a8e0ebc23980e5178a1d6c0e28295164214ca0a1c1430d02147c417880d0c9d1a060a1845b09ee0fc4340898f16221ff42d6853b07321fd23fec81113562002340c835101e193a1f8c0610ac218540ca83750c721ff42d683f10d0217523fec8111329050e22d85f912aa147c4068995105a26ac3fe814312d926ae28f8061073215e431c8451096a0ddc31b81a50dd21a1c37086f1076e109c1e5499580c2158430a8195034a0dd453b8bfa92ab149430bc4f716121acc3388a690bd613dc4fc8bcb118a18540c7886d0c7617d2292c62f0a4a1ef440986170fa9149622d88c50c5e1492494c615032a06945fd82b106e924562228914921311c440148fd95721e2a46cc9810f611ace3598472918b066c30a46b397b211b222bc6430c8a1aca205c4a908ad02ae46c84f70156060458d82ab06cd02ae46c84f70156218458d85330c22102a44dc4fb17cd181626984f5152a2c6c1b185c9036a275c302440b88161082447c18106cd21a602b83da8c9f0184327484783ce21a23fac06106ee06541ba87f710020ad43fa47ad89c2298a045c06106ee0654045472f8a3e1e82045c06106ea1e6404587a48e03018438087078f3e251c3c7470188b6149631d85248dc7019c0568447098a2654049406787d6134403387ac8daf01844a345c78b8e122c298464f86ee0dd40ca808a89b7235c27b87310cc20aac2f18367036a061c26d8aa50125185e03082f305e228341bb8375022a0a240d28a388c2b01841bb452580c20da43ea87cd0f8e147c3e7837706ea063c0ca808b0fa619c4534852511ae0aac0c3886112f1149627b86610e9e178c26d85f50932075228fc06110dd136e26889d881170fc431c85d480c31cac0458061078b259441f43238cd6237a190c4330a3107ee5af879080c3018419181fa82fb17244db416b89ae170c035816d04fe05ac0be809f03a5092e3f7890b00d6242418341fb8f2218bc0fd424988921ae44f741fb80c2022c19187d482132efc3ad40618e561134089806108b60424317879903f60f143d08489035214941be828b049219ac3d28815172a23f435382010c8628fa100c643040109263c7833906d21994270845f08ba145c07283af08520c0418383210496092410f83df16961e8a1e2c061021218bc0fd878f0f321c8419c8369022619b454a86650cc6138424a874d08be03941e287a50f62178c3f785bd06020c1c190824b048a)) (q (ReplayFast.packedGroup 6 0x1d8404587910ae61e643d0837b0e520ad400d80b5009202ac26b84c90fdd01263c885730f321e8400d80bf016e01841bd82b5055e2e5439487950ec21dec176844d0226165c2dd8ac501620484024849d125a144c273888280931e843cc868710ba1a6c0eb80490e260f044f6848d09c228fc5d3879e81632e54058849d0a2628fc0a040b1972a22645148179089e2c4c28b40ab8f420abc390811301d60fac07780b10b4e2edc05540b1958a042410e836301b62c3c0588149092e116c5968a8f054a234a084c87100ca020a077c4fd14c903ae07587ef06c6092c0b5401b80c20dec15a8b950e521e5407789fb0b522edc00d40ef93da006a075c7ef0b862aba06dc21d06c60c1a055cb950f32169c2dd87ef091e006c05f853b089e061451481210092190c5cb401b8246115400d80490d4228da045c77b0cda134c5da89bd0caa169c2b987210fde13d454a8b1b06c617240da89d70c01019e006836901c6019c0d480eb01561e82033c0e3029e1cac006806106d201743ca837b0e520ad407580ab00ce1e643c787a101b6283417982f1017e1a9c4a681d90115019e030837b056a1ca403387aa815719b426980ab0ca903ae030870680bb003407180e70ef61e9433588df0936135c264805c81cf053c5f740e38c5e0032045c5731479019e50880610c8e00bc19a86d10d5603b4179405d8f421fbc28984e113f10036017800d0212003e19788da801b003c3ea8813005e2cd400682ed16e2053c03083690226017441881a900ce1ddc3ca857b06f627fc50782af0562022c05b80e70242038c52e80eb0d4a07a451686430e0615042da40e7816e08d4119804301ce2b9c289851908a2139c1fe84370a7a1bd4372868d04ca0772073c6a50d4e1c0c3448a2d14920772071c44d02821af424d844f02de0a4c29d853f108e074a045c1a900c20dec15889ff023a022c0778a38811706a408e892100c20dec15889ff0f2a1cac0458a2913fa12a428b843704021bca045c9e912421aac35286fd0de20922033c1f506160bac05a8145120a230202ec00f005e2cd40068b7100c21134089850700ce1ddc04587950b020ae40c78195034a017424d845308a2046c50e823b0a720e741cc893a81171cc441d8b0711b201e40e282db0dc5019e0078731005e2cd40068b71029e044c0fa830b021a0bac0da81450432225c0f28aa7135a1a04136806700ca0b4c2e28870801f00bc59a800d16e2018419587c70692022c3b2800f13fe1f3c0d484ab01c61e5450782b101ce048451486a508a21bc40cd40e7856212ac566806103521e5452a804301ce114437a86f30de20e7434686a5145a139c2d586ac828328a435e400f805e0cac59a8b71001a0d240458765029e1134089800f031e0dc4056849b0bea165c56687c708a602fc08d8639064a217c228408b83ea0c2c17580b5145608644608aa701ca2d8401a811e801f00bc19583490f8e2cd40068b7100c21134089837b001e1d943ca89ff05621f4c338808b0f9a050405b864b141e1a2407586df0242117c2308233008613841da89b90cc10506017832b00c20dec1588a0f13fe1f1c5a6811c811719c40a784f714d2235c4fc85eb06ca17d44bc81c50159003e03081f506160bac05a8a2b04322432006c02f16e22cd4030872b001a204c3ea87bd001e20c40d48a0d128e0dec04581410eee283c16641418faa0bc41448813141a1a9c418822d058215cc06d8a4d03b228f206dc2f1051228344a38852811706a4030837b0e562e245b184a9093a11240a086fa801f00bc59a8b7106d200343de8061128e0bcc41480e509ee022c08c8143001e036c27b880308f211b20a1c83b160e136a06dc47307322892045c02f166a2dc400680610f7a1f544a3882909ee0bcc07282f10a0e204c0a7837b05121acc2398b0908e20ebc41d8b1110061ca41cc83cb011617fc0ec853c811728343538a4d08ad003e2b3857f121220da006c02f06561eac3e38349001a1d944e482cc801b00bc19587ab06920184226811303ea00343e781a9095629541bd851909c20abc1e182f301ca11b4239848d075e0ee41e883d30fa2244c12d400d805e0cac3d5800d069201841b480db032a06941b887ab12ae141c0fa800f0fa616b45e3860b124e284c04540db805e0cac3d5806106f600344ab81f5045a1f1c1b4800f0fa61ca415a80db124e115408e8123003603b4441400f829e19c448889f90cc207542fa85eb11150036017832b12ae0d2433286690ce217243e9800d06e22ffa006c1f5005e0cac030837b055e050c007800d06ad050e0348a2f054a09e2007c1f5005e0cac030837b055e003c06d87d306d601ec3d840db817e00bc19583490f8e0184394894705e20bcc5f487cd03fe045c3e880db17a21f12007c11d0246039407880350f9a13dc007814308e623e433442cd80c227fc1cd419b8732039a0a1c4f70d65022e49d82f0801f13dc23986690a9a1aca002c2cd05aa0034002800f084500be395802f12ca1cac0178817107e022c327883c811700bc395883f0f5200bc395881700c2022c3bc861502861e340ca81a5016a04540fa8bfb05d60dd4144830b05ee1efa0a1c72b005e022c3bc8817132a20e42fc88c50eba147c41986150f1a06540fa89110c7218dc21c882b135620144c787e509e5022e395802f102e) (q (ReplayFast.packedGroup 6 0xfbe2d683ee8e5b0c6c396432586360c9235ec3110d791b4619486d08e1f1634387472386361c8a07ec47d01f90976188825c80ef0c3c03b47b78c8e2d5a33fc4831609141e283867e890f141c24344898a0e122226cc50709b11a0e28386828d0b141c342444b8a0e112a212c5070849140628385008a6b14d45ac45338a662d62298c53116b114be2978b588a6f14dc5ac41cb83962d620e7c1cf16b106e60dc8b58837706ec5ac44c5898a2d62261c4c316b113062608b58839b07345ac447588ea2d6223dc47b16b111e623c8b58890b12145ac45298a522d62293c52716b114b62968b58888f111c5ac45238a462d62295c52b16b1110e2218b58888311045ac45218a422d6228ec51d16b113e627c8b5889eb13d45ac44f789ee2d6221ec43d16b1132e2658b5889a313445ac44cf899e2d62338c67116b113362668b58838307045ac44d389a62d6228dc51b16b119f633e8b58890312045ac46778cee2d62336c66d16b119d633a8b58838f071c5ac467b8cf62d6223fc47f16b11ec621c88f68f470ae455847a18ae618023bcc3b907791dd62bc89b48e3b12ac38e470f85be1c3a3b9c41b083e151a399c5190a26024451f47318b5a2bd2397c31708d51c86339872085a70b4c16280828e5b185c10e89171169156e5c88452864b156c1924555922a2ec42aa42558fd20952394c2d110c5129e2c68a9a87df15cc29d853d0ca20fbc253801f097225da391c1c917651c8630a83870392178227fc7e90942173427f4551861a29e42f6830080930c4c024855100b20eea388c7e901051c3e18d89728e0f0dbc33146bd8d7a06de0db85cc82af0dec0ab837481fb0ee407e470386521e6a380c36f0cc11bee15a834106f51b9621c85a48dc7108c33c82df0b6e10e431146d78c2e04ea0d2c1a5066a2a02368c33f03220dda051c36f0846198c33086230146063414e85e706cd042e085818b02fe0e2a35ec6b9070e0d6430b455b8ab6014c2f646bb8bda0e32125c35d04951ae61888389071e0b8c2f646b389361e02343c31b07060c141f346818626156a0d4c313043e06a214dc0ff010508ce1c4829b02fe027c041407780ee08ca12ec07704b904ae03b812a84ab01dc12a41e580ee0792327c0771649010603b80408c9701dc54c461980ee22fa2abc0770aad185e03b8b2a8aa301dc2a843e780ee0f9a251c0770945185603b8ac28c0b01dc4f844ff80ee13fa24ac07709290d2e03b834a8beb01dc4f345f380ee250a1c8c07707210fce03b83f28be301dc45d43f580ee0fd21f4c07707d117b603b89828bd301dc45c45e780ee26022f0c077119d176e03b87c28bab01dc4d7429f80ee0a7a2e6c07711e1171e03b887a845701dc115408380ee020a2e2c29b044d16c625586508b2f18bc3894543801a1c343188712891b163422288688403108c24641d98a8608020e8c54303a107160e281d8835306a40ec459195fa07622c7c54313bd012602481d88b1723d40ec4589951a07622c3cbdd03b1156e49a81d885930b240ec4223844607622abca8503b115564cb81d88aa7297c0ec4551963e07622a7c95303b1153658c81d88a4b238c0ec451f91da0762281ca9303b113fe47781d889e7253c0ec44db8fca076226aca7103b1128653381d8892b1aec0ec448f8a861dd2246c88d03b111c648181d888df230c0ec4225844a0762231c54f03b1086e10d81d887730ee40ec44578bd2076222ac5f103b111262f681d8887317840ec421f843e0762115c5430455108e2c481d88823162c0ec43f18b0e07621e9c5430a050f462ad81d8878715540ec43bf8aa607621dec55703b10e8e2a881d886e3150c2f9436f8bce07621b5c543077d0d5e2a185908693150c2c743358a860ef2192c84d03b10c2e1c5838905a20c72183c1550241022611b808904710b6e2ef801f0a7501fe0788aec80ef1c8431787310c7601da03ec0ed032e047203bc07d00ee01fc4bc40af815e067a12ec0590206097445a8b2a859b0d743378664854b014c58e40bf885e128454384e90962145c21881930b9a02fc304412b965604ac45a429580b20c6c1304249895a092212ec47d12fd095646784fe849719cc599413187b604c41eb40e7865e039a124c1930a2508ce1c7838906b60f9a0ecc1d9052908a6063898a84030c3400880fb04520c020fdc31304322f4c58e41e59286020c0328a1b0441076631d87d083a714e422841c58b0e178431141b589aa0e8c54b41a980b2162c12e41a580b211dc454419f892e24fa013c02708220eb207ec0fd08dd066e12a83d681cf2c9c1f7819b0686039a0cdc6370c720fbc44c85d5033d065615d823a82df198c0b5c2a30b490526078846113860bd44a382030416081c0bd89d5076a00f452786de82872834578414185760acc44c411b888a18a2084c4e908c503ae318873881cf18e41ba837703221752071c45f08ba03cc2d840db88be117407a89d4817f196c1458992816308645b040ab8c761df2045c30905fd019e20f870f0bb50186078882880bb0ebc44d4049843e2c5a017c6390dd10036395800d0f521cac006802f0fae0cac4ac401b86162e3a006c02f001a038c0fd400d801a00bc03380e3003606a43d083710ef619b42698bb501ce26f432a85a70ae61c8430287ee8037038c3bd8067001a01841b4805d0f2a) (ReplayFast.packedGroup 6 0x95c130821905f6187c099897d004610543198551078e1c6a20ac3351502105214ac313052a0b7c2534295852a0e0e16e83830bb50a5602c830302560da41898385052a095c1ae855d03fe141c3178a01138e1e9220ac0c9080f1c141fc8aa90dd9100e2498500879320ec41f88030ad220a21e3c63b11450d46396838486070c4c10f85570606095c029849486071a041ae8303064b07bc1e14303843e0c4c480868106ba0c0c07d849500f6155c192835103ee0f0e59d878c86a72be43d3435187ea17dc2a6434f86260e121a2c1cb0372020a198c63b0fa50b2e23d85b50cc21f44165853085df198433282cb8bce0aac44742158396110c29a41ad84361de20d0c5330a62110424540f3888214da05fc6ef0daa0cc2043c4410c4100ee18d8086800300041a7803b17c1021e16f838480ff0c5c57740458596185a01dc001069e021c3b28001068a0d3c3e084e900020ce41a2834f00fe021c01d8045063603ca022c73f0e6a06b43a4403b807601fc022800106a20d4c1a78345067213a432b85f9017e15f404784330936145c30581a10b4e0bbc1e182150e790f0e000834f010e1d92177c6830ca908563a784bb0ef906b633c82df0716063c39b86b30a250426450873f062a1cd2079c7650f821f4c33c8b148077021c03f804500020d441a9834f068a13a4079863f0c7a1174084808f035a0ed436f86ad07fe101c2588607007506b6218857f007504264ea87dd078e0422047c08f0a2503ce32c8000810f15ec03f804500020d441a9834509d203cc04380bf89d202fc06d410987fe144425881ac817f13a405f81ad13d903ce274807f008a00040798087810e1fc2079c4e906a20d4c1a286a50d9203cc22f845d05de0b0c11d83c90a22145c0d684b10fb903ce1a983510d4a1b2434d834513aa042417782c31701021e177845e80e31a943a04045800213a422f82ef0ac22dba01dc7650e7a1f043e9874f05be19e442c4001928e13a422f865b01ea03cc31f863d0b920bc422e81ff052e0ebc2a283c3082a157428880710d4a01d406d87dd0d361b0c20183cf00760114000821480e313a431f865b0c7a117c07a82f1052e11742a284150a22145c0ff85c9075e0f0c2ae863500e2021c0d083cf08061a4c37c8399097d023e047851080e301c4274865b0afa18fc31e845d082a0ed428886df0dc21ab438584070c1613c23f8c4e90afa2d9a363c67d039a0e322bec4e916c50f9615b857c85470c3c16f82a30cfa0e1a151c67d054503b607880ed11f61a52148c2f305e203a4101868884cf18dc3f885b307ca1ba43f686c7105e080c133829105e120be34681e913391fc631b8a2d0a7627243b9c39d0fd90bde3d9868e857707ac3f841418aee27240a0823703d22b7434682bb032a1a543b989e9093a045c228833705ed1dce3b9860b143e180a0a0c2bb0aee08d44f5882f13d2102c03e8140905f045c17a42bb8aee06544e487b3057608ec0f482b30d72293c3534195807a065215dc7b3047a08e415982bb04061ae4525868e8c0b17b44c486048d7719f435d482d8cfa0c7a2fdc3b10732298c23089450a8e214447283cb02f20a5c47385fb00cd209e25584508aa3031c07d8550904b03ec0628b55020a020a411c0cf018a1bb201bc2bb006e08f240bc56d12812056405879c902713d438044178986133c20b4593853a164a05dc0bb04792046270889309ed203e0e7838e854717b40e7807683030a0c13d809503020a8a406cb9d04fd202e3e3889e90130ee44c348078baa189a400c1bb039e020a3fec4470a691aee223852d0d750a8e15180828f8f18ec3e546dd8b1a1f1a2dac4f70cc9096e02b825a800b001431444198986133c20c4401880216d21d0c3a10dba1ba23fbc26d0b7609ea265c5bb174903e626584c10e2d00be07c802e87df03e41f740bf81f202fa073c0f901cd1b0607c86c08feb03e44e2414181f205020a1c0f902851fce07c89e28fdb03e442e47e981f22fa201dc0f900750b0607c82c08fbb03e44c947d781f22dd23e1c0f915c906b607c81ac8f7f03e459f47a181f2215a3ccc0f913b5061607c81848d1f03e4347478581f2290a1aac0f906a91dd607c8a368ee703e451d439b81f20e6a3a2c0f912cd1c7607c889887cb03e41f2469381f21a4a356c0f90d591bbe07c86ee8d3303e434c46ab81f21aaa353c0f90d4d01d607c80748d4b03e435246e981f21ba234ac0f90d291af607c87f28d7303e44a6459781f223a220fc0f91105107621e85368837073c2f64419802600540058596881f1af435c43a988860f620b9c00d174503e63b9841f0f32201c20d841901f21dd43fb40f981f21e6440387bf0e3a204a07cc0f90f8605cc3fb40f9883610641ca87a101f215741f8880881f31f5c3cc8807081e0ea401087e90c5203e42428745001a1f7416c878481f3107420d83df077203e23f4c7bf0fd2204a207c7d70f7e204c20786210fd30dbc31a88168e3b1c7422041738f4211041f8841d02e60ee423c83d68faf1e843eb841e8f871e643e188068faf1efc33887d68f431efc40987990e3a201a20fc8110f7e204c20f84190f411dce2b087728fcb10f4265852e8f4316b43d047998c621e623ebcbf7102d1f4629880a10a5d1f3e27b89f88f8f110431547c3883610643ba47bf8c5e1e623dcc4f70cc1))))) (q (q (q (ReplayFast.packedGroup 6 0x7c423b881503f21d3200bc12b0082040c239818d03e211dc0fb83131182005c38683f303f2109437f80770bcd005e020810303ee005c189804f0482212400d818f034604cc06a874c84830104189821d1201006e00b8041003604aa0fcc1f7095a005c020872b020611cc0fc88110f5107e6408895a83e304ac0f88041031e005c00dc01b04c507c6095804102060c4c09d805900a6240410e821f03e2020a0fbc12b0082040c189847b1202087410f81e1116e020c02281f1831a0cd44d341e180a606960e5813a8257247c02040178082005c3c983130206230400b85890e2a06945b287e108f611f45bb87da82530c4c081882501662ab40c384970295006e18981031182005c094812b0e2a006c3bf412b8252005c3c941298626040c460812906520cac0958b5f0ef600c45ae8712825718bc3c58145003504a63c8862f0f6e1f52092c74d00ef2bac5aa403b865200ec3cf40418f3e18bc414863b0f9900ee5c9875680630c4c480821d1049008e01187830f2e031c00d4029858a2d6a011c029004600c440282a506260d241308783118e0b4a018c6410f8900a60148796804710c40114029909e00a4189803101aa0fe410c8aa280630c4c175402980a62c74395880480470f1c1fc40178046005c1268313048204a401d4017862600c44808031062609741f38017004604ac1a880e501f601dc0928041016a00a41f9870515da2544376871b0cde0e32020c12b024a005c03b835101f6039401883030046079c020870f0496101c0fb81f10f1101060958723062604f40df818f0536008c1a880fb024a010400b807706060dac018825d07ce097c1a483d90852112c1f583ed07d207dc0f0838d0cde146425684ab0eb507861ac837104de0ab2092c07702560c0c1b58031062609741f3825f002e1134011800903c207e42c6812505361c8c1ac810d055a0dc41f683ad08960f62092c031062609741f3802303de04ac1a88125070a0d741e141f98046005c03b812b06a20394018831304ba0f9c12f855d0606079c1a4824b03f211845768ab483f327343fd41f1956e2bb44024077825600c4189825d07ce097c18181cd00ee0d2412584bf0d8e19f428284930bda111c29b407783f207c40e6807683e300c4189825d07ce097c2c6802303e215740f3867b06a61e920fcc02302560c4c0e6813d00520d4407d830306d600c412e83e7002e079c0208ab707f20f642218382825700c4189812b151207e2095c031002e1134095870f090e0a8a095c02303de04ac018831304ba0f9c12f8303069212141c2833906ba0a543c6864111d61f4a11fc447069107e6011822d03f21b6c38941f983be008a018c0230626087411f8617048e00c20efc1f900df07dc3bd403185fa00c401182e906ba2ce2018c023043a185c1274017802e077c018824300de1c32127c23f069d090e00b80310bba185c0118303062600ac014802505fa0a6c07f810307ce020c1b5825f0e3e0bec47f852b090e1234127403183be008c18181a50062090c01481f705fa03943c48a510f05077e011831303be23341f3825d86b60c12121c0310486120424a8303034a1c141fc831314a2039417e865d0829090e0188495060606942ee861706260d4453e80e507ce23341fc8a510e0900c618181a506d612542ee86170626120c0288a7d0be20f9c46640178606008c1898243002e09742c6824f0062120c54183c906a2039425884a7064a1c1457686ec864b0c9401144b1860609741b5848307b20c4c22185ed05fd0d461898350894f0c4c49743c9872a0c0c01181e7117900c600b858d103a008c0f383031542207c3e580310c822082127c36b005600a40fb8787090619fc253872307b2102422540178046093c18183130792005c03784b1005200941a482fd0496040c410881b15520734363813d0bda1aec4be44b180461c340f7878680df0c4c07d865d169e208200bc303092a12c400b806f0dda092c1a4438d86ba0c4c332838d0a020732037c303004607bc1a4824b0f19005e258849506060cd454083c90046005c38281ef0f11005e32b849506060cd45408023049e0c4c25d81cd0902129c53e80d300de0fcc28284bf0ad2005a25fc1cd0d8e19f43fe85ec80df0734011824f06060c4c0f783490d8e19f42f6844700de14da25dcaa9060512c61e48023062600a4253830300460d2412581f70f1a0c0c01181f7066a2a045548788894f0734240813c892b03ec06482fc8793008c121831315120f241fc843183de1e0a1e4c023078f07dc3c14351916a1b5a17ec313116a185c099424180460c4c12080530bda0bf2022c059090a04ea011c02300ee0114396424785f60e1201dc0530705008e011803b043a185c18983510276014c12383838bda0e121a8c03b043a185c18980ff05f60f9c1c2429b8c2e0c4c391829b026d00ee189868704ae014c2f68350804704ac1818313004611ec33a867d090a120433d8383070a17b4029825704c2086417d855d026602d41e48295078e00ec3fc881d0ad220821e3c635104500ee442803b0eba17443ac429596a620aa01dc8851031008e095830306260a5401183e705ba1a1c07f8b1d0c0a08641238133090e035c20a402380460c0c14a812b06260e142f6805306920982011c295060604ac18982df00761c8433c85ed00a6) (ReplayFast.packedGroup 6 0x1e4c2b0835d0f1e178404282e3067215943b0858d122a08ac2d387390bbe14ec00f87e880af012c31986610bd6012c33289f900ae07e411987e509821fba02bc7a7067210b43a680570e72017659a886e80af131c0da87ef01de09ba025c7010cca18b43ce856100ae01743c9825f00950176380862d0f3a1994166805d0f2e1e3c2b086570bf608fc3cf405d8cca0b343c785e105c61c0419c86610b9215943b0858d0aaa0bc40f381ff04b5015e380862d0cc217ac2e486650e9a015c081879304aa070c17182cd0c2a1e3c11f85650ec2229448a8b8b03c2194c02e423f866a11cc07282128207040c11f879680af1d342b08057050e1e4a02bc79f06d617840e182e3059a1e3c2b288170ec21e5c2468057088a009c05242878f3a1d3419c800d009608fc39c87970a9209bc1b2878f04220bcc061849b04eb0c8c029426f810621f402941038cd60da433085eb0c5a1e74006873908fa11b40818b2284471104111425f86722d1a11fc79d0cd603ec46f805281f70e6402ac49b08a1012e32b800d0e72012c24d84c3099e07843f780fb0f3e0dac228839504be178c33581f908820f6431380550b26020c1a2823e8097012c134c62d0f3909862df80528097012c33b85610cae0da4006873904c211043cb85fb0f3e13dc1654261801a1ce433b804b0cae09841a285eb0cee198433184f50bd20784313404b8cee1c04250836f09ee13d40f0804b05c2020c2238263900e014a130c5610f5214cc29b84f703f21e7c12fc5fb0f2d097600d878e849f07dc315424d8ce613fa083c4c5020d092e00a800b00260e4a123ca5905ed090e3fc84ab100509061d789d0820f090426781068483024c2698754847f13e429a41f9890a11fc0fc4233888219c42974223868a14d210fc5f500a508661d8834714c5084e19c82f283f716b44bd41f98f3a003439c41f785b2014a0f8c5e70cc907862db8b4883770a7433141b9862e073433d8388835b25a402941a5871e0626168805282ff0c3c30c895c82fb1cac2fd413f88ea11a209dc01b0e7104e628c84910a2d04de0cc81ab0d4d04ce24e8450814712841b7842301460f9c311412b894a1142094c78f00021e7a093c4e301c5049634782f4821b15ec105856513a22b741d986df05221a2414c81e905ea0224076403980721af2082c1bb053e0e1a07fc49703121402048c0910fe503ee33887ce81ef159c13a40db86822dfa06bca3f01b503560d58320819b288c5e740c3801a2e2451486950d621144229801d0152030a064c601051a1e8204fc637005d01ee33e8389013e0e1a024c48500f6015402483e3027902c61198386815705fc041409f8376173203bc1ff0a92087a037c4110359014e029877a8057121401540538c5e02ac3c54051885e160c0be8510809f068c496404d89ea130c299404b8b220dbc1f883bb07a10126041802d03960ea409d83af177500ae17d82a7010600b40d240298e560c34463895a80370c4c00d802b0ef600a402481e0805300ac3bd801b0396014c014879d062612143cb804916da04ca024c053062601e405882d3039603ec03b8713043e0134031804b014900c60ff8a8880571cac0154029862600a406b80c90e2600c402480ff0199012e221823e809300c401480d701921c4c00d8481062604ec0dc80cc806300a406b80c90e26075c00b831305da08b401a805900a6049c3cb8b1d04461ea42b183b114c613b42a58547079a17642eb839704261b14377402980361204189802900a600c404180ff037204da018c029009e0c4c10e877b006208740f782688053006c2408313027229ec07d80d500de0c4c00d848114f604f40e5808300521dea019c6ad14b500ae58e87a880372ce458e8033003600ac10f804a8057005c015801b01f6116c1b580490f2e25140ff804b80ee1dea024c0530626120c02883df0e26086457b4033802e00ac00d80ff01f6116c1898033009201642418411163a027c02580d5819a1c4a04fc48300b2027c05083d9072a0e9c45e871303ce07ea024c017003603fc072845b0f2e03543d28a510091035600d85f906921dec10f8b1d00ef03fc07d831300a622b405887128057006c07d831300ee00ac17d877b01aa2d0a015c0770036005c39587a901ca03ec18986eb0e2600ac3d2845f09c219a42e4877b115a07fc54e821e805701dc03d801b0f3a005c39587a901fe116c189804906d615842fd8797091a00ac32540d580ee014c00d80ff06260336058877a80ef006c07f808306261cac08687a88037247400d821d043201dc06a8b3706261d340928849019a020c082871281ab01dc00d8219043a005c22d8313166e1d343278aeb026e04cc02c848680ef0c4c00d82191672179c09280770f3a12b40d1821f03fe005c3ce85e700a6116c1b58339128a008c1bc84510a320e54214848d07b61e942ae8a9e80ef0c4c00d82191672179c029821f03fe005c03b871301ae04e424189450f2d01de189801b04322ce42f381250346014c0428791002e087c19c811305da029c06480b3150604fc3cb8a5100ee13ac07b86b70d560de4143832680ef21fc020c62d0f4d00c654487128037006c189868b06262a2200dc31300362ce200bc313008207c423e8017066a087c480401b8bce22b43bd4017802e010409583131256087409480c70062)) (q (ReplayFast.packedGroup 6 0x2c0c27b87ad161906ee2f581bb0c4d086617786770e0205bc1a9800b002a004c1c987df0616068433084690bd60d44111821916050bbe0d0867705dd0d4e0d0867709ea130c177c5310fa20bba0d0c2610cee068428d865483e30dbc13141a182de19dc3808353087a111c220852703e2068423d88730cca19842e485eb0106061c24c88171619068633b83530a4e14b41aa85c90f7206821aac67706a6149c3808441066a10f40b783550fbe1f6c40b889b0fc50d5633b870106a6110419a8527087a05bc185889b06a619dc293852d034318b40d0435396f20d4c33b870102de0d5400688e1090a11ec0e588730a660d4410cc56d04310d560b7867704c218b420b865486a705bc20c867705de14ca0b7c6770bc619842db85e30cee13e413184f90b6e19dc223816f01050d4626184cf1619041e0a78106869f0b4c0ef807e81bb037410f4347868e1d9a1a6c777069318ec3b24347801a2342198c0b501a2114c256821e8623204c4ae41c18382087a069c0d3043d047e20f811e8607069c535812280df11f4037424d890a016412642f5899a087a0e3c1c7043d0b8653787648597143c1e742458606091417042218442118215dc5ad159101be208805900de03f42f8402f8af600340174127824e1fb214fc6450ee614fa14cc3430e3909be14d86dc84530c34114424d94fa0126024808280570c34014892300562402110c1790065087e5d6875b0c761d3a105c311043e185c1ac82ad070d0796155834482ef0bb4116895d022619cc0fb817704160884251831d04de0d842f0835f05ce0792110c24d06de19cc1b485f90442178433384e1142a1d4c3a78585141a243c5b18070844317e404282210ea61d3c2c28a0d121e01c2105c57b0532010c105826f0bc202140f5839a84432854270870083cb0dbc33981b503ee08b40e182210b8e0794151831d0c62005405684930e0109be339870684170dbc33983390cce13843d983690bf2082c5b1826e8533093442a420b867224e40c7829e82ef01842b7856503ee257433985c904160da443b82f5067205dc14c838b0cce0d540c784e1059505d60308790821b15ec086820b0575056e0ba815a86571d2c006881e864b1a340cb869486170054185426d84da1692191ca2913e50c8605c8452863f169c516430b8026002c2a1871880a7132c0294305901a014a181c7f700a506060c0805285fb11ac02942fb8e5e014a169c2d300a50bde394805285d3154c02942e38616014a0f2c1e500a50b86373805285b3232402942d79572014a16acad500a50b464dd8052859b29d402942c7863e014a110c22100a50b162f98052858722ac029406380c6014a135c26b00a509de13b8052855b0b1c029426d84da014a034c06900a50a96438805285030a04029427f84fe014a035c06b00a509ee13d805285070a0c02942a38b72014a0f7c1ef00a507ce0f9805285370b54029427985ae014a133c9c9110a02e431c8266805f12ac31b875f15c619442288a410c7200bc3f98539073e1ab434f8519026e011c158823c84e702dc4b84257884214d211dc2ab07a507d60fa805283731e940cac62f066220ea032c06500a503b612b825900b20d2203fc27900a501d62198609011a1452030c20b0ade21dc19c80750372018407682a500fe18ec3ad407f80fe18ec3d340ed927a08ec3b44061927a18ec153820b159e21dc31d81b9067224f42b285c900c21e9c500866280c301d418b856f04160bd443b834d00c206542568453016a039419c893d0aca0bac48d81e7031e08dc0768272832b0654134c62f04d108ee49e8b78832b18ec08cc89f0f4d01d61058acf00ea046431d883e8233082c567896500eb21dc19c893d0aca172403a873f0c760a8c3a540ed8bfa146203ac56f0416018443b834d06720bd4487893d0aca172411681950cce1384076818f034e046403a823b0d9a0b0c2fe82ad0a22191c24d829a81db082c1a6851707fe0b2c07680750d4a1b343788437008626c20cac877067215942e489b700c2082c43b834d06720bd4487893d032a1da433982ad0ade21dc03082cb07fe144c10582f5121e1594076883b093e0b12165c03d16c624e2162c34d0b3a1c72156c7690aca082c2b782ed031e069c08c807504761b3416182af045a17f4288849b015a18c44cc41958cde2de2076c20b032a27b407642a58aca1724151c66f0cc506e631d820b159e0f12030c8770672082c567893d0aca172431d81b9078a0bd456782a30cce13dc03084f705ea238407886b480c301843a5429b8c5a0a4a0dcc63b10ee0ce41058acf054a0a6c41f81b90f510a9e46e8792854b24f41058acf0c7621dc19c85650b92198c151c7c90cea1f9a14fc87900a50a7602985f307150a6e19d88d4852b17540294291839a0c5c146c82d00a50a1e57d851684e708dc044826f851601c203fcadb00fe079c504425f84e61f5212dc6990ded09564b58052847f110c24542338b76014a115c6770ca9084e3c0805283f3170402940b181620c020dac64d00a5040e1f884f281df030c179405d8b86014a02bc60b051a1802025c6610cca1c042e4804b00ae1e5c19a80ef0e720ce431988170f3e11cc09f80e5020601743c9410386ba084c3c740ef8e02015c3cb8335009619842e48633102e2b7c3cf40578e0219842e4866500ae) (q (ReplayFast.packedGroup 6 0xfc40268679081e080413083510caa17b402d8083029e0f6c0d9861b0715000631680fb07e2013433c8b0d00021c5c207820109120f5c1ee844500b503ee316886b01f6013440a83f9095a212c40a43ff865619521fdc31b037e0e3a1fcc32b042507f60b2828303fa053207dc62f01f50fce211891883c30dbc32a40fb8f3a1e5c0f0867901f6195208dc3f102350fb623a835508d90f8e0328168810f0fc404343ab875605b21e9c0d305ea11621e6c5a105050f261578a8a878f17241ae43c5867e0d8c1e8835507750f0e2708360876b0194052423b86c608ec1b0428985120d821d9c2a304c50e9e10a835e843f172440b820e829f053c26c406d829e01b20a5c14f0295037e0a780de82cb059410f416982d2087a1c6c4d3043d0e16268821e8707131410f41b18362087a0d9c1b3043d0196032821e82c3058410f416382c6087a034c069043d033e067821e81b3036410f41c38386087a0dec1bd043d06fe0df821e818b031410f40cb8196087a068c0d1043d0dbe26b821e82bb057410f415f82be087a0a3c147043d0d96334895c86c719844ae43618cca25721afc66312b90d76333895c86a713e44ae434b8cea257219fc44912b90cf627e895c857b17bc4ae42b586c22572158c35f12b90a7e1b1895c85130d944ae427589f62572122c45512b9088e1ae895c842b17ac4ae42118bc62572107c36f12b9083632f895c840f19cc4ae41fb8cde2572024c345009103362c080cc83df07bc12241ed896a1d7a0efc57f1291074e2ba81fa83571214111404f895a013a0c2c1f506950606242821482f317a40c040ef8b6e1b92007c49b099a003c32840b1809a2faa051c2b1067a0dca028c4f512b9012e336895c80770c24058808a803b04ec40a87a70f22014400e84e1007606e402589628077003439c801b0f1e0cec17882f315d215cc01d82890df6036c4f0403b82f2030c24e84a90a160dec15e8184803b04ec3d38791102a003439c805100361e3c574833b05e20bcc1168b39014606e45058573003a0ad45b180c3093a06ac077800d0e72006c3c782b516c6282c4af851713da17fc3cb853b072a153c32180d7007506ae24e8b63056a282c19d82f1041e03bc28b85ff0abe14ec16d81ed089e1afc3ba40ef83320612051cae90676098413a866b0146126c10880c2803b003439c801b0f1e0cec1bd82f315d215cc00e808f8f860e9c061401d8ae6003439c801b0f1e0cec1bd82f105e6036c10686090c06143c2d4845308a200740548539053d01463c8881502761e9c1c280510c8225741c181b915a21d8419480ef0a260db4288842f011e282c2bd800d03a628b430181df0ba6173c0d586450dd1077e288842f011e0cfc00686a50d36191406680f701860bcc36041d38a2210bc0478a0b067e00342d481d30af619143fa869f0356082406641ab8f2e15ec39c86e10d3e0ed4066845d040e1e7c28f878e81df17e419f87610af6003424e80ef0f2a06ac1d3850f0d421f0c304860b0ad6286414b85c90a7203341e083cb0b2a0d4a077c33d06760db428b89ed08661f6435285a90d3628b407b86c10199014609d87a70ec215ec40a84e100a2142c284872b12ba0e0c0dc8ad10f2a182419c89be80a304ec3d387610af6205402880ef15a101463c8838506521d8440a813b0f4e01440dc80ef8706258a028c33f01aa014419c87950a1a1824305859903be03bc0e9c6450e3903be0e98a1880a31cac4ae833f01de077c028433f83320cfc1bd40ef89c20cf41e1879480a31cac4ae80d5001a1ce434a86e100a21e3c19d80ee80a3138433480510b921e5c30185a9147e1e7c1d9847d17162e6a1c2c7610f22205409d87a7001a2ce45028a4114061a641c6838303722b44458858115221e6c19c83a707090f0e28689c0874f143c3cc86090b32182a1c2c5810d4a1a6c02880cd0c8a1c742d48a2d01ee1b021c1c66b070a0e0c33284e1112a087c26b8274870b098433582750096126c1c2438d902a2ce409d87a707f612a40ef81b90cd609841c1804b070b138432f818d0a2210a413143838cd619944d287ef092609d20efc4a905721604215860b080a114203cc57313921a3c066406380f20b4c03181df0505012e335804a86f3172c2e987d882771fac40a84ab0c6e18e42d88451080a1bbc09d83790f1e1ffc1a087850f862e1c34c4379902a003439c85b100361d842d6802f10290dc615c802e827712ac31c85b108a218dc202837706ea1ab41b8800d026e0ac43b0813b0f1d0dc61788289026d0d6e338895c86b310a44c8435589ee25721a9c3af07450d2e0c4807e82631844306813082db05b410f416782ce087a03dc3090cfa0d2c20d807a86a31114597432b8992087a035c06b043d041e083821e85df0b0c0c4890b00fd0b3e19587e684571ed450b873a83e3249c3cb41bb817a1e72055c2ff06020894055404d809a258a0d0c1ff09bd05be2db86e50542140a0b5c5e502d5013613086770caa08ac33b81a103e22004026862f02de06ea115c1a1088e178433b866509f21c4210cc4c30fdd07c616789a88377133c3f741a18cee0684130862d03e2133c21e841d037618bc1a288e1102a00343c941f184c208ac130821909f219dc28e81f102de0d4c0d087df0616004c00a800b07220e4c10c84f90a3a19dc13081bb17aa) (ReplayFast.packedGroup 6 0x71c0658533033e05a20c1c29f05fd05961868a890452089401640ab837a020c14f80aa827f08441d941318c7212ac2d884510c6e10141b8878480db0ce41af402584fe09ec012806c82170d4c1b040a9844602a2049c16f0125040623d8353020103ee06882ea81df1aac52c803d01d21a4410181e9047103161aa836080ff0f3403f40a984220d7a050c3390785024e107820706bd01ee111835e8077088c01d402187560f4a00ac3fd0741004e57487d4801f2614010400b8c6a0012003c72b000b0d6c0038215000a002c24981ab070613040f188150936298439c400b800e078c2cf84130fdd001e1ad809d06b60594209800705462c32003c2a3009a0014220835b0826002c2ae861d07e216343b6800f0fde001c050838a801f104c04985a7093603bc3ef84850bbe07a40f587ef0a76003c31b880b073a137431c84530fda0704054827d0a69002e00a801300160e4412584410c520f5c0fb848501dd00161ad807b0ac215e42bd820f000a1daa03dc2a300f6104c0628b030926042a062c07b03c61e5a03dc07b018a0e6440a40c58b4e14ea03dc4c100f60b5a04ec35506c501ee07d82f50982104c151824b001600540098b03018a1c14440832f0fde1f7c03d809d0ae21c5a07dc4c106b6104c2d382a305ae092c005801500262c0c3b680c50e0a15e431b86390a7603ec107800481f70ec41cb822114c503161aa813e814319f429080fb1001001e03d81e3026202840628007009a0714158863504be1ef2062c67d009a2d4415a816f0b9a203a050c37f0702028415a816f056202840f1867d0c62104c02682a3018a05962498362829b21dc11540c589ba00540098065059a05341728164814318c406240078546001c209804d014202744058281009a0a4400383830c6a1d2c40180bd124d001e11384230cfa078c209818300f6001c188828d84960f420c1c281044e108c30e809d0cfa078c209804d07ee0f1426e835f000e0be40c142818cfa078c22083f10501089e113867d013a078c0fb86290a52111c1c580c502dd089e33e81e3044e0a060fb8628844f19f429482c6813b0a8c03d84130982092c0f1804d014202741e88423000d078e209804d0b92167c15081e306120c5411384c101f21db42b280a1041d089e11382a103c60c54184859f0b92104c1408717051a1db2140c80b0706089c15081e3062e0c241b485c909360a0453081090aca1cea113c2a103c60c54184859f0b92104c026809304021304062820e83c70a842e4804d05920c3418c8631044e08040f1422785420b2418c830d0b3e17242098281044e0e0c38b85650ed9089e164860f05420c6418686110826169c02684dd092618d410a8345044e14d2164c59f0826126c02680ef09820e0c40582cf0592298439f42c98b4e126c45742a18c62169c405872b041e126c2b08ac8851b1594140c635041d09b62b2820e849f18ec0ea42278b92120423d848510161cac107848f044e159442887ae844f1dc42fd876a84031ddc2b287bc83c71cac10741c590020a320c1c1c7071d05be15a82b1010504c62c684410cfa2272002c42306c60d7c28e818d000904a60f88814813b0d6c188809c82170d6c1b140fb842a0d72077c30b0fbd033e1118360818b202c18b849b009a031431a8453017a1d2a062c413009a0e0c15180a18c6a024a04ec24b0745001e1078207000e07dc4d14007841e081c150835f06c60ac42498227002a0a8c2d240018c5e19e4000820f06c6001c2498212800f19e4000820f06be0ad42e682b10106001c111809d049600541d183d10846089a04ec04d000219e4107835f056a0d8c28082230b9a0ac404180070c5a1b8c2db8ac702de189c0a7846508ce0274050838f063a04d4037c0cf018a016e13683f4800f16f421f86268003098407d80070772000433c862d07e201341ff86550c5e126c094840f11c201bc244819d0376146401a842907c20e540c1400780020fac31680fb0cf20fc41de83a308ae03bc003805b06360a84164822700120eb4098835107fe01b4140405b81f60fc41d18457000e185c33c82c6800f098407d83f1077a18b4000862f074603bc02d8679009a0ffc32a83f3093610a4003851880b7115c1f5867907e20134113831d002200241d681c506a2195402d849307ba0f6c244861b021614920e2c6130c220e3c57983da81df03bc1094183914e2052010c3d700420f7a077c62f0cf2103c47080fb07e20e8c22b80010c5a013424d832b0ca6124c0ce835101de122403783590a3103be5e58524800f0674470400181f60fc433c80ef0002001c0c1858b002610ec2de8b0106a219541f98457081a0f6c02d840f044e0ef20c1c0fb07e219e40c184631602092c2db81f70389060e077800101f60fc433c84d50306004a077c0fb0cf20fc412780ef09aa0802077c3f103c6118c0778b010029093e07d83f1074603ec1f88679087208060c18014800318b407d867907e2000412782df09aa080216fc3f10cf20b7c21d800b087216dc0fb862285bf0fc402686790f62002c2de83a507e618ac31085c508c6103c24483d6849f03ec33c83f109b608060058183887616f4127406f91c206ec58540018c5a03ec33c83f107ea0e4c1c883e90002040c3bc84570402089c24682df00de020c0858473031a060c1c5420188ae)))) (q (q (ReplayFast.packedGroup 6 0xd540e0853107060e14127402381622052007c815001a003c1ad81b9017203cc18980170ae601cc00d808700922efc25b802280e70c4c00d8073010d03ce05881730f7902c605880da801f003c073c815001a02e65d18134801f20540738017001e060c0798bbf002e0c4c2b984b700360124011c02304fe0e644b0817d124e04ac22885a90b0e02e406081510fda1f5419c853f03b60c9a011c345002e0c4c126400f83060cbc25c884b14fe06e4559826f0046003a0c1c0870035039e07388290f7a05cc079c1b901e6055614d84850882055436e417397861e9c0fa8319177e041c13f805902e31f540abc79b079224da083cb27179212dc1cc896117da04ac2d4829906ed03ce4018579043e05f4174831105ad039e06d84b901ce07d418c855a81cf036c19784b914fe06e414d884b0ca21e5c2d386dc81b72e7c043c1f5063203ea040c04d00960d5423d8119013a0d8426782ab111e218412b40738ae606ba022c355013a0d84155888f06ce062c0224049843a060a007c20f05d1001e0078107001e01cc0078767000e01245c18814809301241ad80b10371012625c832f00921d8c05881b90ec20c34425876b010e076436d855a809312e419780e7109606e43b584850882020404382950ca2169c0b8862706aa0144108821506d61db41a28bd5081a03ca007c00f0c620122036c3f1077d01260248041001d012606d800e8057280c38e400f96f62054006800f02e604d2007c00f102a2dec003806d00960d6c024819501620ae40ab802b0f7a1c0c3ea41578162200c1cc812b12c216a42d78bbf11622a445e4819106721c7449183410f7901260ca80b1057220a40ab81ab11622f245f68803012e0ae40ab8339001a0c3402482ff050a07fc3df869f019906ae0ca80b1177d01261868029009101b6007881516f6001c0f2827d0c5e06e4036809d08f60d542e48215041e08044d381ab066901b6414806d100612142208081046a05541314235844208543de830d0091055600282d700a214ba036c57b177e12dc1cc8927043e114405c80c102aa14fc0f4868d0dea01b41b982b7046a109c1e7427d857209f41aa828115ae0d82147c3391246025a13ec27d0c5e0ae441481570672025c186802906020bfc02480e50552117c270835c850318bc5df427d84fe09f45f688b084ff18bc401427d86521f140acc399124e056422841e5902a2dec003832f097215ec05881b9027a12142208081010e19442d3829504c6172410a83450a8e00b404183af07b2009c3934087841e2acc043413d8972212c42a40b1865e12e453f400f96f6001c007804b0f4e012c5f9835b102a12e40dc884b07dd003e5bd8007001e0d5423d81e50f4e02c404e836105560d1409e41e586aa205419784b910961e5c32883ef0b4e05c40dc400f96f6205400381e504fa1e9c3cf804d01622b440ab833906be0d842e484e10f46117421483af166e22c40c78485009a14dc2678219001e0d5c19f427d902a09f40dc804d0f4d09f63cb8399124e11440ac81551161079640a81e509721214425879683cb205425c832f10961e7c22886510f2e0fbc1ca85a7037205c4220808109c2098c22e8215075e2f520d7c4b9057505c6220808103560854131413f84220272040c08104f904660258355013a14c40f2836081e7121407941078e6a038e1a38760800f001c5bd80e3102a18b40838118826b23843a54107800e2dec08d80e3889a00344708ba3059d02fe318881480ab15ec2e482450c0608bc54e4033817e1942003c00700e6001c0e082a701c62054019804d06b61e9c02a8485088214dc29a810706a604fa02ac0d106b601340e08803073204d40f382eb061a1ef411080550faa025c0b6893d05e201ac18881ff078a0a3209ac04d139e200a071c631008100ce00382a70af607040dc82b90066012c1c686550b4e08cc02e862f0fde01444e5853280670ae42bd81130f4e034413f83c1090a04d40f381eb03d20bac18687bd0faa025c487806106f60bcc072817108de06bc41487a30c16038c2cc85af0a7211442488032827b0d5429a809d085217243d1413581a215ec0e082b9047a00d409e8135061a03943de809705e509fe06882b90af6044c4018399139e079c175830d0f7a1f5404b890f126e01841bd82f303fe05c40d78470800f001c08dc81501b718c45cf40078692070406d835b0236121422085370a6a001c1a9829504c6085401683b50105046e13f811b0c760a3c3e2427f939e215208dc5390235036e4b78647037209fc5cf80d10e62079c175830d11120f042bd82b90b5a182c301853b0c6e0e7431c80db0d5a1bcc384843509de29ac1f2427f97ae215208dc64908a10446298813506aa044205fc53b0c6e0e7431c863b017d024e103811b0125002e005852e84fb0d4c0d5427b871e09c61c4826d856a0b12010c2f50902034c010426b87160d4c1624009801209c41a74163867a125c16283e302bf05bc1c5406983ee0b4413d828304d605840b1815f00ca01a4041838b131a0fd20b4c051019d045e0b4816c807b045c01e425f8b9a221a125c207062e06fc1c4838f056a1732115c221088e089e299800b0c4d08961c585230c4d08862e4826c824b09141af403d807a04920f1c1c3010507161c38389055a20020dec1cf11e5067e16e816e82d3) (ReplayFast.packedGroup 6 0x8bc11882cb06f5002e2fc800b16fa00ba005c4ab0bf2088431d802f104e0e7c1cc800b06720db428984e106c9002e3e282211712003c3e688770205001e00280070ed2002c1a681950036025c3de80130f7a0884167881501a21f5449e8937121e0bcc0ff80c30936059c0b6806b06be0d8c0c380ff04ea0d9c16b816b0519006e0ca881500360ce431d84ab0f5604c4110836d0ea20d7200dc8150c7606543d584ab171207b4110882707320d7c1b184e1031a144c2888367033210dc142825a801f210c3eb400b800a0d343b488150aee00243de8097102a0ae43ca81a30faa243c04782f280130ae42bb84ab15c616b40f686370c720354301809f0d5a1a7c06682970e3a04dc289817b0f29001e002801d0f250016002800700120d2c005835e80130014003834b02de073c13c838e800b0014003801b0636238418a834b0c5a003c1aa80c5056a05bc1588381004219543e88533046611e404c8009004a06ec094402587c603840b640218696003c062816f056a0ce41aa862d06360c3c18a838d0986133c06f814b0ca6018c55f82f301ca1fbc23980b303de0e4a007c34b06360c3c18a800f05c62004012865500ba08cc0108360804b0d2c022835d057a00e2007c34b0c5a0c6c470830f062a0ad40b78381021e003c06f8027004a0c6c1a5862d062a05bc1c0800f01be0c3c15a810f0986052c01c823300c602cc0f783f4804f05bc15a833906960144106814b004e195402e823300a6251c58640278ca602cc031805b0071003e1c6800f004b1f4411f85328037001c00d8309000e0d2c002822300f605a40678027008a200432a82bd00ba1fba00dc00500360092022c34b06a6148414e401b8036001c0e680268073133c10c4027800e0d2c024401b800a006c012c62f0639006e0038317000a01341a5837f070205bc19c801b030216543c7802508f6027408c85350132194c2348305066a118c1e2402586c617241dd82f103fe1d842b283bc80370ce42708355041a006c3c740238ae606e200dc79f05e211740ff83af0ec221dc1e84005804a001c002801b06960bdc3d3401b80460014003834b00360712012c00702de00141a581bd062a2e82011c00702de0d2c00281bd000e001400dc22d0c760b82007c06507c602bc0b6400b820a0e22002c005000e0d2c005803b0f4d002e01380050eee001c1a587bd00160d842bd833902de02144a3882907360bcc0f58b7301ca0fb440f400b8f7a13841aa89c3105100161a480270016003c003834b019e0012007c0070696009c00580050076006c40087a5042a003a00dc34b044609aa007c34b00f50016003834b000a0d841a5835300a20b141c588010a46003c3dd821504c60ecc0fc8716801f0d2c1a982c507162004142818f00b20094318857b069620540ca80bd0442089418f8038800b044c003834b06720ad40b782c5039e001400787bb088e006c1138533041e01140a6401b888e014410681b507661c5a007c16f039e021415a82c5067215ec1a58369003608ac00787d280370ce42bd8073001f28344878071097a0e6a002c007039e0b141a580651582008c0ca8221088e098c00281168017001c1a5800b00762e7a005c5ad004e002c0078a170235003e2bd80070696006c02c400b804e044c003834b056a05bc16281cf1342222400382b5058a05bc19c81130696002c31d8073142e202c03f847508fe1f343e280f10086241c007812102a629fa03fc1cf071e14d4298840901321304173807f03a901ce1aa899a801716b42bd800702de073c1b4800b102a02b424d803280b3071c1c540458f76084407c4027808a009c09a404b867e0d7a013c007004e1e9a024c38b02160b12022c007173e2e8c013c34b039a0c5c13d402586961e94110835e80471e941108447036a0ecc113802180a21fba00dc2af058a180c1a983c6801f03c418389748017001c0e386310696002c18e82e304da0e3a005c2f5000e071c1a5848101a600841e9853702ce0f540884007800e18b45d08631000f001c0058b7b102a0034470800f0c5e006a007c00700162dec40a800d11c2003c0258355013a0d8415585c908b602040c08083008a040418c83af17162fc2007c00b157e001c5bd881500160034470800f0c5e2dec40a800d0016238402681b9004621ac242804b004e060459b804b06c60d8419c82ab06ea0d141578531099e086432985a30049009e0058b7b102a001c02681b9001a23845c2802310d612dc270835308ba117c16983af01ea009c1428b8d0f222f2419d864313aa165c38e80c113c9009e02c8485068a020c22183a9004e25f2011c159020d003e026804b010e0e3432a823300ba1fbc0288499028e0d8c1b0823b048a0d9a005c00b01ce2dea005c00716f6003c22d8815002e002c3de802306b606e45e187a703ea0c64024880300b205c45df8b7a8093116c00b87bd0732258409585a90b5e1ab45df8bc9164e1a9c0c8834306ed008e23d8355004606e40aa809d00e608541078083066a0402011c45b002e1ef45e187a703ea0c641478023100601643ea832902ad008e22d80170f7a0e644b0812b0b5216bc3568bbf17922c9c1bb81910d4d002e007881500160d6c05881b8801711ec1aa8815004606e414d800b027a0122039c1cb0ff9002e220800b0db901260dc813f08f6)) (q (ReplayFast.packedGroup 6 0xd420889750026200a001c07d13d2102c422801700060b6c5b985a9003222cc38e400d800a00043178007035a18c440f80b51262021a005c433050d000602080008007000c0d386b90019000e08e80e90d721a34181843302721fd2000c7a7001600043ce800513ba1ce2000c00703f6002c1b480050226082c00f857b0f3a1e3c25689c9064205d400087a5000600043d2879d095a1a5c190857b1392044c42589eb002a14fc3cb80250b4e1e7c5f8865508fa11a440484e1029e144459e85ff0175007e0038761063607ec0d28255039205ba005c00b0f4d003e10781f70125002e00381fb001e08b4005801f00520c7411180cf0096049401681fb0656011a016ca3303c21fba014c1fb005e09e401482c4803f002c007879d0af608b400381fb000a1ce44e4801f02ea17e43c7807b019e17242708a9d0412081401684e50b4e163c02a85de805b2b3403a83250a25007e0fd87a504c207dc0f083ff005e0c7405487ee8017003c01680450f3a001c0fd81bf0af608b4005832b06de1fbc119804b067e01bc00f400b800e06fc0fd86550092169c02e8233016a1fbc0f8816306c60d8424c85c9048a0ad40ae8601058a10a4005404983f619540b6806504ee057a022c007005a00043d2402d800e07ec105800f02ea1e3a00fc007056a05bc162806503f9003e0038005001e00b400080230ec21e740bf878f03f605fc00f836f065600040dc87390fde012c19f879106720ad41b18a0d128e0bc4201801303fe156200fc78f03f619542d3823300ba1ce43f7894b0f2e007c3cf89470142270a016c005001e001c3b0879d02fe1e3c0bf802d0bf215840fd8189005e011424d86530092138428885130852063c171816f00ca02941288282809307ec1b1836103a205bc03282d4808b07ec2b0817f005a17e432a85a700ba08cc428853b04760e54270804513861fbc13a879e808b06240178b290e86058c13a81c306d61224225819a805b06240fd81b904c2084c0168045054a01940b0816f05c501160c48045005d003e003800f0ec1011e0b1833d03c5007e13a8891003d0116034821104a500fe01d8ac0807300ac39a402982de06cc0144031862a00bc16e83e702de06cc1c4402f870e0e3c0e1816e805b07ec15883a6805700ac1c381b7071100ae15a825f02dd00a60fd8388801f06fc18d81fb0712067c1fd400d80fa047a003c0070c5a001c006800f0009007e13a8524803b211403e87a101ed005e1cc88510266077c2d485af007e1c72009c573073210bc09981df079600fc1db86af0dc21fd402b400d96f2001e00380130ed2001c006811a800f007c4fb8007003e1d2c3b48005102a00740fa831901f6005c0dc82d9124a200a00bc815000a007c3a580070ed2007418c81f501f612b40d185f90ae61a1402788950a32200c27087d515d21ef400b81a9108213ac1bc828900ee0b4c076401f8ed2001c002801f005203ac11680db005618c412e402b865e068c1be842d051612cc3ff8b87058100a640a801d005216ac2d9863b15c600ac043873c805712ac0d1832f1266146431c80908053205400e8ba3010e0cbc2d8401f8ed200140038ba301b612cc1978a7e801316b431c85730a7614f431b801f0742002421581a7032e0086064860a801f18bc00e4007800e09a4003862f089a0084007400383d2000c344868d0da61a74013853902661fd2013c6a3095a15ec34b89c90642258429d839d00be009c34a82b300f1009e256819306460924199815a804b0e7409380d704060cdc17840158af612b44e483210a7e0e744f5884b0d2e177c51680030d121fb4361869d008e08f411c82b3042e1a3c2738248801f2de4003c00701c6003c00380138fce1e9c006889e801f001c3b4800d102a00143188b350f2221d431c8637095e281c01540098c72146431b80150a75001e00386310ec2001c4fb80090c62001a004c769000a2cd43c88a410c6e12bc31c8a03140a1c72003c34d001e1da40038005001200842bd8815059e00a4186818f002617e43ea8025095a0ca4432832113922f8c36885191266280c19c8a730d4e0bfc34686a903fe07a451681dd04ca1002012c30d01f602ac0ec8be4804300740024009902a04ec00481950c761cf40c784ab0a26138428c81ed00520084041829f042a0d92007c007000a1da401288150f7a009c11080970faa2ba449e8937121e0bcc0ff80c3001e01b41214027831e06e404b8794804b1da40038815000a007400481950c761cf40c784ab0af6144c2708519085218dc31d81ed00421eac110882704ce0e541cc81b10f8a020c14a8285004a2b242d3862506ca0fc419c856517122b845148066804b04bc09683e107b209041f840218c6e021431c884b0fe5002e041802d0149001e1a680070ed22054002801d00160b3c186857b003603ec25681a313920c843ea886506521b44051833906fa2904353892305fe1a2441481ff03d228b40ee85410b361cca00dc30d03ce2f9411481a11511004e00e82cf061a06e415c87d50026288407d4013861a079c5f28031046d002e31d873d003a002431d830d0052209c1cc87c5005e0cbc17e80d105d607cc45181d902c9001e0038769000a1a141a68815000a002c00287bd0442025c3ea8ae9127a24dc48782f303fe030c007806d1005003e2bd83990a7e) (q (ReplayFast.packedGroup 5 0x4001800b000a18c450b8814800b00140048001000e000c006863106d215ec2d687c7095600ca006c0070006003401f820703290036005800500120004003800302ee0652004c00b000e000c0008005001a003c0dc83690011003e10380150691003600280070002191c001800b002e0da40078023037216b456586390c620034008853b0c6e10bc0e9892d072e1ab402b808d0d960afa006c3690ede00340d680b50196036438680131582048c18180350586007410d4017862a0d32007c20700620d32005c00700060004002800b001e2e8c2bd84b3062e006400b81948033081c015400f800200140058003000e0da4084800f004606e425980178032005c39240198b5a2b2a007c3690212081c00a8038801700040018007001615ec00785ad17460c5c56980fa801f000c00580050002001c0ca8207049600fc39e8061001e1d0c57180be801700140008003000e0da4084800b004606e42d68acb00321cd43a380dd0359006604388d0802f0cb453f4009833a12cc4968a61001100360cb800c802316b42b98033001100360d3850f0041002e10381f7005d000e3c8863b0003001c00280010c5e000c006889f0af6002c3de8223011607fc01d80110602039452c82071076005c17586d903ce26cc29f89eb046e20a41ce82b3147e117a00bc44d022608b405a811d031e27d4149400b85da002a008c30900171ef43ea80171076227c506890f0af62724008814101de052410186fd003202dc01e82470d1e045400540199196102c4f4871d0d72295c4f540178f7a1f5444f857b0022200c0a4810d001d00464e4890f0732273c02181e904e62aac35c8142801b001c000862f0e960014318881f062e00343de822316820cc436c400d800a001c000862f000600642bd800d0e9618c440f84ad1392081c41d82fb062e006c008871b018e1f54175890f03ce212c00b40118e9618c440f84ad06420c5c1b4801103ae1b643468689016a1b3c34e89e90fea009a00dc0010c5e000c03087d480330034103883b0e9618c440f831701a203ec0df86d90faa079c2bd801b0f7a018448789cd002f15ec4f580a7100603f4414854101ae022401b8203024d00363a58631103e0c5c2bd803b00561ef43ea883b121e003425689c906421a5c19186950d4e1a340f486450e89003601781bf04e1000e000862f000a1ddc318881f001a1d2c4ee8002802b07d40c4831505ee0e3c0b78179012a026c0c285a105dd000e000862f0eee00343a58007035a0c540028031028a081c41d80230026000c3de401384461baa001c777062a06b4318881f03ae02d40fa818900fa000c10d82c304b2) (ReplayFast.packedGroup 0 0xe56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2229788 : (runProg 6 (evenMask 217) (s2229788,get4 s2229788 0) p2229788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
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
  intro h3 h22 h26 h28 h33 h44 h50 h58 h60 h61 h64 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2229788 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4110,(R u1 Z6 1),(R u1 Z6 1)⟩,Z918,(R u37 Z1908 37),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u71 Z330 71),(R Z1127 u94 94),Z2262,(R Z3312 u124 124)⟩,⟨Z526,(R (R Z1390 u89 89) u123 123),Z2430,Z3757⟩,⟨(R u71 Z739 71),Z1638,(R u60 Z2665 60),(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4139,(R u65 Z65 65),(R u65 Z65 65)⟩,Z954,(R u101 (R u71 Z1988 71) 101),Z2906⟩,⟨(R u71 Z369 71),(R u71 Z1167 71),Z2333,Z3359⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1446 u124 124),Z2465,(R Z3904 u26 26)⟩,⟨Z773,(R Z1734 u33 33),(R u101 Z2736 101),(R Z4027 u26 26)⟩⟩,⟨⟨Z160,Z999,Z2054,(R u61 (R u57 Z3118 57) 61)⟩,⟨Z458,(R Z1205 u22 22),Z2356,Z3501⟩,⟨(R Z621 u5 5),Z1558,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3947⟩,⟨Z797,Z1818,Z2795,(R Z4050 u93 93)⟩⟩,⟨⟨Z284,Z1022,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R (R Z3258 u123 123) u125 125)⟩,⟨Z490,Z1227,Z2382,Z3645⟩,⟨Z693,Z1589,(R u60 (R u50 Z2649 50) 60),(R Z3981 u26 26)⟩,⟨(R u65 Z843 65),Z1870,Z2833,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4115,(R u65 Z22 65),(R u65 Z22 65)⟩,Z924,(R u101 Z1933 101),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u7 Z340 7),(R u7 Z1135 7),(R Z2272 u124 124),Z3319⟩,⟨Z538,Z1421,Z2437,Z3820⟩,⟨(R u71 Z746 71),(R Z1655 u94 94),Z2680,(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4145,(R u65 Z69 65),(R u65 Z69 65)⟩,Z966,Z2011,Z2910⟩,⟨(R u1 Z389 1),(R u71 Z1174 71),Z2340,Z3385⟩,⟨Z577,Z1503,Z2476,Z3916⟩,⟨Z777,(R Z1759 u114 114),(R u50 Z2754 50),(R Z4033 u26 26)⟩⟩,⟨⟨(R Z164 u3 3),Z1004,Z2060,(R u61 Z3166 61)⟩,⟨Z470,Z1212,Z2365,Z3545⟩,⟨Z632,Z1563,(R (R (R Z2616 u49 49) u59 59) u179 179),Z3956⟩,⟨Z801,Z1825,Z2806,(R Z4055 u93 93)⟩⟩,⟨⟨Z290,Z1050,(R (R Z2217 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨Z496,(R u122 Z1334 122),Z2388,Z3665⟩,⟨(R Z702 u94 94),Z1606,Z2653,Z3986⟩,⟨(R u50 Z868 50),(R u101 Z1890 101),Z2839,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4124,(R u65 Z31 65),(R u65 Z31 65)⟩,Z935,(R u101 Z1938 101),Z2888⟩,⟨(R u7 Z344 7),(R u7 Z1143 7),(R u37 Z2278 37),Z3323⟩,⟨Z545,Z1426,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3825⟩,⟨Z761,(R u101 (R u65 Z1692 65) 101),(R (R Z2695 u114 114) u124 124),(R (R Z4018 u26 26) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4151,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z973,Z2029,(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u65 Z424 65),Z1187,Z2344,Z3415⟩,⟨Z592,(R (R Z1521 u22 22) u26 26),Z2484,Z3936⟩,⟨Z785,Z1773,Z2767,Z4039⟩⟩,⟨⟨Z182,Z1010,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z478,Z1219,Z2370,Z3602⟩,⟨Z659,Z1571,(R (R Z2641 u113 113) u123 123),Z3967⟩,⟨Z807,Z1852,Z2811,(R Z4060 u93 93)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1075 u69 69) u93 93),(R Z2221 u123 123),Z3298⟩,⟨Z503,(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2408,Z3689⟩,⟨(R u7 Z710 7),Z1620,Z2657,Z3991⟩,⟨Z892,(R u101 Z1896 101),Z2850,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4131,(R u1 Z38 1),(R u1 Z38 1)⟩,Z945,(R u37 (R u7 Z1962 7) 37),Z2894⟩,⟨(R u71 Z364 71),(R u7 Z1149 7),(R (R Z2325 u105 105) u125 125),Z3328⟩,⟨Z551,Z1434,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3896⟩,⟨Z768,(R u50 Z1726 50),(R u37 Z2703 37),(R Z4023 u26 26)⟩⟩,⟨⟨⟨Z155,Z4161,Z155,Z155⟩,(R (R Z994 u28 28) u148 148),Z2035,(R u61 (R u57 Z3111 57) 61)⟩,⟨Z447,Z1200,Z2348,Z3443⟩,⟨Z596,Z1553,(R u50 Z2560 50),(R Z3942 u26 26)⟩,⟨Z791,Z1799,Z2783,Z4045⟩⟩,⟨⟨Z187,Z1018,(R Z2165 u105 105),(R u61 Z3226 61)⟩,⟨Z483,Z1223,Z2377,Z3610⟩,⟨Z671,Z1584,(R Z2645 u123 123),Z3976⟩,⟨(R u1 Z814 1),Z1866,Z2824,Z4066⟩⟩,⟨⟨(R u71 Z320 71),(R Z1123 u94 94),Z2254,Z3305⟩,⟨(R Z519 u3 3),Z1372,Z2418,Z3746⟩,⟨(R u7 Z723 7),(R (R Z1630 u64 64) u160 160),(R u60 (R u50 Z2661 50) 60),Z3998⟩,⟨Z904,(R u101 (R Z1904 u69 69) 101),Z2859,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4112,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z919,(R u37 Z1910 37),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1128 u94 94),Z2264,(R Z3315 u124 124)⟩,⟨Z529,(R (R Z1391 u89 89) u123 123),Z2432,Z3810⟩,⟨(R u71 Z740 71),Z1641,Z2666,(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4140,(R u65 Z66 65),(R u65 Z66 65)⟩,Z958,(R u101 (R u71 Z1997 71) 101),Z2907⟩,⟨(R u71 Z370 71),(R u71 Z1169 71),Z2335,Z3375⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u61 Z1451 61),Z2470,Z3906⟩,⟨Z774,Z1749,(R u101 Z2742 101),(R Z4029 u26 26)⟩⟩,⟨⟨Z161,Z1000,Z2055,(R u61 (R u57 Z3123 57) 61)⟩,⟨(R Z461 u26 26),(R Z1206 u22 22),Z2358,Z3505⟩,⟨(R Z623 u5 5),Z1559,Z2594,Z3948⟩,⟨Z798,Z1819,Z2799,(R Z4052 u93 93)⟩⟩,⟨⟨Z285,Z1034,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3259 u123 123) u125 125)⟩,⟨Z492,Z1228,Z2383,Z3651⟩,⟨Z696,Z1597,(R u50 Z2650 50),Z3982⟩,⟨(R u65 Z849 65),(R u37 Z1885 37),Z2834,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4116,(R u65 Z23 65),(R u65 Z23 65)⟩,Z926,(R u101 Z1934 101),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u7 Z341 7),(R u7 Z1137 7),(R Z2273 u124 124),Z3320⟩,⟨Z540,Z1422,Z2439,Z3821⟩,⟨(R u71 Z748 71),(R Z1656 u94 94),Z2683,(R Z4015 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4146,(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,Z2025,Z2911⟩,⟨(R u1 Z398 1),(R u71 Z1175 71),Z2341,Z3386⟩,⟨Z579,Z1504,Z2478,Z3922⟩,⟨Z778,(R Z1761 u114 114),(R u50 Z2758 50),(R Z4034 u93 93)⟩⟩,⟨⟨Z178,Z1005,Z2061,(R u61 Z3167 61)⟩,⟨Z472,Z1213,Z2366,Z3546⟩,⟨(R (R Z649 u69 69) u93 93),Z1564,(R (R (R Z2618 u49 49) u59 59) u179 179),Z3958⟩,⟨Z802,(R (R Z1839 u44 44) u164 164),Z2807,(R Z4056 u93 93)⟩⟩,⟨⟨Z293,Z1053,(R Z2218 u105 105),Z3292⟩,⟨Z497,(R (R Z1335 u89 89) u94 94),Z2389,Z3666⟩,⟨(R Z703 u94 94),Z1608,Z2654,Z3987⟩,⟨(R u50 Z880 50),(R u101 Z1891 101),Z2841,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4128,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z938 u3 3),(R u101 Z1939 101),Z2889⟩,⟨(R Z360 u136 136),(R u7 Z1145 7),(R u101 Z2304 101),Z3324⟩,⟨Z546,Z1428,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3854⟩,⟨Z762,(R u101 (R u65 Z1698 65) 101),(R (R Z2697 u114 114) u124 124),(R Z4019 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4152,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z976,Z2031,(R (R u122 (R Z2998 u114 114) 122) u124 124)⟩,⟨(R (R Z436 u89 89) u105 105),Z1189,Z2345,Z3424⟩,⟨Z593,(R (R Z1522 u22 22) u26 26),Z2485,Z3938⟩,⟨Z787,(R (R Z1787 u3 3) u33 33),(R u50 Z2770 50),Z4040⟩⟩,⟨⟨Z184,Z1011,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u122 Z3201 122)⟩,⟨Z479,Z1220,Z2371,Z3603⟩,⟨Z664,Z1572,(R (R Z2642 u113 113) u123 123),Z3968⟩,⟨Z809,Z1853,Z2813,(R Z4061 u93 93)⟩⟩,⟨⟨(R u7 Z314 7),Z1108,(R (R Z2222 u105 105) u123 123),Z3299⟩,⟨Z509,(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z2409,Z3690⟩,⟨(R u7 Z713 7),(R (R Z1627 u28 28) u160 160),(R u60 (R u50 Z2658 50) 60),Z3992⟩,⟨Z895,(R u101 Z1898 101),Z2853,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4132,(R u1 Z39 1),(R u1 Z39 1)⟩,Z947,(R u37 (R u7 Z1971 7) 37),Z2895⟩,⟨(R u71 Z365 71),(R u71 Z1161 71),Z2329,Z3351⟩,⟨Z557,Z1437,Z2462,Z3898⟩,⟨Z770,Z1727,(R u37 Z2710 37),(R Z4024 u26 26)⟩⟩,⟨⟨⟨Z157,Z4163,Z157,Z157⟩,(R (R Z995 u28 28) u148 148),Z2049,(R u61 (R u57 Z3112 57) 61)⟩,⟨Z451,Z1201,Z2349,Z3449⟩,⟨Z597,Z1554,(R (R (R u50 (R Z2562 u49 49) 50) u58 58) u178 178),Z3943⟩,⟨Z794,Z1813,Z2788,Z4046⟩⟩,⟨⟨Z188,Z1019,Z2170,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z484,Z1224,Z2378,Z3613⟩,⟨(R Z676 u142 142),Z1585,(R (R Z2646 u113 113) u123 123),Z3978⟩,⟨(R u1 Z817 1),Z1867,Z2829,Z4067⟩⟩,⟨⟨(R u71 Z321 71),(R Z1124 u94 94),Z2256,Z3306⟩,⟨Z522,Z1384,Z2420,Z3752⟩,⟨(R u7 Z725 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 (R u50 Z2662 50) 60),(R (R Z3999 u22 22) u26 26)⟩,⟨Z907,Z1905,Z2862,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4113,(R u65 Z19 65),(R u65 Z19 65)⟩,Z921,(R u37 Z1911 37),(R Z2882 u184 184)⟩,⟨Z334,Z1129,Z2267,(R Z3316 u124 124)⟩,⟨Z531,(R Z1392 u123 123),Z2434,Z3811⟩,⟨(R u71 Z742 71),(R Z1653 u94 94),(R u60 Z2667 60),(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4142,(R u65 Z67 65),(R u65 Z67 65)⟩,Z961,(R u101 (R u71 Z1999 71) 101),Z2908⟩,⟨Z386,(R u71 Z1171 71),Z2336,Z3382⟩,⟨Z573,(R u61 Z1456 61),Z2471,(R Z3908 u93 93)⟩,⟨Z775,Z1751,(R (R Z2748 u113 113) u125 125),(R Z4030 u26 26)⟩⟩,⟨⟨(R Z162 u3 3),Z1001,Z2056,(R u61 (R u57 Z3124 57) 61)⟩,⟨Z467,Z1209,Z2359,Z3506⟩,⟨Z626,Z1560,Z2613,Z3949⟩,⟨Z799,Z1822,(R Z2800 u114 114),(R Z4053 u93 93)⟩⟩,⟨⟨Z287,Z1041,Z2201,(R (R Z3260 u123 123) u125 125)⟩,⟨Z493,Z1328,Z2385,Z3661⟩,⟨(R Z699 u94 94),Z1598,(R u50 Z2651 50),(R Z3983 u93 93)⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2836,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4118,(R u65 Z25 65),(R u65 Z25 65)⟩,Z928,(R u101 Z1936 101),Z2886⟩,⟨(R u7 Z342 7),(R u7 Z1139 7),(R Z2275 u124 124),Z3321⟩,⟨Z541,Z1423,Z2444,Z3823⟩,⟨(R u71 Z751 71),Z1657,Z2692,(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4148,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z970,Z2026,(R u122 (R u121 Z2978 121) 122)⟩,⟨(R (R (R Z410 u25 25) u41 41) u137 137),Z1177,Z2342,Z3388⟩,⟨Z589,Z1510,Z2479,Z3924⟩,⟨Z779,(R Z1763 u114 114),(R u50 Z2764 50),Z4037⟩⟩,⟨⟨Z179,Z1008,Z2117,(R u61 Z3168 61)⟩,⟨Z473,Z1215,Z2368,Z3550⟩,⟨(R (R Z651 u69 69) u93 93),Z1565,Z2626,(R Z3962 u26 26)⟩,⟨Z803,(R (R Z1842 u44 44) u164 164),Z2808,(R Z4057 u93 93)⟩⟩,⟨⟨(R Z295 u69 69),Z1056,(R (R Z2219 u105 105) u123 123),Z3293⟩,⟨Z499,Z1341,Z2394,Z3668⟩,⟨(R Z704 u94 94),Z1609,(R u60 Z2655 60),Z3989⟩,⟨(R (R Z885 u22 22) u26 26),(R u101 Z1892 101),Z2843,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4129,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z940 u3 3),(R u101 Z1940 101),Z2890⟩,⟨(R u71 Z362 71),(R u7 Z1146 7),(R u101 Z2311 101),Z3325⟩,⟨Z547,Z1431,(R (R Z2459 u64 64) u176 176),Z3866⟩,⟨Z764,Z1712,(R (R Z2699 u114 114) u124 124),(R Z4021 u26 26)⟩⟩,⟨⟨⟨Z141,Z4158,Z141,Z141⟩,Z982,Z2033,(R u61 (R u57 Z3106 57) 61)⟩,⟨Z440,Z1191,Z2346,Z3425⟩,⟨Z594,(R (R Z1525 u22 22) u26 26),Z2486,Z3940⟩,⟨Z788,(R (R Z1788 u3 3) u33 33),(R Z2777 u22 22),Z4041⟩⟩,⟨⟨Z185,Z1016,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R (R Z3208 u94 94) u125 125)⟩,⟨Z480,Z1221,Z2373,Z3604⟩,⟨Z665,Z1577,(R Z2643 u113 113),Z3970⟩,⟨Z810,Z1857,Z2815,(R Z4063 u93 93)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1114,Z2250,Z3300⟩,⟨Z512,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2411,Z3691⟩,⟨(R u7 Z720 7),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u50 Z2659 50),Z3994⟩,⟨Z901,(R u101 Z1899 101),Z2855,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4136,(R u1 Z44 1),(R u1 Z44 1)⟩,Z948,(R u37 (R u7 Z1973 7) 37),Z2898⟩,⟨(R u71 Z367 71),(R u71 Z1163 71),Z2330,Z3352⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1444 u124 124),Z2463,Z3900⟩,⟨Z771,(R u50 Z1729 50),(R u61 (R u37 Z2714 37) 61),(R Z4025 u26 26)⟩⟩,⟨⟨⟨Z158,Z4164,Z158,Z158⟩,(R (R Z996 u28 28) u148 148),Z2051,(R u61 (R u57 Z3116 57) 61)⟩,⟨Z453,Z1202,Z2353,Z3469⟩,⟨Z598,Z1555,(R (R (R u50 (R Z2563 u49 49) 50) u58 58) u178 178),(R Z3944 u93 93)⟩,⟨Z795,Z1814,Z2793,Z4048⟩⟩,⟨⟨Z247,Z1020,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3247⟩,⟨Z485,Z1225,Z2380,Z3635⟩,⟨Z683,Z1586,Z2647,Z3979⟩,⟨(R (R (R Z833 u25 25) u49 49) u145 145),Z1868,Z2830,Z4068⟩⟩,⟨⟨(R u71 Z327 71),Z1125,Z2258,Z3310⟩,⟨Z523,(R Z1388 u89 89),Z2424,Z3754⟩,⟨(R u71 Z733 71),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u50 Z2663 50),(R (R Z4001 u22 22) u93 93)⟩,⟨(R Z914 u114 114),(R u37 Z1906 37),Z2869,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4114,(R u65 Z21 65),(R u65 Z21 65)⟩,Z922,(R u37 Z1913 37),(R (R Z2883 u64 64) u184 184)⟩,⟨(R u7 Z339 7),(R u7 Z1132 7),(R Z2270 u124 124),Z3318⟩,⟨Z535,(R (R Z1393 u89 89) u123 123),Z2435,Z3816⟩,⟨(R u71 Z745 71),(R Z1654 u94 94),Z2679,(R Z4008 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4143,(R u65 Z68 65),(R u65 Z68 65)⟩,Z964,(R u101 (R u71 Z2000 71) 101),Z2909⟩,⟨Z387,(R u71 Z1172 71),Z2339,Z3384⟩,⟨Z574,(R (R Z1468 u25 25) u157 157),Z2472,Z3910⟩,⟨Z776,Z1753,Z2753,(R Z4032 u26 26)⟩⟩,⟨⟨(R Z163 u3 3),Z1002,Z2057,Z3158⟩,⟨Z469,Z1210,Z2362,Z3524⟩,⟨Z629,Z1562,(R (R (R Z2615 u49 49) u59 59) u179 179),Z3951⟩,⟨Z800,Z1824,(R Z2802 u114 114),(R Z4054 u93 93)⟩⟩,⟨⟨Z288,(R (R Z1047 u5 5) u22 22),Z2214,(R Z3262 u123 123)⟩,⟨Z494,(R u122 Z1329 122),Z2386,Z3663⟩,⟨(R Z701 u94 94),(R Z1600 u93 93),(R u60 Z2652 60),Z3984⟩,⟨Z864,(R u101 Z1889 101),Z2837,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,Z932,(R u101 Z1937 101),Z2887⟩,⟨(R u7 Z343 7),(R u7 Z1141 7),Z2276,Z3322⟩,⟨Z544,Z1425,Z2450,Z3824⟩,⟨Z758,(R Z1658 u94 94),(R (R Z2694 u114 114) u124 124),(R Z4017 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4149,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z971,Z2028,(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u65 Z418 65),Z1182,Z2343,Z3390⟩,⟨Z591,Z1516,Z2482,Z3932⟩,⟨Z780,Z1765,(R u50 Z2765 50),Z4038⟩⟩,⟨⟨Z181,Z1009,Z2135,Z3178⟩,⟨Z477,Z1217,Z2369,Z3601⟩,⟨Z652,Z1566,Z2639,(R Z3964 u93 93)⟩,⟨Z804,(R (R Z1844 u44 44) u164 164),Z2810,(R Z4058 u93 93)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1074 u69 69) u93 93),(R (R Z2220 u105 105) u123 123),Z3294⟩,⟨Z500,Z1358,Z2406,Z3670⟩,⟨Z705,Z1614,(R u60 Z2656 60),Z3990⟩,⟨Z891,(R u101 Z1895 101),Z2847,Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4130,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z943 u3 3),(R u101 Z1941 101),Z2893⟩,⟨(R u71 Z363 71),(R u7 Z1148 7),(R u101 Z2317 101),Z3327⟩,⟨Z548,Z1432,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3868⟩,⟨Z765,(R u50 Z1724 50),Z2700,(R Z4022 u26 26)⟩⟩,⟨⟨⟨Z153,Z4160,Z153,Z153⟩,(R (R Z992 u28 28) u148 148),Z2034,(R u61 (R u57 Z3110 57) 61)⟩,⟨Z444,Z1199,Z2347,Z3427⟩,⟨Z595,(R (R Z1526 u22 22) u26 26),Z2487,(R Z3941 u22 22)⟩,⟨Z790,(R (R Z1791 u3 3) u33 33),Z2781,Z4043⟩⟩,⟨⟨Z186,Z1017,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3211⟩,⟨Z481,Z1222,Z2375,Z3609⟩,⟨Z668,Z1579,(R (R Z2644 u113 113) u123 123),Z3972⟩,⟨Z811,Z1865,Z2817,(R Z4064 u93 93)⟩⟩,⟨⟨(R u71 Z319 71),Z1118,Z2253,Z3304⟩,⟨(R Z514 u3 3),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2414,Z3696⟩,⟨(R u7 Z722 7),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u50 Z2660 50),Z3997⟩,⟨Z902,(R u101 Z1901 101),Z2856,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4138,(R u1 Z45 1),(R u1 Z45 1)⟩,Z952,(R u37 (R u7 Z1974 7) 37),Z2902⟩,⟨(R u71 Z368 71),(R u71 Z1165 71),Z2332,Z3353⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1445 u124 124),Z2464,(R Z3902 u22 22)⟩,⟨Z772,(R u50 Z1732 50),(R u101 Z2729 101),(R Z4026 u26 26)⟩⟩,⟨⟨⟨Z159,Z4167,Z159,Z159⟩,Z997,Z2053,(R u61 (R u57 Z3117 57) 61)⟩,⟨Z455,(R Z1203 u22 22),Z2354,Z3496⟩,⟨Z599,Z1556,(R (R (R u50 (R Z2565 u49 49) 50) u58 58) u178 178),Z3945⟩,⟨Z796,Z1817,Z2794,Z4049⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1021,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3257⟩,⟨Z489,Z1226,Z2381,Z3644⟩,⟨Z687,Z1588,(R u50 Z2648 50),(R Z3980 u22 22)⟩,⟨(R u65 Z840 65),Z1869,Z2832,Z4069⟩⟩,⟨⟨(R u71 Z328 71),(R Z1126 u94 94),Z2260,(R Z3311 u124 124)⟩,⟨Z525,(R (R Z1389 u89 89) u123 123),Z2427,Z3756⟩,⟨(R u71 Z736 71),Z1637,(R u60 Z2664 60),(R Z4002 u22 22)⟩,⟨Z917,(R u37 Z1907 37),Z2875,Z4109⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2229788 ok2229788)
