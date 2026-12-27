import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (lf 106113677893785) (lf 140200551833759) (lf 15504007331)) (node (node (lf 5435957261) (lf 3293535) (lf 5435957261) (lf 5435957261)) (lf 15503646887) (lf 6241787981) (lf 68726792478821)) (node (node (lf 117110136348821) (lf 1277980) (lf 117110136348821) (lf 117110136348821)) (lf 35737416622125) (lf 122609976533143) (lf 8389615723)) (node (lf 1286173) (lf 11584834533905444192282) (lf 139103322218653) (lf 3449251))) (node (node (node (lf 4630683653) (lf 3440961) (lf 4630683653) (lf 4630683653)) (lf 6644080675) (lf 17248559265) (lf 1062977070778040516)) (node (node (lf 1204243) (lf 3359079) (lf 1204243) (lf 1204243)) (lf 32438613270563) (lf 6510223437) (lf 139104127590605)) (node (node (lf 10256777031044749778962) (lf 125356405981236) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3959857203) (lf 1008925627905638552) (lf 2072701)) (node (lf 1302559) (lf 16980074653) (lf 12913153249393756520478) (lf 3326223))) (node (node (node (lf 10268778629) (lf 3293515) (lf 10268778629) (lf 10268778629)) (lf 29140078338053) (lf 1026937276964839556) (lf 13208364209366475784230)) (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (lf 11068262641749675245580) (lf 14698586323) (lf 131407344877742)) (node (node (lf 10330320810210796666888) (lf 125358553464916) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1482805) (lf 9224371956933029675162) (lf 1720444884026638398)) (node (lf 12819095707) (lf 1564735) (lf 53332690051153) (lf 3277083))) (node (node (node (lf 95118293049477) (lf 3408215) (lf 95118293049477) (lf 95118293049477)) (lf 15369412773) (lf 15637979273) (lf 7315742763)) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3154468903) (lf 121510330671253) (lf 1007715)) (node (lf 972865490711134344) (lf 1396146124410372118) (lf 68725718556701) (lf 141304291885280)) (node (lf 35736342732817) (lf 69823216672799) (lf 9445746397716005191840) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (lf 123708011454621) (lf 35738356162593) (lf 57731139264581)) (node (node (lf 3288604689) (lf 3408225) (lf 3288604689) (lf 3288604689)) (lf 11208532105) (lf 7315628109) (lf 7315693645)) (node (node (lf 7822230220957885309074) (lf 102266124582956) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4362477613) (lf 999917878962077846) (lf 8523833435)) (node (lf 18143888187405) (lf 11585104749883086422042) (lf 139103053652125) (lf 3383707))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (lf 87650737709102135901454371) (lf 55531042021381) (lf 1062975421309026468)) (node (node (lf 1812127763) (lf 3506535) (lf 1812127763) (lf 1812127763)) (lf 10994520702001000833058) (lf 15101206733) (lf 1135037413930598604)) (node (node (lf 100615985504407) (lf 123157516910646) (lf 100615985504407) (lf 100615985504407)) (lf 3691405347) (lf 6241869851) (lf 1711436586065690716)) (node (lf 6375612447) (lf 12953428125) (lf 123710025195735) (lf 3195157))) (node (node (node (lf 1187977) (lf 3211601) (lf 1187977) (lf 1187977)) (lf 10773132750418740527108) (lf 15503909063) (lf 1044962122311188646)) (node (node (lf 29139004465171) (lf 3252619) (lf 29139004465171) (lf 29139004465171)) (lf 11068532857727317475340) (lf 14698569875) (lf 7449976881)) (node (node (lf 1261025489527685128) (lf 138552827412566) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387137825643986964) (lf 53332555816989) (lf 140204578824383)) (node (lf 14966841503) (lf 69823350956091) (lf 12986944728738600452128) (lf 3473693))) (node (node (node (lf 253969) (lf 3539287) (lf 253969) (lf 253969)) (lf 8412526040113556504708) (lf 1044949476048404616) (lf 16040960235)) (node (node (lf 117108257235091) (lf 3539327) (lf 117108257235091) (lf 117108257235091)) (lf 7449468967) (lf 990909030104334484) (lf 811059)) (node (lf 32437539397651) (lf 105015642841239) (lf 105181121531399715726917660) (lf 3195139)) (node (lf 53328528744465) (lf 106115691405495) (lf 1859683) (lf 3326251)))) (node (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (lf 123708011454609) (lf 1441187619047604256) (lf 13134568226422340206660)) (node (node (lf 11879456909) (lf 3539297) (lf 11879456909) (lf 11879456909)) (lf 96768164659336) (lf 14027432133) (lf 7315497005)) (node (node (lf 30238247673875) (lf 123156845821996) (lf 30238247673875) (lf 30238247673875)) (lf 11879702701) (lf 119311441764505) (lf 17114833147)) (node (lf 10478164982626875818004) (lf 12953542829) (lf 1826911) (lf 3178765))) (node (node (node (lf 13221798021) (lf 3211591) (lf 13221798021) (lf 13221798021)) (lf 11476983971) (lf 15369609413) (lf 61029942616135)) (node (node (lf 12013707411) (lf 3441003) (lf 12013707411) (lf 12013707411)) (lf 102816082649251) (lf 1728595) (lf 8523735147)) (node (node (lf 118209782145171) (lf 1523770) (lf 118209782145171) (lf 118209782145171)) (lf 12550840499) (lf 8255135771) (lf 17249050845)) (node (lf 4228112407) (lf 16980025517) (lf 123710025162911) (lf 3375385))) (node (node (node (lf 24740957888517) (lf 3342675) (lf 24740957888517) (lf 24740957888517)) (lf 15369281699) (lf 15637995717) (lf 7047274597)) (node (node (lf 46731190542357) (lf 3375485) (lf 46731190542357) (lf 46731190542357)) (lf 15906218149) (lf 46734814781461) (lf 7315529777)) (node (node (lf 119307280507029) (lf 126459138850916) (lf 119307280507029) (lf 119307280507029)) (lf 99517816152213) (lf 53332555767885) (lf 1153061709118554302)) (node (lf 35736342749213) (lf 69823350956079) (lf 1585320401323032608) (lf 3178785))) (node (node (node (lf 1302673) (lf 3178845) (lf 1302673) (lf 1302673)) (lf 56628540203047) (lf 876635) (lf 16846282987)) (node (node (lf 86321931657349) (lf 102264782405656) (lf 86321931657349) (lf 86321931657349)) (lf 16040468655) (lf 52232641470487) (lf 2056403)) (node (lf 10404369013426501148690) (lf 104465887019174) (lf 139103053766869) (lf 3260675)) (node (lf 87046201075363972919820304) (lf 140200686117047) (lf 7181492323) (lf 3522861)))) (node (node (node (node (lf 4630585349) (lf 3309887) (lf 4630585349) (lf 4630585349)) (lf 8265006124671624741008) (lf 12953575585) (lf 13134568224772871192612)) (node (node (lf 11879587985) (lf 3424613) (lf 11879587985) (lf 11879587985)) (lf 127555161342088) (lf 15906480325) (lf 68726792233005)) (node (node (lf 47832447000599) (lf 105565196386356) (lf 47832447000599) (lf 47832447000599)) (lf 12953460881) (lf 15101272277) (lf 17114816747)) (node (lf 14832345243) (lf 12550840477) (lf 53332690001951) (lf 3211535))) (node (node (node (lf 145136608681988) (lf 3162443) (lf 145136608681988) (lf 145136608681988)) (lf 1351717) (lf 15369543813) (lf 61029808136231)) (node (node (lf 14161207443) (lf 3408241) (lf 14161207443) (lf 14161207443)) (lf 1053944579064422562) (lf 6107619411) (lf 69826438324327)) (node (node (lf 963870386419859607) (lf 125357211287616) (lf 963870386419859607) (lf 963870386419859607)) (lf 12282388643) (lf 14967070931) (lf 69826438225983)) (node (lf 10805829783) (lf 1135012671697354924) (lf 1008928926708973726) (lf 3522841))) (node (node (node (lf 86321394720901) (lf 3473749) (lf 86321394720901) (lf 86321394720901)) (lf 12148121765) (lf 14027382921) (lf 1908967)) (node (node (lf 29139004465157) (lf 3473789) (lf 29139004465157) (lf 29139004465157)) (lf 3288719403) (lf 12544200348022960848916) (lf 13577299093589848621104)) (node (node (lf 720660063086346376) (lf 138553901154406) (lf 720660063086346376) (lf 720660063086346376)) (lf 30239992635415) (lf 53332555702301) (lf 141304359002337)) (node (lf 53330676293663) (lf 69823216705591) (lf 141302345474257) (lf 3162407))) (node (node (node (lf 1187857) (lf 3162463) (lf 1187857) (lf 1187857)) (lf 12282290339) (lf 1925339) (lf 1941613)) (node (node (lf 117108257235077) (lf 126454038577176) (lf 117108257235077) (lf 117108257235077)) (lf 12819226791) (lf 1540278906820018198) (lf 1728691)) (node (lf 837756402579759250) (lf 855784546461073558) (lf 139103322218709) (lf 3326211)) (node (lf 106113677910169) (lf 140200551866551) (lf 15504023779) (lf 3424565))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 286725) (lf 286725)) (lf 123705863938201) (lf 7084410014100092207262) (lf 15772442787)) (node (node (lf 2214731785) (lf 3318163) (lf 2214731785) (lf 2214731785)) (lf 127005875298467) (lf 5436448781) (lf 59930565189677)) (node (node (lf 117110136283269) (lf 138548935098396) (lf 117110136283269) (lf 117110136283269)) (lf 3288719405) (lf 999917878962176198) (lf 8389615707)) (node (lf 18143888236557) (lf 11585104751532957909034) (lf 139103053717709) (lf 3482023))) (node (node (node (lf 4630814725) (lf 3473729) (lf 4630814725) (lf 4630814725)) (lf 2886000675) (lf 1153027620231053472) (lf 1062977070778040484)) (node (node (lf 1543675923) (lf 3408231) (lf 1543675923) (lf 1543675923)) (lf 58826892337187) (lf 53331750395921) (lf 139104127590573)) (node (node (lf 10256777044239291965458) (lf 1474612) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3557187619) (lf 1794139) (lf 1711436586065690716)) (node (lf 2214846491) (lf 12953493677) (lf 12913288357932669026334) (lf 3457297))) (node (node (node (lf 1122437) (lf 3342667) (lf 1122437) (lf 1122437)) (lf 55528894341157) (lf 1630279) (lf 131407143526599)) (node (node (lf 15944596496403) (lf 3391859) (lf 15944596496403) (lf 15944596496403)) (lf 11068532859376786292772) (lf 14295916691) (lf 139654017663150)) (node (node (lf 10330320810210796666888) (lf 1736788) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387137825643986964) (lf 1810525) (lf 14093884496544365527102)) (node (lf 14966579355) (lf 35738356244535) (lf 53332690051105) (lf 3326235))) (node (node (node (lf 112711552966797) (lf 3424599) (lf 112711552966797) (lf 112711552966797)) (lf 15369281669) (lf 15638143185) (lf 7449960491)) (node (node (lf 83418980732527781374738436) (lf 3408255) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228243499) (lf 990910679573217476) (lf 1007699)) (node (lf 972865490711117960) (lf 1396149973036613654) (lf 68725718491165) (lf 141304157438144)) (node (lf 53328528777233) (lf 96111964126363120197550110) (lf 9445746397716005126304) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (lf 106113677861009) (lf 1441187619047604256) (lf 59930162520101)) (node (node (lf 5436088337) (lf 3440993) (lf 5436088337) (lf 5436088337)) (lf 15637733541) (lf 6241755149) (lf 7315693613)) (node (node (lf 7822230220957683957892) (lf 105564659515436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288702993) (lf 999917328870719638) (lf 8523833403)) (node (lf 51129505521677) (lf 12819325099) (lf 8265136760400524181660) (lf 3178761))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (lf 11208532131) (lf 1459212463857246212) (lf 1062977070777794724)) (node (node (lf 82814444134824463330082835) (lf 3539303) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 10994736874783114616866) (lf 123709085556881) (lf 1135037413930401964)) (node (node (lf 118208171548823) (lf 1490998) (lf 118208171548823) (lf 118208171548823)) (lf 3691405331) (lf 8255168603) (lf 1711436586065690716)) (node (lf 2080595991) (lf 16980123821) (lf 140202833862875) (lf 3211543))) (node (node (node (lf 1253513) (lf 3244369) (lf 1253513) (lf 1253513)) (lf 10773348923200854310916) (lf 15436792007) (lf 1071984270166769830)) (node (node (lf 46731190509587) (lf 3449251) (lf 46731190509587) (lf 46731190509587)) (lf 11068532859376786243596) (lf 981902380739747986) (lf 7449944145)) (node (node (lf 1261025489527668744) (lf 125359358771296) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387137825643986964) (lf 68725718605909) (lf 140204578693311)) (node (lf 8191210140627843104918) (lf 35738356211759) (lf 1585320401457348640) (lf 3490077))) (node (node (node (lf 385041) (lf 3359067) (lf 385041) (lf 385041)) (lf 1368103) (lf 1044953874094915720) (lf 15906726115)) (node (node (lf 99516339626131) (lf 85772107743256) (lf 99516339626131) (lf 99516339626131)) (lf 7449600047) (lf 990910679573102740) (lf 679987)) (node (lf 50031738724379) (lf 100617327796375) (lf 123709890978005) (lf 3219847)) (node (lf 53330676293657) (lf 140200686117051) (lf 6913040483) (lf 3391789)))) (node (node (node (node (lf 872488965) (lf 3522875) (lf 872488965) (lf 872488965)) (lf 7084274890716363292816) (lf 1441187619047604256) (lf 13134568226422340206628)) (node (node (lf 10805715081) (lf 3309923) (lf 10805715081) (lf 10805715081)) (lf 127555161342116) (lf 14832771277) (lf 68726792429645)) (node (node (lf 47830433718291) (lf 125355869110316) (lf 47830433718291) (lf 47830433718291)) (lf 12953460911) (lf 15101272279) (lf 16980599019)) (node (lf 10478164980977407000588) (lf 12953542813) (lf 53332690034775) (lf 3195149))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12013854883) (lf 13758931077) (lf 61029942616103)) (node (node (lf 14161191059) (lf 3457387) (lf 14161191059) (lf 14161191059)) (lf 837765199746654370) (lf 5839167571) (lf 8523735143)) (node (node (lf 118209782210711) (lf 138550948364346) (lf 118209782210711) (lf 118209782210711)) (lf 12148170915) (lf 104576584825608357357961242) (lf 16980484317)) (node (lf 6375596055) (lf 16980025501) (lf 140202833862815) (lf 3408153))) (node (node (node (lf 42334217805837) (lf 3375445) (lf 42334217805837) (lf 42334217805837)) (lf 99517413499043) (lf 13356277897) (lf 197919140266084)) (node (node (lf 29138736029701) (lf 3391869) (lf 29138736029701) (lf 29138736029701)) (lf 15906218125) (lf 1531274456545771588) (lf 7047094321)) (node (node (lf 88520954929289) (lf 1867876) (lf 88520954929289) (lf 88520954929289)) (lf 12148056213) (lf 68725987057749) (lf 1153061709118423230)) (node (lf 53328528793629) (lf 69823350956063) (lf 123710025212113) (lf 3359011))) (node (node (node (lf 1433745) (lf 3195229) (lf 1433745) (lf 1433745)) (lf 1324087980348203042) (lf 181426532859980) (lf 16040943787)) (node (node (lf 99516339658901) (lf 105563317338136) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 52232641372183) (lf 2056371)) (node (lf 87421711769747) (lf 104465887019158) (lf 121510733455517) (lf 3285391)) (node (lf 88521357631641) (lf 140200686117039) (lf 6913024035) (lf 3178801)))) (node (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (lf 1335331) (lf 17248559295) (lf 13134568226422339960868)) (node (node (lf 14027071633) (lf 3457381) (lf 14027071633) (lf 14027071633)) (lf 127555161325704) (lf 13758931085) (lf 139104127639781)) (node (node (lf 47832446984211) (lf 116560312827956) (lf 47832446984211) (lf 47832446984211)) (lf 864788446912544912) (lf 123709622493337) (lf 17114816731)) (node (lf 14832378013) (lf 16980074677) (lf 69825498701855) (lf 3244303))) (node (node (node (lf 84122371432581) (lf 3195211) (lf 84122371432581) (lf 84122371432581)) (lf 29140078338083) (lf 125908377247941) (lf 13208364209916567371846)) (node (node (lf 12013756563) (lf 3441009) (lf 12013756563) (lf 12013756563)) (lf 1417261) (lf 5839151123) (lf 140203773485287)) (node (node (lf 963870386419851410) (lf 126456722931776) (lf 963870386419851410) (lf 963870386419851410)) (lf 12282388627) (lf 16846151899) (lf 1720444884832075870)) (node (lf 12819112095) (lf 1135012671697289372) (lf 1144037465621479582) (lf 3162395))) (node (node (node (lf 95117487743109) (lf 3490133) (lf 95117487743109) (lf 95117487743109)) (lf 11611185285) (lf 15638143175) (lf 1908965)) (node (node (lf 46731190509573) (lf 3506557) (lf 46731190509573) (lf 46731190509573)) (lf 3288719399) (lf 1531274456545656852) (lf 1657385143260282928)) (node (node (lf 7969714099905612644488) (lf 2064508) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307581975) (lf 68725987057693) (lf 141304359002305)) (node (lf 18143888220177) (lf 69823216705583) (lf 141302345474209) (lf 3211559))) (node (node (node (lf 1140957193) (lf 3211615) (lf 1140957193) (lf 1140957193)) (lf 15503515811) (lf 15705260236) (lf 7315742821)) (node (node (lf 117110136316053) (lf 1245208) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 1540282755446259734) (lf 137454121795762)) (node (lf 981871590655615122) (lf 1531963) (lf 123709890928797) (lf 3350935)) (node (lf 123705863954585) (lf 140200551866543) (lf 15772459235) (lf 3473717))))) (node (node (node (node (node (lf 286739) (lf 3424567) (lf 286739) (lf 286739)) (lf 106113677893777) (lf 9371810785588751483038) (lf 1053968771944571042)) (node (node (lf 3288473609) (lf 3342687) (lf 3288473609) (lf 3288473609)) (lf 1035927981531652258) (lf 6241755205) (lf 68726792478765)) (node (node (lf 6641530511650192507012) (lf 98967589650476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362477615) (lf 999917878962176150) (lf 8389615675)) (node (lf 51129505521691) (lf 11585104751532957909018) (lf 121510330736797) (lf 3514795))) (node (node (node (lf 78582687194285503361908741) (lf 3506497) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 6644097059) (lf 1613893) (lf 8707908163813707907236)) (node (node (lf 1812111379) (lf 3424615) (lf 1812111379) (lf 1812111379)) (lf 58827831877675) (lf 6510223377) (lf 130307497500845)) (node (node (lf 100615582834835) (lf 102266795671606) (lf 100615582834835) (lf 100615582834835)) (lf 3557187603) (lf 6376104027) (lf 208915598884972)) (node (lf 2214846487) (lf 12953493661) (lf 12913288357932668993566) (lf 3358995))) (node (node (node (lf 10268844169) (lf 3490125) (lf 10268844169) (lf 10268844169)) (lf 55528357404677) (lf 21878194247) (lf 1071984270166999238)) (node (node (lf 29138736029715) (lf 3424627) (lf 29138736029715) (lf 29138736029715)) (lf 90673421184014633310388236) (lf 14698602707) (lf 139654017630382)) (node (node (lf 1261025489527685140) (lf 138552693194836) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 169328347856932) (lf 53332555817045) (lf 141304358887615)) (node (lf 12819095703) (lf 35738356244527) (lf 53332689952801) (lf 3391773))) (node (node (node (lf 918828891648401540) (lf 3473751) (lf 918828891648401540) (lf 918828891648401540)) (lf 125905692565637) (lf 1044953874766020804) (lf 7181459499)) (node (node (lf 86321931657363) (lf 3441023) (lf 86321931657363) (lf 86321931657363)) (lf 7449468971) (lf 990910679573217428) (lf 1007667)) (node (lf 1269787) (lf 11437260579116744491030) (lf 105181121531399715726983244) (lf 3162371)) (node (lf 53330676293661) (lf 96114251527134608856825886) (lf 9445746397715736690848) (lf 3244331)))) (node (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (lf 123705863905425) (lf 175926223028272) (lf 57731139018789)) (node (node (lf 5436219409) (lf 3490145) (lf 5436219409) (lf 5436219409)) (lf 11879637129) (lf 7315496973) (lf 8389501005)) (node (node (lf 7822230220957885309060) (lf 116559775957036) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4362477585) (lf 123709622509781) (lf 8255266875)) (node (lf 10477894764999764770828) (lf 9224227823600260169882) (lf 9298167940976811278492) (lf 3211529))) (node (node (node (lf 11074183301) (lf 3195205) (lf 11074183301) (lf 11074183301)) (lf 12013838499) (lf 1459221259950268420) (lf 1892455)) (node (node (lf 10134659219) (lf 3309929) (lf 10134659219) (lf 10134659219)) (lf 10994736881380318601250) (lf 15101206673) (lf 1957999)) (node (node (lf 118209782161559) (lf 138550679928886) (lf 118209782161559) (lf 118209782161559)) (lf 3959840803) (lf 6376087579) (lf 208915598770268)) (node (lf 4228112411) (lf 16980123805) (lf 123710025195679) (lf 3227927))) (node (node (node (lf 1155085) (lf 3342673) (lf 1155085) (lf 1155085)) (lf 11611185315) (lf 14027382981) (lf 1071983720075411622)) (node (node (lf 46732801122323) (lf 3187075) (lf 46732801122323) (lf 46732801122323)) (lf 15906218155) (lf 1744981) (lf 7449944113)) (node (node (lf 88520954929301) (lf 1835104) (lf 88520954929301) (lf 88520954929301)) (lf 169328347742228) (lf 51133398294557) (lf 140203773386943)) (node (lf 1318945) (lf 35738356211743) (lf 12986944728738600452128) (lf 3522845))) (node (node (node (lf 385055) (lf 3440987) (lf 385055) (lf 385055)) (lf 30239724199971) (lf 1044953874766020744) (lf 15906726059)) (node (node (lf 117108525670547) (lf 94568200896536) (lf 117108525670547) (lf 117108525670547)) (lf 11879702695) (lf 1761367) (lf 1666398938913718322)) (node (lf 50031738740763) (lf 105015642742935) (lf 139103322218715) (lf 3227907)) (node (lf 53330676293649) (lf 106115691372719) (lf 7181475939) (lf 3440941)))) (node (node (node (node (lf 1409359877) (lf 3244351) (lf 1409359877) (lf 1409359877)) (lf 8264866511433774596240) (lf 175926222913568) (lf 107598382910851810972958756)) (node (node (lf 11879456905) (lf 3375461) (lf 11879456905) (lf 11879456905)) (lf 1044931881714614408) (lf 15906513101) (lf 68726792429613)) (node (node (lf 30238650343447) (lf 1409068) (lf 30238650343447) (lf 30238650343447)) (lf 12953460909) (lf 123709622509721) (lf 16980599003)) (node (lf 10478164982626875768844) (lf 16980123835) (lf 69825498701915) (lf 3244301))) (node (node (node (lf 1122313) (lf 3293511) (lf 1122313) (lf 1122313)) (lf 15235080355) (lf 15369674949) (lf 61029808365639)) (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (lf 1053937981860438178) (lf 6107603027) (lf 7449927727)) (node (node (lf 819742003801809042) (lf 116561118134336) (lf 819742003801809042) (lf 819742003801809042)) (lf 12148170899) (lf 14967087323) (lf 1153060609606910172)) (node (lf 6375858207) (lf 16979959965) (lf 140202699612375) (lf 3424537))) (node (node (node (lf 9887797112474236461060) (lf 3391829) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 125905692565667) (lf 14564335815) (lf 15638257893)) (node (node (lf 46730922074117) (lf 3416479) (lf 46730922074117) (lf 46730922074117)) (lf 8707655931444491223180) (lf 1531274456545771540) (lf 1657385143260479568)) (node (node (lf 119307817394327) (lf 138553766936676) (lf 119307817394327) (lf 119307817394327)) (lf 99517749035156) (lf 53332555767837) (lf 1153061708313116862)) (node (lf 35736342749209) (lf 34638576148527) (lf 123710025212065) (lf 3178789))) (node (node (node (lf 1433759) (lf 3277149) (lf 1433759) (lf 1433759)) (lf 1324114368627269666) (lf 1794253) (lf 15772442795)) (node (node (lf 117108525703317) (lf 116558433779736) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 1540282755446358086) (lf 1859795)) (node (lf 102815008792731) (lf 100617260679318) (lf 139103053766813) (lf 3293443)) (node (lf 106113677910173) (lf 140200686117023) (lf 7181459491) (lf 3375413)))) (node (node (node (node (lf 4630618117) (lf 3375425) (lf 4630618117) (lf 4630618117)) (lf 2617548835) (lf 141300197744817) (lf 130307497681061)) (node (node (lf 14027202705) (lf 3506533) (lf 14027202705) (lf 14027202705)) (lf 1400875) (lf 15906611405) (lf 130307900350637)) (node (node (lf 47832447049751) (lf 117659824472116) (lf 47832447049751) (lf 47832447049751)) (lf 1466419) (lf 14564368537) (lf 17114816699)) (node (lf 14832345237) (lf 12550774941) (lf 69825364451415) (lf 3260687))) (node (node (node (lf 9731907717) (lf 3244363) (lf 9731907717) (lf 9731907717)) (lf 55528357404707) (lf 125907840311429) (lf 13208364209916567371814)) (node (node (lf 14161240211) (lf 3457393) (lf 14161240211) (lf 14161240211)) (lf 26941055131685) (lf 12470404365078758055954) (lf 140203773485231)) (node (node (lf 1253401) (lf 1572928) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 14967070875) (lf 1720444884832075838)) (node (lf 14966595743) (lf 1135009372759752860) (lf 1144036915530088606) (lf 3195163))) (node (node (node (lf 95118293082253) (lf 3539285) (lf 95118293082253) (lf 95118293082253)) (lf 15369347237) (lf 15638077637) (lf 1925227)) (node (node (lf 46732801187861) (lf 3539325) (lf 46732801187861) (lf 46732801187861)) (lf 4228259887) (lf 119311307530437) (lf 1657385142991847472)) (node (node (lf 972865490711134356) (lf 2080894) (lf 972865490711134356) (lf 972865490711134356)) (lf 1396149973036711974) (lf 68725718556749) (lf 141304358772929)) (node (lf 35736342732825) (lf 69823216705567) (lf 9445746397716005191888) (lf 3227943))) (node (node (node (lf 2214731789) (lf 3244383) (lf 2214731789) (lf 2214731789)) (lf 12282355879) (lf 1679437) (lf 8389501035)) (node (node (lf 99516339626117) (lf 138548666662936) (lf 99516339626117) (lf 99516339626117)) (lf 16040583343) (lf 12617996332616565440534) (lf 2056315)) (node (lf 981886983952629915) (lf 34638576050203) (lf 139103322218701) (lf 3416479)) (node (lf 123708011454623) (lf 140200551866527) (lf 15369789603) (lf 3506485))))) (node (node (node (node (node (lf 141839281831940) (lf 3473719) (lf 141839281831940) (lf 141839281831940)) (lf 123705863938193) (lf 1581121) (lf 1876069)) (node (node (lf 5435957257) (lf 3375457) (lf 5435957257) (lf 5435957257)) (lf 11879637157) (lf 5167947789) (lf 8389501029)) (node (node (lf 7822122132367603810436) (lf 100067101294636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416605713) (lf 972895731106496662) (lf 8523833451)) (node (lf 51129237069845) (lf 11585104751532957843482) (lf 139103053717661) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3522881) (lf 10000343173) (lf 10000343173)) (lf 6644129827) (lf 55531042086981) (lf 1044961022799544484)) (node (node (lf 5570207763) (lf 3457383) (lf 5570207763) (lf 5570207763)) (lf 58827831861283) (lf 1513262256791060496) (lf 139104127393965)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (lf 3959873587) (lf 6241869907) (lf 208915598884956)) (node (lf 4228128799) (lf 16980123829) (lf 12913288357382577635358) (lf 3178773))) (node (node (node (lf 10268844169) (lf 3178833) (lf 10268844169) (lf 10268844169)) (lf 55528894275589) (lf 21878325319) (lf 1071984270166999206)) (node (node (lf 46730922074131) (lf 3539315) (lf 46730922074131) (lf 46730922074131)) (lf 11068532859376786292748) (lf 14430134419) (lf 7449976913)) (node (node (lf 1261021641035644936) (lf 1753174) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 169328347856916) (lf 68725987057755) (lf 141304358756543)) (node (lf 14966579351) (lf 35738356244511) (lf 1585320401457348688) (lf 3440925))) (node (node (node (lf 918828892453707908) (lf 3490135) (lf 918828892453707908) (lf 918828892453707908)) (lf 125906229436549) (lf 972891882010476680) (lf 109412288176133265261609002)) (node (node (lf 99516071190675) (lf 3506559) (lf 99516071190675) (lf 99516071190675)) (lf 4228243495) (lf 972894631594852500) (lf 811091)) (node (lf 32437673631771) (lf 105015642841255) (lf 105180088500219139439820828) (lf 3187075)) (node (lf 35736342700049) (lf 96114251522628260181950494) (lf 9445746396616225063072) (lf 3309867)))) (node (node (node (node (lf 10872832132) (lf 3391803) (lf 10872832132) (lf 10872832132)) (lf 123708011454617) (lf 175926223028256) (lf 59930162274341)) (node (node (lf 82209907429036952849055752) (lf 3514795) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15637815463) (lf 100344827939109294114897932) (lf 8389500973)) (node (node (lf 1237015) (lf 117659287601196) (lf 1237015) (lf 1237015)) (lf 11215908654132681342992) (lf 14564384981) (lf 8255135803)) (node (lf 85837127537679366701088780) (lf 12953542837) (lf 9298154428528259072156) (lf 3227913))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (lf 15235063971) (lf 14295867589) (lf 57731273482279)) (node (node (lf 10403094675) (lf 3359083) (lf 10403094675) (lf 10403094675)) (lf 102816082665643) (lf 123159329734800) (lf 7449960551)) (node (node (lf 100615985488019) (lf 123157785346106) (lf 100615985488019) (lf 100615985488019)) (lf 12282405043) (lf 6107586587) (lf 17249050861)) (node (lf 6375596059) (lf 12148121757) (lf 140202833862871) (lf 3277079))) (node (node (node (lf 24740957921293) (lf 3227987) (lf 24740957921293) (lf 24740957921293)) (lf 12148056227) (lf 14564253893) (lf 1908841)) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (lf 15906250925) (lf 51132995624981) (lf 7449747505)) (node (node (lf 84122774184073) (lf 138553498501216) (lf 84122774184073) (lf 84122774184073)) (lf 12148170901) (lf 68725718605853) (lf 1153061709118554334)) (node (lf 18144022470681) (lf 69823350956087) (lf 1585320401457250336) (lf 3522847))) (node (node (node (lf 148437157003280) (lf 3490139) (lf 148437157003280) (lf 148437157003280)) (lf 56628540137507) (lf 1044953874766004360) (lf 16040943843)) (node (node (lf 117110136283283) (lf 98966247473176) (lf 117110136283283) (lf 117110136283283)) (lf 12819243183) (lf 52232641470535) (lf 2056419)) (node (lf 10404368998033204142098) (lf 855784546461073558) (lf 123709890977949) (lf 3252619)) (node (lf 87046200935750735069642768) (lf 106115691372703) (lf 6778806307) (lf 3457325)))) (node (node (node (node (lf 2483101701) (lf 3277119) (lf 2483101701) (lf 2483101701)) (lf 8265006124671624773776) (lf 12953575601) (lf 13134550210374361710628)) (node (node (lf 14026940553) (lf 3391845) (lf 14026940553) (lf 14026940553)) (lf 127554490237064) (lf 14832738501) (lf 59930162339885)) (node (node (lf 47830836387863) (lf 138550008840236) (lf 47830836387863) (lf 47830836387863)) (lf 11879686289) (lf 14564384921) (lf 16980598971)) (node (lf 10805813403) (lf 12550840493) (lf 69825498701911) (lf 3162383))) (node (node (node (lf 13745036271621) (lf 3342663) (lf 13745036271621) (lf 13745036271621)) (lf 8338730055520019054755) (lf 14295801989) (lf 61029808365607)) (node (node (lf 12013723795) (lf 3375473) (lf 12013723795) (lf 12013723795)) (lf 1053944579064430763) (lf 5704933395) (lf 8523735087)) (node (node (lf 963857191877664914) (lf 123158187999296) (lf 963857191877664914) (lf 963857191877664914)) (lf 12550856883) (lf 14832853147) (lf 2089087)) (node (lf 86441664369572614550798358) (lf 864793395117523100) (lf 140202699579551) (lf 3490073))) (node (node (node (lf 9887797121270329483268) (lf 3424597) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 125906229436579) (lf 15638077639) (lf 15638257893)) (node (node (lf 46732801155093) (lf 3441021) (lf 46732801155093) (lf 46732801155093)) (lf 1433647) (lf 1531270608053633044) (lf 1657385143260479536)) (node (node (lf 88520954912905) (lf 1884262) (lf 88520954912905) (lf 88520954912905)) (lf 1499191) (lf 68725987057741) (lf 1148555359906676926)) (node (lf 53328528793625) (lf 34638576148511) (lf 123710025113761) (lf 3309861))) (node (node (node (lf 11678236816) (lf 3342685) (lf 11678236816) (lf 11678236816)) (lf 11745419427) (lf 1925325) (lf 9224444023324234498218)) (node (node (lf 99516071190661) (lf 125354526933016) (lf 99516071190661) (lf 99516071190661)) (lf 16040452267) (lf 1540282755446358038) (lf 1859763)) (node (lf 120409073885339) (lf 104465886920854) (lf 123709890928845) (lf 3318163)) (node (lf 123705863954589) (lf 105015911309487) (lf 13060772241828668530722) (lf 3391797)))) (node (node (node (node (lf 2483200005) (lf 3408193) (lf 2483200005) (lf 2483200005)) (lf 2885984291) (lf 12953460897) (lf 125909316706469)) (node (node (lf 7674638256168252833928) (lf 3539301) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32438747504683) (lf 1712209) (lf 139104127639725)) (node (node (lf 10256632915856673923090) (lf 123157382692916) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3691421747) (lf 15101272217) (lf 16846250171)) (node (lf 8117288054694580748428) (lf 16980074669) (lf 69825364418591) (lf 3293455))) (node (node (node (lf 10268778629) (lf 3260747) (lf 10268778629) (lf 10268778629)) (lf 55528894275619) (lf 125908377182341) (lf 13208337187768711561254)) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 59926672416811) (lf 14430150867) (lf 140203773452463)) (node (node (lf 18143619768341) (lf 123159530176596) (lf 18143619768341) (lf 18143619768341)) (lf 12550824083) (lf 14698569883) (lf 1720444884831944766)) (node (lf 10671579287) (lf 1135012671294636188) (lf 1843297) (lf 3244315))) (node (node (node (lf 112711552868493) (lf 3359063) (lf 112711552868493) (lf 112711552868493)) (lf 12148056197) (lf 15638143173) (lf 7449976939)) (node (node (lf 46732801122309) (lf 3359103) (lf 46732801122309) (lf 46732801122309)) (lf 7449485359) (lf 121510599237829) (lf 1657384043480219696)) (node (lf 972861642219094152) (lf 1396149973036711958) (lf 51132995575837) (lf 141304224555201)) (node (lf 53328528777241) (lf 69823216672815) (lf 8302034753247350751392) (lf 3260711))) (node (node (node (lf 3288473613) (lf 3277151) (lf 3288473613) (lf 3288473613)) (lf 15503581351) (lf 5436448837) (lf 7315742765)) (node (node (lf 117108525670533) (lf 100066027552796) (lf 117108525670533) (lf 117108525670533)) (lf 1450033) (lf 122610110881943) (lf 8523849851)) (node (lf 981886983952621714) (lf 67623924883483) (lf 123709890863261) (lf 3424517)) (node (lf 88521223381137) (lf 140200551833775) (lf 15772475619) (lf 3522869))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43c01a80111452244a526c40b068628964bb881e92272894489825d04a2292c4864a498a3a2922489c91312820934525c51d001e2926074815e9453288c1bf806900d600dc50f835906b609ac0428083002e00541a487f70ffa1df43c2881f10b6102c5144a4784ba0a42514c10f00f2005400c8035145228f432d891184ba242c14c831300ee07e40b0851f09b615544884a3d929628ee2aa84da945300d4512ca25145128de46787e2945324e448983150521288e1bf826b006a23be4778a22944b196c14b4a238eee0a5a510c9af0f8925be42b87810f8e0652477c8ef1242097448248ef9456096448948c1924621c651889428acb01ac00187e3144a288a1bfc10f04d601a40358037143e0d6c1ac8001147602140418079002e005400c8013006a000c1bf840b103e1df43e287eb0fee065416583430a52198451184730ed620e441f87db0ece1dcc13a88710f8205c41bd86150ac91f7e127896e8acb19e415d8565147a23d447b88ef086a196c130862a8acb101c0c0855511f615943bbca370cb624822b2c5650c5f147c4a64565852e057c2b28a2b076d15964b0892086ff043c034806b006e287c1ad835900021f7c0908a3b010e02140418079002e00540098035000628a41a18a210fea1fdc3fc8839107620fc42087890efa1e043b3876b0ee61ddc460888911721f1c3f688710fb61f043f38195059609d4512817106fe18bc2f586950dda12cc27885cf0ac918be135810f0c5e23ec51ec2bb03021a3c2b285bf147e28f432d8952947f14744a14a3d8532058451e831b00ea085a51ec3130dbb07e403b463781d2003a317c4b30dda18dc31786dc9453043c135806900d600dc50f835b06b200043ef8121147613b40428083002e005400c8013006a000c51f852914461dac3ed82750c5a28f430a8a289467130c05f46158bd61a2c32882cb148a1852514ca291466248448d844b086a196c28e846a947b01ac001810f04d601a401b8a1f06b60d6400087df024228ec01a80130032005400b8083010a28fc2948a230ed61f6c13a8555096628f42f58a470cc211cc41f87730f8205c41bf86ed11821e2442984d6948f0b2c30c8a458fda290e4658898947b28a451e89191472247a51eca2b1297252c51e8a418a3e058251fc4ed032a1f1c3e487810f06215c3f782cb146a1a2c33c8a291466248448d84350cb61474310846b0bf2112a51ec939041e252a51dc085010600dc00b8015002600d451f877d103e102c51d83430ff21e043e387ed147928fe3e287eb147b065424482ca94771a4416587ef0f061f240ca85590abe158c51d88fd11e60e9c4774a3b947624fe518893f126a28e628f8a38945323dc32d8a289477246c48c891f0a3a28e61078160945f1e0442b84da8fbf01ac00187ab0f5e1dac3b987e30fbe09d45128a23010a020c00b8015002628bc0ca87c90f061fbc34882ca946f28ac4a94a3589661362519ca3114562502518c0fb0a3a057a517c087010a005c009848905961fac3be88b90dbe18cc36d4a2d8a2e251a514c8f7145223ba515c65b1453098414b4a278c6e1cf2512c47102d60ab2511c83b0f7a01a40008171054a11ca510c3430ff21e043e387ed032a0b2c24485290cc211ca50fc0030002047c13987af116a1f7a4fdc9fb081928764ee8410943727cc44346038c061bea50cc1c302f5285e1ec873e942b0d7c0a28a13900223843d84a118d6a1abc507c06f08e61e64467883a941b0dc41ba81c5026d137637a84dd0c4d282e2bd84e4941326ac20a4a07904a2236447888c91a7172c4698a0591aa2222501c81f0829280625f850693ff26a445c49fd93e622da4fdc73d13bb277446f48a591962292405c787101527e62aa81e50b9527de21f862893eb05941c249f391c2237a4f8c32f06e527be38b86fa9143228431e49ed89861bea4f5c5f90cae191a4f4c3350666003a4f3c5970b95279625f850493c72394402c8cb1009278627b89df91ca218e465886293bb238440e47ff8f0e1ffa4edc4bf0a0527660a389d78fee23543d949d58cf21c924e9c6ed0e4e23044e8c8e111a1273e4da87fc939b03a426184e49397158439349c9841a01da4e3c8c10dd92716259856109a91e8603780390f2e23343c5477b80de1dec3d049c38ab6172a4e0c239068926fe1218344937b08c414249bb87061c9415f840c9313262426a49b986421cac1a389b792f6235a4dac78510b526ce1908346935b07ac4d649b19356103a4d7c8d5103d26b620787271357207c4d4c8d511a5269e1308354934b22544d1c8e11141268640e899f91c220024cec8cb1041266e0ca819100a205a40b38999800e01bc3b488cf0f311e560ca819100ae05a43ca876f800e1db63b7876c932f1fec4cac8bf1135264e190834493230c7c1a2498f863e0d1a413c787104d26362b885838b0611ea4c5c3f107f20eda4c4c81f130f235442a498580e201cc2014983800e11cc3b688c910792606060835492ff15e439a497d90420c7c1a2897b8f021fe23bcc0070ef61de24bcc7050e4925de46a87f68fe71e5c46687f292eb0ce41b941f7840e07dc03b4973849e097c00749718dd20d724b7c0e7001d25b613886b50c7925ae25085590ba125a62a485930b95259e21a84e292cb24c448a83c312c70c24206496181ce03dc4afc24f001d) (q (ReplayFast.packedGroup 6 0xd2a531c251052d298648f892294bf17e43104a5d8d46188a3e2c8d50f892966512834c86fb0df42084a4b8932125c39a42c5858a00dc47d441f85020a5a162c41f058a02140418017002a247a51ac7110e69247e1a687f7923e1fda514ca210829280e0738354935f29641aa49a58786102a4b0c71d071924de2248506923f1df450148998dfe225e34a87248f9326bc30d42cf8986139a162c087010a020c03c8017002a0064009803500220b3c16247838ac2185e3828726859f193c08786590cb6255c4a98923118217ac3e48617122a225c44c889b0efa1e043c188890f8e21643ef8161059e0c4403b81fb129a15542e847df86fe28b2167c259052205840af80e7001e09dc03b81fb123e2532162c2c502ca043c0438083002e005400c803500221f7c49188c104b20a5c14d82cf126e147c5168a35129924de4a98a3102be12440738443001e09ec4ab85eb0ca218fc4d28616859f24dc167862292831b8c39347df802200d40098019002a020c08781650fbe248c46089e912811f7e00880350026006400a80790106043c20f87df080e0a5c176831a8fbf0a6c14c822b14961f7c52e861512c2147c516894d096628a24b0c29b12c2057a52ec29b04c2248a3efca3f12361f7c0af441f806e107c47d493b859624ec3924a5b917e236252cc97306a628ca20fc41f1279295e21a862694ab093418882770529293613c833906e928e618f83489297252c44d493f87e21d4220fc035021e28e420f831500f20044526894d127e28fc5298161049a07e4148827700ed24fe0418017002a0064009893e94a7292c4a14a51947224fc4a64a4d806a107c0438085002e00644ac8a4c949f226c45f885892b3193c32c865b12ae248c4a985eb0c2e0e9c44b895b0efa1a1c4ac4a4d862a294414d4a4784fa0fb41bb4a45911e236a520c2ef147b06ec03b4a3b8f92254a511c6dd02c125be128862692970d2c3c187fa927f15540ca87c70f021fe442b834b0dd613623e6c7870f9924ee46c87ef917e1fba20fc41f122915961898076883f043c0438085010601e400b80150032004c01a8011083e15944914935917221c646a88968acb0b140428083006e01a400b8015002600041a687f50ff21e243c088010f8e1fb40ca82cb058214a4244866108e6159441f876b0ee61eac3e0811f127e05c230ac29b053208ac134441f82ca107c49a88710c9e19644a586151275252e1d3894a90e3059420f88711269256645c86de9297252c34a82cb148a186a4a5c61512b124fe193837d06b90d0e34a856106860b2a438c9e910e224fc4a0c97301ce057c05f851f0962135c4b7894c927f27a414b835501ce003c13d87c98c2a255a20fc65b04c228c41a089370c4619e416587ed0fde1e043c188570f92065420f8a23127e0e9c2ad8944883f28ac32d826105360bb451d856106360e9c20f8a41129d24d6518894b126a250250fc8890ba1281626084e4892311b42358491088124de37a86f70bfa003c07380be926b28ec47bc555140923be2ad81948c6f1bd42fe863709cd0dfe25984d6868706543f788bf0f910b161bf806900d600dc50f835906b609ac0878087010a020c03c8017002a0064009803500220b141a18015002e020c042806900d600dc50f835b06b229341358019006a23bc47b864f0cb2255c2f58a5291f316bc28248f7852e294448a48ef806a09ac00a801701060214034806b006e287c1ad8359149a23ba1a1c011006a004c00c8015002e01e401b8083010a021c087826b00d201ac50f835b06b20dfc1628a4f068623b44798315148e23dc1a487fb0f06226c47c82989217158439548f98c9e196430b85eb11f10d0e01a80130032005400b8079006e020c043810f04d601a40358a1f002202141ad835906fe0b14527834306921fe43fd87fd0f021e0c3c287c71136216c485492188921922485c90b0c9e196430b85eb12ad242e14b82991226242c1268311001e01dc4908a4912692486490851f09b6155449b492182c207ec49b891f8aaa0652489c31512290d0e01a80130032005400b8079006e020c043810f04d601a40358a1f002202141ad835906fe0b1452783490ffa1e1442d8011006a01e40878913002a00641a18a3c923b1eac488c8cf0f790d0e32d8911052d0b161a182c508160b0448cc81f0fd723543f5434386860b0448c87f8858b0b1447d477781de28ca162c777124624741628299049e24f41898a55001d247614b82c58c9e1a2c30d8a450589246646587ec8eef1ddc49089190cb60a64189807703f2058428f851d0a2e247c48d891d146b155451a8a058ba224e650288548eef28ac49c8777052e0a644b9831314ab039c03b81f902b126be4d7889694a7296430b4a23923228c449a437f80d60dfc5118a5300d200dc50f835904d6005c00a8019006a000c52b8349149e2954034806b006e287c1ad80850106296644b877d103e102a52bc06b14a6005c00c80030ff61e0c44d8a558c2e186433082ab0fc61dac3ed865104e9294e00185eb0bda09d41558a370fb5293e48a8a4f14a309644914a4f85220c5449e4a2989ae25be2aa896e9447005400b8083010a01a40358037143e0d6c1ac8a23149a0dfc1358035145223b447b88f3062a291a514c015002e020c042806900d600dc50f835b06b2288c526837f04d6) (ReplayFast.packedGroup 6 0x4cc1b94af995f20d1a5c4c727170f26dc1a64b858ce21d4c13e8b838de60dc25c0c5af0ead29fe09685088ff329fc3fc4b7f808a05623e8c7d100dd2df6060815a8fa31e5c46687d096f709743154b798d761d425a5c0dd16952dde06e89b296eb112428443e587ca205e40b806e8f3b22d43ce4b738b2e2cf253fca7f0c2d2dc612d829a91432384450458f8302163a5b7c0dd16612db637f872696d7049c2824b698cf218aa312c25d0bf218925b3c425018213625b2c4b309a92d8e1b98371025229aa5b0c27d06e12d2637f8b4896bf00b40854b5d8096058a5adc3ef07da01da2b2c3190ac919c63aa87530de619c41b882810d812d661ff840100ed2d5e096816096ab011404f4b538bf6188a522c68f0e59216e42d8a450e592d4637184d2969f12cc27c4b4d80560a42554c04315512d2e1a38b498ff229fc3934b47821e2d162c88504968719cc15a4b4180920a6259fc4b90b2613d259ec6ff0e7d2cee4668765000d20be464882e9673012c14c478f91921e3a59bc5070a1213142dd4b3593462342599c0dd09662cc61a38b2f939e1352596c827081d2cae3828b298ab61c9a421c84308e505260a48b27933a1052592c0d7163f1edc0a5414382861ede58f87b696470c7c590c0d7068d2c7e44787fd068d2c7618f83609637161c2724b198a1e139258bc5710a8128f62bd851909d50dbe1ba837305f228f2144c36f05120d5258ac55309661c1457ecafd16112c4e197835496230d5437c84e6961f20043094a4f89ae293c3084b0d809611aa585c5f10be6260a584c55309a92c1e1e18327081626845064b058dc61352581c11502222662580c4b315ff135457ec85b111e236c3934afb86922be637584d495ef1cac57aca2309a92bce3928af193fe1b7a506c11906bd1fce13c8a0c861f0c3c3f9806e94b71c9440086109137077c2e8480194b6226a3dcc6870e491ed646587b48f0f1e1c3dc47998f3201ba3c4c8010f12207420741c3838605fa423c06f108e23343cb4a1583ba034450a4ac985022b22577c82112c52bb650385d0907b20f42394aeb83ba103a574c4b309a52b9e09685068b87170c0a24ae581ae2b8e0f58144959f02d45674ae18e22257256fc5910b912b76184841495b707ac2074ad987820dc256bc13106e92b5606b84d695a704b41b9415382a60a42568c27906e120fe43a877388e61dcc41f42b98de210bc28784e284630bcc11882b8959f06fc0bf4acd911e1eda565c4390c4d2b261ba8371021e0f04563c145081626764ce87b4958b0cbc1ba49c983f62722561c12d06e92b062fc84490caa192255fc3090d1e2aea53cc70507b229e43924abd8cae0a4a55dc70507862ae63928ab79356103255ac61315671b8439249fb8dca27ea558c1eb14121c9241cc4a1094a11cc02a8839119a1e42552c57115492abe06b834c90bf238442f4aad84160c642114aab80de0f9c40bc79d116a205a554c263052d1e9e0de809900ed038e00380e30eca23343d34aa78876138a552c4c109d12a8e2fc84350caa189a550c43b08f52a7e131843f0c4d16a62d484c50a052a761e7840c93a327444064a9b8982138a46fc8df11c21fd254cc5fb0c412a5e07c84e6952b010421b846a952710bc2714a9181320bc403b47678ece20e42394a8f8d66165c3a04a8d919e1da2545c30d1513129436f4a878cb2112a542c6ff0e492a0e190834b150326dc3924a7f9196235a0e0c1c102f129f622489370dea192253dc4b309ed29c606b83470dd6135a536c5eb0c792986385838294a71b9439f4a51932e0d1251dc2fb05e20a62514c70507861c9c4d584109447235c42bc8cb10ad287e18a877c935f0f641af49598dca1c9a479c2f9053123c621a862091db12d42a584d891d7112428548c18bfa188a000c037000223ea41dc83b08e51f2e19383c307091e163c287ca90ab0c841a547df864229923e3c7590f0316bc3a9477d849a0a421bec0f50687161c25f84e4858b165c39f418f862201da000c001021e021c042808300f2005c00a8019002600d41be87df021e0b144808341118224f41d18959074e24544ad85610686063c4a987c704c21e0414d885706261df451142c5858a24023bec51f09b615544a6437d802200d400c8015002e0df40c08a610ef91fb61fc83728efb043c536437d821e02140418079002e005400c8013006a00441be8a6d021e248c3be84cd0a3a058449e8a5303f201dc189827714ea0a4432c865b049a28ec48a477d821e250c528893c86fb240400080850106005400982c594520632160c6f509c9000601b8a1f0022020c087816514e20b1447589e9010a005c00989af11ea000442a88570efa1e0440f87ed07320ebc1d288f111da23cc1be82c0935f04044d74a1f806a006400a8083010e043c1628a7112021f7e079815902be080c51f894d0fbe0ecc42a895b0efa154c50f476b8952179a000c2c5006e01a400a801900020dfc09087ab0ed61ef40b7852f0a521362538c2c5021e00dc00b8015003200d40088a6114e129e639f8a7793e6234253ac29904560a6a539c5530ba129c653688fa94df0fa41b94a6d920224f4491820102c2056451f80e50fbe003c42d87850ffa0d2418f8321125624c41f4897494d709f403b4a69939e135a533ca25082529860428083002e00545304a65939e))) (q (q (ReplayFast.packedGroup 6 0xd1a643c1cd02c53216068856115ea1e0a641c3090d1e10444d587249903103c5128bf898ff0be417d8750919b034c48f8415002e233263ec0d318e2052c3d98977130e0d240118ad498f7091c1a44c71802e00646384c7981ba0f3c45a4c77863e0f3c1af4c7592ee261c5384c73865e0dc2537c33714dd31c6534834898df129c36c4c6d832206540d680570f261e6256cc26b15b131ae0dc8134974717842f385b3174531a62b585ab0bc121e643c8497118d319e372873c98cb12e425d898298c70ce4630c33b001d317e08b811313313176194832b0ed1316621a8c590c4d316e2d789da98b31bd42734a0994121cb262bca8518ab27fc36b4c53932a23643924c518b2e1cea627c72513fe1b52626c725136e0d12517c0d10ac228bc3c14c4b870a02a4624c383070a19840b787c38f86210a623c131098e24da622c167039e0642508c6df0dae12942508a10935b154c4d64c4387ae0f543ba4c4189920cd437d479f82d61e7a517ca2f11ad30fe46b885709a530f625b84d6987706940d985ca98730f1c20781a307092fce193811517e5308e2d78c22986f28dc3cc4c358c020a0c323465f8cbe283a619c3d90e7930c61c48383035a05ba617c1e7082920fe41f8566985b0fc41b94c2b83560e12614c55d0d1a1c8a613c5f90caa188a612c1e717a1308e28985e09843131437d4c1f8d5e18ea60ec32706bd306e0f38774983317f43144c178dc61c343878c1597fa210a609c1d5081d304633182aa905320ac41485a697e70f5c1af4be397c62fcc344883a981f0cbc1f88370981b1a2433d860f10861de425b80c709ad211e36b86df05d2211c2534c0b87c20f7c3cc4c09914e20f2603c1e30ba130160f2840e90eb2ff443a4c038a8a172a600c48108fe136a441c8430ece1de4415832d110610b25ffc4a10aa2171a5fec4d5090a135a43ac77310ea15a25fdc0230ed21f6a292c5a1096a149426a4bf981ae26ca3cfc4b50a8a16543cf4a8d951a048a5fbc1a703521cfa0f8c7d103e12f76385859b17b92fd638583db0d6e1cf25f9cbe30c36109c41d4bf1832a136c026842500652fbe356864697db1f4c4724beb81ae2f325f4c68910792f9e1e48bba97cb1acc39d4be38cf617b43094be1821e05125efc4b50a8a13525eec3dd0e7d27f64fe86d697b700d40a54bd9944a0d125ebc3c915d52f562c884f6857f0afc5304bd385960b0c02a82a50ece1e425e6c9b307922f325e8c7f713652f3e4d981eb179b28942074bc19782141a5e5c3d107a61dd25e4c70b07920b125e3c6690d812f1605681369787217c3d84935926a1b5a5e0c1330b76140a05cc0b90df52efe38582c4977b099c5654bbb8e162ec25dcc2c5124d2ede2a2855110852ed638583c9081a27745d84bb3911a17425d8c6b30e792ebe3ba8833088d170e08c84b30fea1ff442f8acd136a2e6c2e184d4975b127c36f4bab91660d225d4c5950b36283a114c2a10be608a2055c4b7022202aa5d3c4b709a92e964f1873c81d703f4075800e96fb043c4d74b178942283a54ac0070fce0aaa48ec16f123a0482541c4490c8a1bd428149618b221d4a470c52d0ed9235614f8998919f202442784f8919b26740a548cb8d761912464c55b03ca0642463c6f109c92316182867d141d230e3bd8884917f043c5be48bd866e093413c837506e204a41fb8077008a0c5c14848b5863e21bc1a388b392ee200a458c5fb0df522be19b83f912c11f5619f87d4914f0c8c192876e912700f404f488f8bda271a441c5ef138d220639687250a9e158c380883c90f31bc427348738df213a2437c31f06bd21b618f835c8fab0cf4007424b96761dbc3ea883d0d26092a435c7051505206e38a8a948fd3206c3f447c390361f0a239c88308e501be441806e800f220c00348679106220241ac88310691dc645a8770897b232425e47dd91921f723d6c8c90f5920ce46488329077233c41d4769919e1da2428c8cf10e520b6467882c8f53233c3d44793919e1e4a3bfc8cd0efd1f6646687d88f7723343dd4829919a21e20dbc829036d1fc641487f08fa7232c3e94025919600923e7c8d50f9d203e46a880e8f37223c3cd448f911e123a427c88f10cd1e8e45f87a2811f22fc0474845917e22f2420c8bf114d1e9647087a48f3f23843cf422991c208a2055c8e101551bb646386ec8fa7231437647cf91861bb2333c8b10ccd1e9645786668f4722cc33345f7912617da299c86d0a651e7e43585328f3721bc29944bd909e12f23cbc8510979123e422848e88e7210423942298fa608a20dbc7cf036d02ae3d280aa811f1e8c047406f8f3e01ba3bfc79700dd1dd63cd806e804b1dfc01240078eea001a3b8c771000d189632b8624952b130458b4a2b8a3a2a524d7c327135d26f60258a2a902f0fe440b42f385e626f25a1c2f716852e8e256807694db1acc5364ba1960a1c9a5cfc5af0bc12e762248644973712cc08c84f6973311245864b978f5e1e763ce806e951b001c54687aa969715845a548178e3a1d5a1f1c81707c51da63b48006972b00f41484b93901e235447148139052204a3b0c5bf0ec12036470880c948302645204b91862e063a5c7c13106e51d96003824b0eca23343ea49c791c2271a3b6c16f000e1db43df4b8d895a177a3f1c03f02c11ef646787bd0fc605bc00282aa9717) (ReplayFast.packedGroup 6 0xf414d48419082366a6eac00b004e33ac017829b0c4e0bb42fc82849ba708e46bd4a7794ee2eea6e8c60104f6191a6e7c2a50f49373626184e89b97131c098850a9b930dd40e283709b8f1bfc39d4db99b722c4a6e2c6af054a199a57bc4b30ac2034457b4dc38e221d4c3a782fd0d8211dc23c86690e6a0ecc2c54dc189961bea4a5c68b0486252c6bb4dbf84860d2a6dec56f0a8136ee26189730df20d526dcc23918a536ae54f843f1b5617ec6dbc5851b6b15cc23d4db39ac222ba6d8c293012a0c6a454c27d07fe0dc227cc6870bd618fc45188a91352213c39286e309f1314e3438c531af536be1498029053136b618b803d16e12b4619c8ad09b572a7c07f86f509d136a626180ad09d1369e3828af69b4b010c21c84689b470a041ba4d839b062bfa6d0c23b0edd367e3478a849b3b127c01a84689ac302d46b049fd86e20a640248b5a916f1acc343865113fa1b5c1e088b706e2268c6cdc26b1ad536660218d9784c60a6a6cac495095d32a60f28555195127f637f868713f9364e2a985970dfe235c44588e50e46171c3638c509b1f1acc3288d8e9b230f645df4d8f8d0e315a636c7cd18d9216e068856110b613526c6c0d10ac22bfa47fc3b311fd362e46b8a430c31362624c84409b0f1ab43254d739ae6238a6c2c4b30b2e3614359826b13c1200634388011af536163598d6b021a229408788e506e60f045474d838dd6356c1a54d8189ca03bc0074d7f91ae22626bec4b301a2158434a8af69af71a1c6bb4d7998161e642cd873e89a31c8c46b8a430c3213444e94d778bd619443094ca99952172a6b8c6870dfe35c268bcd1710a535d64c38b649ad30cec6b44d719ae21c8a6b4cb5b1ad201da6b9c9a9113135c635988d11adf268c6b5410d8b2e1acc6b588a9114a213c472810d09ed35b619383d906c90be634386b305f235ae2f586510c7935a609783729acf012414d4d65962e1b3c3d24d6387360e9c49883c9127935860df81369abf16ac38d87529abb0ce4141837495eb0d2c3758af512b1356e3fe897b136a235c5d045bd8b7a177a04ac293012a0a5a47ac0dd019e23d26acc5971aaf079437f8d558ab6234a594c6ff165132d62cb8cb495af0cec56b4d538d361a8423d4d518cb211243254c218e363082264c4c9015e15026a7c7010d021c92606c6e70c21183e3078c0d096a135a6a6c31906262d6c03b8d4b82520dda6a4c12514912c3e58788989a23153c6884d4784861a541a28d458dca1c926a1cb3b105610aa6a0c1e1199934fe09481609a7b058c0dc815e9a770b742e885cb011a06d43ba4d3985020dc269bc04b053534d611f8247114e1da40648346840b08fc3b741f5840a07d403b4d33810a021c36f4d319006267c4d4881d118a103a68ac23b19f523161e688c50a8e3452697c7010d0a1c92462c7270e5a1c0c4624d2d83d610524fec65113f934ae2a98b2e9003200454249419352261c2a989411611276608c831f01ae27645904d29967a349e4ee8ada9a4b1e6446e87691a471ffc11f83449a430c34462c68d118904d60e381349a030d1c68087269a3f154c2e54a1b8e7e286c2e54d1d8202282a06ac147018e03543b44d1b8a96283a5d2c0c30edd27f65d886b313f91916324864504d61ab45d2886c9a3303d42754d1793e63142683c85f169d2cfe3818b3f1a0e1c9a68ac55719e9344e2fc85fd0509344638187269a1f1a343964d0d8e4e1c9424485471079342e2068415191a0f2c0f68a0e9a13071c09d4d0793522182682c5990b26283a681c10f06e93406060854309c933fe1a6834501a6229a67ec57b0bc133ee3cc87750ed2229c062834695e32bc43964b2f81ae2cbc46e88d70ffe215c57c4b2f81ae25643938b210dc62cba67cc09b08cd33de1e883d3141d33ce33e8cf299eb0c144628a0f19e71c043924cf1861a0c1408b8aaa99df10d43154ced8d6e1ac45074afd8966154c57e48d391a61c9a675c027005a0a5a015c02b00620a5a674c1df1385339e46889f31761339617e8404995332a44444b358a86138a17ccb3515090726282837505f207242024a6d8ca229b2671ca85079e26c2670c0fb1621337e2338cdd884a184266dc5530e59336637689c70ffe214c468834b09b2183c3954cd78a0e140c0e38cd5815a04d2659cbb10dc218ea404c809100a213c4728cb2940f281c2e74b378a12141c59b86f903922e2a49cc9390b9527861b883750782043c4f0874099a71dfc3c8805499a3058c667c0ad02753336186841499871c1c6614ccb896613d2664c3d1060a104a5f4c67b17d1331e0878160998b12fc2714cc38e12283a660c5ff0df532fe07c84e70056057a65ec57109c932ee384873a952f10dc54b4b17894a2c5a65cc119141a1bac27b4cb785c62aaa65acadb103a217c4f98cb389ee1b8c1624cb1819e32be3db8144934326844374cad83ca037420a8a25068d32ae34586d69953261c26a410d8dc63142084c10900120432509c3611426051a653c5c509f5329642787fc994725dc5904ca181ae22d264fc243069932764e387f4993713dc5e181448fe70ccc3f94c9983be051264bc4970c5527fe1aa8b11066a0ccc4ff4c958bf21922649c50f09cd324628e84e693ff10fc00747298e5227fc36d4c8f871a0e4c0bd4c8d879a322e0ec840e99130c7c06b8b09139e)) (q (ReplayFast.packedGroup 6 0x3b7e07b800e9b27165c5df89df14f5192e49e851d12ba25343258901145a165c76a464b8a2e250c4a682810096196414c8947096625742cb82810c96110c27a886311ca364c5e4895b1c530e84498464b8c92192c2ff8e289dbb1bfc5804a25944a264a625c15518953b6e078800e9db3301476bc9dd17913b56491894309663b3a625c1ff06dd30ae6158c4a9da70a041978601049e1f42660c713198100a6014803108d13b460778103001d32fe0968511197e003a554c2811552318a767c0dd19513b361c9893096f31c645bc4ecb8502353414c4ec9807e058a141cc630506003a763c28106ed3b1602281608dbb082c36e4ec38e3616d43a74ec184c63afe128800e94bb097452e4ebd8862189a738c3cb1ce13aee0ff80768e971bcc37883730e96141275cc1ff1d6f056475ac0f101ca003a741c12d1d5601dc37c8e829b1710946c587249d670dd41bb8eb19d46318a757c6bf1d2d1df649083170efa003a68cc5871a31180e301847a9d5b15dc23d4a9b8c521a9434e847b0ad62a6a5c5c07716b22e2a755cb5916c5298e13c8a629d53098c02c80329d4b01cc10b403b8076058a023c0471d493a9e02380769d4b07fc0b14c5598aa1c92751c03f0fc6057c520802d05213a8607a89009b0f09ac2218d869d3f318c5c7800e9d3b0a04630cad118c13a6e38c847a9d331c443ac874e9d2f193454386469d2b03042754de581da37922c4c6bb0bfe19322bac5750b1211ea749c69b0c513a461408daf18c53a3e1e087569d1b19e434786231d17097448a4e898e3222c2227c4e5089e13a2743c6570bf22a7c63186fa9d0b0fe419b83789d0716dc2824d239a462372465c5a7162e17322c1c50319ae232c2da858309c9386e25f850f1c353a062868aa119891dae2bb85190ed539fe2be86a1146910ee21d86a50c551fb619b87ec956b2ad41a24e7d8afa15b423d4e7b886e13aa73cc71d066e1bea73bc47b0b0a10ec2744ba383ee2e8a73ac3091a5904d609a85029ce715ec736c4bf1cd9275646b89d49ce30c14206443d8d4a099421e862a88670a0432c8513188e11242d486490bfe180423d8433001d39be271802f09c91fde18487f71641025e04b809d05312d265a483449cdb143c4b34dd98e261c5423d4433886612a42324bc18872003a29dc957128e24ac6f68943089237644ed8bc10a7614d437d84e309ca39ae0178c6297b32f6420a4ac192ae251c56089529cd310d42754e67928624042c3895a9ccb0f242074e63866e0dd26ecc6010dea1124287893713b62f0429a8dd89013165c4044e618fba2f2a72fc23f19f5397619b8ad28f471ac43d14e5b83da3332603c4a5180d3966067898e9caf12cc06e84d49cab031406987789943046465047d78e0a314a124c0070fae0922728ce510e4d394e19889a698af1acc62b4e51870a1034727c5291a4139363468e4b8ac61cb2724c68f0e49384e709834c9c8f1b8c5f24e45896213da50eca1d1775288e2698a230e45390e09283749c830f0c6024e3f83da1dea70bc3271c2d38f618f83cf06b938ee0ee8b06932f265c4c94e39861224d271bc31f14a3375c1218a50926b1a2c6eb8651126938d66e483f700ed38ce20689ab113138c60d881449c5f28944c74ab58ff625ec4ca88d715690a0e14183709c5b238c39e4afb81ae154c39188dd11ae1ffc42b8afa93af275c0a24e2b968e1cfa714c2f10d85389e06687689c4b035c47d4e2392a61a1c4ad4e218af6177a5dcc69d1771387e18f8a0c9c3b1a9c34f847a97731a9423d4929977224a270dc42f0b0a138a6a2cd45068d386606781dd123d385e1ec835c9c2b25dc4d48959068d384e06c88a69c23275c1a6460f81ae31ec3078348974f035c26a40c7818e2e9a707c8390dbd383638788389c1709044534d7f92f635fa704c5531c05381e2a984da9c0b0c846df4e038d2a090c3828855136e1caa5b5c4c716d538063ce87af024537fe3498dfd8aae1cb2580c56116011f466e48371046e0bd420241ef8fa207ba6fdc3c107861d4c38e893097df09ac5f74b338aaa2cca336c71f0cda0e3227cc65109f102ae06380aa8b8f154c37f872711a227cc628885f0966165c27a88db111a0b141758a7b0362172c2e3808b0eea20cc359844699eb0c3467a4c7181be31c26cac2631b29376637a8dd88fe700343f9479f8e1e1e7a114c32d045102ae19580aa92430c5c4904da58cb636926ccc65b1b31232e2ff88ca983f12d425b8779106e210c2228c1e97570c7c06b8bab06c137e607b825f06a904ee69e813a9bef26546eb4df5886a139a6f9c3c311692ece24f8bb28f6f1edc64cc11919311e263c4886c9be326dc3964def80e2011409d81608b4722142d14d658da235926f6c943097e251a6f5c38d037e323a6f4c08b01121b6a6cac65b087236946ca862a98c32aa463083709bcf196c6b38d691bba003c37b8aca9acf0c646b34de581fe003a6efc24312292e561f4833706e1248612d8b948a17196414084491242192418c83131bbd116e285845b0a09248614086591bca2482554c65b1551379637b82810cb227f26f1c65b0c41378621a8a998cb62a6264ac6571929255634789548c1f08fc3074ddf8dee37765ad8b8b00ed0fde19b827d07ee0dc26edc601001d376627184e5005e02b40074dd784861a2c6bb4d9b8632) (ReplayFast.packedGroup 6 0xc044cc4ce78b2e0f3c4cf885f13e6339c71e8ccb0e823ace31c89569cc71acc49a4e3f8a7e24aa71cc8a704760d12717c33f0df5126e10e811b1d75019624d806493df180419e89ee9bb70ba458b4b47933e27cc1af8b47167936560f2855b1521364e21c862a9b0f20244374ce7933e217c4f98ce69adf08e46bb4d57896612dc0904ce790da332c6c38740997f12dc5984c959286248c625c0dd17db38bc2074bc1860e104a5a8c491006211aa59bc25704ce003a596c0870ba12c6e06e898e95b3076471f4a9193622db24f0cb510e79022e04581ee92bf022477a4887879e0f2449245458e0a3ada29fc04712b90b06197804b029e114a023c93d0096011c1978545029e114c160894d065e053c29f845381f60d546fc895e85831514023814f0582112c77f894d128e255c4a98943065e3612160c12d1df2293476f414f81ce04940af40b39ade214a023c94d127a011c2a2895b0dfe02cc1408b1b1d66251c09485c71dca250c47189a9150a2db45948543120203d427582c11d2e053c543845305322a440b1414f992a388a059c95b029e251c2cb80b31aae2402059c95b0b8e250c07a8b5d12b602cc09485c7128603d42cb86ff039a07fc46980770a860fdc27589311792238c4d48a85086a388a059c5c70166250a0a7c9570dfe2b64625890119ce2ca2059c0f502be05746c9803f18c60dba023c93d016615140238b1b128e24042cb81e51daa251c2cb82811d66049408789e1103a221c2e58543029e0dc414186f91cdd053e2e5854305023acc09483c108220bfc5968045029e01dc1608ee8965b0a0432c829893c3165c42f89f309ee1b8c77240b38a8a011c58d82810e4206047598947021e049409489e11286399c07a80b307420b0437c8e9719ca0dc24f0c597050212cc27b886311ca2f2449883371c6a278402281ff0d5a058c74b80f11bb52c6e140812d15ae3b1c5268ea3001d2b6677c80e51db5231e3598e388fa3012c202c4350cb611aa16cc9530cb611ac5318bc0816703d458d404792461514059804b008e10147768957128e24043e8810f024a04a416c4559873e245216cc1e50b2e17ac46389310e160f241908bc9143623a447188e70ab2152441387ff10261f3c4468411070a298425d85cf02ce061c16c808d141e0d2c3cc82a7048e1da2463c33707ee01dc0868ad904d622543be8dd712291f460258677949a057c524861581f2003a202c923008e04b42a2804b02c2185413580b3149a32fc59b84431df2312c4ab8943120217ac33b840506e61be428285911d9d19de025812d149a32fc4a18c4b02c23974520855501823b3c2c885050962131c00784d5005a214c14d89a30c9e18fa30ace63080a0dda023c04b0166181c2a28efd1db62fb407a85871a320ed40238d3d02c6139446382c1086e10bc03b81cd0df21304007827d07ee2d8c23d87d10782290417a82fd0472185433b864f0cf23464212861b165a227a5f6c92312ae251c4a185eb09663654498870b06422fb45e44d95866e3612059c5451b2a02cc22589531dff012c32d8a6308da11ac21c800f18c604940b0809b06dd02ce2a28ef90166254a65fc12d097e292465f40b3809604b40b08717080a29040598d9914923bea38bc04b025a05841b983770df2318c13e85050f4e3662059c65b009604b40b083370e2e39741b78a410136366414d846f0216187c05986fa9ddb251c2cb8ed49b2b15146ca89529db704b477c8a4d1db536560258efd0cb6298c0078eed01e2112c6ca4efd824a03940af4eed9d6a3be275bc3211dd935762fd8676920b0e7c4824ad98d66268c4f98d6b15b22a3a59bc12d166d14fe6ae89470b2e0cbc4a1853f120207942aa84b30b96221c42f89f309ee2f24087893106e60e6c1e08b7312b53576197812d1dee3574770453f865e03cc75b8ef7128d132e29f84ca922f0e5c48b4ef9825a3bdc77c815e839304b425f8c6303920dca77dc337025a12fc731800f046a27ba10dc21b05553be60208c629def04b40af815d01260dba77ac08d0b9d3b5676a89009de716546014e65944a39922a2c54512b93a961268b91052110160dd8ea508093bc613e82908a8b15144a64ea9881e1034044830103dd365621c8ea91b293aee00f80e28a8b24f42a28a3f145a165c75b890113f2221c4f98bc912620e6c7234eb78766391e2e3895a930309844c084da8a8b151449e464b807e03c432545458a8a28fa716c85f13e6391c27b4d93808a07fc0ac45458a8a256c2e38a2c98970f041e48e5d1261192e0ac81f383e63aea2a2c4cd0a8a043c51685971daa29ec480886311ca2f247144545809613343258957145a165c2598ed51202312c18e833b06720cdc6318931002203c438583c91792364c71688e911c615442a288130f9e0e140548b0a98970dd462582791d6d29ae53583769d9f15540f28a1b0dc63b3a777c279001d38b60078931007e1c2c1e48159039a286a35cc5f10d721f3c7164eed993a264a775c0dd16661b9457e4af992ee261c57c411f8f5e047a774c2fd1d2d395e2aa8e56986f20344e38385071217b41e28c3705553b9e05180e29dcb165c14082c50e760f0435683710dee3a5a771c1d103c21dd2645c3d31915332e2cb8cca9c27384c1a24ac583b2172a325c64b065e0a04562812502a225cc1aa4ee181ce)))) (q (q (q (ReplayFast.packedGroup 6 0xa4401f89e8987f1bfc61f4c0d981a13626c3c12b02c135fe256831a9a7701140b14cab861232aa177c04b0502196414c8e97186a1bdc007837119d60bbc69d4d359a020cbc4ab828106e20dd46e481251a6a3a5c17e807712e6196404a4d3b8a3e27240ae816302523a9a69ac6011bf2003a61fc561187e272a68cc55f084e134a5e0c1e1178134061978515025a3bdc5268ee099cf152c3934cbf9dba240248bc39b122d26b64d6894c97df079c3cc48c1933e27cc70b8bef0e79095e12b88c0997b07ac0688555144132ce1938930992b03ac48049ad8e6e101c26689ac93bf277c5294c7b898e04c42824a03872e24524d6c00118f6280c49189ad192a23ec4ad855316da23744138e74992b0f24643c91518030e5c49849ad91f6256c37f89ac9787168443387e094d32d3c5e181469407280c4a6487590ea2c12501cc8714d20ecc4808d630aaa03440f58c05165a209444681eb14052cb641088250f6a2234596814a95db0c342528aed0825280e2e88ef3103a207c4f98987160a30045014a21882a28840c84c8b87622452643cc7b124529a600088fa87c7283c1f18a6917bd31ee091893c98ef24443cc4a038e7a280c39f44bd914e12f44e34c5d8ac22a425eec4b7138d2d1e4bb8e15068e152c604491f8dfe035c557891f12f6079c46b8b6d185233cc68d4b0997f20f24577c97b15dd2b165908e0b155d29a642e87ff147128c621384da944f154425085d09407166c67641239286048c000894d11f634ac4ad49ff850227aa091c00111f625344a181230aaa25340f58beb13c724c44f0c3a1120124a63b4878d0071048e00088fb129a250c06b81eb15f2207c3d9888919162b6c20a8ae30b960f3c69d85970f5a048c493c32513c123fe3bc8884910f26fc34a8df08f3f03e431b40018002257235cc69519c515c637f831f16960f3c35c879f0fea20744688991131e15c45428b6d003e03342a5855d04962c2c10e86ed101638f23cfc31f079e267c4f989c7144e38f22b8c3cf081e3aa40d28bf713c631da29fc1d10119126e35989a313e632ca24bc24d04f60a520cdc70b17ce2ed4474830d060a209c3ff8813081e0d1c61c819a88a71b8c5fe8cc286fb0cd450142bf8bf63a4a000c0011299066e06e81ee80d335fc4df4065898232f2000c93d000214fc032806903360afc49542df84c227fa162cdbb09c90afe4ad83cf1b2a251c4808b7307320ebc47488e312622454413881313520c9c20682bf1509066e07d8511097e139c272837d092e066c2c6853508a501a603280010a7e0b140348922858b248c00084bf0a7e0194162892b079e0c7c4ad8b470dfe0c7c3fa88d11a010b16491851100d3133409e892b079e0c7c4ad89471b2a01a2032c06500020e6c16f849b0a7e0b141e783b31202251c76c8930893703ec25f84e50ae20df424d845396d6114c1998a97001d126e0de85ba86fb03ec5ae42c581f60e6c47f8887124a079438582c5124e24a42cb88e71436012c518884f0a86043c72284e4858b12fc0258a31152e049c4f4845280cb248c16f8e3f063e0f3c000837d128e165c6c3811d021e01940f28c050f12207441289f3111a0b143a089690b9e1c1c6ed40658e4213344808e6701ea34641da83a112621c2c5e488e9104e204c2078385039a05940ad819f007e0114032437d879e04f427684bf06fa24040f28789079e301440e899f18ee2094446881f12ee26444c7821d003e0304064876909ca1eac2a18ac502410b7e28e8000811b1e643ba8d351c250006000894280d32dcc47487ff1016263c1a2835d093631da000c0010a7e24f4034895b12560f3c6ca85c70119028e643841080d304f4723834112560f3c0348c7b14d20e743cf408d827a154c5b688db111a2b1446b8857079e1bfc46889f30e7a2374413899f153a023416f80a30f321bac62e8b090042134a534c1e51895247618f8b4a8f5f03cc480406992b6171c034479f92b61bfc2a98727126224744684069863e256c2a98b49122a090c03444a39086005c3bc40019286000449e408f843a09d2000ce3f14d20f3c09e83b307360ec44808931122a079438583271db2301440e8823133e20344f9879f135e0e145308bdd02d20a7c15082a502421eac3d7883b0ed21e7402984a300020c1c0474a69924638fc09e83cf14d20ed463dcc95120129a61e78c7b0aaa245448083a112621c2c53489f3058a247263dc31f079e278465f8d87023a31ec48a4cbf879e325448a80691202090c1d08991126224743fa40a386ba028c1af4c7b8b2e0f3c673491d8e160c7c1e7899f101a27cc63b838517ba1cfc054852d123929a63fa881d131e32340668eb68f53037c2148a690f512b162cd8ac4972f037c21487a9139f273c26d4069863e0f3c4f08069103a323475b4069863e27841e7899f13e631dc71e8b97103e209457c888d01be01a25cbc40d191a0c1c1808b97024101a6135806904de2b024f0c0cd197d02360f68413011a17423d4c0df18f503864f483548147028c26a86e31aae1cf43d782e90f39028e05181210f561ebc3d4879d01c20ba401089e0987b033461e40698ef21dc43b487af024201b40348c3b1af21c1c5db4c9583ca3252759c25b0529339e75b899f10be27cc6738e3d19961d0432c8eb29d6f1fd440e898f1322103406f823b060e) (ReplayFast.packedGroup 6 0x2fd45f3873d044602a4331816b04ea1f6c3ee8a370ed220ec77182ab00a2157c06d8194835308940c1892b031600844b2840d081e0aec0d4891e844b089440f8977030624ac58d80210736248a112c18b0d92258c206840f03530744182830d01ba060c4d685bf031600844958915063e31e44c78ee30f321dec3fa87fd0ff61ffc3d687dd110a267c4f989b5132a355c71e81a90d9a114c39e41a993e606a44ab82750cae0874112895317c61c24376479b896a1e6a470c4270d123032364c18b0042103418489048353267c35981a91761060e0c581830d92238440e881f101a27cc4bb89ff030b1894498870b064226cc4c9873f07060e1406f821f030927fe01089010766248a32bc657157923860c588e10d92060c4d685bf081a0c34182819a8d9f1b3c484419b881e066c49848e18306062c20683091da91b3e3858dc48d93060c247c9e10041066e0f78d7f0e160c8439f8189972630e20c2c1af11c1060e47d89ff0306207440f89f312ee24c45f3818916ee248a0c1c02113fe062c2068309081e074404489ad0b7e24c448a870b0762248c19080dd03360d1c4ab87f50ffa0a0440689f3070a1cf40c2816b03061ab436486cf19da27ac247842712a5371639f8d7f881e10340448ea6983f12cc60f4d1b81be389a576c1ed15d91c5e28b871698bb0cdc71a467f8cfe31725c4c65917112cfe2a38b3e965b07a45964c5d8e1a37125ccc2631ba92e2628b8b98817f0cec05f4a978a3a2a5a5bfc20b16fd2b063ac8e7e957b17e452e49ff8042062c4ff4aa9808a0a42482c39b120927fe1cd839f1246245406e89fb92c60c2440e881f13e625dc1a6834704861b944fd8953176227fa548c915123f0ec44914625819a0c941a34571803a015a28fc13300ed062e1e4802111f624c44f083c1079224c41e7892b066e34e44ab86b31cba112c4a380211ac6248c1e889ad080e03740c5881d103e268c4bb8987069a08e4548864f0a3e012c1cf829708da0a6c13e8d7e83170f2449883cf1256358c49183c1066e34e44ab8e5d128e35040c544cf83c210520c5cbcb01ba12cc1e983d10792133c204818b0dca330c2af8b30831703742598931031621743ff8e13068e229c1208558831703745fe84d509ae15340c58a0f0be215c43fa87fb138e1fbc45385590cfe090416545719c2639841a344cf879224c420a849b86121562154c1dd01a20512010c02112b506a63a0849b0dca1c241af84f30b41008601084cf01ae06a468d892a8353247c01084cf0552255c06b8ab7122a1bfc14081a9150a19e43438e230c4a27ac21286ad0e7a238c4c38ac083531bfc46888dd13e6209c59e873d081e06a435b8a70899f247c01086ff135a16fc554892b063e2d2c5c48a8516da388c2678c5d12ad133e4d685bf0ae2133c75d4aa9923e2adc48a8021135a16fc5fd8a851c46097474689310336255c14086571552372455e8095031d3a3637f89cb199b0e744804bfb8dfe234446e8b8913e614fc5d8873d12a627fe4ab86ad13fd247e1e983d1004226b42df8bfb11f6247c4ab8a71150a388c62ec6570bf23a32538c8dd11ae209c3ff885716422abc62e802314e12b061bf8ac098bb0c8c6664bfb879224c41e7892b066e0f044d68e5d1a72112c4ab8e4512a6147c77f4a9189660d1c1a686e906460c9431e827317f6135a010c0211522317455b8ed592463b3e48a8d35875e2402548c02107921bfc4918931152234061cc8900952307744e588dd104e105449dc309140500864d685bf004224ec5484c3f91a223744f988270e7a1b342064ab786122adc6cf4a9197122a446cf8914952324041d7892292771bfc2b089cb1522234446e81e103a2267c4f9882717621cf420686b70612248c47d89150eea1eb43ee818912560e5c49889af1c2e0c9c6ab8275044a274a0c4cd35135900861e883cf079226b449188fb126224ac680894709660e5c1cc891512020c246cf868f0ac2237450487f11dc6158437f8c3f15fe008406581890ede24ec10f82c690eb1b8c43a46938aba1a4c3914ebb879e1bfc5d888df131d2b1e0ee80d1158d0aa637f82a917623ade46f8bf89d530f3c29f8b889a37263c4bd882111ae346a154c0d70dfe1acc5d888e911c6209c4d48e15081a0aa42074bef83aa2fba666c8a719f6306c666453f904e1ffc206840f061a0c1429f4e458d661a1c37f8a851002363c468830d060a268c4f98a6d0e7a08741e78e449a0f1f7413943639a0e1fd2194c775133e1f745068363065209d2753c1a903dd306e0ea8c1a9d3f0e0c614c22304e92e2637f88d111ba27cc413873d167a103420786b703520c340f742a99852152c18281d50551247e35986ff07920f441e9891f061a2f2c4768e9f055334841868799146e0c2467a883b11a223742f887a50ffe0aa41918b2091db035c2a588ed1711247e48f8e9f8aba2cba48fc0d7123e079c67bc415103e23345a3491f87a60f4448f86b30dfe2f2c3bd884d11da33dc33e8cf311b22114749c4a70db523b606b854b0e4e237446b87ff10ae2c844768e618046229a68dc6ff18520f3c54e8e71081e1c9c679830d03aa346a5a3c9a919e62d1a62ec1dd18b9391e4d589ca83370c841e4819a9c8b39841394e3f9496110250ec3c9143905ce0138290817f04bc0b980be9c172b4474f4ddb86aa)) (q (ReplayFast.packedGroup 6 0x40c0778bd7001e3b4c4824717940607264ad81c90e2e24aa0e4c95b1132237441382df0a320004247840f03ba0724480448f865e256c1e0848e84af095c59b8d93001d0f4e1e78d2915b6164440e881f0a0a267c4d4810f12b20d7a1e8c3d107a607ac47748098232165c40449ad92ee396248ccd2d12320b0a03fc07f032925f637a8601083d25960b8818c91df033c2ad8b291c2a237440f87ff0f9a1054046807f11dd254659480cf170d247e19086ff0d0e1ee44688c3f101a27cc55a8a610e7a08fc60849078dfe1ee446e87ff104e077424d841519920f4c186808c920b1c2c40e881f13e626a45f387b912a122fe1e488be918f0f241218a2512c520264048a0d13be32e245fcd27179122f618482431c3122c655b895a8f7b151c342459d848208ec2ce46858d321a14421471f8e3e22c23cfc54b096a2bfa3b8ce2319c51c5e1e78ab6899722641218e3311ba0c0426588271825126e24d84888313090c0c4465f87a20f4c44c824311ba132c41387ff082a33fc60d41a98cbe06a2367c5f10c75197e0ee80cf179906a619083c90dfe207440f880d13e625dc4d48385167a26cc5428617035e14b406281a88c2b033c45a45bd83ba033c5f6459d87a60f4467d44cb91320c1c46e87750ffe33fa24dc23f048e090c0ee80cf081e207c4bb89a9068e2a146a78d11064a092a24bc68d107d12260ee80cf14b2103a229ce2b135d107e7378d8085df15ec5058e6f01da003a141c3cf023232d20e4c1011b7634720cdc5971a51062634a8b0e811315ac756404781d21852000c089047223ec02389230e6e101c00082df0a3606242bc89cd01f2003c02581e112a6090c0e4891512560e7c498819b12ae196424b8a5505fe272454e881d103e267c4bb89af117e263a0cdc04712461cdc47d82df0312022420380010a3608e40f089530392090c48a892b079e0e7c49885bf17ce2ed4474830d060a209c29f819a8313022411c88fb008e248c39b840700020b7c28d85bf12b6012c0f089531c46391454289570312196420f892a83c310d432d8a570f3e31620c4cea911b90226023892303c224ac1e780890e6e101c47d80010b7e0a0c49889931cca1fd44bd89f310422fd4229818885070224023892303c224ac1e7899112f620844b1855883c323ec16f8737080e000404485790a36273407c804b001e07244a9865b14c5072647d804b05be011c4918737080e00042bc851b139a03e4007827909123a9448a81e1118e07244ab82ef19ca0a0a244c1fb1a7d078647d82df008e248c39b8407000215e428d89cd01f2003c13c8c631df622f448a88c712ae27bc1fb8dc918ba13044e484ad0b7903e607c8e7a8113011c4918737080e23ec00085bf12b61bfc244892b079e0c7c4c88b490fea25ec4bb899f13e6208446b808910da1cf42078a8503c20744688856305d2197a244c95b008e248c16f8737080e23ec00085bf091210d432d849b17f62adc54289150cf22dea24dc8fb0e6e101c00082df0a361f441e083c90e2e24c422583371a7112264ad895309120f041e48931066e123e69c8e4512ad12264ad8047124623ec39b8407000216fc7118bfb150900c6018800e85bf00844a14089903e200c4718a9d081e21b404482db0d9d047e3b8811e858b25f44b1403b81f200ea023c0210e6e101c47d894301f6000428d804712b615e4162404791f600844a18737080e011c49580010a360f3c07d82df0e6e101c000851b01f636ec27285430dfe254c02581630e4e07344e488dd104e104417f86ff1c8a320c4ab891504fe09646ed404780421cdc20388fb12860b0428d8046835312246244183865e368a010c1a9091e00840c1893117f22fac3858b0906421fd40ee81d5101a27cc530838517ea1cf439f852d17de1ac43de41a98352248a247c021079224c2194c28106f108964c7892a804300842474123835602a47004021830603440d480210e6e133420389230246089440e881f13e625dc4c38aaf068e18944c786e50dd60c8c495832913f6294c5d8873d122a255c358865712a6091c3bc8433128e167460a43298352248c0c18225103e25dc3e2802106f615641e9862501a2077456287bf1796013c0c681950a9a05c2112c18303ba105424d80208353008438489050c5a0ca427681a9125626b42df83cf0306132c49883270e162bac40e899f101a27cc5f9838517ea1cfc0b58bc304491e3e43e878f0071241601087090352255c49583cf0306132c4988be713ba2baa265c39b00410ca60d4892b0042251c265862d0e12060c08c84b3079e07740688ac70552326c18683050f62167c19444cb928e00840d4892b030604641e789570d66132c3d887ad85521c261d989008997267c4f98c67141906a601083b31202060c010818b07622454184832f03ba0344209881d13e606a4564895683532eec0c2418b879206161cd8930817b02f426541838042062c0d487ad0306207440f880d13e625dc48083b3030a248a0c1c7ad0352060c4d685bf0316062401046cf8e1207ba0c4c90112c60ed4206840f1212241c1868305064e1c2c0f781890d9d1eb60d4848e8e1306945fb86c98dca0d7a229c99f101a27cc77187dd17ce0896193870b1d3e385a0d4c2250306062c4958931064e1c2c0d4881d103e267c40689f30f8a385c4d78383070a) (ReplayFast.packedGroup 6 0x2e6c652898e81030084040895c81fb2ee448a40818782247c04086f315a222fc49886fd01fa34e44ab8947096625446428c9506a9254611c82611277314c4a940fd8782247c04086f306e622a456888bf12620f1438c871b0e42101c28f81311c1611ec03c8973002211f41aa80c101fa32541dd81dd0f06158415d8c6d11b9247e45f8931078624aa482c603118733cc38f8a0f19ea30ba040c081116300844ae4081917e24c41e183c7078a0f04040425f81a22bf205cc25f162502064988705004224ac05c890103ba03443c1856111ba235c46d87cd10ae22340ca819116ca01340b58905129a22c42e885a70102230a482c947065e16fc48f88ef04b234e44548b8b0d820c5c334867305a902e649887050e42101c05c894d03d6154c46985910ec61d4a05cc92b12620ebc1978705122a247c4a3868f06121c9446888d910be21141b8837304fa043c69c8a7b0b221d5c35686c10dae19bc05c8904923f24542df84ed11de1ab434783090e4a236442286d7065e0dcc09889058c9e0cbc69c88a912ae1b04328866904ae254a3c9c53d14311d9e35688168d33157434c405585c620ec3b388490f2201543f588b91209015616382c300360152241c2e305d61a3c46e88d90fe2211416382c30db6006c24180550f26212448248bf917e0774680490796861d42482c06b05d63a4a45fcd010ac2034449d88be91df25345c08946918f1e044a346998d321cb245fc415103e261c4d48b05139522c64a088891a3d1e6e381854b0f351c7e2ae8d0e8c071c0c673453b9cc22aba229c32d0542298213bc277046d0f461908c9d13650f3e0cd82df81be0a0e120834c833738e43b7418b865e2b4a000c2df0506254c0cd871f05be0a0c4a98435033639b44a380010c062532000c18b12560f3c404800087930d741af827104de2c0a162c24305890a0e1418923031624ac1e780010a7616f44804283831624ac0cd839b12621c2c1e7800105be13341e4894d05062b6c4a38ded103a143c4cf89f308a50f2616f8519031624ac0cd839b12620c9c38583b312020f3c00084cd17ae20744cf89f3135e283439f810f128e37b45a2418b83160b7c0cd843507a224541d8892300021ae44a683b5073e240449883c9117e12244a382391cda0afe15f898c87a3066c16f818b07a239b438fc98d0e6637821e8c3d1124600040cd82df03161ae44a689470b2e22fc49883a11202196c38bc0cf03d610d41848e751c32208441282390f6a2234551814b0b9e112c6ce43d183360b7c0c586b907660f4448046b9886a15e4301c5190ee2259c260859d9aa6378a209c3b51229062e0c5890112a6104c491853b83360e841da8931118e2452209c19b0e12062e4a9800103ba062c1e88923019e2f34498819b000222f42ac43d3998a107c2178dd90c050f464a6873707a6066c166800103ba0d5c16f84cd07360f444988a1d0a750f4e16f850f128e066c166800103ba0f460cd8d630736104476b89308317066c00081dd12a6062c49180cf117a2f34177c915073e24c20c5c19b03160b361848c8a8317066c1cd8931000207740c58413103a27cc197819b05be0b3428c85790e162f9c39e89570d5a25f437d84c30cb230d47688e7b001d0b3628c85790de22a4c6ec41c98a2628540d4c119128d062e0c5819b8002256c16f84cd03922534177819b12560a0c4a38ded0a1e39b42a183d28337256c1778001039225340f582df07a2248c166819b081e36540d489010b3a24c2166c6b905be0bbc21a895b000207244a681eb0dfe0f2449882cd1202196c2ce859711a6150c4b3871709d5167619b84cd128e37b47368e1b0e3e36d2166c3c912620cdc1e083d1124600040e482df05de10d44ad894d03d6156c4a880cf165208e470a88dd0cb6207c3ff87cd0c56295c2ce81910dde24540b282cd07191ae64ad82ef000207244a681eb05be1bfc28789470b2e356446989010a86197e21a865b1b56197c1288de51b9a003a32fc43509ba295c27484cb8bfa37921e8c2df05de126c19782df05de256c00081c9129a07ac37f850f128e165c1e88a1b0ab62404130810106a90f461e489311a0207244a682df0a1e251c6ac895a85df00040e4894d03d6256c4a982ef1246132c48a83d1081e36540d4865e87a300044ad82ef1246132c48a81c9129a0f241e8865f9202123e1ce893085df256c00081c9129a07ac177892b079e1ae46ca8ece85df0bbc48a895b039225342478d951a690bbe4ad8001039225340f586ff091e320a132c3af122907260e488ef1245072616f81c90ee210d428c80010cbe22c448a8a9b04ca095411c800f0912130c1778900916322c432fc2df03921dc421a85190cbe245412e8a9a91df072416f88998a32126a3b8c5190dea17ec04489668cbf0b7c0e484350a32197c46e88270ffe196c2ce89010af628f44b387179bca1bd44b7459d800207740678415069a0c1c2ce465f9b3e256a24dc4350cb609843138c590bfa3b420e4c00112a6256c0e489230996245432f849b12020e7449880010352103420784cb060a2fbc51b891e8cbf00044a9895b0392248c2658915079224c41ce8001120e2402265c65f099507264ad89530002072448a871712560ebc48081dd0ee11c5e4a981c9122a0b7c4ad80010e6e101c1978717126209641d783551202))) (q (q (ReplayFast.packedGroup 6 0x199602883c8839316bc00284b10dd6285408781c90a091676723840e8aa3001433288a501ae16743ac887511860fe44a681eb15b6207440f8821134625dc4c38af90f6a18945578b2117be1544572814b002e1bac191810f1676260c56a8e8505ae20ac13589570d5e35ac21648c3868200144a68adb103e25dc428459d920216744528665074221d6002887517f225ec4108adb129921d649781eb1185167648088ed114a035c332858107420ed451a893117f20c843fa87fd12f620344da88210b7e00845708721000a2454184840b039a07540f3859d128e12cc5b28bfd10ea0e0c1c282a5053e14a4507459d8b0216fc39087c70b5e2d6474c85e30cd212ac23d887513ea167243ac70d0e1e21d2476c8a50cca240448283a1076a23b4590897b1042245473a894c920b0d040108ae1000a101c2c083a103762052481c551146106ee3e385af184606ec74c82fd080523b618f83211249205640a8946918700146408930914b248c48083b30cc9219e0dd84028ccb19944ad43d18e0a0f42332c665124600144338b2f081e10342a5855d03aa0c145388cf490cf035c40f8e150aba25dc5578c7500462d1a428c923164624aa40ac923194224aa3fbc3f906e119964ad800512020e644988705075e2454184868f157116a64d887248b3b13146de457f861224522b4c95b1282253229dc321166114de258898888af07740688190800b001445841b18afa1a9c51a40859112172a02aca4b0d42297a002c08503d6079c0ee845701ae001425981b1004216a45708055078224044a687591abe1d4c2c883a112620f145fc832117de1dec3fa87fd16622144406885f136a29ec1bf8bfd182e10942b489c70a5217a41c4822718be1ea42ce895287cf0f0c714408588ae00144a880d7096606c401080850f661ed44bb898710422c845fc837f082a14ec16e881507cd021622b80d7000a12cc0d88145029614dc49883c517f20c845e887f50ffa31f45988085101a26d462f877b17fa305c4e385f5044e283c29483888a6f001422b80d7028a043c4a887ed1255001601085a915c20f0400287c7128d00162bf8947118623b422b85a901ae00143d9897715f22fe42aa89e2800b115c06b81a7028a14dc16e80048a6f233420a881f12ee18944338b20800b035c0a58145034e22945fc832117a21fd43fe87f7010a26d43cc877b1c0214dc60b8a37000a12dc1558665138d22960108aab07ce396c01b8815114a207a476c8c30b52115c1e183cb079a035c59187fd159a051408889b517be25ec4108785063e2c7c20a8931010a1e64488817108b22782461c3c1004216a457087c7129922964538ca290cf0c8c546453783d61ff444689b5159a1fd406b80210a6d1eb625285d08b4b1944508445788ae16a42d289228f3719cc17b86c08b4b0b344338759129a34b441087b50f5a0f042d2879a90cf1e6c1e0802115c212cc3a98591076624040ee80d113e2043c64d479b92560f0c0c24235846a00346e04457928e16a422b892307820f0c3cd4819896a13523cdc02115c21f1c49582cd129a34b441087b5065e0dcc08787ac8b5301544ad448380b60b5222bc9231262120c22b839b00aa0f044a781eb122e0e6473a8903104203443da81450b4b043c4f8457f83d62532241c39b090514de3ce887f17be052c2d385cf0f42006426b86e30dce3592241c45700aa24b44a783cb079a07ac48b83991cea0c244818821104a03442aa8cbd0f6a22345718b2d0b9602a42968c7702e1115e02a84570736252222bc05508ae0f043c0875912b511662aa819088af1c4438e893280ab008402a895c810307540f38cb680ab015404089c8877f0d5c4988aab1d0a01e463f807680ab277402a871d12620f141e389d6832f19cc0bbc8af1ac21fb202ac9dd01ae05dc25981b1165e15842ae854b0b7e24141ab890112de065c16e83c512620e7448a868f090633cc02a42d7866e0ca20d8c1b50361065e0108aab118625ec5fc40bd8ce619bc45780bd1cf105de1e085bf11de1ab44a385af120a144c2198c7b12ae05dc23c86bd0ce60efc16b81a1078e24c4457819702f50efe4ee80d7120a0b741e28931115e065c48081dd0ac21054178ce15103d065e0cb817503322e3403b42d793ba275c4ee85bf120a0d5c010893115560f9c45781e7061a205440c8165082a20cc4338825088a16943cd88a482ef16bc2898905086631ec2bf89570d5a27741ab80810e42101c09e847b0d82148c2d482d700e601d417d82f705e2110c45283c7126222bc0bb853704260efc2ef845708b22954759800e914b0084461897b114a2c845fc86e906460f9c3208d071029230e41088d7118515fe482847508ee12a436082d700ea0bdc2bf83c7126222bc0bd8199032e177a2bfc47d08ea277406b890506ae15fc480817b03ba22bc4768931061a2f422bfc47d01ae0d5c010857f0bbe0734476830d082a2f4440f893107ce25dc1ce8815158a2452476c0d700421dd4555870517f22f44476897b13bf235c67a41a7834e38c24eec0811245275e5fc897b11ae035c30b86030aba33cc67a8c25141d27264918d2b12992416482892a8363069c0d88c9a92df2cbc2ae80d703ce0c3467b490581020f2c1e68923164625ec41088d71209256623d847d141d254606b8b23123f04644eb48bf81ae) (ReplayFast.packedGroup 6 0xb346f9899101a6031411d82430ede254c6a984c10b561504184816508160e0414f8c1a8b3b07ac73a868f0612207c5048ab1119a25dc2ab85470dca1c0441e819b868e03140cd4569879a0f2c72d855111ba1ffc4c7899101a6397a2afc21d0ec915466968e5b118914de4bd88211ce9115e49883078e0a392200ac01503d62454495895b0a6e248c18f855f060e0c04698855106be103c08a881f12ee115a2afc1eb1a5a207c4bb89a91322263c697823b048203143b787791a1a1c0c34289830aae28222a8c3cd07960c1c46289b708ad14de0f5839912620f0c382840f103e26a429b889712a514de1e1832703d6103c40e899f141a251c002881f1352250c347872d0a8639b222bc9910476115a00ac92b129a256c48a801512620c9c1e18005059a0d7c3828803133e203c4d4881d13750056002892b129a0b344ad8915002a0e64491831f0afe1a3c20083cb18361f7429b89531c6e090c4df87f50ff6267c3f7836118520b0a29dc53b04a2295a29dc00f0faa27b229bc005128625342bd865b0cbe1dc421a8a5709d609446f244ab8a1a316a22bc991048233ea200c9a112c50dd61218c52802b00544988005128624ac4a683c3064e0b342bd840f05e22074491899f020228344a38ded0a1a1392168c3091956255436b4149923e263a00ac00512562534166891512b60dec16883090d1e10540a4881f002a1fac4bb89a90732248c06282f11322066c67983cb079a08ec3f28775055a01ec16342f19342103a168c005129a0b3448a814506122c9a166c943021e04644a38ded0a1a23e2102c24704090aa62138d04852b09f41ff837883070fe43a987510f261b0405a82d6824700f412d8032800b00144584111903a207c4cf89a906be1b943dc40bd933a103a010c2f1081d004e06889c4800b02f42a8802101a20774002840f103e208441287c5130e1ed44468111129a048c154814b12d615545968459021e02a457c84db12460cbc6d1840f103e1f140ca8013103a060c4ab41c9843e0e0a0c1c32f00720ec43c687ed06ea24544168769126209ac216823d04510446068800503ba103c40f89a90eb2256c2b087830e5a3854498868f1406248a010c0d103ba0014010892b081e207c41088250f8a261c3da888d02221d644a682a9029627e42aa8c99165a11640d9819509b614b42d3801d0f1d02f62a880bd01a2077400284cd129a15540918183081e207c410882515f21ed44468923055227e4197810f0b22368c6e141838aa202f4091894d0aaa03440ee800500421c7c2768aed081e207c41088250f8a1ed44468459032a0aa40a585cb1876004c296878f0b4d048e4a680d1000a15a440f8c04817b02f401085510392167457080d103ba06040028123128e12cc0c185430afa15b423d8b7907f224c429d8923059a26242054183800a15440c081dd039216740108ae1017a101c51a84010ea60fe449882950816207c41089770f6a2fe41548923021e0ec40c14295926203440ee8181080e0bfc1668923076e0c8458f82d1050200d432c8294880315440e4859d146a008457080050302077406880bd0246251c2d585b31aa620544a98079080211ec32e85ff16f21a7c29b89150a9a157c184883b08161e3440f8821130e1ed41bf814b085200e2200c55103921674002818103ba02f420381b1122a0c2420588210f6a21d415441238b5e1d3c35d8e7d0b5e1d3c35d87c716b20fe420081230c8611ea091c5af0956144c2ee40bd8aa207242ce80d103ba00140918947096602f41fc893108ae150c29d8923059a1f0a22bc1c9017a0ffc091894712ae00842a8859d15c228d433c845710922f1c3a748498cf22d6403c84b300422b842df855101a207740c080050b2216ac64d8d5308f6045c4a9865d0d3e19ac32889150a6e0c242a6855f0816283c41d88230d6a21244228c6e88af072405e8b5900f20ffc09189470966255c01085510b3a2b8406881dd000a11dc56081b10d82254c48a874f061216442058c9b103e2084089898710e21ed41bf8d77029610a411e8928817b048c4a384b3004215440e4859d15c203440ee8181099a1d443a985911936043c22b80bd0cd224c439a89f10a8614ec491445780422b843a88d5f080e1b0423d8c7f036227c474283b6824700842a881c90b3a2b841ab80d103ba060400284ed0b5e1f1c3a783ff07f22d64360893100f219a433787350a86048c49183b10a6d048e06881dd000a2fe457c87fd103e1ecc3c2840b0552115c18281228a6f24544c58309065e102c29b86fa8b3b03440ee800512b61584207859d103e1bf4382898712622d941fc88c690eb043c0c148519482024c14c418390a2060c4c5485185020ca4742832f076d205603b8b590d7e1d42321c4c50a8205e419d8dcb0c8630823e1c40b1aea207a246c195091a1caa0e4c5510222072438fc005125620544a38119142a0c9c0c241c9804215440888ae10f8e16bc74c82fd03ba101c38f89310376100c2a1857d0ada068423d86bb125604444ab832701a2077400281c91662248c1d889150612102c40e881f1042267c3e289870f6a0d740ca84db029609c403d801d0f411c7e002839f07362454428830914cd04460ee80051256256c2b0840f0b3a207440f86e50e021c0c382899f0f8a26a41af84570e3e045408887c302e1)) (q (ReplayFast.packedGroup 6 0x97400289430a1e196c52b84cb18b1060e4ad892b03ee388c69a81dd04e625340c18c0084e7001416685af1bf606620fbc0051286143c24d419b800a250c0c2c65b0ee2295a0c1c3c3165626ac602406b869a1fec4ca8d7a802b06141ab8015000a250c48a890103ba07dc4a3819b03061d644a683091cea2074410882513461ed4446896912d60ad449180cf117a233470c81450296254c11c823b0226260c3b4878d0fb6196c55187170072295c4ab84f300d617a435782730c810ad673a881f0fd60c240028943027a0cbc1cd87f312623b441aa823912e6098405089530d16246416582a1054a0afa0c1c711120224540028943056a248c0678183129a22f44a9898b0cb6258438b418392461c4448a840712fe19e44c583b71abe1d446a9866912a60c24121834d0ff61fbc4ca82c31bae0a744ab88af0d7e060a15ac0051286251c0ee813d065e0e6c3f989311da236ec1aa823912e60984050895306121a2c15a894d1cea246440f882505420a943f5888d059625a44b582bf80a2260a15ac5790a32107a0cdc1f7002a24040ee8915000a250c0c28407027a256c15a89230afe066a15ac7f307760fdc3f68d611da222bc6dd82b50cea39e20cdc68f082a386440f824112ee26a40cd888083ef00544808915000a250c0c281f707660c2415f80051286101c398850f065e22a425f8cc509ca39bc20f83531c1609e43a38db108a2276a1d9c015030a07dc00289431202245418483b3057f248c45e8e1912a608e415f43b3922a00540c28005128607dc1d9894d0a1e0cbc4548b8b00e200144a1839b126224041e980c100ca0d540be8973026228ca1e9ce751046211440f87c5061200144a184bf03ba126c4a9868b07a6150c4c68a21188a33040b585a512ad0f4e25f87110df628d44be83d3178e3b0a1d9c32f11521c442d7897f08662f1c74c41f7800a250c25f890103ba2454203895b03ee0c243478763082a143440f897713521cb42a183b31246033c6a243b3883e0eec1fc8ad086b3185c109c9b7136507de4ad8005128612fc48081dd122a101c09e83090d1e105440f89a90e5a150c2ad894d0a1a16bc2ee85050bc204cc04d82128377033c18f87b6830b07dc00a8005128624544958901061206ec4a68e7510421ed40c28923019e386445e8c990472254c15f8946830b0c240ee892b030a24ac0dd894d076639d440f8871000a250c09e84bf0a6e254c345850f0a76255c32885eb09020d641f3453b8a1e12fc224858287cf39d441087b507cd0d6600289431cea208c422850f0d1612fc40f87c5103a268c4cf830903ba043c08a8a01126e110c4ab86510bd6284431f8a8b0a920d6229bc0051286098415fce6d086a0afa1d9c30903ba0ecc0c2c947160e06121d9c64f1cea20944468823108a20843da881f10e20c240ee8005128612fc32d89530d16196428789570bd60ecc1f384818182337427343e783ba05121d9c4bf0c9e043c08a845b142216442a485ca86b30d6c1ac866503290b1e60e893083770c240ee800512560b3416381ba87430c7c65741bb800a250c2bc875912561c442038931037638ec4a342c787360b1c491439991ae1542163c31f196107de00a8915125624044ad81f712a61a540ee800506122afc20a8a09103e156c2b1854f0fd626a44a68d4f059a210c08887e907960f343bd804f05960b1c11e82ac83ef245400a890103ba24ac0fb8923019e263c171c97b10422b720fbc9151202256c347891503ba00144a18309082a207c4d4872d0ab622644a64199881e207440f899f13521b2439240818486265c6eb4015802a245404083b3124606644a981f7129a090c1d089310a6e264a0fbc243000a250c2c387110eb225fc1d086791262264c3fd897b132a20841848d7712ae07dc0e685190ed631a45d1847b07fe2de20fbc0051286102c1e087511abe2de435f847b03ee1daa0ccc00512861ae41d08931129a00144a183b3124607ac18485870cbe2f440608e68810300541cc8953122a256c0cc892304861a5404089310e0a2a044c9408192b60dec48a81991246090c34a83570e6e15fc17187fb12f61fbc41082c3082a020420642e384861a546a38cff11ba209c3f88415081a0b0c1718c1a8733005448a895b0332248c002894307ce0e6437786f10dfa1c7438d871912622a8427480c11bca26cc128897b13aa18a21f3c0051286256c0cc89230af616744a64399802a24544ad8199124616741cc419b914e066a1ccc91512b60664491857f0d1e0f9c498870506420e621f3c94d000a250c32d8dab0ee214ea1ccc72511a2237440688270ffe30e420a89631366264c0f383c501a634520d4ca09082a207c41189a9108a1c9467986db0e06120441f4199800a250c1cc832f020224c41aa8dbb0e0a25cc13089530d2a0664377871b0e3211ec2c281a90bd6255c69c82810e922b5c74b4199817e00144a186fb0bd206a42a1857b0b0a15cc0cc872b129a11ec51988dd03d619bc0988827081e16e474741a992a608e46c584e8802b005448a892b0766248c1f384010352254a200c24313210f9e3218537129906a60c080050e42399c1f384010352001473689428c8700140c087211cce24ac38884070eb20e841d981bb1262248c4a383c31c3e200c4cf8977101e207419383c30e2200144a1875912fe) (ReplayFast.packedGroup 6 0x101c3b18005081e20744cf892b059a24ac1cb82c680e7006c2038763002a0014495819b12460f0c49882cd074201760678ccc803700144a1801500360ec41da892312020e7c067893100ba25345e7801500360ec44918005128601744a683b51202033c0ee871107821d443a9859100e61a7c3398a350a86172c44888270ffe1f3420a834d032a0bfc11c804d05a901ce00a80051286006c02e894d07821c443a98591073e24c41e383c50762248c19083b51202033c0ee898d146a19e4351895313662f4458f87fd0ff60c343d0888d132a091c00c85cf0da6186a031c25b09050176388839f076a15e40d8897f0d3e11ec26085ab1abe206c0e080af0a32139200dc111000a250c00a895b017a248c039801b039a07740ea81e703d624044a6857b073a021449889470e0a0c8401080c102fe0e140b2819f00ba018c5ac8d5f1d3602ea0bfc02101a60c843828811101a25ec40e88d11326103439283051a4233ec25c82210fa502ee49887051abe1d443a985b3049611ec031819f159e05fc19d8329052a1b02010c3210e0a26cc1ac87f512f6203441088d7070a1034727872480370054088807312b602f449182bb027a060c2078931103e208438e83f90f8a25dc4d487b50ea21d4c67980bb055e0e7448080cf091234441a3802106460c942b182b5130619cc00d88af02ca063205dc39d0b5e24044a680cf0ab60082039c95b017a248c0028943078201cc0e681dd03d624044a6857b073a357c49880bb0de61c6423d806303ee03040cf8acf06e502ee002894300e607340f5894d03ba24042bd8085128e0e7449883c51836256c38283c11abe10240f381d5017a248c3a887530d5a16442d981f70182034c062813f0ede086405d8b790ce619a435e895700ee017418b82a705aa315412e82738ca2254a05dc943120225341ce89310e0a15ec23d895908fa018c25c819f09ee0594567817f0176218c299832904e6255a0fbc705129a250c4d9897b11ae1ee44a9819784ba0612042c50d173d01ce4ad80bd124600144a182bb03ee251c03986f10e3a1c6c38c893108f60f141e382270182033c4808585085e13a2039c1f7128e0f044ad80bd12460aec3a9859100e624040678085129a065c103c3c5078e089a042c0cf0ab638540424197827a24c415780bd124624041e087510ea616cc10381ad032e357c4918901019e11ec15a847d0f661f144bb89a9031a0d1c1a68cf31a22006c60442af866e0abc6d98294840f033c09e820705ba105470c881f0f8a25dc4d48e15068e33cc68883230ac60c9415cc77313061f0400d8964856b248c48080cf0ea21b045f082d6840f24c41ab873715560efc03c8d6100ee0abc457407387821d4c2c887510d5a07dc4a3895b017a248c00282bb073a24c43828321078a0f1c11380c101a60314039894d11a6155c2a382071cb6129450342078f32283c10c876880e7256c49887050ea61d442d9824b0ea616cc6af89430af616fc49881810ea211ec03182b500e6081c360819f159e05fc05d8328856b256c38286ad00ee205418882f712ae0a9c0d48725061a23443cc87690be608644e384b912b10a9e33c8e2304ba0b52139c3210e0a1dec3cc88770ed2159c2f984b90a521514376821f10260e22113c3210e0a26cc1ac8bd10fea25ec186880d11ae01bc67987250fce348425c852907a20e2411382aa83ef256c05e892306ae00144a181f71202033c13986fd0e3a1c6c38c8931078e0d642a1819884e70f0439b87530f0216444a6855b1c2a0d6440f88891cb610542e683050da22aac39681ad11ba1f3446441f7800a250c4ad81f70e361c6423d8585057106664d9819912f6253446b8e810f72254a0fbc005128612fc1e080bd1246101c09e87510ea61e042da85b7129a0e744988705078a0f1c0cc80c101a603140fb824b96f219cc33486bd12ae01dc02e831705aa08e412e893a83ef24c4190870508f6161403181f700f201cc3cc86c10ed23a1c4a98d230f7108663828cf30cfa17d415387a511a107de03b8219033e2b3c0bf80bb052906664d9835917a225ec2ab854713bd060e1908705081e207440f880d12ee26a41c183851366264c30b8725043e1984052852901a6092a05ec00512860cbc12c83af06aa2404060810301de07740078279149a2b446e4810f07823a9401a80bd0281044600a811112560e7c49883c3076a24041d885bd1245044649580150306251c088892312b60c7c08c8015033207740ea8901056a0e7470f89311006267c382880f1352207472887248333256c17883cd056a2404067898f12f6208446b84151a2234847258cf4822300144a1895b04b224ac4a381191a6a07740cd840f0222254c0cc84350cb62da20cdc3c31801063e480839d12621c141c2816f0a5e14b427b418392b624ac0028943002a12fc0c189230336254c0fb894d1c46143c139818f0ad20ad440f89ad1201063e0f5831f05e21e2456d810f04d6207c28289770b6e270404a818f05250ad600a83c3091d09ce0f5831f0c9e196455a8957048e08fc13982f10f122b6c1388823160621145454273863e2ad411f824707960f342b4881f104625dc4228a8b19f507de0028943059a14342d78dfb05e216f40e68cfd1201066e495801504ba07dc48080cf0b7a066c4c7894d12f620841cc41f7802a))))) (q (q (q (ReplayFast.packedGroup 6 0xa061408956899719644ab44ab8caa255a179c62d05e5128e31686c0850b18b4142449b8c9a255a24bc64712ad123e3248956891318b436244878c5a1812241c5ff12ad12062fc8956889718b4225447d863e2dba1e9c04b025a0f4c52386dc88a31c441f8875b0ea5087e385821e8867137c2708162885f356c4c7441f81ba356c58d44098aa6185a0aac6dd02aa291a1f3c51d0fa10f6e676818d0dad0f4e28b8b5687a31c0c3cf43c5807e365a1dfc4bf0a2213921dac23916910e261908388866b0cd43bb43b38e06151c39143af8e16285a055c1690155051608a81cf02890e7e0ed81948733155444d438b867209e45548eaa86f30e144e88724869b2ee460c43438e4e1ef439243298096196414b4325809614440968676864734bc34c860310790c3632d8d9286031c2c15287a2838714f40e141a78232035c18f885310ba267c3ff87871c3e0d841a48147028a069c173801705ef020c3d042f586421c2c4e342e5898e049c28342d78ab62912166c70b070a29840b3816911a90b1e6b98b72843f065c00f8a61070a1cf4331821f014a2a5215cccf31a2239345078cf5099d05360a680ad18d50ade0f0865b153e3afa15ac1190c290abe135886c854f1a5c16584870c35092e3858c32844f237c62842218e0a271a10cc0cf1931081e417884a83ef261c4d48ba083d70adc11b41e787ba0e140d7873e83bb0c3418281ee83ab1b5c36f86b50115070635786ce83673444206840f03a233d20d8c321137d06a619789a68337034464c419987160bd4159419787b60e0c172873c831f13dc27a811d175d063639d874105ba330a0c2c2791d49060e1978b8e827704ec0af417f84fe3aba09fc4c10ae604fa0b7c1b9026d04fe38d85408263187c37d4117845608b41b84113836621ba088c3cb0602103205ec71d120e22ba044c6f706762a7c0074085850234e437b864880e71a745a940578de61d5a010c6390da9006e19d8b8e802b005401080571246006c06780848037006c0108759129a005402b892300e60e7c5e7893080e7005400d80210eb2015c039839f12620f141e38923064225344a381eb000a250c1da89010e5e02ec4a98bd113662c7c18687fd0ff61ffc3bf8acd111a26543c5814512d625a4507870d0bda19ec04440bb84ba196c67740898dda13c42e780390da600643084073924600144a180730182033c480850f068501ce491839f12621d644a68bcf124600144a1839f126213b43ac894d03d61cdc1e283c7010a01cc2a1898d0cba2f444d9830d0ffa1dec3c2888d110a06440b588ca80e71d644918073000a250c25f8b19000a25344a1839f126202141e383c507821c440448e6d12a502260c08005128612fc276892303d604f45e889b3061a1fd43bd89a30a1e20dc737844518c6041437d8131188e17a41bc895704d6194431f4085876a2402039c005128612fc3ac894d0e4224ac1cf893100e603040678e67163101ce1e18bce80bb143c282405780420ec400a40218036101c3b1805712b6005403980bd124600144a1805d039a07740ea81e712020e744988021018204fc0428089128d02160028901073a24c401080c501a60c8438285bf02fe0e14042861719e61c942948496810b24041ce893106421c141c188d111ba217c3ff818f13261efc10f876e80bb015c4ad801500e602f4491800512860aec0c1840f1262207c4bb89a900ba256c1a3834d0dca08e439281851c45015e00a8073017a248c002894300ae07340ee81d503d624044a6839d12620f1460d8bef1222021406080d3018a1dbc044895b0e0a25344a1894703360c8446888dd101a1ffc0888992811315ec255850d0b5e13ac2268e20810b07dc4ad405792b6005400d8073017a248c15d840700ae1c7438d871912620f141e3876308f61bf437880051286022404280c101a6031443c84e90a1a2a844a389530f72033c0b740858332089c4a340578036101c3b1895b002a01cc05e892306ae0aec39b8085019e02ec4a3805711ba33cc6888113022e105470c881f104225dc70a87b5068e158c0a08323064a128a08bc95b0576015c46e8cf31a22044c067818d032e06d465886eb1935044e067818d0226045c0cb84151c32207c3e289771c2a0d1c2b183230571015e067818d104e015c6788414832f0c141868aaa8177256c05e8923010a033c0c68931000a250c39b84bf0a1a16bc282810f017506364d983c706b22f444bd85630a9e277a05dc0bd12460d5c002894305760dec0cb895b00ae237406789530f721b946574057819e209c3ff87870f9a10541a6834702820c141868323064a005c5558b3b035a1e440c8818d0ac6015a042c95b017a248c00289431202021406980c50176251c1ce89310e0a0f141e3816f03371c940cb8e2282df0c8446888dd101a209c3ff8415068a0c343cc8cfb12220446110821f138e0e2425c816e817724042df83c112b6250c2768e7311de0e744a98e230d5a24c40d4870506420f141e3830d1a4a1ee2042c2bb010a251c1ce820712610216739839d12a624c438289b3136e1ee2039c95b002a24ac039800503ba07540f58901129a0b341ce89310e0a0f0c19383af1246008443780d3018a200c4bb880f135226441c283830c2e087c294876c80e724ac00d8005002a101c039808512460bc41668762810b) (q (ReplayFast.packedGroup 6 0x254c6c28a3e883b04344198eab07e22ab2086c833021a107413e82790dba057427a89470ec21a643ad8ee110ea3ad44ad89231dd624023b0c95d021a107413c827d02ba20cc36e84f5128e03043b0869710ea3ad465f895a8ec3043420e827904fa057441986dd09ea251c2a485970ec20e9c49188751d6a240472b88530096331c71648799a7e159227ac12d1d8a1e7a0aec6dd0c9a18040ae441d883a0a44154c04516b620cc5b1410d8096043420e8290821b28fc51684b30a9218bc0258155106609ac13e827909ea043c092812902a2003c2b280771b32366c03c895308be0434019895d00b2016c3ad8901122a256c2aa82d711a2235c42f89a310ae13dc6b584d30d5e1ad415444f584f212cc2a48c2d02b225747708eb51246240472b885309ea0bd443bca6f126114d629a85b890931bec3ab84c10b7120ce025884905220a6c0a9826b06d60d9c211816102b2196c4194875808e250a437c56103ed20ce19c8337065e21bc317895d1246254c0238761075620ca437c0c10d321d6c1e9884b947e24c44a38b1512b52126025832f063a1bdc2a485651a9a07e4094828f02b239ac31380c112460c544a9883f92962452419c5490d660cdc18e8d6b0bd6228c4388dd71212243438587cf09660f4c487461b8522054c022861a89bb196c26e4815922205c23f2c20d03f601da1e7c4c3001d0c8e4d483cf06451f5615d83b68fa3083425685e48f8f12b42f3453d8cee14f43e1c26b0f83043c58e47bd8a3615e44e647b78c5e2d7232ac3130db918d6131865489eb27cc42f85970dce13d4370863518a10f96025851d02c50d6e152829f141d051e1408b9481070d6c17380cf131e1ff45668145028e0e8404183e48f6b109c4c147a58aa6035c57d86e514ca2c1206acb0301aa1e623d1c65b14ad1e7e5ad8b611bb91e6e34a872c8f270bb414246c7893e1b1c66f478f847a260a144c0e7024a0a221e7c625079d1e2e2bc873489e309ac08784f08f031a146fe477787de04bc1bb477383fa16c42f247718bc2124c2f2476b8afa1cd23b1cc6509ed1d7e0b4816b13051d760e385e08d5311d423c86a88eb307f410880768e931c144dc474793221fec4bd899511ae2acc30c4093812601da39fc4c10ad6259a061c16901860642391c1d7141d17e625f85f8885710ac417883c8e3f0efc4e6813a83e30c841a387f5133e2fcc2e18a0d12a227641ea808303e11c5e71289428e2b376432d87150dde10c431047158e2a354a376c0011279047e0d5811e820b060408246eb895a119a222c553148907062d3887d10f620cc41d844503811b460fe80768257144c025820f02c2108c09585648d9f12b410885e4849f0cbc127827915a237245ad856500920a42364c26106f91b1676883548d8315dc2f345398a6a14e427146bf84f60a5a35dc26109e51ae6255848111e117e622485f88c8b133c13d867687f318bc10785e686f31c141bc41978e16065a0f3c70b03cd02f61fc80bc8b7f145c32240f98a3a03e2290c5bf0a4108562df8214842f16fc10b458d8b7e16322c5c5bf0b1512be2df84ae8b7716fc2dd45b98b7e16e22f2c5e51299177e2ef894c8bc7178c4a645e18bc225322eec5dd1299179e2f3894c841b08344a64211842225320fdc1fb129907f60fe894c8adf15bc4a6456d8ada25322edc5db129915ae2b5894c841f083c4a6450d8a1a253228ac5151299144e289894c8bb317644a645d78bae2532256c4ad129917562ea894c8ba7174c4a645b18b6225322d9c5b3129916b62d6894c8b5716ac4a645af8b5e25322bbc577129915f62be894c895312a44a6457b8af62532101c203129916062c0894c8a37146c4a645798af2253234ec75912991a663ae894c841308244a646978ebe253228cc519129919f624e8c968cef1124247467584ba14420f0c51d03c116f62b2842288ab0f642de444d88aa11342734637886a147431b41538dba09f40a98a468ce7112466b45a9824a1fb20d1c70515760de42d481a303b919960228eaa85ab08c416a4661868e0d1406482048cbf0cec7214659884a28ba103c47f0856081c253449b8d5a126a32bc27b0651195632d8aca84430c9c110464d841634ea144c32f148e2dfc36e8b5b051205622a4c4cb009615221f3c3370fed078621a81e107ce0944131844b001e12fc07484e68c9317f400744dd886a316426e84e88c8f120437d464588920b92275c50f09d518ee221863a8c8700c45a646418d363782166c453059918e639884228c5b1be436e820b07da2d8a15bc51d056d186e5ad8422883b10746a585648c0b0a0419446038c96180609480768bff09fc03b433d805a0412158c0fb077d09de19e82b104ed17e628785028beb00d40a04135826a141a2f9c62d0f3505fe0bf895686530ca44ab45cb8c5a2f1a042c08512ad015602a89568b7b23044ab45a592fa255a2ceca8312ad16266e889568b0b34e44ab45838cae255a2bfc9eb12ad15a674e89568acf3a444ab45579d8e255a2a8c58912ad153e5c489568a933b2c4ab45459d2e255a29ecb7512ad142e28589568a7723ac4ab45379aa2255a299c64512ad14be5ce89568a5b297c4ab4511984e255a279caa312ad13c653e895689d724dc4ab427f84fe255a13dc27b12ad1126224895689c31afc4ab44df8d76255a267c60112ad) (ReplayFast.packedGroup 6 0x15c03c877d04d602cc49183b10552256c1cb842505ea24c2059c651096617ac000895d1cae03740738853195224c44d185910ece35aa02bc12d1d562d6403b832f025206f4491837700ae395c13586ad0165036e09684ed023e003c12d8605089600fc4a982d90cb60a246d2862f087a12ba02fc061024a03d449e800112ba0cec14a81f312023aac10680450b5224c40968a491286017c11c82591246395c06e87de80bf03d449e800112ba16a419d8eab00c2026c02f8125052a07cc480820d008a29244a18555025a12cc49884ed0cbe0a0418b807904d602840e682bb0536193c32d89530bd6039c548895b10961c1406d8c5313a60cb412440e789660c8472b80dd10a6215c65489a3138e222c2cc85930c7a1c3451386b5141d017e09684ed0cbe0a042258317008a119c2368eff05aa0a2c02f4061823e03d449e800112ba04b4030833b024a16a47558931008a0c5c75c815902c2240406080e710ea248c0c28e5703ca155442e87ff0f9a21540ca8239009a0a6c2318b54823f03d449e800112ba0ce4332838080c3003c01f825b0456047c4808eb500c2180c0b183110245047e01f825b0456004407a893d00022574096813d06ae0b947558b5900ee1bdc1978337025234fc31a8923030a24c451f89531cae03740f284b310a6217442f87ff0f9a215422c823f02ca05a408f8bd503950b96096803f01ea24f418b805b1b5a2d54172849f08ba07941548123124621d447b8e568703003419c82790efa3aaa192c4431a062d3a0c2c325041a07ec03b822b04b609f40c2865f001d0c96192836d024a04a403b81850456096c007417f850204b42768eab16b21bdc1bb817f0c010c96317832486df196c14d4325882e04940388185001e0b9618b805b013f12b404f40958672094404a8eaa80af2d6402b8eaa831710fc131803282af05ac0b38a0e829f1ba4370838482630e043728386825b251c28b8947025a29341e9813105ca003a098c94707a604b4526800f0882117c77b8157029e131c5618281064a0dbc04d81ff00f20304135818b148207341fb83ed0002248c4a1895d12021fb43a58555126204c44a986510bd60c84221863f1156228c3ff87cd130e21c41a58243047e091c470879487a7251c22f8ac305021104096836f03fe01e477b8157018209ac0c58a41039a0fdc1f6801101ee00b414d864f09ea29fc22d84431b3200046f6892312ba24041e9895289eb11044a3845f1dee04b41b781ff01820fdc1f6859109ea2b9c2588ded1952240227ac18b088229044a3845f1dee055c016829b0c9e03dc0088ac305020c94096836f03fe01e4060826b039a0fdc1f684431b3200044a989231286257448083d38bd61fb42aa863f126222ac4518321021a0f4a22fc18b128e04b41b38eb08883251c096804b02c10fde4a3812d0a2a0fdc631841706de0db220bc045041a05821fbc9470a2a062c09687e31d4608341b3836e8317251c0968ad30df2062c28a8c630a0a1f8c2d8820d14d5062e4a38e5d1262062c0968557064a0fdc1f680010bd60ddc13e826b15a61be418e801b149a248c007894312ba004401f864b120203740f285550a2e2b9c28287e31d06057c22187a700f22d7c14d864f021a18fc45588a307a71ffc3e6898710e20d2c47083d287ef251c56986f718c618d44a943ed81ea24f21e9c23f0f2904c632d829b026211ba16ac0091a92110202fc4770932017c16a431188be36b217ac6510bd61a1c3828a5a855303dc02d81228513366404e8da484570c44778415d8be6057210fc993043e26ca0aec757102e1c6411840b981ee02e20aac03f16e1054e37f8d82821b0c844a540f582a6080408680f507c904360a9810d051225cc4918ec112a615242f583d3128e250c25981551d6a093448a8dd7112a05741f883e912ba0bd4498415d82a6250c0aa8ad11d6905560a982010a9204341448ec112a617ac4b9892304721edc1c98931064205541d683a912b624542a987050d2a13420aac15300960e4c10081630f6e0f4c1d6884a82a70434144897312463b044a985490bd60f4c4a3804b04722404115893102aa250c5af84b301ba105c42a87f50ffa0bd44da895d1cae0fc40a94155821a0a244b9892306423b044a98549099a05540608875049a20fa0aac51d07ca0574326862d07da2a5c0aa422b85120434115800f055200b428e83f702b90aa608682890456003c12d891507d22404760895312e6248c1e98947009615244a18b5f082e0aa420ece571bee216220bca470dba0562154c04b02a7083c317815284570cdc08682891d82254c11c854904561fdc1ca895d1002256a144c3d3128e012c08682390512352409289231286291c36e836d02b2030407289011cae21743ff885510ed05566318b6282a704340b1802d024a08e42a487610d2e1a644ad895d001e20041288952821b054c08682a902c228b40a9810d02aa0db6025862f02c1043620b827d021a0db220bc10d1a9a186a1b6c12906da2ab403b415582a604340aa842309ea2d6a0aac1530aca04a4086841706ee0a3469f841d0a922574359815482a719540a9476190f2108a0aac04b02aa28fc21185650252171c4ba815912b63b8475a8395124624044988e570e16345a27ac549083a2574025810d1066082c18c8aad1ace0a441b6865b02c2))) (q (q (ReplayFast.packedGroup 6 0xbfc091895d00220ddc6e481c7007609cc05c40118aca0fbc5688319062635a4007801112b60c5448a82ff050e0a3c0928953025230b43f6832f1262036c49141298ca21a3c1f7810f0266071c0df894702ba19c4457869912621c141838c5515e6314c46886b50d5e1294250823d10be34143b1412587de2b446b4800f0086379c01d8439061a112c1b98469038e125433884af0d31048e2b282ff024604a409289528253363c4ad412587de00ec1b9412392b61acc18a89150d1e15941f782ff025e04cc0df844b024609e4143836b001e22dc4a98da5061a127c36d88b913521254355866d08ad048e4ad8d8f01cf254c01d8dc881730cdc49886f312b61a3c3828c5712ba02e43ab40db8e0a0dd2059ced11625028e49e80290133017c47d4085805223ec042809780be24f2042c029010902466318873005a05ca042c091122a051c49882810a16132c4a3809518e616141bb808512461bdc18e86f90676318c2b3810f0a8a04dc008804319d600ac17f86ad038e025c2b48952812f110c47d8243012e1c5c4a183630695025e1218443099a1134227846f0a86146404b895b1cce1144067895d06961c2c113409784861a2c3828e030e5a033c46e8729167e1fc425284a117a502561f78b5b0aca2d02048c4cb062a0a042b389fc80bf000400a895c80af395c06e8a6480771bdc31a8c628053015c48a80f5127a00044ae812d09da0c2402f803b066e16a43fb80e712e63b04140828b1246254c22586511bae1a2c52188bb175a00a201dc05f0472015c48a80f5127a0c24000895d025a24c4048831d0df20cbc19d8c6312463b044a9868b007605fc6eb889f0fe20b0c165829f054202cc2f58dd7148619fc45d889d111a2254328868b00220c2454586df09422a5c6828c65128627e470689c680770cec760895318c600b401f832f124608e409684ed012a025c1b3836902b200ec04c409798c600fc1978923025a13b404b85570076056204bc32f1246318c00886f90dee043c1b58097013b2a5c4a1409781ea24f403c868b061204b427684b301b6151426586ad010a110c5a7886910c221943f88987108a0b0c1658e570db60a7c15284a11072334c68281d902da0f1c0db409598c600b410687b68123015c07a893d1262017c000895d025a3aac0228091001a049432f83731d720a041e0809512a609841db4095801a049475c89010cbe09ac0508009122a08e418486070d1619441348ee102b207341068411103a207c41289a304521fac438888d1ad60b2c15389690d5e0afa048c0f5127a00044ae8eab008a015c48a893100be08e409689731d82248c4a98091001e00c4008802d013a058c04a87b70b0a0f04140868b064203d449e800112ba3aac0228079061204b42658a3f012e11a41928869104e1ffc3f8841106960b0c0ec80cd053e0a844cc409d81ea24f4000895d1d56011409684ed00760a042c280998996214201dc1ff1202112c08680dd0076250a048c9151d82254c34580f5127a248c000895d1d5601144988239061204b456883c1012235dc086889f0182209c0518095861228fc25980da812303d41dc822f01ea24f4000895d04f204b42768eab1d82248c2a286ad15a21d1426f874d0996123c2218045053202444288097149a043c1e0891512a61a2c498832100f208e418483b7030215d42f18095069603041f2819f1286059456780df064a148c434886110261fc4438814f17a6109c30c40958fea1fec4bd885f108a208436d8ca70821017e02b805f0c0a03d449e80e7000225746318eab008a02540078123024a3ae41db40958132254c07a893d0002257413c865b0129026609684ed0896245407a893d01ce24c404c84b3000225746318eab008a0c2434585eb0ca2036c4918123149a0e2c04e8355018205442338425149d048e1be800e81cf318c07a893d000225742d48eef0fed036e34582431bae227c3f882cb113a26d444a85eb00f20c8408689c701be03743878bd3084e122c269409981ea24f4000895d18c63aac02288a9122a04b4276894301b60a5c148865f07ce2a1c04c800f1262039c51f83e505b20b04060811f821a248a073c4cf0aa207aa06dc94301ea24f4000895d18c63aac02282791a92003a02fc05700bd02e63568c5480bf00fc48a80f5127a00044ae812d09da1814225805f0c5e02cc755820d0dd600be01781628167002409684ed089600fc31782d90df20cbc19b8a97124624c44a1810d018203743db80618406240202fc12d0c0a004448a80f5127a0c24000895d00be3aac37b831d0df20cbc19b8635152e248c49889531286375c49a8243021a1a2c2f586510966225444f8a430d5e03744e387f111761c3c70782ca80bf03d449e812d09da1814225803f00162454184828912a61a2c2f586510076250c02f8061016603dc75a8923083a2402059c05f00f200fc07a893d025a056401980590122240414881e504d60dac0598df9124501862598425005e18440ac8895113a290c087885f136a22ec27b84d30b821b7a02fc07901ea24f401f812d039a07fc04c8901052209ac05980b9124500ee28e843719f200ea02bc11f00c2017c007803f04b608ac3f280570a3a011c21b8d3d0066016c03b40579286036c096811f001e096c3028061007e08ac0f98901039a03d449e800112ba) (ReplayFast.packedGroup 6 0xa404280110146009c03789530ca2248c2f581a111f600b44a1801b128e0fc413584070a3202442c881bd038e108c61687ed0eb60c74498895b1c461c144bc8c5311a2236446d82431346271c422888d1ad612e402e40918052021400880a3004e01bc4a98651124617ac47d802d1286006c4a383f104d6101c228815d12b6388c02d810f1ac213e4457893106421c144bc8c5311a2236446d82431346271c422888d1ad612e4277805d94221ad44af830e80b70fc461687ed0de624c43ab89790d5a2284468401b84fa12fc00d80770a3e16dc02e401b87e2382c00d83ab07520e4402d895b120224c43828091170a108c2c885af039a3552048c69908422cac0ef855b11262ecc46d401b87e2382c01e80710036248c13c827d122a02443ad869912b601641de8093066e1c7440b815d094611e46474059807a37941c98059031624c406d8952812724544ad892312020ef416b87ed11ae140427f8a431bae0b62048c91507e2006c7058923170a108c2da81f502f6240405e80cf12620ef4086871112a624fc131843f1aa6128c337862881131d64211406f8052021400880a3004e00b413c827d04d601bc4ad83ab04d609f413c802d00de256c24488fb012a0eb448a802d1286248c13c88fb1202033c1ca89310112043437a84c30982254c0078ec11aa627da044c9151246240447d80cf04f209f449882b3021a254c38a802d128609e413e80910842196c04487351aba2632044c71501121bec1b9861d0372024c14d40918e2a00b44a1863908461cbc32d8cef1d820cec37d83730c3e36a2037c95d12861bfc03783e905f2254c1c889150d1e1c9446889f317ca196c6cc8435001e382c26189470896165c3ac85190846259c2ec846480df248c47d893100de2404067821312ba0be44a986ff12861c94183867901762452037c95d05f2254c4a18de512460c8432d8d99086a003c26180bf09d201dc2a183b51acd00b6491827904fa09ac47d802d12b601bc4ae809101ae0f4405c890107522454766868f0dfe035c062810d060e0f7443588d111ae2364120823b13e6215c5f280c70aba041c41e8983105e10b461e41078be20c02063cb65018e23fc29240b98dfe035c2b08d8d1ae2054c25989530472379c4a3409192b634ac491406f805a256c47d892301ae09f403786990aa6356c048823915e90246016895b11f609f449180d700de1a6413c8091072624c41d48705122a2bf470489470143379c4a94091924623ec06b855303ee22241f884cd04fa240408481df19d216440ae809112620cdc537871d115e205c05a8deb08f2128a048c5530e0a185c57e88dd11ae251c3e688571c16010c5f8406f87e219c42118591039a07d43ac89010aa607dc44489c2805b00b4018c395126100b6266827d005a0fc43ad8711127e00c41d685cb094611dc23c858b146900b6491832111f6035c13c827d04d62574359870b005a0f04018806f001e382c05089470966314447488e30ffe261c3e7834917be2ff41bf8023161501be6cc895314da22ac3ff8bf8805b00b447d40318d2e02e43688422805b01bc4914027810a028c0138923005a250c014803106e223ec1e083f107d224c4037c95d1d6e2eea01dcd8d120100c6013802d124600a438b8011010a318c19b89310076010c4a9829104b6043448a402d804e028c0088085005223ec037895b012a0ddc016837106760ce463180310266190c04886390b0e08542bc403198c60cec1bb816f0c7210dc048402d91f602541bb807100920a441b886f906760ce46318137006200b464940b984221a5c211409592460fa4498895b017223a43ff8813012a03ae1d58914812b0fa449883f112ba2d6c03c83c112b60254073c3ad1201025619080cf05060b32037c0271246028c00880850052025407383c116b60fc41f480eb00de084420d84ad0a32179a037c91500de156c069406f922a248403c806e81d7150c1f489310c2e23444f980b880df24c4190895d0dfe185c468880d13e6079c1c18bbf032e1cf4331894700de2b5c3f3821b001d039e04a891506e2318c12d80430521034e1d48900812b2e54498809507820fc44ae80c594ee0c1a04ac09518c2254a05cc3c107e22eec4ae40959246133447d85eb0d2a02e45ca893106421c1404a8895113e290c40689c70ffe235c702872b019e034c0628527097a1e5c3df8e55054230c204ac923048617ac30382bb0c26193c1498daf012a045c13440b99246090c05c80e706ee043c075895d07ce1f5c49840eb8d2a17ac2cb8189150a234442f89f309f618c46e340e787820fc4163895c8173248c12182bb0e4203ac07383f107ce02e2073c9230486039a075c69901cf20044ae40b9884608241de40978472098404b8952804f028c013826112a608e40428c0f12ba025e40083a712b5009e051832f002200a4148809706aa02cc0758027020e1ddc0568a47009201da04bc24f0145004601488fb012e0bfc04283150aca0c4c18c8915002202e41358279051a0a1c14783a71246048c4a980e71ad2003a091ce631bae257444a875b0e22268c49f86ad1ad5039e1f78de700761c5421c830d0c6a112c23486a11aa61bd425785ad06e615b40df854081730214008856507de0c5448a82ff06ee071c228895d074e248c73180e6802315941f78315122a)) (q (ReplayFast.packedGroup 6 0x2a9a0fbc5dd095211ea00ac31f0e42181c376893d12ba388c00a82d3126207dc1218991058a0c2444381770e8e1fec1e683cb17b21c0c38084850fde283c03e82ca85a70c7c1e18979034614fc46e41f7927a1c843038e23063e0b4c46e81f7120206cc440897b0cc10b4e04282b983ee2402155c383070a0aac0b582b8859f15ac502423781a2033c48d41b985420a944c1414d84f608da050c1b9029a028409c42c7884e10a4441415787060e1414f8156858325dc19142bf82c6056427f8d088203040448042bd897e143c6fa41f18e0a204446b8383070a1cac14f816b02ce07c215dc6e70c12135a15cc4730fcd074e15e859b1ac9053e2cb86b31cae053c0f1885310ae074c4f9888b18a22a3c5ff83df19850ade02281e71bdd06ce41088d71ce2393415c83cd036507fe0ff8900829707a4699814a81d310d415b80e909863242159cc8d0ee90aa62bd8900854f0c843828176841308244804295836a1b5c16d82dd10d90a3e34b878a837b10d428e80fb059e06f2146c51d19c10a2e3098611048a08f46a14289897e13aa0c4c91303110a1e01d85bf001d0a0e07b8ec885031c3444742798b26300a0dfc2fd0fc901a618f806882e705cc0df402781ae158401384da83e31dec342411d81ae07c2048c11d0121054e56c815281e70d540798226826704cc14c4273896e032c26a41178852045a136c9a910e217ac3438cdd064e1c143e7872b09622cd2134c499093a138a0c4c189122905560aa891484cf2e4448a425f8cea24520ccc2bb0331097670e891480e701cc48a425b8b06245212cc43b1229095652e891484a7287c48a40678576019a127c2bb0d550936169891484631a7c48a422f85760c6a115c6a5122908a63538914844f0aec1dd421b85760ef210ac6a31229084e1268914841b094c48a420384b224520ffc3a9122907de1ce891483b70e8c48a41cf85fa128a0a4c4b301a20c9c0a482b513b2076c0e783d518e21e820a7c5550b2e053a0fac23f048e2a520f9c04b052106d617482eb10d9044e0da811283d716fc22484cb007628ac00741e782c202b40b141c18dea2a5c31b41bf869a24520dec0fb166e2c420dbc99f13e6385c39e826b093506be18582ca835b1c343af41a984c23af20d0c26709562b2a0cbc51912cd063e1ea899f101a21b4170813083170f54136886c8313196c12e8d36830b12cc08c88cf1419060e1ec82c682ff15b40bdc57d08f505de3478c4c82e7095448a416f8d1e37c44c8416d8ff2264a0aec11901ae29a20a9cd2f06861c0c3c08d0a82a308640678e10829f24e472b414786422cca09fc0d70b2e12cc404811917360c7c0d385c307c2326c43288630692135c5fe860f17be07a442288e50c1a0f6a099ca75050904be2f8867e82530c9c1ec8a60824b0e4448a409b8ab60492017c46d092211ac04d802e824b079450441238ed2302a08bc5eb084e307a062c3d9018904260678c9e820f1dbc08e87748207165465d40db83b207b43cc40d38e160e14229875e818f0c2c54440bf864211c4152870d07120e0c0d6876c817b004449540bb8e16115205cc565167102d613f8b38816718bc1078162814710dc08184e6814312fc28684e4812f146439f40959a0a063a049c9a3133e25b413883cb12e102461e6835e811307b43d640858ffe209c29f8d411ce20f34046407181f60f92037c04b06dd018e3ee877480bb0cac5ee40598e2a191a01ec5fd04a21e8a01dc4cb0c8900b628e82c0804f21743ff8b228037014402783270599004604280a3003600444ae80970146009c13e8011003609e41358085005223ec1d3895b005a251c4ae82f9014100b64ae83a712b61bfc059894309660e9401d40118036009c13c827d01460044042802911f60fc4031802d09da060c7058973007a366c32783f1074e022439b8058805b018c02e80710146006c008802704fa0fc404485b9071e11e4118802c80c7028c00d83f1074e256c008802704fa02241978279005223ec5c58d69128e25cc1c780b3074a24c44a189010e0a097a02ec0710146006c04283f1074e0044013827d01121cdc13c802911f6057401684ed0306382c02489731b36193c02cc95b0166250c02c840900b70e3c49840598aa6234446e88d711b6268c3e68857111a01640608c951032077c674845912d606bc0e0405991ae215c46e87cd074a240406881df17e100b6051801b010a0e9c4ad832f185a00a45e2817712621c146dc81a912a5006e013827904fa028c0088085005223ec491802d128601bc1f8801b00ba0224031815d02ee016c02c825d0cb6359a02cc45112b6248c48a83bd1bca0164631800f185a130c05a8e89027e39da02dc029010a0044051802700de09f41f88923005a250c47d801b00ba0224031845112b605744a3826b12a6024471185eb0ca2166402d8d61115e025449840898d320222031c07107e209e413e85350b7211e4251806306d6024a04ac70512f2314c46d8243111a245467480d2812704dc38d8479109236a421a848680c71c6c13e8479094624fc3ad895b185a1fb4631893104621c146cc89530d52314c0318dde80bb009c13c80a304fa01bc6b4800f00ee0684042802911f6004401689430036112c1f88d99008610dc02e8467012619c404886988127071c2d98c2d095e1be42498e6e80bb) (ReplayFast.packedGroup 6 0xc7c1018ae1067208941b8825d06820f041ae826b092e120c0bd40f3927a250c1068943043e0a6c28a803f16d613b4096893d12a6256c00a892312e603cc014804b077215844a985eb0d2a0c243288a4515e2234446e88d711b2268c4138a43108a184416884270d5a08d41a68443078218fc2088bc103a2211a079c6f3056603ca14dc01112b624f44a9869506120054491892b077215843cd88d111ba235c4d188271486012c1e2829b039a1f94514841112620f0415983c70c9e28ec1a643c792a61e6c46c884505a21ab41a6429b809618bc34a87b703ce0ef47708def12e601d41178291053609ac13d864f150e17ac6b5823515e10f1619c83bd039a28221dec04b0c5e33441b6421f92a624f410f80110777008c491801592b6005449543258baa0c94195833c85fb00fc1c3834305fa219c20183b1838a0db218bc5790a361ef41d8427d84fa0c5a1dcc061076f1ebc3db43818aee0e021b8c62f061a0cb43f2807702fe1f1a19dc44b08cd06fe1018ae1007e0e1c2f081bf068504de17c833701ea07f43ac827d148e0dc45c1833b06fe00fc09b43b5861a1f920d1cea107c900ce1e1805f0e0a0c8413281a300661a3406f89b31be60d643fa854b101a30aa1d8c5e103f605e21d6c66b0cd214ba1d5c513007e14f21d4c31b06850e961598342862f0c5c1b843a3859a0d0a1cfc6f7177a27a21cec9830ebe1c3c1c2439787aa310c5d2899a87270ce42b24391807e0d0a173c2f9066e108a0c2c00b19d61e4c1e2415d898e18d4007408f81ae12cc08c8185169e05744348c710ffe202c2168a3906c220ac17387d9011d02d605a86dc8513043c144438b8a3203ec02587bd02750e2625981a7174d0e1e01f8348870315ac23d431b863a0c6c03b437f85f20d0a032c50f00c90df65ed8468828f250c4a38931028e248a1bbc3a712450dd625f850d007e14121a8c591021e14ea0e5c51b1d420aa427241c7844a072a032c4bf051217e433981c700ca0d421b9ce2d0f61010602080f102c5077631d8508839f234446e87ff03b9072e1a481cf068505d60ba81ca830306043ea42278302089a10bc181042d0dbe0c0858c8437060410d410b8302042a033c18100cd05f60c0817c82f306040bc419f833e24021b5c41312010da62c0890086cf15bc48040f181e2240207fc0ff120106760ce8900840308044804363872624021adc3a512010396072890081db03b4480417582ea24021a8c7370b750d3e39b86c2869b1d5c4ae43498e9e25721a1c75312b90d063a8895c867b1d544ae43398b66257219bc69912b90cb626f895c86571af44ae432587f62572191c3fd12b90c761fa895c86370fcc4ae431787fe257218ac5b512b90c462db895c861b13844ae430787d6257217cc3f112b90bd63ad895c85b71c6c4ae42cd8e322572159c71d12b90a7628789e484db194413642878dce307a11ac6cb0d8d0476002811c83eb090c0fa4233846608d20cac5550329038619380e084cf1c3417c41a189020682037c26100dd098e31787d0834b1c4c0d2424d84c60c320e0c2e1185106a632d81a882f705ec39a41a58d363572074c1c101d102a618f805f0476258c40e881f133e25dc160835f1dce263a019c31f00be0f0c38280a9103a00cc2078c39034a2044402835e81531c141e1831f133e2034126835f01521f2a0a9c99112f6208473888d70ff61fbc18f805f0612258c1658bd9079a01f40a981ee84cb26444bd88d70fea20344cf831f07861c140b687cb12f20d7c294868d185509360708abf0abd06ce58d897b0365092673882b2845b158c24642258b56257210fc943041b001447d42038d3a25720eec9f3101a0c8410f419581a2077c0ca41c9845a133443a82da82e713b40258a2d1a6e05562b281f91b0d053616f86251b420d12070c3c306b902760e38160807f16bc4ae40338e0a2074468840f081a1c9c4bc81dd0a8e3482017c225124500ae193801b073e0b32014c947007611242658ee1009628b42a78d3d005e0a1c2ff802a804700a449583411916256c04e826503b6280c480893d12620f0c19382030046254c019803f12861e0c645895b140624c4014892b064e076c49e83c311ae215c1328901013a080c1a0802312a600cc01f89430ac210944c08c8b12b6280c498802912560c9c0ed893d07860994480809d0682008c4a986f70c6a27a201fc0fb087e0382019c03301f605344a140338682322c4ad809d04ca24040ed893d140624c4014892b07860c9c011895304060d5437b89e90c5200fc1268032829b0d04645895b013a099448081db127a280c498802912560f0c193802312a61c14376895d01820d3c77085fd02e63084580894680471c1434382f518a61ee41bc802311a205a440681c9049102760ed893d04060534770826506fa0d545018901001e1be4498809d005224ac1e1814d1dc21e0c46e8827007e132c0aa82ff04ce104469e81e50c5d0536014892b0666322c10684cf12b609944808a0312620c9c382835503b603ec49e8943060e272c468880d07060a740a643078786321a180c9310e0a28fc2598301005224aa180c3270fa50be63418dce85d7385c4598b1a85d3205460542e59b6e240216ec38d12610b6e1168de501620d4419e42d985960b0c029835a85ab15cc48041b78dea1c2c0db42d38aee)))) (q (q (q (ReplayFast.packedGroup 6 0x150c2b5849f0e5611ec46c813b108a194436c4035866e0cf405e8923063e033c72c81410fea1fec10d899f132a244c58e842304d607343ac8143061a00d46e98290814304dc095813d01ee254c004808300220cdc1a186f30de21bf416d82cd08f605f40ed86950142250c2b0872b11ae144c2548a430a0a140c3b98cd5089235bc1aa40a18a1a15dc050417d8012020c07b833706860b3416d847b056624c409b812b1246033c0be4137825603dc4a98009010602f419b820906c6108c498891306b60c9c4918a51026e04ec4a38343023a0b6c4a1847b0a321dc20bec5130952388c2ee85430e91050619b83a4826f01f4004412b81ee254c0048083017a0cdc47d820f0846244c34a812b128e04dc0a0838f126205f4038894282fb1c1425985610e56234411085eb02760d0c16d847b0c5e1dc20a0c337074a086a09bc20f0f6e18bc0ce85e081ef254c0048083017a0f04183831b126201e419380f70282251c0be813703b6061c506406387060e1414f81c102ce018a0c3c7051006201440781f10706158c0c9417d83fe0d6c4918e1f116606c20a0c079126202f419b807d026e076c09c89430a1a1b3a09cc695064e1c14068856103e21cac42b88d1101a0e0c1528a3102ad04de49883270e0a248c10d86151cb203cc3fa897b1286267c40688d706ba0e0c485869304460b8434082aa81ef002418d8083066e098c47d408380120ce42b28083026e0b9a041c0f7037e04f419c803f027200242b2822512a60cdc05e894702320714041837b0e0a0c9c0c38d7d02fa250c28c81cb066a108c4b981cd0eb217540e1826d10061ecc1b0826b05220a4c01a84611d2a05020e5c37b0435070e2d2830d04fe15120c3c953001200fc19c81bf010602f419387050d2a251c08c833706b6248c08e82430362250c3fa87fb12f6267c4ca88d706c209ac28c818700ee35dc0e14083928e02f408c840712620e3c491831f137e1fd44cf8a0d06c2020c1b141c5807e254c00481bf01ee251c05e81190672164419b81db03fe248c06788bf063e39644a187f50ff625ec4cf899511ae0d84135812512621c1428c818700ee070c2f5826f044212ec71186511aee1d2430882470ac6350a0e1c4cb01f20c343778496830f084425685e70a86388c39540f780120c1c498818712a61a54382831b00f20f040df81c3017a03dc193880312ee203c4d481b107061cac49182a506b6158c0ab41c3807e251a0c3c009060e24c41e081bf007e254c4a380bd01ee0c9c401818703b6248a0c3c687030d06fe0048339037e0cdc17c81370b7906fe0048339066e06fc2de820f11f506fe19c803f063608441de88fa830f1c144bb880f135226cc1c2872b030e07fa0cfc57703ed064e152815682770b341968340825b12b41fc40f98a320cdc1a08343061a0cb419c82250eb201dc23d84ad0d8103de1e0830719662832079c10f02320dd44a340a1807e0dd405085e080fb00fc10483370a261b3c2f285e1063612a41b3834300eb0b3423d404d8672178200ac02311f5002605e893d01320d5c00480150af20134158838a809b005400487bd127a01d41848ae104061e2c33c857912a6248c12184011c6e1fec3f782cb009a01f40c080f90996024c007858906460dc203ec51b0f7a15e40308ea113c2067c0e185e080eb2b84101878b06d615641188229013211ec11283171035005600a8021813224f200ac00912a6146c00883bb002a248c07d8dbb09ca139c0e5804b070210cc11387e50bb60c92004c02101e624f44a1800511f6080c5708953002224ac0048515070e06fc0bf832d1c6e248c1cd82fc801303cc49e8943000a23ec008892b0042080c5708953128e01f4491862f0096002471f80f702f6194403a40f7809618bc0088339077a175c19d812c8013002407b813a825b1f9402584cb012609fc520829880eb03cc49e8943000a23ec008892b0042251c03e8923073624c41e183270612080c4a9812d04c605ec0c9840b039a0ef43db836d00ea0d4c08781c5045e0d7c19e81f3100e1ab442041938bd60c9c259868b103a207c4cf8281138e21c41ae835f0e1e35dc308826f023609143da417b84062b84049834906e207ec1d8412d927a250c00280f311f6012c3178011125600844a3807d12460e6c49883c3064e0c241018ae106720ef40e685d50bae102c39a881d133e0d741af826b021e057c07b83531b120cec194407d8612254c345800511f6090c71b8401063e1fd43fd899f0fde024416182cb00fa0144027809307820d741af82e10446046c4cc409384062b841a1834106720dc203ec953080225ec41089e11262269414f807d03dd0086079893d1286254c00288fb04062b84011801112460dac06e892b16361fd44d18021007e14541c38343037e1ab41e0817f116a0cb408785eb0ca20772010c00511f600441b58023124624ac58d87f5133e251c0968b1b0fea0c7c25985eb138e1944049899f012225ec4108d4100421dec29585a280432c6c3fa831f096617ac4e386510126267c04880dd12f620843fd8845132a1ff44da878510be35043bd877f0eea21343c880210cf61a24507854d0a62064c2b884d8804319442f584b30c26184410284270236129c27e8021163904b6317820315c2132c096834906e20cb40fd817f0bc104b601189231256) (ReplayFast.packedGroup 6 0x12c424f89470b221094224853b007211a204ac04f000600b400e806b017a256c04c802d0006025402d4099928603ec042409580120b5c46d888d11ae215c468885f101a0c9c382855b12a6000c03584cd005212cc6038d19050202541ea8156809f000c1ad802c803b000c1d3802c8007248c027800312a600244ad801d0179021602584cb147e0f9469e8565016900762ad831f110d000e02789531246090c004895b0d2a007404888fb0ff625ec3f7899511ae25e43928dff1a9e0ecc3d28002803b00b4100801d0346250a00ec02d04020074038c363126100764ad80090aa602f418f89530d2a090c03587051c121cac06080cd01be234446b885709a21b9c2f685ef0096134c3bc8163058e20dc5168447167d000e37088430c321fa42158003003a0b2c16483030559013e49180bd063e02144a9824300e223ec067834b0fea267c004804f128605446f6894700d600b457082f5013204ec1a1898d062a1cd423d850f04d1026618f806b07820a241af404f82121ff444689b50f0a2b343fa899f0486054418f80cf03be15540ca8459164a249c5cb814517be013c01a87a112221da40c5817080e300b4018808512460c84035802d0132250c51f80708133254c121806b005a00242668057128e28b402584cb013101c657082f5009607ac038831b01f20d0c36e809d00ed02662248b5102e501ae04d809900d600b4004895306b623ec02d81df0ca21a2c2f5895b017a0b5c2ad8705064e234446e88d918a6268c3e68845047a09144b680c3018e0e5c3b4837902ce1e62065c32718860f2204dc02d074e02664a989230486375c44f87ff0123248c4c880bc810f248c05e871714710216073802c8103043c042407181ea082c15b406d95c20bd418c856506360352035c9530ca21a2c004802d00d603d42f5892b00da248c1bb895b05ae234446b89a3148635dc3088239047a10941468943022e088402d406d81ea24ac035804b0486375c18f889f14861ffc46b834b05ae030406e895b128628fc17a8ae107ca193438f86dd06362634195834080d7039c100895b00d60d6c491406b8d16090c6eb8a4300d6235c0608cdb07ca250a01cc10f0be900b6016893c806b1e3443d80390b4e021c2e4402d806a0c2400489530d1600b4036809b12b500b604c8035061200244a9868b012201b40f2804b0102250c51f80fb1b7601c4016871f014634f41cd80bd19221cc44c689e9042e24c42128355130a0f0c11c813b082219443e440818612254c34581e5099a155405e839b12620c9c1e18411103a207c412885f0fd6261c44680cb005212cc0408ae904f2301c5138273050210a43c782d881970c240f283c30822208c422881f10e21f1440e89a3101a0c9c2aa868b0bd635dc328896d0c2208f41228cab018e109c357899b01960e7206ac311068502964798132812301b401a800912a6248c12181e5017a0b8c4c8408d8f420352036c06d0e1202f449e803512a6248c03682c50786278a042c26b06c901b605e893d013201b40428101006a24f468089310786256c3828c83039a0f92042c93d1286001447d8953128601b449e803506121a2c00487af1a0224c41e1832712b625e42a9870511a2235c514899f101a07340f681d900960e0c0b18159053e0a84516810f0eea0c041b287dd0bd609d2036c035124602f44a98243127a1a2c0a9895a806b02f449e8009006a254c0528c8b0ab224c419383c303ca248c6258c050f12250c40e881f104602644cf880d12ee21144d9899101820364064823f040a1da43ed806d131a0efc4a38091010a023418281b5031e0b8436d8383094206b2046c275011a1944545406d83ca0f0c1788c05103e25dc4d980d90192264411f87690f561e24135805f0cba038c03682710242120c19684ed0a89038e602881f12ee26cc06c80c9047e1da43ed82051046211440e880d03ea09d4098865102d6059c5f48a8b0119029e26283150a7502961b58034814303c4072800e810b19ec344860b17d2319438787ce810330ec2cc8a7a806b24f402f895b12a624f4004801512461a1c040801512461a1c04280bd057224c401a8264810b1a1c66d88dd104e1ffc72d8625017a264410282488103156c39688dd010a02f201ac247047e0c84382897911a2237440688270ffe30e472d834701c6029c0528c368013254c0048337006a2b841d380e7021a03ac1ca893101421d6420c80f90102254c11b811e814300d45708009066e04ac0048035014204345708137074e039c1e08923125603cc30a40a1801200d45708137021a02844a94137866e0dfc1c982e681432b8419b80a1025704dc21140a187820e9c0738237072a24c40758ae1066e04ac01f83870142144c2f0410d801200d44a9833711f60e540738931041e03ac07a8377021a250c28d85790bc20ce401f85bd056e0c6a086c0dd021a05ec1b687b7067200fc66740f9861a0d02040c923010203e209bc56506720d0a095c947124624ac650894281ef24c44a38923125604744a140a182fe248c086832c8107251c491892b0712250a01ac95b00120cdc4a98083017a03dc19e812b026e02844a38119006a076c1c7869512621c146be89430a3205040fe87590656050c0cf847a82870b6c2b584c1059e13240bc854082830cdc19e86ad08461dc42f085e505fe)) (q (ReplayFast.packedGroup 6 0x209fc1a1000104f67608000807b00f4000406f80de000202cc059000104e635c8000826f1c540004097812e0002095c7a30001048e01c8764823f1374000411b8d92000208bc635000104360f08000821319f400041078afe0002081c48100010406296800080ab015400040ff8a22000207dc4f3000103e6734800081e70934000407380e60002078c257000103b6202800081cb095400040e39cda000206ccde10001035e54c800081ab354c00040d397320002067c0390bed031e4de800081871a6c00040b58c4e000204ec2510001026621c8000812300e4216408d84560002043c6a100010216310800080ff188c00040758c560002035c0390ca501a62fe800080cb17ec000406384c2000202ec4310001016e21a8000809f196c000404580021aec49140398c0e000201bc597043204641b94029809e251a001c11b020d000600186ed0002000c4a980bd03b6248c0148687024a24c44bc83d9039d00c607680448057359c3cf402981d6256a012c85511be092a00ec04308d5000600e84cd0062000c37f895300ea1ee446e87f111a227cc406899f000224f434580bd0052146401b84cb004a011c1c788fb12620f64193838517ea006c229802b02d2251c08c80631ada0c2c13a82cb0fb609143b4403780061bfc4a987b911ae290c34586b30bd619446298d8f189e1844122830b040d00a605e801d0062000c37f89530f72000449e868b012200941c7893114f2060c2c885f9128d009601880690179007603a80311286000c37f8953000224f405e8029003a248c01c804711f6009402d402b8dfe2cf439e85910d5a1672012c0d10ac2000c37f89530f7223743e688d1101a235c1ec802b0272006c1228429006e0092023c4cb041e18bc025828303ce003c4b986be8073000c37f89530f7223444f985eb18a6363c5d8805d047a09141858122803b0c7c00e4029817a250c01880030dfe254c03a87b911b6223446b885711ba1e1c3ff868b0b8e02442658039011a00a447d403192b6000c000893d074e011c00880bd12b601d40018001127a254c491831f00621a5c1ca857912620f645288065019e0ad445a8289128d019628c88fb041e07ac1b6875d077900c603a892312a6090c00880bd000601ac018813d02a201944a34031817a248c0358003063e254c12184cd000224f447d81eb010a251c060834b0fea27cc6c8803080d70c7c5288952808f000c4ad8001127a0e9c4a180bd12b601d44a9892304860c7c06e834b0fea1fec4cf89951bae011c0018001127a132c03a80bd00d623ec03f89470a26021c018406b800224f4107839506da2df4498404792a6248c03a80bd063e090c4a180dd06961fec4ca8dd70996015c4a3804700d5021e17584f1135d01fe18f800312a612cc45f8ca113b225443d4859f07be0bda023c9231286011c03f40758006000449e835b000601d437f89530f7223743ff808680d3000c4a980691245024600188d9108a235c52188d113e6268c37f89530d161acc2f586511af62f944b686d70daa040c0e9408d92a6021e49182430121020629783ad0cee0bec1a7407f81ae254c12180030d1628e43fa87fd0ff6267c4f98acd136a26544228bdf0c26052c14a8be30dc235e2023c9530ca2193c001813d1246090c000868b12861c5c05e8087027e1fd43fe87fb12f6251c4cf89f3159a26d44468995108a112448182bb008e1864212842900fe020404686db093e17141be407f80fe026436584a50e761d0438383df07c20f8a04ccbdf0db6173c35b86b103d21c8a046c6ad0e720abc29b40818b360c0c18586cd1752023466182a30ccd01fe18586d30d9a173c0eb818c80eb000c000893d01ce256a035c44911f613b40018001127a28b40b9804b16a100b619383d9025200b4125404f8892011e4f9899f07b20ebc4d781b706a100b633180d2803b1a5406e890b136e36fa004c2db00e9000e016800303b6248c00e806b000600b40048953009e033c2ad86870e920272022c0ff001d0076027892311f60204001802d013a00b4001800900d6254c1908045128600744a18321147e108402580bd0e0a244c2ad86870e5a235c52188dd0f9a23444d1899f080e0f940b080c1008e043c1098253013209ac2f5863f0c7a0d944b68443046a0f5c579830f03c601fa022c06b005a000c004855b12a61a1c39688db111a235c52188d11346267c05e8943003a250c489804b147e01140e6820b0dba0c6c06184cb0169030e2f58d7b04720a4413582fb0c7e18f419e8443046a2b7a022c91307ca030c022401d805a000c48989530ca2026400e80c38426011a040c8fb000600b4040809d824a24c2040c06b0012254c001802d0d0e336c46b8a4310ae23444d180dd10d608fc123823906421c142ad89131a6e193c47080990bd60a1c66c404588460f0418d8045052202040b0409b928608040d14099899634da04ac483065a125a035c95b000603ac016404f805a000c0ff401d89960f9436e83130169000e00e800300d600b400489530d16013c04a80bd12b623ec2ad82d703be234446e88d711b6267c40687870f9a215c521888d099600e44a18c070ba225ac674838f0b2224c42fc87050186251c08c89690b32018c1ea8b170bda099c365828a80c70c9c03183648073077c2ad80d110b629cc0098d1f09b6) (ReplayFast.packedGroup 6 0x1ff44bd83a1100600643c288d7022a06541168191012201ec415882f0f76032c0b8401782fa030428780e300b6001c2ad804f01a60414056829d0a720dbc01d8109148a248c11c8b86800f001c00b895b00620cdc03e862f041200443db83bd033a0132018c167000a02f40628070802f0d6c003895b11f607fc49180bd00221a3c00b8943164625ec46b8a8506c601f407b40178552005c01e8030800f0d6c003895b12460114008892b0136154c100804f0096111446888dd133e1ffc02a40598096013c4a38a2d00b101560b78055131d01660f3813d02e50156060823902b21f0c14b404582ce001a020c04f0171001e1ad800712b6248c69588fa800f001c4a1403b82f2013c0468074800f0d6c4ad8007124600f405e80310052005c0328543025608e40b74029807a00c4172801780b6047c27484c30279001e01e804f02f20544039847b05aa00c408f40058022005c00380050052080c033862f0126021c06a847b01fe0cb404e81870332058200bc007000a00a402a8020800b00144ad8017127a01144a1805912560104081814a800b00a401d847b065a002400b893d008a250c002892b12b6016402088fb0206132c09f852f012a08cc08d800e80b301144a18017127a001447d800700c20edc00380451286005c49e800512b600a44958923006624c415982b90d1e0c241608153103e22e412080a9022210541e083cd03de03ec03c80591bd101060d98922807700a416d80451286005c49e800512b624ac08184cb0082248c0d9803a808311e423a80151882093c078403b800e01144a18017127a11e423a895b1256248c019893105721a3c1278153047203fa00bc007005201ac4ad8041000e005c01480450206132c023803b0b1e017424e8084808f0cdc16d822504c60ea2020c0070082005a01dc029000e0cdc09683f9063612a409d847a807308941b385e0802f23ec49180291256001c08184cb002e0eac03e89ad1005005e2658923008a1c5c47d892b063e250c0818947010612cc08c81a70aba2b540478443088e123c418826b105a2eac5098017012100a600386ed00520e9c01c80e7041e02da01cc92311f6001c0148137008a040c0238543010600ec22485130072041c37d40478996001c37680290d2e04dc49580451286040c1ca8735126202041ec8ca1128d00a601486ed000e027c02388fa813f00a4376838f1262132c0818063016a0d6c02289430cb2256a014c02912b61bfc376895b000e027c10780b70081027e4958923008a250c47d809f0d1e1c944db8b22813f03f40ab402992b624ac491831f0dfe1bb40228943013e059c47d8b4b024a24c45fc811d00521fd204fc47908ea248c022894312b61bb449580070d1e093c54280f311ba1ffc59188fb041e0104317804b014e02ca043c203026e15b411285e1076a0d22033c137010e1daa02ac0e701d6080c09b8103099603ec02a875901760c7418d8565022e019c024809e8177080c09b83430276089423d40b7808a040c08b862f00961edc053c1e7021501ae09a84cb0206018c05a8499066e076c6b3824f063604ea02cc6ad03090106104862f0096079c020800f013a195a003c007017604dc022894302060e9c09a893d01aa001462088fb0272031a003c9230252001c022894301ba1554495831f019e02ec08080d5028e040c08b80a700b200ec05b800e800f04a44988923008a02ec495894302c2039c49e83c315de264431282df047208ec07f80070cf21f84456896300d62074411899f108a038414a8274825301144a181290aaa248c05d892b031e251c259847c8253278405d40cf81761bb41d380ce8203132c07f8101047210944e7834a80b3131402c40cf82ee24ac491831f008a250c08184cb032e24c41ec870b019e251c2248532819f1c2c1ec84b31b2223a447188e710261f3c427812908a6332c1528447106a033a0cbc6ed072a02ea0c7c103022e00ec01c818f001d05de0b080bb808a250c05d893d000a23ec0bb895b017624f402289431256248c0cb80451286248c4ad80bb127a24ac2a9842f01be037449380451286256c2a982b9126210240b688d10246267c10e80e0832f0b0440f8553085e0444646816f1cb608ec68d8798817701144a1895b0aa6040c26580bb071e018c09a835b016a24c40bb8679084a1c1447d872b01a2235c42b8e068177256c05d8923008a250c2a9892b032e107c0ff419781f601144a18553088a05bc1608d2b11ba08e440188fb0ffe1b744c780c10652012c13587c102b1064e21280b48177256c37f8923099601144a185531256040c48e8b6d11a202ec038407580ba01d207dc30d01f5063e19f805882ef031c08d813984f604fc007413580c603fa083c507016e04d207dc27f020d0116008804512b6016c09c80fb01aa130455281c900b1030e061847a808b24ac02280fb02f208e418f8103027a130c153817712621bf4717418580ee0ce41a64001830a00020c6cd130001062e324800082bb0e7c000403982ba0002019c0390065023e01c808e83130b4c0004187834a00020c1c9a7000103a6074800082fb0af4000417b837a00020bcce8b000105a6320800082cf06240004163842a00020b0c25b000103f607e800082af097c000415184b200020a5c1a90001051672980008287065c00041419bea))) (q (q (ReplayFast.packedGroup 6 0x248c495831f001e0c2402e89e10019005e005892312560c7c007830900ba003427689e30016248c495831f001e0c2402e83c312c6207440f8825133e20344bb888d01c20d7c0248057006200d43bc8769017e1eac06d803d003a044c0d585cd070a04c4250870f0371003e005800d124624ac1b5801705dd003600580091256248c4ad801900d60184019893105720c24347805f02a6207c40188b9047239c44b1841507820f340238045001e1b6c03c801f163a00b4026810f00420034034827700ee0ce40ba40199256002c4ad8019124601ac01340198016248c18f805f0032207c46e8e5b191a39c43ff80670ee9009e4ad8027057224c2013c00b005e248c30b835902da0f0c4688027133e21b4014803102450036050800c8033111400c4071856e0032019c03300310006000822680df1ebc0064015802a163a030c061001901b6000818080d706cc00c4067829a006202fc2c100310176656801880b71f94006405980de003202bc2df00310156131800c80a7046c006405196360062026c62f00190016142800480970bcc002400f801e075400240498c4a0062023c00f0115011600781ee808737e400640419dc2003201ecbb7003100ee063800c806f155400c403584e20012018c26f000900be2a98018805b012c006402b800208ba014c0cd0031009e06f8018804b136c00c402389b20062010c15b0019007e3198004803b003c090401b81ba006600a8942802f001418f81e5078639043c4881f04de25dc1a2898f003e03240914015800a04340064013802a003e02f800a801b0004010400b800224f2004c0010dd9001e0028479038d000600383a7001203d400280090016083c317800f000e0004073400b800e0e9c00480f5000a248c00b80131286001c17a892b063e0024027804b01ce00644a38057047234dc6b382970aca0c4c18d8285031a07e4006800b00fe042c2e582bf06790066002804b009e001c17a813700da2ce4052813305f60d0200bc005124624ac0098943000e005c4a3814f01cd005e00280090096013c359892b0026250c003813709da145c0b98059047204f410086dd03f2049c06e83130082057c01280a505e602bc05882dc802700140868009800e0e9c00880051246001c004839512620c8407380eb001e250c47d8237125600bc0a487f50ff625ec4a3899f101a27cc05587ef025e004c70b8bf30d661c2c1ec827104de1d0c00d838502d6168443e887b10fe1dbc41d879d04821a440d74013800e1a5c09b8513007e0e44367831a801f001c34b8067026e025c061828e801300241d380068013001c073800911f6250c2aa8013000e003c073800901d613b400889430aaa23ec49181df046e24ac0178af9063e0e843fe888916622c9408a8785136a00aa004c00701ce23ec49180090059004e0088082801f004400788fb124624ac4a18717002600142aa81df063e1acc58d8af9124e2cc41d087fd1112238c37184b5022a1e14603824b00622ec2009c0e7000d003e0038169001200144a388fb124602f401b8028801305a44c680e2800f256c002800f000e0024107801d02f600640ed838f002e250c22585610d1e24c44a3870509661cac46b88570c5e1edc5b380128033002400e801900450076004801d000a0434004401d81ea0014007820f0c5e001c000c04f0001005e0078337041e18bc003803f0bc21dc4023858e8027013c586400180961edc00080a68013001c0098017128623ec0688009128e12cc2b0838f03b624c43478da68013005c00e800f066e144c01f86cf06360e44377814b0011007600b81db0033001405e838f018a24c200bc013000e23ec4a1856112862cbc49140138032001400e844b001e001c00b8013001e15dc19b8519012e016c02780ed08ca01242e9831b067a11ec33480d8802f0014007801d0896001c37f80130a861c9c46e87ff0a3200f40768043079e05040608016802714640a180f90dea130c009401d801e146425f817d006a009c0718543003a05f201ac519097e062404b8337007e1b3c23d831b074500760608b6d11ba1ffc00bc011005d004e08b8104801f256c00780f5001e001c0098947002e05ec4a184b30ab60e3c498870502f6250c02780630236031c03780f1062619e40c681931445005e49180e902ce250c72b8857002d004e4ad800f0026001c00780e91286248c06e804f02ce05cc05e8239063e0d2c4bd801791ae0b5a009c51700960554037400f800a001c00988fd03be005c4a480350896013c031815d1ace0d5400c80c1128a14842aa8b6510ba215c3c3888b033624b44f3827d1ad21fcc00780990039004e01a8017000e013c031838f003223ec4a18947017a24c400984b3064e1c1442989c715ee17a433c807e8033018c01e80190dee1b1201ac007002e23ec491802d817a06ec4a34017802e256a015c4b5032a136c0288053006a20b40484017802e00b4197804f00c600aa018c2e908b100b6018801709da001c1c788fb1256250c498870501a2077c2ad8783145e234c1e8886f11a2237444488e3101a1f340ed8399032a311423f8051005a20a404840318062005a013c0a3004d00c628784bf014605f4013c0ef03160066031812a802f004400280070ab6005c49188f511f624ac4a181df191200bc18f802715f22c9437184b7096a) (ReplayFast.packedGroup 3 0x3e00480070016000c1598331061200340f2839b028a256c06082d711ba209c3e6841111920f040b2838d009600ea006c00300de060c37b811713d1001e00980038022002400681370006080c007800700da01841b4873501aa013401c4007924624ac006800313c201443fe89b5003604dc02780070a8605fc399806501ae01fc212813d00460cfc25886fa800f002410181370e6a001c06a400f801200340018203026e058c39a817f00ca013c07240038016248c495831f001e0c2402e8017128e006449883c312c6207440f8825133e20344bb888d01c20d7c0248057006200d400180bf0ef200f404440198016)) (q (ReplayFast.packedGroup 2 0x3c4176802b01aa089402a400b8006001c004800500c6014c198804303160514020827700b60e6c006804f00b201340a580f10056093c03884ad08f200fc00a85de800b0044005800700060c24006803703ca24ac00789310786104440f8063009e00ec02c898705da00140c68333016a060c21280c10049) (ReplayFast.packedGroup 0 0x11000e003400580010006001c00480050406014c027803b00b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h94 h100 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,Z796,Z1598,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z338 7),Z3755,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u84 Z952 84),(R u37 Z1907 37),Z2758⟩,⟨⟨Z485,(R (R Z3977 u60 60) u124 124),Z485,Z485⟩,Z1184,Z2214,(R u57 Z3110 57)⟩,⟨Z652,(R Z1468 u30 30),Z2371,Z3333⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z821 1),(R u94 Z1648 94),(R Z2588 u122 122)⟩,⟨⟨Z387,Z3784,Z387,Z387⟩,Z1028,(R u56 Z2025 56),Z2796⟩,⟨⟨(R Z515 u3 3),Z4028,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u57 Z1242 57),(R Z2272 u124 124),Z3158⟩,⟨Z705,(R u94 Z1536 94),(R Z2404 u39 39),Z3390⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3668,(R u100 Z182 100),(R u100 Z182 100)⟩,Z881,(R Z1763 u97 97),(R Z2620 u59 59)⟩,⟨⟨Z440,Z3833,Z440,Z440⟩,(R Z1097 u30 30),(R u121 Z2096 121),(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R Z567 u28 28),Z4134,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1288,Z2325,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z745 71),Z1553,Z2437,Z3446⟩⟩,⟨⟨⟨Z290,Z3718,Z290,Z290⟩,(R u84 Z905 84),(R u100 Z1860 100),(R u37 Z2710 37)⟩,⟨⟨Z461,Z3881,Z461,Z461⟩,(R u7 Z1141 7),Z2161,(R u57 Z2923 57)⟩,⟨(R Z597 u92 92),(R (R Z1365 u28 28) u59 59),Z2348,(R (R Z3311 u120 120) u124 124)⟩,⟨Z772,Z1572,Z2484,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,Z800,Z1614,Z2544⟩,⟨⟨(R u7 Z342 7),Z3759,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z999 84),(R u37 Z1913 37),(R u56 Z2765 56)⟩,⟨⟨Z489,Z4001,Z489,Z489⟩,(R u56 Z1197 56),(R Z2221 u123 123),(R u57 Z3117 57)⟩,⟨Z663,(R Z1472 u30 30),Z2375,Z3341⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,Z833,Z1732,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z398 1),Z3791,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1044 u5 5),(R u100 Z2048 100),(R Z2800 u120 120)⟩,⟨⟨Z525,Z4043,Z525,Z525⟩,(R u57 Z1250 57),(R u37 Z2285 37),(R (R Z3182 u30 30) u64 64)⟩,⟨(R u7 Z714 7),(R u94 Z1540 94),Z2409,Z3413⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3690,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R Z885 u20 20),(R u100 Z1799 100),(R Z2644 u123 123)⟩,⟨⟨Z446,Z3854,Z446,Z446⟩,(R Z1101 u30 30),(R u121 Z2109 121),(R u56 Z2863 56)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4145,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R Z1312 u28 28) u58 58),Z2333,Z3252⟩,⟨(R u71 Z751 71),Z1557,(R Z2457 u44 44),Z3455⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3724,(R u7 Z304 7),(R u7 Z304 7)⟩,Z915,(R u100 Z1867 100),(R u101 Z2729 101)⟩,⟨⟨Z470,Z3886,Z470,Z470⟩,(R u7 Z1148 7),(R Z2168 u122 122),(R u57 Z2927 57)⟩,⟨Z605,Z1379,Z2353,Z3319⟩,⟨Z776,Z1580,Z2488,Z3525⟩⟩⟩,⟨⟨⟨⟨Z35,Z3593,Z35,Z35⟩,Z804,(R (R Z1630 u30 30) u64 64),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z363 71),Z3764,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1932 101),(R u56 Z2769 56)⟩,⟨⟨Z496,Z4010,Z496,Z496⟩,(R u84 Z1209 84),Z2253,(R u121 Z3132 121)⟩,⟨(R Z675 u30 30),(R u94 Z1528 94),Z2382,Z3372⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z849 65),(R u100 Z1750 100),Z2600⟩,⟨⟨(R u65 Z421 65),Z3805,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1060,Z2064,(R u56 Z2808 56)⟩,⟨⟨Z535,(R (R Z4062 u60 60) u124 124),Z535,Z535⟩,(R u121 Z1268 121),(R u37 Z2296 37),(R u94 Z3200 94)⟩,⟨(R u7 Z722 7),(R u94 Z1544 94),Z2415,Z3432⟩⟩,⟨⟨⟨Z264,Z3706,Z264,Z264⟩,(R u84 Z894 84),(R u100 Z1847 100),(R u56 Z2648 56)⟩,⟨⟨Z453,Z3873,Z453,Z453⟩,(R u94 Z1120 94),Z2126,(R u56 Z2875 56)⟩,⟨⟨Z576,Z4153,Z576,Z576⟩,Z1322,Z2340,(R Z3259 u123 123)⟩,⟨Z761,Z1562,(R (R Z2461 u44 44) u64 64),Z3469⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3742,(R u71 Z320 71),(R u71 Z320 71)⟩,Z935,(R u37 Z1885 37),(R u101 Z2740 101)⟩,⟨⟨Z477,Z3944,Z477,Z477⟩,(R u71 Z1165 71),Z2183,(R u121 Z2940 121)⟩,⟨(R Z625 u5 5),(R (R Z1389 u92 92) u123 123),Z2361,Z3323⟩,⟨Z782,Z1586,(R u57 Z2499 57),Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3611,(R u1 Z39 1),(R u1 Z39 1)⟩,Z809,(R u94 Z1635 94),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z368 71),Z3778,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1937 101),Z2773⟩,⟨⟨Z503,Z4019,Z503,Z503⟩,(R u84 Z1225 84),(R u100 Z2260 100),(R u121 Z3142 121)⟩,⟨(R u94 Z688 94),(R u94 Z1532 94),Z2389,Z3384⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z3661,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,Z864,(R u100 Z1754 100),Z2613⟩,⟨⟨(R u65 Z428 65),Z3827,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1075 u69 69),(R u57 Z2076 57),Z2817⟩,⟨⟨(R Z544 u67 67),Z4073,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u121 Z1276 121),(R u101 Z2313 101),Z3231⟩,⟨(R u71 Z736 71),(R u94 Z1548 94),(R Z2430 u103 103),Z3439⟩⟩,⟨⟨⟨Z284,Z3712,Z284,Z284⟩,(R u84 Z901 84),(R u100 Z1851 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨⟨Z457,Z3877,Z457,Z457⟩,(R u7 Z1132 7),(R Z2142 u58 58),(R u56 Z2882 56)⟩,⟨⟨(R Z593 u92 92),Z4160,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1355,Z2344,Z3293⟩,⟨Z768,Z1566,Z2475,Z3498⟩⟩,⟨⟨⟨Z334,Z3750,Z334,Z334⟩,(R u84 Z945 84),(R u101 Z1901 101),Z2753⟩,⟨⟨Z481,Z3955,Z481,Z481⟩,(R u71 Z1172 71),(R (R Z2194 u44 44) u59 59),(R u121 Z2944 121)⟩,⟨(R Z646 u69 69),(R Z1393 u123 123),Z2367,Z3327⟩,⟨Z790,Z1592,(R u121 Z2516 121),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R u1 Z6 1),(R u1 Z6 1)⟩,Z797,Z1600,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z339 7),Z3756,(R u7 Z339 7),(R u7 Z339 7)⟩,Z958,(R u37 Z1909 37),Z2760⟩,⟨⟨Z486,Z3978,Z486,Z486⟩,(R u56 Z1186 56),(R Z2217 u123 123),(R u57 Z3111 57)⟩,⟨Z654,(R Z1469 u30 30),Z2372,Z3335⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z823 1),(R Z1657 u92 92),(R Z2589 u122 122)⟩,⟨⟨(R u1 Z389 1),Z3786,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1030,Z2026,Z2797⟩,⟨⟨(R Z519 u3 3),(R (R Z4031 u60 60) u124 124),(R Z519 u3 3),(R Z519 u3 3)⟩,(R u57 Z1244 57),Z2276,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u7 Z707 7),(R u94 Z1537 94),(R Z2406 u39 39),Z3395⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3670,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,Z882,Z1765,Z2632⟩,⟨⟨Z441,Z3835,Z441,Z441⟩,(R Z1098 u30 30),(R u121 Z2100 121),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R Z568 u44 44),(R (R Z4137 u60 60) u124 124),(R Z568 u44 44),(R Z568 u44 44)⟩,(R (R Z1309 u28 28) u30 30),Z2329,(R Z3237 u59 59)⟩,⟨(R u71 Z746 71),Z1554,Z2439,Z3449⟩⟩,⟨⟨⟨Z293,Z3719,Z293,Z293⟩,(R u84 Z906 84),(R u100 Z1861 100),(R u37 Z2716 37)⟩,⟨⟨Z462,Z3882,Z462,Z462⟩,(R u7 Z1143 7),(R Z2164 u122 122),(R u57 Z2924 57)⟩,⟨(R Z598 u92 92),(R (R Z1366 u28 28) u59 59),Z2349,(R (R Z3316 u120 120) u124 124)⟩,⟨Z773,Z1574,Z2485,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,Z801,(R (R Z1627 u28 28) u30 30),Z2548⟩,⟨⟨(R u7 Z343 7),Z3760,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1000 84),(R u37 Z1914 37),(R u56 Z2766 56)⟩,⟨⟨Z491,Z4002,Z491,Z491⟩,(R u56 Z1198 56),(R Z2222 u123 123),(R u57 Z3118 57)⟩,⟨Z667,(R u94 Z1475 94),Z2377,Z3351⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z840 65),(R (R Z1734 u33 33) u36 36),(R Z2593 u122 122)⟩,⟨⟨Z410,Z3792,Z410,Z410⟩,(R Z1046 u5 5),Z2052,(R Z2803 u120 120)⟩,⟨⟨Z526,(R (R Z4047 u60 60) u124 124),Z526,Z526⟩,(R u57 Z1251 57),(R u37 Z2290 37),(R (R Z3183 u30 30) u58 58)⟩,⟨(R u7 Z716 7),(R u94 Z1541 94),Z2411,Z3424⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3691,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R Z887 u20 20),(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2645 u123 123)⟩,⟨⟨Z447,Z3861,Z447,Z447⟩,(R Z1102 u30 30),(R Z2112 u97 97),(R u56 Z2865 56)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4147,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R (R Z1313 u30 30) u58 58),Z2335,Z3253⟩,⟨Z754,Z1558,(R (R Z2458 u44 44) u64 64),Z3456⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3733,(R u7 Z305 7),(R u7 Z305 7)⟩,Z917,(R u100 Z1868 100),(R u101 Z2732 101)⟩,⟨⟨Z472,Z3939,Z472,Z472⟩,(R u7 Z1149 7),(R Z2169 u122 122),(R u57 Z2928 57)⟩,⟨Z609,Z1381,Z2356,Z3320⟩,⟨Z777,Z1583,(R u57 Z2490 57),Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3596,(R u1 Z36 1),(R u1 Z36 1)⟩,Z805,(R (R Z1631 u28 28) u64 64),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z365 71),Z3773,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1933 101),Z2770⟩,⟨⟨Z497,Z4011,Z497,Z497⟩,(R u84 Z1213 84),(R u100 Z2254 100),(R u121 Z3136 121)⟩,⟨(R Z677 u30 30),(R u94 Z1529 94),Z2383,Z3373⟩⟩,⟨⟨⟨Z87,Z3645,Z87,Z87⟩,(R u65 Z851 65),(R u100 Z1751 100),Z2601⟩,⟨⟨(R u65 Z422 65),Z3806,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1070 u69 69),(R u57 Z2067 57),(R u56 Z2811 56)⟩,⟨⟨Z538,Z4063,Z538,Z538⟩,(R u121 Z1270 121),Z2299,(R u94 Z3204 94)⟩,⟨(R u7 Z723 7),(R u94 Z1545 94),Z2418,Z3433⟩⟩,⟨⟨⟨Z267,Z3707,Z267,Z267⟩,Z895,(R u100 Z1848 100),(R (R (R Z2671 u20 20) u36 36) u60 60)⟩,⟨⟨Z454,Z3874,Z454,Z454⟩,(R u94 Z1122 94),(R (R Z2138 u44 44) u58 58),(R u56 Z2878 56)⟩,⟨⟨Z577,(R (R Z4155 u60 60) u124 124),Z577,Z577⟩,(R u94 Z1331 94),Z2341,(R Z3260 u123 123)⟩,⟨Z762,Z1563,Z2463,Z3477⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3743,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z938 u3 3) u20 20),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2742 101)⟩,⟨⟨Z478,Z3945,Z478,Z478⟩,(R u71 Z1167 71),Z2188,(R u121 Z2941 121)⟩,⟨Z626,(R (R Z1390 u92 92) u123 123),Z2362,Z3324⟩,⟨Z785,Z1588,(R u57 Z2503 57),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3613,(R u1 Z41 1),(R u1 Z41 1)⟩,Z811,(R u94 Z1636 94),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z369 71),Z3780,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1938 101),Z2784⟩,⟨⟨Z509,Z4025,Z509,Z509⟩,(R Z1232 u120 120),Z2262,(R u121 Z3143 121)⟩,⟨(R u94 Z694 94),(R u94 Z1533 94),Z2392,Z3385⟩⟩,⟨⟨⟨Z178,Z3663,Z178,Z178⟩,Z869,Z1755,(R Z2615 u59 59)⟩,⟨⟨(R u65 Z430 65),Z3828,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1076,(R u57 Z2080 57),Z2843⟩,⟨⟨(R Z545 u67 67),Z4074,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u121 Z1277 121),(R u101 Z2316 101),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u71 Z739 71),(R u94 Z1550 94),(R Z2432 u103 103),Z3441⟩⟩,⟨⟨⟨Z285,Z3713,Z285,Z285⟩,(R u84 Z902 84),(R u100 Z1852 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨Z458,Z3878,Z458,Z458⟩,(R u7 Z1135 7),(R (R Z2143 u44 44) u58 58),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z594,(R (R Z4165 u60 60) u124 124),Z594,Z594⟩,Z1358,Z2345,Z3294⟩,⟨Z769,Z1568,Z2477,Z3500⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3752,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z947 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u56 Z2754 56)⟩,⟨⟨Z482,(R (R Z3957 u60 60) u124 124),Z482,Z482⟩,(R u71 Z1174 71),(R (R Z2195 u44 44) u59 59),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R Z647 u69 69),Z1447,Z2368,Z3328⟩,⟨Z791,Z1594,(R u121 Z2519 121),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R u1 Z15 1),(R u1 Z15 1)⟩,Z798,Z1603,(R Z2537 u97 97)⟩,⟨⟨(R u7 Z340 7),Z3757,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z969 u67 67),(R u37 Z1910 37),Z2762⟩,⟨⟨Z487,Z3999,Z487,Z487⟩,(R u56 Z1191 56),(R Z2219 u123 123),(R u57 Z3112 57)⟩,⟨Z656,(R Z1470 u30 30),Z2373,Z3337⟩⟩,⟨⟨⟨Z61,Z3618,Z61,Z61⟩,(R u1 Z827 1),Z1712,Z2590⟩,⟨⟨(R u1 Z392 1),Z3787,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1032,(R u56 Z2031 56),Z2798⟩,⟨⟨Z522,Z4034,Z522,Z522⟩,(R u57 Z1245 57),(R u37 Z2278 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u7 Z710 7),(R u94 Z1538 94),(R Z2407 u39 39),Z3401⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3677,(R u84 Z184 84),(R u84 Z184 84)⟩,Z883,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R Z2641 u123 123)⟩,⟨⟨Z443,Z3837,Z443,Z443⟩,Z1099,(R u121 Z2102 121),(R (R Z2857 u103 103) u120 120)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4138,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2330,Z3246⟩,⟨(R u71 Z748 71),Z1555,Z2444,Z3452⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3721,(R Z296 u69 69),(R Z296 u69 69)⟩,Z909,(R u100 Z1865 100),(R u37 Z2719 37)⟩,⟨⟨Z467,Z3883,Z467,Z467⟩,(R u7 Z1145 7),(R Z2166 u122 122),(R u57 Z2925 57)⟩,⟨Z599,(R Z1367 u59 59),Z2350,Z3317⟩,⟨Z774,Z1577,Z2486,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,Z802,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2557⟩,⟨⟨(R u7 Z344 7),Z3762,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1002 84),(R u37 Z1915 37),(R u56 Z2767 56)⟩,⟨⟨Z492,Z4008,Z492,Z492⟩,(R u56 Z1202 56),Z2250,(R u57 Z3123 57)⟩,⟨(R Z673 u30 30),Z1499,Z2379,Z3352⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z845 65),(R (R Z1735 u33 33) u36 36),Z2594⟩,⟨⟨(R u65 Z415 65),Z3799,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1049 u5 5),(R u100 Z2055 100),Z2806⟩,⟨⟨Z529,Z4048,Z529,Z529⟩,(R u57 Z1253 57),(R u37 Z2291 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u7 Z719 7),(R u94 Z1542 94),Z2412,Z3425⟩⟩,⟨⟨⟨Z247,Z3696,Z247,Z247⟩,(R u84 Z891 84),(R u100 Z1845 100),(R Z2646 u123 123)⟩,⟨⟨Z450,Z3866,Z450,Z450⟩,(R u94 Z1111 94),Z2117,(R u56 Z2866 56)⟩,⟨⟨Z573,(R (R Z4150 u60 60) u124 124),Z573,Z573⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2336,Z3257⟩,⟨Z758,Z1559,(R Z2459 u64 64),Z3458⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3737,(R u7 Z314 7),(R u7 Z314 7)⟩,Z928,(R u100 Z1869 100),(R u101 Z2736 101)⟩,⟨⟨Z473,Z3941,Z473,Z473⟩,(R u71 Z1161 71),Z2170,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z615,Z1384,Z2358,Z3321⟩,⟨Z778,Z1584,(R u57 Z2493 57),Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3609,(R u1 Z37 1),(R u1 Z37 1)⟩,Z806,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2564⟩,⟨⟨(R u71 Z366 71),Z3775,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1019 84),(R u101 Z1934 101),Z2771⟩,⟨⟨Z499,(R (R Z4014 u60 60) u124 124),Z499,Z499⟩,(R u84 Z1219 84),Z2256,(R u121 Z3137 121)⟩,⟨(R Z678 u30 30),(R u94 Z1530 94),Z2385,Z3375⟩⟩,⟨⟨⟨Z141,Z3649,Z141,Z141⟩,(R u65 Z853 65),(R u100 Z1752 100),Z2606⟩,⟨⟨(R u65 Z424 65),Z3823,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1072 u69 69),(R u57 Z2070 57),(R u56 Z2813 56)⟩,⟨⟨(R Z540 u67 67),Z4070,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u121 Z1271 121),(R u101 Z2304 101),(R Z3205 u122 122)⟩,⟨(R u7 Z725 7),(R u94 Z1546 94),Z2420,Z3434⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3708,(R Z269 u5 5),(R Z269 u5 5)⟩,Z897,(R u100 Z1849 100),(R u100 Z2676 100)⟩,⟨⟨Z455,Z3875,Z455,Z455⟩,Z1125,(R (R Z2140 u44 44) u58 58),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z579,Z4156,Z579,Z579⟩,(R (R Z1338 u92 92) u122 122),Z2342,(R Z3262 u123 123)⟩,⟨Z764,Z1564,Z2465,Z3488⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3746,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z940 u3 3) u20 20),(R u101 Z1891 101),(R u101 Z2745 101)⟩,⟨⟨Z479,Z3951,Z479,Z479⟩,(R u71 Z1169 71),(R (R Z2191 u44 44) u59 59),(R u121 Z2942 121)⟩,⟨Z628,(R (R Z1391 u92 92) u123 123),Z2365,Z3325⟩,⟨Z787,Z1589,(R u57 Z2506 57),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3614,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z814 1),Z1641,Z2574⟩,⟨⟨(R u71 Z370 71),Z3782,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1023,(R u101 Z1939 101),Z2786⟩,⟨⟨Z512,Z4026,Z512,Z512⟩,Z1235,(R u100 Z2264 100),(R u121 Z3144 121)⟩,⟨(R u94 Z697 94),(R u94 Z1534 94),Z2394,Z3386⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3665,(R u84 Z179 84),(R u84 Z179 84)⟩,Z871,Z1757,(R Z2616 u59 59)⟩,⟨⟨(R u65 Z431 65),Z3829,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1077,(R Z2086 u33 33),Z2847⟩,⟨⟨Z546,(R (R Z4076 u60 60) u124 124),Z546,Z546⟩,(R u121 Z1279 121),(R u101 Z2317 101),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u71 Z740 71),(R u94 Z1551 94),(R Z2434 u103 103),Z3443⟩⟩,⟨⟨⟨Z287,Z3715,Z287,Z287⟩,(R u84 Z903 84),(R u100 Z1856 100),Z2700⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,(R u7 Z1137 7),Z2145,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z595 u92 92),(R (R Z4166 u60 60) u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1363 u28 28) u59 59),Z2346,Z3300⟩,⟨Z770,Z1569,Z2482,Z3501⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3753,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u84 Z948 84),Z1905,(R u56 Z2755 56)⟩,⟨⟨Z483,Z3958,Z483,Z483⟩,(R u71 Z1175 71),(R Z2196 u59 59),Z3105⟩,⟨(R Z649 u69 69),Z1461,Z2369,Z3331⟩,⟨Z794,Z1595,(R u121 Z2523 121),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3577,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z799,Z1606,Z2541⟩,⟨⟨(R u7 Z341 7),Z3758,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z997 84),(R u37 Z1912 37),(R u56 Z2764 56)⟩,⟨⟨Z488,Z4000,Z488,Z488⟩,Z1196,(R Z2220 u123 123),(R u57 Z3116 57)⟩,⟨Z659,(R Z1471 u30 30),Z2374,Z3339⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z830 1),Z1729,(R Z2591 u122 122)⟩,⟨⟨(R u1 Z396 1),Z3789,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1041,(R (R Z2033 u36 36) u39 39),Z2799⟩,⟨⟨Z523,Z4042,Z523,Z523⟩,(R u57 Z1248 57),(R u37 Z2281 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R u7 Z713 7),(R u94 Z1539 94),(R Z2408 u39 39),Z3412⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3689,(R u100 Z185 100),(R u100 Z185 100)⟩,Z884,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R Z2642 u123 123)⟩,⟨⟨Z444,Z3841,Z444,Z444⟩,(R Z1100 u30 30),(R u121 Z2106 121),(R u56 Z2862 56)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4144 u60 60) u124 124),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2332,Z3247⟩,⟨(R u71 Z749 71),Z1556,(R (R Z2456 u44 44) u64 64),Z3454⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3722,(R Z298 u69 69),(R Z298 u69 69)⟩,Z910,(R u100 Z1866 100),Z2722⟩,⟨⟨Z469,Z3885,Z469,Z469⟩,(R u7 Z1146 7),(R Z2167 u122 122),(R u57 Z2926 57)⟩,⟨Z602,Z1378,Z2351,Z3318⟩,⟨Z775,Z1579,Z2487,Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3591,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z803,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2560⟩,⟨⟨Z360,Z3763,Z360,Z360⟩,(R u84 Z1003 84),Z1931,(R u56 Z2768 56)⟩,⟨⟨Z493,Z4009,Z493,Z493⟩,(R Z1203 u20 20),(R u100 Z2251 100),(R u57 Z3124 57)⟩,⟨Z674,(R u94 Z1527 94),Z2380,Z3353⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z847 65),(R u100 Z1749 100),Z2598⟩,⟨⟨(R u65 Z418 65),Z3801,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1051,(R (R Z2061 u103 103) u120 120),(R u56 Z2807 56)⟩,⟨⟨Z531,Z4058,Z531,Z531⟩,(R u121 Z1265 121),(R u37 Z2294 37),(R u94 Z3199 94)⟩,⟨(R u7 Z720 7),(R u94 Z1543 94),Z2414,Z3427⟩⟩,⟨⟨⟨Z261,Z3701,Z261,Z261⟩,(R u84 Z892 84),(R u100 Z1846 100),Z2647⟩,⟨⟨Z452,Z3868,Z452,Z452⟩,(R u94 Z1117 94),Z2124,(R u56 Z2869 56)⟩,⟨⟨Z574,Z4151,Z574,Z574⟩,(R u94 Z1320 94),Z2339,(R Z3258 u123 123)⟩,⟨Z759,Z1560,(R (R Z2460 u44 44) u64 64),Z3467⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3739,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z932,(R u100 Z1870 100),(R u101 Z2738 101)⟩,⟨⟨Z476,Z3942,Z476,Z476⟩,(R u71 Z1163 71),Z2181,(R u121 Z2939 121)⟩,⟨(R Z621 u5 5),(R Z1388 u92 92),Z2359,Z3322⟩,⟨Z780,Z1585,(R u57 Z2497 57),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3610,(R u1 Z38 1),(R u1 Z38 1)⟩,Z808,(R u94 Z1634 94),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z367 71),Z3776,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1936 101),Z2772⟩,⟨⟨Z500,Z4015,Z500,Z500⟩,(R u84 Z1220 84),(R u100 Z2258 100),(R u121 Z3138 121)⟩,⟨(R u94 Z681 94),(R u94 Z1531 94),Z2388,Z3382⟩⟩,⟨⟨⟨Z152,Z3651,Z152,Z152⟩,Z859,(R u100 Z1753 100),Z2607⟩,⟨⟨(R u65 Z427 65),Z3826,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1073 u69 69),(R u57 Z2074 57),(R u56 Z2815 56)⟩,⟨⟨(R Z541 u67 67),Z4072,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u121 Z1274 121),(R u101 Z2311 101),Z3211⟩,⟨Z728,(R u94 Z1547 94),Z2427,Z3437⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3710,(R Z270 u5 5),(R Z270 u5 5)⟩,Z899,(R u100 Z1850 100),(R u84 Z2677 84)⟩,⟨⟨Z456,Z3876,Z456,Z456⟩,Z1129,(R (R Z2141 u44 44) u58 58),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z583,(R (R Z4159 u60 60) u124 124),Z583,Z583⟩,Z1341,Z2343,(R Z3263 u123 123)⟩,⟨Z765,Z1565,Z2470,Z3495⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3749,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u84 Z944 84),(R u101 Z1892 101),Z2748⟩,⟨⟨Z480,Z3954,Z480,Z480⟩,(R u71 Z1171 71),(R (R Z2193 u44 44) u59 59),(R u121 Z2943 121)⟩,⟨Z635,(R (R Z1392 u92 92) u123 123),Z2366,Z3326⟩,⟨Z788,Z1590,(R Z2511 u33 33),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3615,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z817 1),(R u94 Z1646 94),Z2577⟩,⟨⟨Z386,Z3783,Z386,Z386⟩,Z1025,Z2011,Z2788⟩,⟨⟨(R Z514 u3 3),Z4027,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u57 Z1239 57),(R u100 Z2267 100),(R u121 Z3149 121)⟩,⟨Z700,(R u94 Z1535 94),Z2401,Z3388⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3666,(R u84 Z181 84),(R u84 Z181 84)⟩,Z873,Z1758,(R Z2618 u59 59)⟩,⟨⟨Z436,Z3830,Z436,Z436⟩,Z1080,(R u121 Z2093 121),Z2850⟩,⟨⟨Z547,Z4133,Z547,Z547⟩,(R u121 Z1280 121),(R u101 Z2320 101),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u71 Z742 71),(R u94 Z1552 94),Z2435,Z3445⟩⟩,⟨⟨⟨Z289,Z3716,Z289,Z289⟩,(R u84 Z904 84),(R u100 Z1858 100),(R u37 Z2703 37)⟩,⟨⟨Z460,Z3880,Z460,Z460⟩,(R u7 Z1139 7),Z2154,(R (R u56 Z2885 56) u64 64)⟩,⟨(R Z596 u92 92),(R (R Z1364 u28 28) u59 59),Z2347,Z3306⟩,⟨Z771,Z1571,Z2483,Z3503⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3754,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z950 84),(R u37 Z1906 37),(R u56 Z2757 56)⟩,⟨⟨Z484,Z3963,Z484,Z484⟩,Z1182,Z2203,(R u57 Z3106 57)⟩,⟨(R Z651 u69 69),Z1467,Z2370,Z3332⟩,⟨Z795,Z1597,(R u121 Z2525 121),Z3570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
