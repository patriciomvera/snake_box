import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2487461 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 11216124826914795126800) (lf 125909316706469) (lf 3408249)) (node (lf 46731190542357) (lf 8523341883) (lf 69826572574767) (lf 123157382692916)) (node (lf 8117288054694580748428) (lf 14430150867) (lf 208915598884972) (lf 8117288054694580748428)) (node (lf 125906229436549) (lf 139103053766813) (lf 3522861) (lf 125906229436549))) (node (node (lf 145136608681988) (lf 12617949332) (lf 1071984270166769830) (lf 3383707)) (node (lf 117110136348821) (lf 516145) (lf 13577312605488510992432) (lf 138550679928886)) (node (lf 1318945) (lf 972894631594852500) (lf 141304358756543) (lf 1318945)) (node (lf 96768164659336) (lf 53332690001951) (lf 3227975) (lf 96768164659336))) (node (node (lf 112711552966797) (lf 450585) (lf 16712081641) (lf 126454038577176)) (node (lf 1677910037) (lf 125358554259588) (lf 2056419) (lf 131955623329876)) (node (lf 725166411895472272) (lf 136903762043093) (lf 141303956250849) (lf 725166411895472272)) (node (lf 26941055082509) (lf 1585320401457250336) (lf 3424599) (lf 26941055082509))) (node (node (lf 14026940553) (lf 103916399665325) (lf 68726792429645) (lf 138548935098396)) (node (lf 32437539397651) (lf 14832738501) (lf 8523833451) (lf 136354877866086)) (node (lf 55528357404677) (lf 14967070875) (lf 3178765) (lf 55528357404677)) (node (lf 11879702695) (lf 7181475939) (lf 3506533) (lf 11879702695)))) (node (node (node (lf 10872832132) (lf 11879686289) (lf 1044961022799544484) (lf 3506553)) (node (lf 117108257235091) (lf 8523341871) (lf 140203907735787) (lf 136351522422836)) (node (lf 4228112407) (lf 14430134419) (lf 139104127525053) (lf 4228112407)) (node (lf 15503515811) (lf 139103322218701) (lf 3522869) (lf 15503515811))) (node (node (lf 10268844169) (lf 1499191) (lf 66527500755045) (lf 3506559)) (node (lf 1237015) (lf 1613893) (lf 141303419363505) (lf 1753174)) (node (lf 53328528777241) (lf 1540282755446358086) (lf 1153061709118423230) (lf 53328528777241)) (node (lf 127555161325704) (lf 12913153249393756520478) (lf 3244363) (lf 127555161325704))) (node (node (lf 1302673) (lf 991285) (lf 15906726115) (lf 139648178307096)) (node (lf 88520954929301) (lf 1884359) (lf 2039929) (lf 125358687682646)) (node (lf 3422904355) (lf 136903762043033) (lf 3227907) (lf 3422904355)) (node (lf 103915728511117) (lf 141302345490653) (lf 3318163) (lf 103915728511117))) (node (node (lf 1204243) (lf 139100906021037) (lf 139104127639781) (lf 1409068)) (node (lf 102815008792731) (lf 8707854109071898083468) (lf 17114833147) (lf 102815008792731)) (node (lf 12148056227) (lf 53332555816989) (lf 3211535) (lf 12148056227)) (node (lf 12819226795) (lf 15772459235) (lf 3424615) (lf 12819226795)))) (node (node (node (lf 4630814725) (lf 1080961229026328720) (lf 13208364209916567371846) (lf 3375485)) (node (lf 86321931657349) (lf 140200551866551) (lf 140203773485231) (lf 1490998)) (node (lf 12819112095) (lf 1531274456545771588) (lf 1153060608667254972) (lf 12819112095)) (node (lf 1035927981531652258) (lf 139103053652125) (lf 3408193) (lf 1035927981531652258))) (node (node (lf 24740957888517) (lf 104465886920854) (lf 136904835916005) (lf 98966247473176)) (node (lf 100615985504407) (lf 1459221259950268420) (lf 9445818464106941382832) (lf 1966192)) (node (lf 6509830161) (lf 119311441748119) (lf 141304359002353) (lf 6509830161)) (node (lf 58827831877675) (lf 140202833862815) (lf 3342673) (lf 58827831877675))) (node (node (lf 1187857) (lf 11585104751532957909018) (lf 16040943787) (lf 1277980)) (node (lf 119307280507017) (lf 1925339) (lf 17181909208) (lf 125359358771296)) (node (lf 15235063971) (lf 136904298930329) (lf 3350935) (lf 15235063971)) (node (lf 8707709976289488486564) (lf 141302345474209) (lf 3440993) (lf 8707709976289488486564))) (node (node (lf 14161191059) (lf 139100905971869) (lf 139104396091565) (lf 125355869110316)) (node (lf 981886983952629915) (lf 1513271052884082704) (lf 17114816747) (lf 981886983952629915)) (node (lf 12148121765) (lf 53332555702301) (lf 3408153) (lf 12148121765)) (node (lf 16040583343) (lf 15772442787) (lf 3441009) (lf 16040583343)))) (node (node (node (lf 13221601413) (lf 3557072917) (lf 131407143526599) (lf 3473789)) (node (lf 117108257235077) (lf 140200551833759) (lf 1144045712696983726) (lf 125356540198966)) (node (lf 14966579355) (lf 117112149942421) (lf 1720444884832075838) (lf 14966579355)) (node (lf 15637815463) (lf 1826911) (lf 3522881) (lf 15637815463))) (node (node (lf 86321394720901) (lf 104465886920854) (lf 16712016103) (lf 116558433779736)) (node (lf 819742003801809042) (lf 125908377182341) (lf 1007667) (lf 117661971955796)) (node (lf 88521223381137) (lf 972895731106496662) (lf 141304358904033) (lf 88521223381137)) (node (lf 1053937981860438178) (lf 1144036915530088606) (lf 3490133) (lf 1053937981860438178))) (node (node (lf 5436219409) (lf 1126004373065261226) (lf 68727060930667) (lf 125354795368476)) (node (lf 972861642219094152) (lf 7315529805) (lf 8523849851) (lf 138553498501216)) (node (lf 1351717) (lf 14967087323) (lf 3514795) (lf 1351717)) (node (lf 3288719403) (lf 9445746397715736690848) (lf 3375461) (lf 3288719403))) (node (node (lf 945840594210685075) (lf 1135011022429847708) (lf 62129856929895) (lf 100067638165556)) (node (lf 10478164982626875768844) (lf 1728595) (lf 16846119099) (lf 10478164982626875768844)) (node (lf 15369412773) (lf 123709890978005) (lf 3457315) (lf 15369412773)) (node (lf 3288702993) (lf 13134568226422340206660) (lf 3391859) (lf 3288702993))))) (node (node (node (node (lf 1204357) (lf 11879702701) (lf 128108474179749) (lf 3424633)) (node (lf 46732801187861) (lf 4228309039) (lf 69826438324327) (lf 125356405981236)) (node (lf 8117414157133615939724) (lf 14698586323) (lf 208915598884956) (lf 8117414157133615939724)) (node (lf 1368103) (lf 123709890928845) (lf 3309873) (lf 1368103))) (node (node (lf 84122371432581) (lf 12148048020) (lf 1071983720075411622) (lf 3408255)) (node (lf 117110136283269) (lf 516129) (lf 13577312604388730732592) (lf 1523770)) (node (lf 18144022470681) (lf 990909030104334484) (lf 140203773386943) (lf 18144022470681)) (node (lf 127555161342116) (lf 69825498701855) (lf 3342663) (lf 127555161342116))) (node (node (lf 774704907479523460) (lf 991287) (lf 1117024664621465828) (lf 131951596797976)) (node (lf 2214797335) (lf 21878194247) (lf 2056403) (lf 136353669906516)) (node (lf 1008894837821505680) (lf 119311441764505) (lf 1157564759124410592) (lf 1008894837821505680)) (node (lf 59926672416781) (lf 1585320401323032608) (lf 3490135) (lf 59926672416781))) (node (node (lf 11879587985) (lf 103916399665309) (lf 68726792429613) (lf 139648446742556)) (node (lf 50029725442067) (lf 15906480325) (lf 8523833403) (lf 136355548954736)) (node (lf 55528894275589) (lf 14698569883) (lf 3195149) (lf 55528894275589)) (node (lf 12819243183) (lf 6778806307) (lf 3539301) (lf 12819243183)))) (node (node (node (lf 1089541) (lf 16174686381) (lf 1062975421309026468) (lf 3539321)) (node (lf 99516339626131) (lf 8523341855) (lf 140203907735783) (lf 138550545711156)) (node (lf 6375596055) (lf 14698569875) (lf 1153060609606910172) (lf 6375596055)) (node (lf 12282355879) (lf 139103053717709) (lf 3359035) (lf 12282355879))) (node (node (lf 83572548509828) (lf 4228309043) (lf 66528037642343) (lf 3539327)) (node (lf 87421443301523) (lf 55531042086981) (lf 9445818464107210014928) (lf 1835104)) (node (lf 2214830097) (lf 1540282755446358038) (lf 1153061708313116862) (lf 2214830097)) (node (lf 1400875) (lf 12913288357382577635358) (lf 3342667) (lf 1400875))) (node (node (lf 1433745) (lf 8120606745) (lf 15906726059) (lf 94568469331996)) (node (lf 84122774184073) (lf 181426532859980) (lf 25233924200) (lf 126458199326806)) (node (lf 87650737709102135901454371) (lf 136904298930389) (lf 3252619) (lf 87650737709102135901454371)) (node (lf 130304812916909) (lf 123710025212065) (lf 3342687) (lf 130304812916909))) (node (node (lf 3422773267) (lf 139100906021021) (lf 139104127639725) (lf 116559775957036)) (node (lf 102814874558611) (lf 1712209) (lf 16980599019) (lf 102814874558611)) (node (lf 15369281699) (lf 53332555767885) (lf 3244303) (lf 15369281699)) (node (lf 16040452267) (lf 15369789603) (lf 3506535) (lf 16040452267)))) (node (node (node (lf 10000343173) (lf 3959857203) (lf 13208364209916567371814) (lf 3391869)) (node (lf 99516339658901) (lf 140200551866543) (lf 140203773452463) (lf 116560447045686)) (node (lf 14966595743) (lf 1531274456545771540) (lf 2089087) (lf 14966595743)) (node (lf 11879637157) (lf 9298167940976811344076) (lf 3440961) (lf 11879637157))) (node (node (lf 42334217805837) (lf 12752183462) (lf 15638257893) (lf 100065759117336)) (node (lf 118209782161559) (lf 125908377247941) (lf 9445818463007429755056) (lf 2031736)) (node (lf 88521357631641) (lf 122610110881943) (lf 141304359002337) (lf 88521357631641)) (node (lf 102816082665643) (lf 140202699612375) (lf 3375445) (lf 102816082665643))) (node (node (lf 3288473613) (lf 105016045559979) (lf 15772442795) (lf 116558702215196)) (node (lf 119307817394313) (lf 15705260236) (lf 16712007896) (lf 126458870415456)) (node (lf 11476983971) (lf 1117015867454570708) (lf 3416479) (lf 11476983971)) (node (lf 8707655931444491223180) (lf 9445746397716005191888) (lf 3490145) (lf 8707655931444491223180))) (node (node (lf 10403111059) (lf 139100905906333) (lf 139104127590605) (lf 131952938975276)) (node (lf 981886983952621714) (lf 132506252353741) (lf 17114816731) (lf 981886983952621714)) (node (lf 11611185285) (lf 68725987057693) (lf 3391773) (lf 11611185285)) (node (lf 1450033) (lf 1053968771944571042) (lf 3457393) (lf 1450033)))) (node (node (node (lf 11074183301) (lf 1387137825643986964) (lf 1071984270166999238) (lf 3506557)) (node (lf 117110136316053) (lf 860289795624386718) (lf 1974385) (lf 126456051843126)) (node (lf 12819095703) (lf 119311307415701) (lf 1720444884831944766) (lf 12819095703)) (node (lf 15637733513) (lf 53332690034775) (lf 3547567) (lf 15637733513))) (node (node (lf 95118293082253) (lf 450613) (lf 136905372803301) (lf 117657945423896)) (node (lf 963857191877664914) (lf 125358554316997) (lf 811091) (lf 123159530176596)) (node (lf 123705863938201) (lf 999917878962077846) (lf 141304224751857) (lf 123705863938201)) (node (lf 1053944579064430763) (lf 1843297) (lf 3539285) (lf 1053944579064430763))) (node (node (lf 10805715085) (lf 1126004373065261210) (lf 68727060930661) (lf 126454307012636)) (node (lf 972865490711134344) (lf 5167947789) (lf 8389615723) (lf 139653010145376)) (node (lf 55528357404707) (lf 14832853203) (lf 3547567) (lf 55528357404707)) (node (lf 7449485359) (lf 9445746396616225063072) (lf 3391845) (lf 7449485359))) (node (node (lf 1220629) (lf 1135011022027194524) (lf 69826572574827) (lf 1474612)) (node (lf 103914654638235) (lf 5839167571) (lf 9372081034554964132026) (lf 103914654638235)) (node (lf 15369281669) (lf 139103322218715) (lf 3309861) (lf 15369281669)) (node (lf 7583703085) (lf 13134568226422340206628) (lf 3424627) (lf 7583703085))))) (node (node (node (node (lf 1335429) (lf 132503030849709) (lf 1062977070778040516) (lf 3449251)) (node (lf 86321931657363) (lf 4228309023) (lf 69826438324271) (lf 126455917625396)) (node (lf 8117414157133615890572) (lf 14295916691) (lf 1711436586065690716) (lf 8117414157133615890572)) (node (lf 56628540203047) (lf 139103322218709) (lf 3424565) (lf 56628540203047))) (node (node (lf 9731907717) (lf 103366241058964) (lf 1908841) (lf 3441023)) (node (lf 6641530511650192507012) (lf 401441) (lf 132507192107241) (lf 138550948364346)) (node (lf 6509830175) (lf 990910679573102740) (lf 1153061709118554334) (lf 6509830175)) (node (lf 127554490237064) (lf 69825364451415) (lf 3162443) (lf 127554490237064))) (node (node (lf 918828892453707908) (lf 8120623129) (lf 7449960547) (lf 136349643374616)) (node (lf 2214797333) (lf 21878325319) (lf 1859795) (lf 138552693194836)) (node (lf 1335331) (lf 136904298930391) (lf 1157564759124345056) (lf 1335331)) (node (lf 11068532859376786292772) (lf 123710025212121) (lf 3539287) (lf 11068532859376786292772))) (node (node (lf 14027071633) (lf 139100906021045) (lf 132507057873125) (lf 100067101294636)) (node (lf 50031738724379) (lf 13758931085) (lf 8255266875) (lf 138555109113976)) (node (lf 10773132750418740527108) (lf 1810525) (lf 3244301) (lf 10773132750418740527108)) (node (lf 16040468655) (lf 6913024035) (lf 3359079) (lf 16040468655)))) (node (node (node (lf 1409392645) (lf 132503030833297) (lf 1062977070777794724) (lf 3187075)) (node (lf 117108525670547) (lf 105015911309487) (lf 140203907735727) (lf 139650057355316)) (node (lf 10805829787) (lf 981902380739747986) (lf 1153060609606910140) (lf 10805829787)) (node (lf 15503646887) (lf 121510330736797) (lf 3522875) (lf 15503646887))) (node (node (lf 1155085) (lf 4228309015) (lf 66528037642341) (lf 85772107743256)) (node (lf 100615582834835) (lf 55531042021381) (lf 8892402629997261095088) (lf 1867876)) (node (lf 6509830173) (lf 1540278906820018198) (lf 1148555359906676926) (lf 6509830173)) (node (lf 32438747504683) (lf 140202833862875) (lf 3178833) (lf 32438747504683))) (node (node (lf 1433759) (lf 991257) (lf 16040943843) (lf 98966515908636)) (node (lf 119307280507029) (lf 1794253) (lf 141303956185305) (lf 131955757547606)) (node (lf 11208532131) (lf 123709622493337) (lf 3293443) (lf 11208532131)) (node (lf 130303739076749) (lf 123710025179345) (lf 3375457) (lf 130303739076749))) (node (node (lf 10134659219) (lf 103915996946589) (lf 139104396091621) (lf 117659287601196)) (node (lf 120409073885339) (lf 62128917192781) (lf 16980599003) (lf 120409073885339)) (node (lf 99517413499043) (lf 68725987057749) (lf 3293455) (lf 99517413499043)) (node (lf 12819226791) (lf 15772475619) (lf 3375473) (lf 12819226791)))) (node (node (node (lf 13221568645) (lf 3959873587) (lf 13208337187768711561254) (lf 3416479)) (node (lf 117108525703317) (lf 140200551866527) (lf 1080995317913796782) (lf 117659958689846)) (node (lf 10671579287) (lf 1531274456545656852) (lf 69826438225983) (lf 10671579287)) (node (lf 11208532105) (lf 8265136760400524181660) (lf 3473729) (lf 11208532105))) (node (node (lf 9887797112474236461060) (lf 12752183446) (lf 136905372803303) (lf 102264782405656)) (node (lf 118209782145171) (lf 117111747289221) (lf 1007715) (lf 2064508)) (node (lf 123705863954589) (lf 119311441649815) (lf 141304358969585) (lf 123705863954589)) (node (lf 102815948431523) (lf 1008928926708973726) (lf 3391829) (lf 102815948431523))) (node (node (lf 5435957261) (lf 138001528627387) (lf 9224444023324234498218) (lf 117658213859356)) (node (lf 720660063086346376) (lf 5436448837) (lf 140754200363224) (lf 131956428636256)) (node (lf 15235113123) (lf 1008925627905638552) (lf 3449251) (lf 15235113123)) (node (lf 8707709974640019669132) (lf 9445746397716005191840) (lf 3514795) (lf 8707709974640019669132))) (node (node (lf 14161207443) (lf 851282596235411612) (lf 9298240007368015970476) (lf 136350985551916)) (node (lf 1286173) (lf 132506252353681) (lf 17114816699) (lf 1286173)) (node (lf 15369347237) (lf 51132995575837) (lf 3440925) (lf 15369347237)) (node (lf 3288719405) (lf 1876069) (lf 3482023) (lf 3288719405)))) (node (node (node (lf 13221666949) (lf 103915996881045) (lf 1071984270166999206) (lf 3539325)) (node (lf 99516339626117) (lf 1144019321196232862) (lf 62129856913489) (lf 131953610063926)) (node (lf 14966579351) (lf 990910679573217476) (lf 1720444884026638398) (lf 14966579351)) (node (lf 15637815461) (lf 69825498701915) (lf 3227973) (lf 15637815461))) (node (node (lf 95118293049477) (lf 3691421721) (lf 16175145189) (lf 123155503644696)) (node (lf 963870386419859607) (lf 116561924366468) (lf 679987) (lf 125358553464916)) (node (lf 123705863938193) (lf 999917328870719638) (lf 141304224751841) (lf 123705863938193)) (node (lf 1417261) (lf 1585320401457348688) (lf 3359063) (lf 1417261))) (node (node (lf 10805715081) (lf 1126003273486385306) (lf 62129722662957) (lf 131951865233436)) (node (lf 972865490711117960) (lf 14027432133) (lf 8389615707) (lf 136354743648356)) (node (lf 55528894275619) (lf 16846135515) (lf 3383707) (lf 55528894275619)) (node (lf 7449600047) (lf 1859683) (lf 3424613) (lf 7449600047))) (node (node (lf 46730922074131) (lf 1564735) (lf 69826572574823) (lf 116560312827956)) (node (lf 103914654638229) (lf 6107603027) (lf 2072701) (lf 103914654638229)) (node (lf 99517413499013) (lf 139103053766869) (lf 3391789) (lf 99517413499013)) (node (lf 62125695672337) (lf 13134550210374361710628) (lf 3252619) (lf 62125695672337))))) (node (node (node (node (lf 1335443) (lf 16174686383) (lf 1062977070778040484) (lf 3473785)) (node (lf 99516071190675) (lf 8523341879) (lf 69826438291503) (lf 131953475846196)) (node (lf 2214846487) (lf 14698602707) (lf 208915598770268) (lf 2214846487)) (node (lf 12282290339) (lf 123709890928797) (lf 3473717) (lf 12282290339))) (node (node (lf 10268778629) (lf 103366241058964) (lf 62129454243941) (lf 3473791)) (node (lf 7822122132367603810436) (lf 175926021586976) (lf 132507192107185) (lf 1736788)) (node (lf 2214830105) (lf 1761367) (lf 1153061709118554302) (lf 2214830105)) (node (lf 127555161342088) (lf 69825364418591) (lf 3195211) (lf 127555161342088))) (node (node (lf 148437157003280) (lf 434201) (lf 16040960235) (lf 138548666662936)) (node (lf 10330320810210796666888) (lf 1753287) (lf 16779067602) (lf 139652204838996)) (node (lf 2886000675) (lf 123709622509721) (lf 3195139) (lf 2886000675)) (node (lf 11068532859376786243596) (lf 123710025212113) (lf 3211615) (lf 11068532859376786243596))) (node (node (lf 7674638256168252833928) (lf 103916399599773) (lf 139104396091627) (lf 102266124582956)) (node (lf 87421711769747) (lf 15906611405) (lf 8255135803) (lf 139654889193596)) (node (lf 11611185315) (lf 53332555817045) (lf 3162383) (lf 11611185315)) (node (lf 11745452199) (lf 15504023779) (lf 3408231) (lf 11745452199)))) (node (node (node (lf 4630618117) (lf 16174686353) (lf 1892455) (lf 3219847)) (node (lf 117110136283283) (lf 105015911309471) (lf 140203773485287) (lf 102266795671606)) (node (lf 10805829783) (lf 1744981) (lf 1153060609606779068) (lf 10805829783)) (node (lf 127005875298467) (lf 139103053717661) (lf 3375425) (lf 127005875298467))) (node (node (lf 24740957921293) (lf 105015642742935) (lf 132506789404901) (lf 94568200896536)) (node (lf 118207768879251) (lf 1459212463857246212) (lf 9445818464107209818288) (lf 1884262)) (node (lf 6509830169) (lf 122610110882003) (lf 141304359002361) (lf 6509830169)) (node (lf 58826892337187) (lf 140202833862871) (lf 3211601) (lf 58826892337187))) (node (node (lf 11678236816) (lf 11585104751532957909034) (lf 16846282987) (lf 100066027552796)) (node (lf 119307817394327) (lf 1925325) (lf 17181909224) (lf 136353804124246)) (node (lf 11476967587) (lf 136903762026649) (lf 3326211) (lf 11476967587)) (node (lf 6936768500368374268044) (lf 123710025179297) (lf 3408225) (lf 6936768500368374268044))) (node (node (lf 10403094675) (lf 139100905971885) (lf 139104396091597) (lf 123156845821996)) (node (lf 102815008776339) (lf 62128917192721) (lf 16980598971) (lf 102815008776339)) (node (lf 125906229436579) (lf 53332555767837) (lf 3326223) (lf 125906229436579)) (node (lf 16040452263) (lf 15504007331) (lf 3408241) (lf 16040452263)))) (node (node (node (lf 10000375941) (lf 1482805) (lf 13208364209366475784230) (lf 3441021)) (node (lf 99516071190661) (lf 140200551833775) (lf 1144046262788374702) (lf 123157516910646)) (node (lf 12819095707) (lf 119311307530437) (lf 1720444884832075870) (lf 12819095707)) (node (lf 15637733541) (lf 9298167940976811278492) (lf 3506497) (lf 15637733541))) (node (node (lf 9887797121270329483268) (lf 12282282134) (lf 16175145191) (lf 1245208)) (node (lf 118209782210711) (lf 125907840311429) (lf 1007699) (lf 2080894)) (node (lf 123705863954585) (lf 999917878962176198) (lf 141304358969569) (lf 123705863954585)) (node (lf 129205167038635) (lf 1144037465621479582) (lf 3424597) (lf 129205167038635))) (node (node (lf 5436088337) (lf 855787295844155546) (lf 1941613) (lf 123155772080156)) (node (lf 972865490711134356) (lf 6241787981) (lf 2056315) (lf 136354475212896)) (node (lf 1017906985415508131) (lf 1117012018962530456) (lf 3482023) (lf 1017906985415508131)) (node (lf 8707709976289488437388) (lf 9445746397716005126304) (lf 3539297) (lf 8707709976289488437388))) (node (node (lf 14161240211) (lf 1135011022429913260) (lf 1957999) (lf 138550008840236)) (node (lf 10478164982626875818004) (lf 131955422757008) (lf 16846250171) (lf 10478164982626875818004)) (node (lf 12148056197) (lf 68725718556701) (lf 3522845) (lf 12148056197)) (node (lf 7583703087) (lf 57731139018789) (lf 3359091) (lf 7583703087)))) (node (node (node (lf 7231862348606289805445) (lf 12617949348) (lf 1044962122311188646) (lf 3359103)) (node (lf 117108525670533) (lf 1144019320927797406) (lf 62129856716849) (lf 136351656640566)) (node (lf 14966841503) (lf 990910679573217428) (lf 141304358887615) (lf 14966841503)) (node (lf 15637717129) (lf 69825498701911) (lf 3211591) (lf 15637717129))) (node (node (lf 112710479093893) (lf 8120623157) (lf 16712016101) (lf 125354526933016)) (node (lf 1253401) (lf 125358017388676) (lf 1666398938913718322) (lf 126458065109076)) (node (lf 123705863905425) (lf 123709622509781) (lf 141304224686305) (lf 123705863905425)) (node (lf 26941055131661) (lf 1585320401457348640) (lf 3408215) (lf 26941055131661))) (node (node (lf 11879456905) (lf 1126004372998013082) (lf 68727060930605) (lf 136349911810076)) (node (lf 32437673631771) (lf 14832771277) (lf 8389615675) (lf 131956831289446)) (node (lf 55528894341157) (lf 14832853147) (lf 3178761) (lf 55528894341157)) (node (lf 11879702699) (lf 6913040483) (lf 3457381) (lf 11879702699))) (node (node (lf 46731190509587) (lf 4228341815) (lf 62129856897071) (lf 117659824472116)) (node (lf 6936696433977169445004) (lf 5704933395) (lf 1711436586065690716) (lf 6936696433977169445004)) (node (lf 125905692565637) (lf 121510733455517) (lf 3457325) (lf 125905692565637)) (node (lf 7583703057) (lf 13134568224772871192612) (lf 3375481) (lf 7583703057))))))
set_option maxRecDepth 524288 in
private def p2487461 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd2426847b786a213423dac0b5046d1ece05982348f63061c1194559857205ec00ac1a5080e10241718015057904de09b85588b4b02cc11b431986320af22b0c51b0ede140a25ac3fb096a140201ac2ed05de0b2c01a85a50c1a15823d6c37d0f5916f631085bc858310b422d84cb058214023d7c43f02f606923d6c30306451eae15982d2857305ec15c84088f53113c2634207840e013a3d3c47d073e14723d2c3df07f507fe0ff87a385de128a3d0c25b06c214b23cfc4d90a011e7608c8361076d1e6e17d832a8f33138c12747978972146a0f7c1ef03ca069a3cac4df04fe1e4e2818471054d1e4630b85b78c0a16da3c6c78d009e03a4147825a8f1b06cc3c645a78b4e0b2a3c7c2710ee91e3614682588f1714bc28747898426086a3c3c293052a013a3c2c1b504b91e0e1cf851a8f030924326477f8406013a3bec27d04691dee14882348463062c14682308ef3022c11047778dee087a3bac2210ee7087c04586f68ee313ac27682d28edf1c4c308476d86da0f0a3b5c18b009d07460da81d08ae718542b9476987ce10223b3c2430c6515562aa860309951d960c681a48ec709bc10f476184761a423afc4e90a151d7611d869e8eb708ec3494759810e088a3aac7550d55097e27a825e8eaf136423185008eab04dc027475389be140a3a8c4b70a051d3e29d84ce8aff071c2bf85008e9b17d430c43fd87be10a41fe45578aae177a3a5c5d50c35154e2a9860109951d260f185db8222013a2bbc187046d155e10d85570b0d156e2ad85768aff18642fa857e841b08342ed45ef8bde1d1e30a85da8e8b05ac004474382d2087a3a0c5530b9e0f0a39fc37301f115f630a857c8e7b021c110473b86de0c5239cc53b09a9174e2e9867a8e6f0c1403c45dd8c0a177230fc61f0d591cd62da82a68e6710fc26747318e261732397c34109a11cb623f84790e57011c16585690c1e169a394c233046e046c05d4727870e0c7a392c4e90a19174e0bc86ac899b17542e94403899a100c1904723869e134a390c3bf0c2618542e7471f86020ce238ec4010bdd1c6e38985ec8e33023c110461f887a1ac22dac5b50c3d17a630285e88e2f194438ac36f025a0efa389c6210c3d1c4630286248e1f13bc263470d8c0a180a385c305098d1c1e1f3843308391c0e0c68233083e10841f681f1092d1bfe19586250b8318142e046fd8606131a2dac6210b1d16262ad85888b530c0419b406180c210942da85a88bef12fc28185f70c4218422dac5250916018421286af08521ab42da83908bcb0224182831e8b6b05e4111856f8136025c043800907d61576204855d080d157e1bb85028abb0b8c15e4559827e013a030c0610e0d15462fb84be8043011c01085670c1a157a29cc0470aa215ba246c373077d05d610581a280c305d435a852509161abc24684770a52018437e450986921aa2252c5590b7111c62c884018c2a184a09ac34f09a1018614886a309be0a6402781350d5a01841c8c2490cf5018626586010aa6184c280845700c108960bc8222826b0a4435184df07be092433d84cb0bfe18042ae85530bca184c20985010a06060c22b84630cd204d4353822506b7093431b4225813608dc11180ad02fa05b4004417582ea14942458489091a14a437f82250a161294253846d08de0b4c38586910532013c2d4824d0c6e00a40d481510dee0c2e18584c6844b122420086a70a721aac1c8865106ca1c0c23884a508da11bc284866905a60d6c13e848b09121c2c34882910d46131c2da815104491c2e26787048e1318842f247038e061c1e348854b0e0b090c35947038a1a122413e848b091a0a6438186ad009e01860bc843d041e06a403084b28e070e4432885390d560994351826f0cd2100435383650d5e11dc1ef85b500f6020431b82230e061bf20a8c15107e51c0e26585ff0aba17942098183046e02b437b45b58a961acc09684cb0bfe1804301855d0aa615542c585730b6a164c07c8313054e06fc25b84bd049d1c0607c80f70062038406f8001008e151c30785688dff19ec12486fd8d66152e22084ce8a9300042a585488df717d42ef4175884a05d42d4c4cf0d6516662ad859888030df41c5c38b05a505d6212852509161abc244848d08521ab4236850d0a160e4420082e105be1034259817502f2083c294804f052a09d2200c525091211b428583910a1a1234169837d0a9e14a4200840d02ea05e433d85a9047e1a422d4c29104e9100620082bd002a16a410781a88b53013c14c843a8b0b18542da454f880e10140bd82bc8a730dec1c482d280930124025829a844b01ec112452380020b2c2a485fd0b5110ee121869086af15542c242f5800215442a742c18c26083630a8600827b05c410f413586da1aac1bb865106ca0c3c29185390dfa04d409e83af07620eb402782f507b6083401d8067096612bc24482d305d20054160843b06ae034411a413d8a720f5c37d8528826b04f409a804e8dfb14e4102848d0a4e12bc37dc4f109e60bcc1694523852e0a64027820d0a060d941bb836d0ca21aac29c813d05ea0f5c29184ae8df3063435746f782d21bd60bb80088de710dc0c681a687230e041c882d2830b061423f841286e30bb41b883c286d30da41cd83be8de3087c377c221010e025c376c16900111bae11d82430d111ba611d82410c61) (q (ReplayFast.packedGroup 6 0x18ec32486470cab0e7c09684d906e61c8219ac23303e2147c11b807507da1ea424b41ef831a1ed421c84d30d0221540c68655034e07bc254818d07da0cd420f43ed87da08cc28f84968d03063419a886a8cc705ec3a246558872134c0c6848d066b0cd411b464d8c5a091c326463d8c7a091c340448d831a10e4435841f07de08dc1198009023607c4012804e825310e42698855031a08dc119811b0252123419a886b083e147c0f883ef0e06013c0048207004a1bca246c18d046e10e4269872901a21bdc3b24129831a08cc11b811b10aa02d4163886b10d210e40c6823710aa02b405a823300da088c0b88221111e05e42698265058e21ac38184770a820d5432a86b7046609f435a84d90a32136431186290802133409487570a060dcc33741298c7e1b443648129073e123232ac6590c96198c33086570eae1dbc32a488f8a5e0a4413c46558882152c29a84d30cc60d0426c85170ca92236237846705a5222e0f481ed02ad22263f184fe910f02cc1a1871e910b02c406d488381ba043c06c488185d612c23a0c7410a0d00ae1118013005521fe1a084d290fb1094267487b86020d0418f487990aa125243bc4270e351d46200858506da1d443f24875825e0db41df47318a361cc41df472781421c9a38dc80b08fa1c6a439c095064921c61a7886290df14d42a544318862134a1cdc3a107361caa3eac7d50a0d1206199823488f7120423d872a8faf0bec1b687d68e431c84281486d8026006c0d2486b88721082434c51f03e20a72428c8510b9d219e1a88858867702cc19d85210469219621c82c890c710fc2694861844605641fd85df8bbe141a42fc09b044521761b6850690b70b243f444ab893e12ac27085188fd30cec3f4811f100d1476119823704fa02a437f851c90b310e4269485785f60ca22fdc301063912ee049822089570bbc2fd43ff89760ffa0f2c4b30956079424c48558872133a429c45d094121462c28312909f12dc28b484d8b0a16fa425c53d09a1212629e87ce908f044c1dc4845811e028c00448438602131a420c1a3034a017c015483f8dee088a41ec52f09a116a623982d28b3f0f9c20f44bf897e185a238c1fb08be0a9c2388500882b0d042d441e785f60bfc20a85470b3e0b0a0a9c1e702a520ee075825a82a7054c0dc4207841e081a41cc17104c2087a2b1c5630ad102e608780b8906f0c7c41ac01d057d20ce3cf871d8e3a1282418c6fb0c32140228bc39f0a2d20be1fc84bb06211de632587790011042e32d809d0215209641286508247037c09180f68e5b128c25082ef05da1cb2416c36d09fe185c2db85dd043e08840ac807b07f612ec3f246058c2e16dc188410b8c0a196a083c10702160efa415c3730ca510761f7818f083912162428518882311e4208482987d6102a413c46d0a15209604e800890470b5c16a8314904309bc138864a903f0bb41b583bc888b111428b481d850220421b3c2fd06ce0c4a38dc71b09410cde19b833890370a24145854c9033138c1408782902f08cc11b811b102b01b405d48138bde128219bc0b7076e0cda408c4e3101516d62da880b88fa14623c6c54d0b420b1230ac39d07461caa307c2ff0625183604e8605811600222fec16d043d17ee176872a8bf310d426745f58e2614622f9c399077d17561b9812d01ed073e133803b039d08c6261831e8157022405680ab01aa08c42e4c029009d170e0da880b05a515461f484c684bf0a4412f43e185ce0b8c19140ef87c21542055c305015603bc03c45a784ce1e3218cc01d0631011e2e480468003172400045a18bfa16822cdc60f0b4d151e30785468ac7183c2b145678c1a159a2c0c59b0b0112fe30284be8ad718542b545798baa170a0a5c5f5029515b62fa85f2897f17ec25f456b8bf212fa0a5c5790295011e2b680468acf159c023454d8ad6011a000c54d00011e8627c87a08f4b10a43d2476985221da2301c60309951da627a852c8e2310cc3b4440787ce101a2a3c5470001188601281a08c0711f430187110a3116362cd858c8b1718842c5474980c61d223bfc2090efd203e1f58156901b02d411a45518c421542405c4f704b12026104804e900f02dc11a435d86ba0d64294480582e60682401c18d046d2006059833a874f099c27b81b704b10e961d383a50e551ffe1cf87ee86bf0d741af825a8ffb00ec07f423f847e092c31947fb82e606a23fcc4d90a051fde30186050c2e141a3b5c2fb062514ae11a823301621daa227c52b0a52113c119818d09291fd614b8299009d119623283e9080d1d2e21584ca8b7316e43a585068c27141c2a9c5530c251fce0b381b5039d1fc630b84fe8fdf136428d459d8bfa16723f6c42d09951fae1f784c68fd30ce419d8307076d1d063a086128e73110439c45ab89be0dcc28142cb8b560b2a3f3c38f063d176e11b823503da176a3ebc7d70fcb0db418947e3896e0c4a3f0c5410a951f7e123868c8fbb09b410f47db85f61f6618987d78b72175430d85028f2314143c883128fab1c7425147d3887e10223a6c1870e51177e3a685de8fa3116c28047cf869613422b4c569008d1f36050822081e7046407947cb85e2011c2d6860d0acd1f260ef81ba8f8f0634119413d84de04f23e2c4e90d6d1f0e21784068f8314ec2a547bf82b2088a3dec0b306711eee13e82328f73) (ReplayFast.packedGroup 6 0x9f4164812307321e7403c807b011619841b78731096e17aa009c4410025017e31b854b0a8214ec220800f00be1f7c01581d9002705dc009821f0446082c103809d100e0a3c13c41d98db6002418480b5046e0634164812307321e7443a80790b9e01ec3a8405f8c6e1fec02f827d0f6208d440380b508820024103801280bf136431b854b0a8211043fd86ab06da04bc015805f001202d411b818d0592048c1cc8730828f0c2405a8237046a01e40c581170539017e00981f30f2500ae0b4818700be00aa091c309016a0cf2009c1770446004c0d4408f8d02134a033c1770146088a015c02b0349014e11b811b046501160ec85c6801f003c43786b0801f003c39986ad008a003c26884cf084a215424d863708b6023c19383450682120419886a309be1fec35786ab0d4e019c1ef812f06da20b413e8501054a2184282872108e2184430e861700f60ab4334858b0e1216642ad85b70f220d9c13682a7097a0bfc328849f049e03e40918413028e014a047c6370ff60114007832f0c6e120442a84cf011e088c0ac819704660a4435184df1099023e24d8557011e028c14c8815066721dc11b432f808a116c0078855093618dc24087fb0d5e1a9c354832f05f616e432882630d46137c3b481590446124c04e874c865f133c10f8221032e155c11b82991029011631b86b5008a120205dc2410d2d01d61208692808b13a4007885509a2126c31b87fb008a21b41a2834100ea149424a82cf05a2111c285850d04e20e5203ac4d106820d142748855099e1ccc19983b3065e08dc2638187032e0fcc10f82cf089209c41ca850a80cf21b411a8333089d0116274885509a2133c399813d079e08841118271032e06740b48177033e08cc11b829901761fd403a84c707e60b3c168844d008a149403383b4879f21b4274885509a2133c39985570532205411b8187033606643fa85630012028c00b835500ce149424a82d1089a0f3618684c680cf0f3c1e680668ac713a4047807106aa131c1f9844d089214941e2850a8aaf21b411a844f023a2052290c45d02be155c2fa45058a0a185c2db85dd105d003e0078636894b0c1441f432186e604b43a042a586da1f5428382a50c3613343b642e182b21da2007c00f0ff507de190831f05520d942ef83f883cf0c8418f82e1057d01ce123868a801f01cc24088310a4210e421f84250a5e1ad4111807b043e14dc35586af0d5a04bc1ef845b03ce06f441c826d0d4619442d583730c3a185c30c855b0bba15b42ea80f902460fe40ff80e505b6003c396803703ee158a0f3c5370d5604bc10f82230cd21dbc0f387b104fa0a443f2847083cf19a422d83df0a6e1aac03d8009104a002c051809d06e61a9c44787510b7208cc25285e70306056c0f3476f8446087c249876e8a43085c21c852f02b2065c11982910d461ad426f885080e71fec41880730901124e045822289030904348407389a6085c297848102b205a40bb81790a4208dc00480b500ea0b1c24980730d6914860bb81690a6e0634164800911120d5405a8309046a148419e48898a5e05a40bb800906820c1435a818d02f205a40ac821700e701cc428c5d3109b1da4357407389ae137c26386a307e60a44229823500e6097a240c86d09a614d41118851111212041a0884c9113087c0c6812904da0842240c4d30a6e0d541118851043e21b429a8331090209b404e821110ef061c00442118346017c108486d83160a5c119448189a614dc1aa822310a2087c053886d031621da198c29109020cc243bc52f04f2009443b80b7816e013a43bc7f50469214629b808f00e201b40458355046a04a429082c90679213e047884d81461d363a68008906314d4358476988b620c431e44938a6a0634210841f066a124c1f6433189ea0a443b48233046a062c1988495089a131a3fdc2470cf5009610480250ff5045622f879e80e701cc08a4833848e19f2415c233046e046c43443ab88fa116c213882b094209f42f682330e12060c1d544878512121c28c45eb825a0dbc2f5482b89b2116c43b47e589be1a8a3d4c47d084e1ea23ecc743001103061cf80c08f53116c419476f80da223c11a474584c608822dcc08106ee16e4189468d81020ddc3ec45b58b6a0a9a062c2650d4620641408734818713bc132825a81830bec06080c501861a343f246d98db214ec36a46e985461c82060c36d077e17342e785bd0b0a1e6c060876a8bd31b1429d86c0891b1234311451d85f60e7c2f4847d030614722f0c1fb0cd5129622d863d0bc217742528617111112e625c821a8bd311f41d584190bd202a4312823504fa1e9a346c84d0f3519fe311840109fd195604780088c9b14bc267463d88b617d61ef842707f517ae42883be8b8f1ba4319451f811620aa254c4e30e61076612381d8891b10043ab4419873e11f41d585eb0bd215e4312884f06550eae1ef842708250766374867880a7151c2a485c707560a0412782a703b2014c2a64115822a02ea0c7c18f046d07be26c847d0f3e20cc30882a10be9017e0d1805f034904a60c681ef025208cc21c851f031a07c41f682c7083d0fb642a818d087210641f6848d0952069a28fc18d0a3d04a60f7818d0252147e163886a825306341198237015a07bc09488550a3e0cd42a0853b0c9a18f43a2868d0cfe19543454745848e))) (q (q (ReplayFast.packedGroup 6 0x7e11781a703c6081c02782090d8e07543d78008800715441f6801f000604ce33d834f0692016e2cf86a6800708d411b818b00060d3c3408133009e035414780e7032a066c03c84c505f2157435786a30692016c109867a80b7138c35488190c4615ac1ef86ac803f15442bb834f06920fb42f48009004e007c34286bf0d9615ec32d401f8bd2035400f8235022212ec14e401f81aa17a42a8857707da08dc11a85db0e92016c004827d069e0d240b9801f035210fc22082bb0b0e0b3416782e3061a0fcc26384ef04aa075c36383350b461b020b9c34f069205ec0b981970a12161c19a867b0d4e0e7c2d1853b0e9e19722c3c6830b0e1af22f4c5770bd2155c06a46c78d920cd436645518aa21aaa099c681026515463108551015a033441f46bb899a18222a8c5510d651a5e1cb80570dc91546310855102a20fb431082170aa20d4c04d82230d8e132c2ff87130d761a5c14086a28d7718842a885ff06a6026c11082650efa1c4c35d46c78d5e10a42e9455187da0d0c2bb823505921544363839902461b6637b8009012e088a363c27d0d4e1b1c31484cd0e2d1b1e28d84e30d76179c35146bb8fde1ad22a8c0930aa104ce099804e8d2f146c27186a28d0300a409c80d48cc3092433e45058266141232ac5eb0f0118861c886b28c2b146424384830c2914ee1b7812d0e6212dc29d460f810a02441994551816608dc2ab8551030e03542f4c0270011179e1328221043e033411b814d0b8d177e09980fe81d703ac3fe804e87db0fb40c68237015a1bdc0c68237019a088a2eac1f31101171e13285a7044110461b784108b8717fc26543ed8cf609241f645b9831a1eec3c145ab8e262062092c125077d169e04380970011168e02b86b485eb136417a43ed8d660d9e0c6836708720fb22cfc6a90af619422c3c6c90cb215ee1cf857a8aaf033c2ab457b85f614ea2b1c0eb01fd156615b801e8aaf04e42ed4551861202d403c879d02451536111817703cd10d626984d1086a151229dc0830bd514ae00d80088a3f009c0f34517831a08e2282c139009d13ee0488085001113e610386f289ef0e3c43944d58fea14aa19dc3490676134225dc04b028512d638e8500895b02cc3f4841f90ca134a1f6c41f084208dc11980ad03e20fb2253c80d0011108e1638422892711a4205445589e21542192c3eb098d027e1c6809e814b01b4052409f813e0ad4192435f86be0b4a1e0c4330781113e18e801d063d0f061f386630ab2210216bc3bf05ae0f02226c6e108821b7a223c4390e45104e1a8884a88230bec04183128807137c16041658692218a000c0010af605921f8c26d09750f8622f8500879f1cd4408416f81361c8c111840302de06041dec30500110ece17d839f0bd50e5e13884ba872b02b411b437f84ca08821abc265043d0cde341823b0d310cd623e867b066a0844334433583f619a2194c23b0d350b9e14886b684af08ec350421188ba072c213881283ab05ac21f8210839f014c0ec804e839b0d1416341b58a8a2152081c3350be900ee1738267036a00ec0e787f30e92059c0e681d501d2040a0e7c267036a00ec0e7825685cf099c19b81b500760b4c0e78328853f161c1ab86fb0c2e12d2081c2e70205010627b84f5092d00ee19b8267008200ec2e14117836a0cdc13381170b86095c02081cf81d207363bf87f2822f00ec0e7874903c6073408b8808839b06d419b826702060ca41c682d2807706d419b8267008200ec169878707e20ca427b81170b4e0a7c44581f1039a11520e7c1b5066e099c0b387f3039e010416983f10652222c08b804e86cf0d2416343558a5e13a419ec50d05ce143a19bc26701da13e43c2407d80fa183a19ac47d10250cc613e87ee865313dc12e42f586e604b41cf8730858b0ddc3ed41e980a608cc0ab81e905390776049874482130d44152408f8872023a02bc36d09b2140c30887130a2e16f417d839f0652185c2db83110c3613343c181dd0f3604241df83bd00ae15342d082c505aa159c2d6847d05e109e6104827880e7129c03942cb87ce1f0a0f0c2fd05fe0bd42d182cb058610420c8c0270f5e06a40f08190865f025c16fc17704450b761b98506854b11042a084d4851b1b0c18086ce848b0634122427982e61882125c24d0d110916219859e847b0cd439441d983160a3411941cb82be11742fa4193882a0cdc166835910f620d418e409d813a08f4125869e813b1a24122867880e7072c223847480bf09943a140138c6e004c240402b8482193a009c6370ff6004c31b854b0a82110400784d300560d54033853b0d6a0b1c22085410a761954111822102f205c402f826300e60274166830306fe0afc191409d8d46137c04e83650d5604bc35b872102a30e7c354409d813a054427d870b001105461678009057e0c14191409d898a0fcc19182cf057d01ce0c6882b0841017e220812904f20024182809d00e60c8c15f82cf05c60b7402f407380e60e5a04ec2d109f2054437e4073859e0f8416f805f82a2131c12a82330316064c24c84ac802718dc2a585410a76110424d800f10fe017c36385e90d7620cc26c812f0056004c0048309016a08dc11a818d04fa0b2409183990f3a1cc428f807880bf18dc2a585410a76110424d800f00be1b9c36c8073005604bc0098009061202d411b8235031a) (ReplayFast.packedGroup 6 0x4940fa81f9006206fc25e85690296151a16bc36f05ae0a9c2c885970ae6161426680f9062a1f8c38a82db005e185216bc36f03f20b5c2eb85cf0ab6161407c83150fc60b6c30a873085af1c541cc826a85ab09340f342cb8eea0ac206fc2d505b2037a15dc2f10b5e16b42cd856709c21212158c7fb03cd09e623682cb087a103400e80a704d70b2409141c380f6087c3a181790dee183431f862d025a0ecc31d87b5031a190421484cb0c1618042cc855b0e8e0a9c07c81c30f49051e1bf8221044618d413886f709c60a04316812d06de1cc41cf81470c75094e138877284071464101851a845f091c0f3421b86d60bb41e14203874611ea0f3c0030c6d064612482470c89000e00186b6800b00140c841a7869e069a001c0030d55064621f819083ab0fa42494003800607540f3834f0cf6069e04d81a7060a047611181790a99031620f8301082a1c7c431811d076e0b341be88370bf5000e10d80030d260a1c06286c504861b0c117867d04061ae43ff862308021bc417a8653012609b43358757044a1af2117c21b00061d6a10dc1e7018a080c35a80570d51080e1a484d109a611042a241d78e0a1a42023c047054d06de124875c82a3185c06fc5dd0b6e0ffc18840c5836e054414381e70406031439c86c110b21afc11d867d04e2099413786530d46178409683ce818b0a1c1a486b9073e08ec33e827104ca09bc32986a30cd604b4271821510320314315862903f207d42c684cd0f3209440d880df03ad080e0db81510de208ec33e4151840606dc0f3821b02a2216439c8287047619ec269886304ca09bc21286a309c61ac435786690d5a07ec22e871a82a30a1c11d83490cf6054402d421b836e080c11d867b041f09c432842038de2075433d41db847619ea092c3a30249011e1e181db008d080613786f083cf1c140db41d5847606de0018690822f09943a185c6813f045c13384c306060c140048259013e06dc169405b86de04b439884b700b507461bf8259043e021c04b814f829e00220e7c4d90dd213642b0404780b2011c25585830401063e0b681d080b7138c2f586a300f60dfa00cc019057d007e14382810d1d000e35b8003003e035c02d886310b2134c164826b0d5a1aac22081ce81af035c0cd81a681af009c04d822302d205e41de81e680b7016c014801f0006063c04380ad01ad063e02d801f004e00242bb80cb107d016e00f80030336069c02d86ab031a014c27c818f058e1c0c21282370152066c0d3822f0d520d8c2e141a78136088c19786ec80b71aac00182c904d6007c0cd805b034e1ab40e7c6a90d5e075435341a782f2088c10f8097001205ce0c387b107d607a4129815680b7066c02d81730dee06a20cdc087015a03620b9c207041e02c42ed888480b71094354839f00b61acc32886a706ca1c5202dc093056220fa00fc0030c422164355867b0c42000c431801f004e00a402d87230336067c11b80ad0162032c02781e703b213140f48008803f007c310800310c6016c391817308821ab40d380a9015a02c435481cf0d5e1ac420c83350012060c09941cf90c61c8c22086ad034e02c435480a9013203740a186af0d62106419a818304f1069e06c857701120aea02dc6210006007c256805a803f1884001801f0052069c014802710c61c8c04a836903ce066c0cf80ad098a00240e781e8834f000c0b981a7015202c402781d90d460fb435441a78aee13ec06bc5db01ad007e00182b102e61884431801f026a1c8c04a83690882220c06e80a90a8a04e4186804f05f2062c0ec82030d460e7c37f8818803f000c3108173077e02c405482b110c6069c027813901ba007c1cf807b09f60b5c0c387b1026617142e0827d0cd2162431286ad02be086a0d3c18b03b21a8c0d3820307db0e7c40c86290af20b5a101c6cb0d8e04cc10188050011069e22081a6803f02c436584fb030e1ec4099801f08821b1a1dfc60f01b10da604a80d70d02176a1b2c6bb0995086e3cb821a86c70e7c2de8713065612dc2dc43338866198c3b241a7840e069a186c0950fcd0b5e3cd86a68577026400442b1815a021406c426b81661fa2117c18f0d9e0e7c361826b0cbe04b41b782fb077e17342de87130656206405486a3046a08bc13e87ff0dc9063e059805d031e169a135c0930d2e0174367422f8b8e0994277821f000e00141f7814f045e131c12e825586c60c32117c0b3031e00220f1c2610ced077607485de83af0b5c1b4872a82e702cc42d405d8166036406b805d0bb5000e00186b682cf154c281413382ce1dfc0d040038d5615441f680030a120e7c1a781330446075c0b4817102ee05e435f800902e6168c056865b0bce08d4096836f0d4609f425441d7869e088c0bc86a70b461f040eb4173872e07742d186a30cd61af4362848d103104ce0438097019f033419940038aa2000c0668577069e0d2427d80ce800715440018132819f016c33d400387da1abc0018551069e1424353839f019e02c405680a905f61e6c2df85bd0b8216142e6862510321a8c0ec804f00a205cc3d881e3045e015c00486b51036002c01c826b0e9e167408286b106ca147440f82b1062108be3d387ff0d621d3c35a41e3887e11040ebc6ad03ab14743584173816202a41cf879b0b821894068827d045e1e9c0b981a7040e1ac20b9c4410d61)) (q (ReplayFast.packedGroup 6 0x98c09d8562805f1364145828906ee00c4019802f103615241f181af02921cac17e85f680a30a8c111828709b20a2c1448007077601ec0498097010e193c0048377028a140c308861d0c2e1c4c2ad85b701f203dc3b58031006600bc40d85390a92172c17f80e300d61cac1d484450bed00ae31b827d00a200aa02ac13701a9014611a8233015a053437a402b8c6e0046111827d012e021c3d8800880170a0400580110de200ac352826f0ccd00ae13281e2802318bc09e864680170a1c140800b002200ac00f82610cc900ae140827d0056199c0b88223010e025c0048187046a02c40658132805709f413082630c96136411a80ad107e02cc336807b0589004631a82610c5d002e37882810c6a20e431740078d56144c1178003008e004400385130006015c005802b025e05641878059049a090403c869f09c604f4111821f0cea01ec138808b06de04943988399073e0e74367810b0dc609e436e816102b60144153858f0b22165c3898573099a03e41e1803300aa0aea028c1f503f215a438085470aea16dc03e402b8016015c00880070a26000c322864702b2144c12180790c66138c0a3813d00f6094c317862d025a0dbc1d981250e6218ec1cc839d00560a9c2c785910b26165c38985730e1a133428c80f909960f0c0198055093a0aea015c62d06de04b403d8159061e07040fd80f90c8615d413c85b70e1a18fc39d83f70995002e02880570022001c0ac85130006002c35a821f0056016c1ce86a3044601ec3b181b880a30044028800680af004402b800680f301641ab86a280b3191c12686e480af0a04351805182b2087c13286b48043004c2a240118a2608bc02b851309fa02042a18007014e09341b681cf04821a7c1d180c10d9e04bc26c8159044601ec3fc87510c2e16442b885cf0c4616dc1e1831505d6208c00880210a320a9c24f81f300b21b8c03c8615086e1132010c27d051208cc11a8807031602a402780c700a20082053c08106da001c28980030c8a090c31981cf07460db426c81590a26088c10f87f900f6184430e86170e26156c2db870d062a132c154842507ee18fc0b98409081a18341f384570c5a1904190812d01f21d2c243882300aa1f2a040c36d09b213f400381590a26000c005812f039e0204111807b0ea216442e78623014d002e28981e6800f144c18780070d6a144c001863706da1364289830f001608bc0038057000604bc0e780810a06184430e861b0e26166426680a78a320a9c1e1849f029502061b684d90a260a8414085150d46140c41c86190ada19a40a5849b08be12842a2887c80f3136425884b308ee115c33f851880af000c023c7fb0c61002e003822f00060204023827d050e0a0414582890546015c12686e50d3e1a8c26c836d01821c843fc86cf0a2a184430b880704661ec40ec87090b6e013c0c1818d094e01f402886e10016206c2a485a107ca0b0c20b40578c8e1914319863506da015c3fc863b0c2e186c40385b70e1a133411a823303b2013c26583c3016a063402886f70c8214e4111842b0b6201ec41182f0808f150c0238079025e093437284d906da1cc423887f907461b8c308861d0c361c4c2cc84cd0a320a9c1e1847703e607d40fc82eb014e037c2584079808e150c00186470c8a13641b6824300ae1fe4319863b0c22187430b861b0e26166438684cd0a32132c23b842502a204b431681ab04c601e410e860d02e6107431f84290c8101e611186f706121ed405a8079031608d4073829c8357070c110415188e20a9c1e185d50c85011e0a8812f049a1b9426c836d0e620e741d1804682a3000c323862f06da073c1ce83a302e2054409687dd0c5905461b684d9008f1fe4308861d0c361c4c2cc84cd008e146206fc43d0db9029e29c85b106da13641e180a705e102ee0a884fe814f118406f87f08103092c318400783ce0ac40038081014e03d409381bf01761f0409e81290daa19bc36981fb054e163c2c887130afa2044351826509de0dfc10f86f702f201bc368825d08ba06ac0e241bf84fa0a0435184ef04ca030c16a8258814f001c158878f0cad020600381e7049a1b5a003c2b103ce000c097800704de099405386a309c60a04015808106de1cc41ce81b98cd2042c0a5c0130d6100ae13286a30502138c138812f104200ac3e081290cba196c0fd85b4814f079c12686b2811f014c10381a08117093432f400783ce0ac4001814b0902088410f807b0036022c07a80a700da08d413e805b07320e741cf80070d46023c0858013025209ac366410b89c604bc1b781fb054e163c2c885970e2615cc26680f9043600bc101408f81ea04f4094826b0cd9001e110806d046a08dc0f6807100de001c277825d0e1e114c41c81b88117088410f801b05960b6435181bf0502138c2408221025e07ec153858f0e26207428c84770e86042c094818d011e022c39442d986fe0b5e10f801b0e860024045865085ab088403782d4837f1d0c3e081bf00110b5610f801b029d0b2e1108743043e04f400d8778837f022c32e41258746049439885cf0b0a1f8a0a5c2b1029609f414086a301860dfc03787768297079c09782b105960b5432f808106de090434f813d0eee087c33a806902f21b741d986cf0f6a060c0c686e107be0b5c31586230c52189c2cc855b0b0a133415380f90626) (ReplayFast.packedGroup 6 0x103c00241a986661aba0d1c7070d5d065627c86ae8327145c357418f90061aba0c6c8590d5d06261e086ae8307103c0f2418190aa1aba0b9c7eb0d5d05be0c486ae82cf123c3574155886e1aba0a8c4330d5d053e21c86ae829b1084357414b88361aba0a4c48b0d5d051e1f386ae826f103c24c4135881e110a099c40f059104be21786ae8257137c1f0412988b61fdc3f6412786da1d4a092c02909a900ae0c3802a823b0c041a1831e823705bc09a41178a621d7a02bc18700ae135208ac0ad0d021352085c249002103ce1b080f2815f0c240578338821313a43c540b983f60a9c2aa859280db032403680b8820708fc32240cb81661dea001c0cb0826000a07cc52f0e6501ce15b8073035103ae2d4840a81cf004402d864881970d3c41e40b588b61da414f84b8814f0dcc0b340a388aa0b4a02fc13f0005006601d8267074e00641c6835e805705ac0d1401b84ca017c015801b0a190236088829a80eb0a44119406b88a207ac24a405b849a016c010c0210d6d016e35980bf001d011e1cc879a80430934008400b80161a9a008c6b300221fec0654011805e0044289884900d6032c05f80130d62004401788490042032c02386a30d521aac40c812f0c56166409e866903f60a9a023c0bf04ca011c240405188620b22023c21f0442205c0a688448043004406580bf048e06fc02340118d660044065805100410166422822280a300bc1a588630021008605f851300421cca017c0070d4d004606582470021006600c831e80231ad400886ac8033113c04680088023004424080ca802300bc0658011058e19ec00c80f90d5d006606580bf00a2052a008c5130032039c05f801106020d0416486850fc21c7c20a86df016a0e6408e845b01461e7c00486110f621c4c198401986020d04289840f00a20b2403a80590032029c09380ea80b301643434019859210541cc83410e3e02d4289807506021cbc05383c90dee04742fd844f108a0afc3d8818705c609f43f7862b0c46166420082a70eae07cc339805b003205540f440f990aa200c3e38129031a046c3e6886b04c621a2075c6870e4e1972073c34100ea10d4164407586820c040c9402f819600bc05f8012805f032c00386bd00ea001c36286c10a2600bc02886be8033006415f82e303a5038e375869e8197007c35940558166200c164401f8a2618dc061886300aa18dc289801f0005015635686370196015431b80df888e1aba065c5130006042402886b0818f006408040558c6e001c2898003018e015435e40c78a26000c43380070a26000c20986c50d7e042402886c0818b001c33e40c386a2000a060c1710445029e2a087ce8117025c0c082228103091c344407780ee095203ec3f90bba185c3e8407986ce2162017c02f036901c608b867880df0bec0f0403182d605ca002c17b00090046008803080d70d04062406984ce03aa017c011005d016e130818e80b30d14152401985ca006202bc029034100ce2198406803711241f9400780160934359800b048e19ec00580bf00261ac4003801b0a7a1ccc42a813d099e109435786690d5a11f40fd845d0082040c2f681590e260d5c40e86a28037002c2408513048e02fc0038013005e1abc35886b509b2014435685d310c6088c10f8173068a1aa417d868d0c1a1942005c03303ae001c00588670c6d002e01981d70c6e00cc00580070212006c02c805706521a1202cc68704761a7202bc00b006618dc00d800706a2218c0038351066e014442582570d15006e003810900aa1abc358800706a2006c26c880b0c461004028855f022a0162020c1fb10a500ce01983910c6e001c02088670d65010631b80070d660d44084805510961ab435886b500a21aba019c637000e144c187803300d61abc0c68233046e014c0568057084607c414e804f005213e424b804105a20f3202bc3ef0db101561a88862806718dc005805500ae1acc02d817904461ad403786a309c600cc034406f82f20d5a02dc0070d6601ac02d84e30d6a0cbc35182650e7a1f6202dc6b5072e04f435686a90ca219a421482fb099617fc30586010e2616642c28519090e146c241805b074a0dd4155831080b704ac02d406b868e02cc02e85770b4d016e0fc82a680af015431b800b00ae1acc02d8179044601a61fa861f0add016e26c805b0abe1ab4328875707e219a202dc6170e1a132c21486ac80af136440586230c4a1004386855f022a1d2c02b4051884e014202cc65907e219c202bc67507e2197a02ac637000e0d4442588630d6a001c1a884d3084a1edc2a086b10d5a014622d81ee806710ac301403190aa063442c8345039a08f4435402f887221640e6870280571c3c1ab837f00e214aa008c5410bf1002e008800b0c6e1884003801f86a2006e42586b48023002c1508287000e0044022867904921a7c08483510d3a218c269869908721ea434d4011801618dc310827d0466001c1a882a10212218c0c686af0d5a0eac358400b850e09f40058011003e18cc350826509de0742008c00b050209f4003801100361bbc13e821d0dee02b411c81950316015200dc6350c8e0dfc13284ef0186006c12c806f029d00460058281002218d41ab86468017002c1508287000e136431b802b003e01440ac81790dee1a6403480870eae118c30e857f0b0200b40e2802f0c9e)))) (q (q (ReplayFast.packedGroup 6 0x6860608097034105b60b6821e8377003c073414f8a961ac2002c6ad01f6046c21f80050ab901be156806e8237132400886b70376003c08d885f029e09920ddc16b10be003a0a7c14f077906ce02d8636834b067c0e084d1039e068602d80d8833f132400886b680330064334419b850e19a2034c0690cd105d60ba8668832317f433440c1818219a20c7c2010cd100ee01d8668804b0094334413d827a19a20a9c1bd02a506260de87c8830f0724334417f840a19a20bec1bd08e905de2358668807b00f4334417384e619a2021c1bd008505c6134866882db0984334416b82da19a20a7c17d0cd1050e0bf8668827f0824334413b841619a209ac1710cd104ae1338668824b09b43344123837a09ea090c1bd04ed047e17b824482331a8c41c8668822306cc3344103813602ba058c25b04b201ac3d080b10a5903ee137866881e71d9c32240f188de0b4a055c0ab02e60a0442287be81b71a9c1b686b481b31324008800f0c91035e0c886f903110066148801881ab0a4c12c406f87be0aac03740d38ee20a2a063c1fd0f45027610b809d0205027e04a838f013e04ec0e9829b01e6031c27b40bf829e06fa059c3610163046412540af860207e418f40ab86020c1437b82230136213a053c6f90729029626d84790969027e09d81d303c208f204cc44f014a0c7a040c0810c89023e1cd871481170e54004408989920044015c02b0d6d01f622e85f50bde010202ec605024d0156013818e80531aa401483490d661aa42d280270df100a635480b30aee00a402a80af001100a635485a50df2022c03e80290d52017404b85a50df2027c05985db027201ec0888089073201543de82f9060e094c19d808f0caa1a9a047c2f9051a17ac32f405580aa1aa2014c07d0d5202cc06d80290b4a062c04786f8811301f435480b303ea16940c586f90112023e027811f011704cc4004089805204fc06d407d8f661aa202fc42707be116c26f807c8057073c0e084d0804f009c01580bf00be00a426a86b7049219ec005809f01ae1aa406981d3099602ac2ff85ab0d45017e013802b017e017c00586b709aa1a9c05684c90266092433d819b010e035408a84cb024204fc328860904ae0dbc26685f30245017e015802701621ab405680890e6e035406c810d03a6132c12486010cf61d1c38c80fb0446050c0ac805f014e0ff40dc86b505521eb407840278056132401386b1011e1adc092808b013205ac004818700ae13540d28075041204d43518669101e132c3e48601059e100415e812b03aa1ad20b5c32f0721022e04786b7024a022c04cc099001205a41c8409982ee0e42045c08b030e0262045c08f0d6e009c26481a1034a04d404580090f62203c26a80750e9208243e482cf089611544148319062e0372045c027099206940458134811f001c353808f0133002404c82df0721023e00386a7049219ec04d8164804f0e4437b802702d6088c04b8009030e023a053c68101aa1dec328813f014e1a8a0b5c0bf0052067c26a81ba804f02fc124867b02d6009c014800909aa05a40ddc6b710be002a0b5c6d9030e05a40d2402b884a10ac21486b10d5a00ac0b580090117022c1c8416b88521ab4058c26b072100ae0c3816b101e00ac0ef8207041602c411c828f08ca06ea14fc2130a4106a628486b2816f0d641254031835e06a4018818f036a0b1c01481f1016d0a7609f875484eb06f413a429581fa0502042c5250a521fd43c381f1011901a627a8267010a20ec3c38293052a04e4034423f877208fa14dc1d303a217920cac3e9087a153a029c6f900a60652145c1d10a1506a60c780ad03510a2610384ae81cb0384072852282eb05c437c815502e90a1e137872485030fec1ee84c684f300744134015828e05e40a8801481d708740f182d2818b012c09b84ae803b1f1400e80eb04f205e4062427982161f120d1c1e7045d06460d786f90f6a0b1a018c6f9034500763e28011003a03ac3e280070cc1007611184c10ee211cc205801d01d613a410f8191049a090c31c8693010e00c40044191800e1f12075c4eb09da1eac26083f50322174c0754191832213ac27687ab098216a42024191887e13ac27687ab098606441c583228323130427584ed0f5609e4205819102d60a020c8c08903210a0626084eb09da1eac13c852b081509e627584ed0b51029e26f80a684d705e43ac426581360d3c2a641c38386134212ec1e703ca08da032c23d00ca08da00dc01b0301095e1dd835282870eec0a1425587760e4a129c3bb076d092e1dd83b4848b0f64355423f87ae1aaa11ec3d50d5508de1e986aa845f0f6c355413f827e1aaa10ec37b0d55086e1e886aa84070de435541f9867e1aaa0fac3470d5507ce1e586aa83df0f1c35541ed87621aaa0f5c3ad0d5507a61d786aa83cf0bcc35541e587061aaa0f1c3890d5507861c386aa827704ec35541d9878a1aaa0e9c34d0d5507461c286aa839f0d4435541cd8a7e1aaa0e2c5330d55070e1a586aa838314dc35541bf8c9a133c29e822e837302b43bd416582d2088a028c34900a20cea039c3eb001100160b28005087e009c3e982c7006601cc0a5414d82aa053204fc133110d006604f8018823b026c08e406b881e01aa019c0330d5d006e207801a80f301e435741b58f8e1aba0d7c2450d5d06ae38886ae800b) (q (ReplayFast.packedGroup 6 0x16dc0268411047606cc02ec0290d21013635380170cf60134351823b03660156359869100520bec02f83df00f1013600b867b093608ec35981b300570184012869105ce00ac00c807d036901161b9812880570b9c040825a800f01141268637008a0e4400381d30136129428f831f01ba032414e821b03e600ac0264049848218da022c0070d6601740e1400780b601b431b80490492001c19380290089001e03680070d621ab4024842d00e21a9c02d863700c61f1412180570fda17fc30385bd0ada010423b869100ea0e643cd80a900a901c6036805b0c6e01240c78390808b090c03880448093016c024863680db016c31b804900da1ad402486ad08760224358808d858e009c05e40898582137c01380ad0d4501b619380290875012604486b2808b001c03187c5008a07d406180cb00da078c0f8808d0092047a021c18b008502f637c80bc807300e401582d28193079406440c380c61f1402280cb047a030c036407d80c20094173806b00fa092a06ac25b036a02cc035400b8076002a069c6ef044d02b617381b48087010c119400b8a1a143c19e817700160b4a03ec06100fa096a033c52301ca139c128402f80220e44008802f049a18dc04d80d300ce088c0b48009015a0152069c43b0021034601a8220819b010c03440cb808a01d2064c20305a5031624080f2817b00f40a640b188ee11f401282e700d101ae173807700d60962057c4df0426012a052c0b304b501de01282e700ed0136026807481470bec3c6832c812f021404b8220813f03d409140998202194204bc1250ca1024e0b98650812304e4328408581261942040c0ed0ca101f6074865080ef14b435b40758a4a1ada036c5290d6d01a629386b680bb070435b405182ce1ada026c4910d6d010e14b86b6807f0a6435b403d82921ada01dc52f0d6d00e627986b6805713c435b402589ea1ada011c42700f9007e22c80a4803713bc00d40198196067a00bc0010d6500163b0802b002e01b403a8247003e1adc10b805100321a8c43886510d4e020c35a84df000900660dc829109ea0144009843f00f213543d880b10012048c0124017805601d40368247003e1adc02e876101960a443bd81b90032218c43884d50f62155c06680d1001205ec01f80390046005c0218100804703b403b80a28033008c1a78018804713d40958069007601340048505028600f404881dd01fe041402780ed004600fc12a405d8ec201d4438808100561a9c1b68247003e01d435b86a309be00a417d87d700be017403d83dd0552045433187d2810301b435a402b80ea091c00f802a80eb091c06c406d848e007c07c86b680cb039c3594063838a1ada030c12b0ca100d61318650801b003401a404d82220352025c4bf0a0101160f486b680870b4412a4021882206a200bc07502a6097a005c3810ca1001e003867b00c2042c35b4007800e01840104007839a001c10e827900c218dc005830303a6040c04b400b80c2002c35b4007839a001c446804b03a2034c145851103ce130426184ef00ca02040318085009a01b404c801704e2011200bc0630a220b3c0a0810d002e0c8c39b82b5001204ec13a818902d205bc0ab401786360ba40c380170085026611b823102260a52026c08100ca22340e6804b051613bc0e88511009a074c04f829d046205fc04d8274810b019404080070e92081c08781928103018444681cd0096074406981e7045e074c010863680cb0734446804b01a6079c003806480db043c03680af017901960aa84b280970184025404d800e073413c846d028e04bc0f181d10a9d001e00381cd04f203ac0e88064809700bc35b400780c21adc00881cd0266020416980eb08de144400386a70516130c025804d012e074c1ad404d83f202bc38f81a301fa032404c404b80c20204169846f039a001c353828b09de130c26081e7030603ac288813d04e20314257813700960134077811d03f20212077c061039a025c0e98141047d03160ce81990312088c0ab8844800f018400386b6810b079c237806101d607340d182370226081c06281408103018435b81cd059e119c069802e80cb119c167819480c3019403081e3022d0196237806180c2020427481cd05a607ac10e823d00ca0212030c08100c207ac078806103b2045a030c4e9039a016c03086368103073424484e90a4a119c244811708ce07340f681ef0511003e00386b7042e003c1248080807f00fc2ac40a181421942073c0130d61025604a865081af06bc16383270052035a05ac4270169038627280ee818707c414e40c18736215c19581070f19025e18e844f057e0b340f3825d108e08ba009c01310de110406184d280bf084c26f836d0bed015e01486948003015c000814e80af015c02f818f0d69017e02b849b0992000402d80e70c8e066c07d835509d204240bb82d306b20d7429281f110f1015e26481bb0236000435381a5018201ec04b80870f72001400484df02d605b4351400189920004073800f0003000406084c9012e021c09a80110d6e1a4426a813f00ae0022002c7d70d51000608c819f001e046c35380c1010e068400480c1010e067c29785350d621ad437b8229028a0644000800507d61ab2000c27f034a049c26f82150c22162c12880c100f61f5c04984c9042e06a4328818d01c21da402f82ad0001) (ReplayFast.packedGroup 5 0x4e359849b02be02d414f86a1002e1a8a007c00f0007000c353400f8cf6003c05f86b2801f19ec041815f03b61acc073803b053e008c34880b10d4500360d9800d001e0e440068013041e0b5c110400f841e003a009c67b048e18dc00c80130d65000e00186b28033002c35881fb000e1ab422e867b02be00343e281db0d6600ec05f87b90d22072c10885e308ee02c42c0806900ea033435181c7007e02cc05b804f053e00b4048807b013100360d98025001a006401086b0804b090c00640218d220234193802880331ab4006800b000e0064010824d0c8d008621682490042117402680a101a209342018634804309343184019800e003400586ad08ba092433d80850032009412186a104461fb41068020804b090c356842d0fda0b0430084d70d22009c3a380aa8033092433d8085085a117400c84cb0c021d1c12186a1044600860ac86f70bea029a00cc6a7085a1174022400d80ca06cc00680190d661ab40428221006a1a8c35a84df0d22088c1708078803301240068019034e1aca00cc1b30d4e00340058007010a006401a86a30d661ab43df821504fe07ec22e86b501b6217426f87950c22186c3b481310b1616f4266818d049e06a40d681b101760bec15580c080330034007c08501a5003600580070d5a19ec12386b3001e18dc0af81fb08ba037c21381cb00461ad42f185dd08f21da405a85810be213740e3800d0945003e005867b0d5a057c353800f003204843b0802905ce08d40da80a90396008c2ec84770b7a011c03b4019800e19ec35986a7001e1ab400c86a30ec200a403c82fb07be017c35a40198d4e003c003849b0ec2005e012801905ce0352005c02b001604f41c88064801700ac00386ad002e002c09e83910d66000433d82470c6e1acc000867b007604b424d8003017e13443dc86a700ae0dbc041802105f61a442d985bb0b6e01542c4855b0ba21a8c3c480f706e2084c070816302ba0392005c02b001604f4310400b81261f1400540178486005c0ed40558f8a05c417380a500d500de08383a10f3500ae015824d048e005c33d402b8d6a00ac03286b101ce0e4431b81d7004e05d2015c0070d5a00ac01b8636809b1a9c022c36d0c2500de124867b008a025a015c6370d5a00dc21380170cf6116c003823b0d66037c353885d0c2e16dc015841100b900ae359849b005601543514037802e19ec3568007009a18dc359830f08b6037c1ef806106e604b4283861d0c2e18642ad85dd0ada18f41fc81ff02c6086439f82db006e15942ce82ae80c308ec35980df07be0d3c22d849b012a07dc17c802b015e1a8a026c0170cf6116c353885d0c2e))) (q (q (ReplayFast.packedGroup 4 0xc04d814702a20ae413581650011002e001814702a20ae40bc884102de0162003c003028e05440bc800b08120b1c15980068017000c0a3815102f200cc204814b056600f4028817c800f00e44214003805e003400580070d5a000c009824d0c6e10b4096800f04861a440da827d0171004e358801306b6000a009c003001e004c02981b5008600fc2e440138876000a007c4c9004e075a001c00f001a002c00386ad0006019435981b30026069c353401383f61174096836f0026063403c86b503521a4416e83210c22187430d82ef0b7a166426682a7006e08b414180a280270dbc0fd845d025a109c35a82dd003e1f54308861d0c2e186430d82ef05da1c242cc85dd0ada1334153804108fe004c348808f0051004e0fd822b050a11741ef84270c7a0fe4396815b00de137402540038366000c00580650d5a003c00680070d6600ec0c084cf09a2006c35180130d220cbc00b822302d2065c0454017810e033a009c1fb025a09fc15385950ada16443a385730b1e1c242c5821506de11741ef85f5084e06141fc815b02c2010406382ab08f21c0403f8066801f0e4433d82470c6e19ec006800b000e1ab4007806508ba004c35386b301be072c35a85dd0c2e0b72009c00b0d5a001c006800f00ca027c33d808304761acc00980790d21) (ReplayFast.packedGroup 3 0x60038005000206ca003c00d000e016c322800101c6001e1c880c50003000400a802d02de1b62000c00101be001c0db800a800f00c4000c007000200240024001800e00040024007801a001a004c01d004a00ac00c800f0052008c00b801b06060c2c0044005800a19ea003c09d0015000600084c90022001a004c02f0011000e0398002806300c40014005800a000a017c3250005007600e8002805b09ac0014015802a000a015c151000500a60198002804b051c00140238356000a010c2250005007e2ae800280371eac00140198572000a00bc4690005004e21f8002801f05e4001400d81ae000a005c67b0016)) (q (ReplayFast.packedGroup 1 0x6000843a8007000c00340018002009c0d9400b805a06ca004c32f0365001e00f800700121aca003c007072100260d981a70009001e0d9809b0041) (ReplayFast.packedGroup 0 0x500120004005800f0026000a000c0010d65001600080050d65)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487461 : (runProg 6 (evenMask 217) (s2487461,get4 s2487461 0) p2487461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h36 h44 h58 h59 h64 h84 h89 h92 h96 h100 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u32 := (R (R (R Z4067 u36 36) u96 96) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have good : Claims4 f s2487461 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1205 u20 20),Z2577,Z3859⟩,⟨Z453,(R u32 Z1557 32),Z2815,Z4027⟩,⟨Z700,(R u121 Z2093 121),(R (R (R Z3180 u30 30) u58 58) u64 64),Z700⟩,⟨Z910,Z2365,Z3534,Z910⟩⟩,⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2645 u123 123),Z3881⟩,⟨Z485,(R u32 (R u28 Z1611 28) 32),(R Z2881 u64 64),Z4048⟩,⟨Z758,(R Z2167 u122 122),Z3247,Z758⟩,⟨(R (R u84 Z1017 84) u92 92),Z2389,Z3645,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨Z293,(R u32 (R u28 Z1400 28) 32),(R u84 Z2691 84),Z3955⟩,⟨(R u28 Z549 28),(R (R Z1762 u97 97) u100 100),(R u121 Z2939 121),Z4136⟩,⟨(R Z805 u96 96),Z2252,Z3307,(R Z805 u96 96)⟩,⟨Z1088,(R (R Z2460 u44 44) u64 64),Z3719,Z1088⟩⟩,⟨⟨(R u71 Z367 71),Z1531,Z2770,Z3978⟩,⟨Z605,(R u101 Z1936 101),(R u57 Z3116 57),Z4159⟩,⟨Z883,(R u101 Z2317 101),Z3372,Z883⟩,⟨(R u71 Z1161 71),(R u57 Z2493 57),Z3782,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u84 Z1220 84),(R Z2591 u122 122),Z3863⟩,⟨Z470,(R u32 Z1562 32),Z2834,Z4031⟩,⟨(R u7 Z722 7),(R u121 Z2106 121),Z3204,(R u7 Z722 7)⟩,⟨(R u84 Z947 84),Z2369,Z3570,(R u84 Z947 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1341,Z2649,Z3885⟩,⟨Z493,Z1712,Z2894,(R (R Z4106 u36 36) u100 100)⟩,⟨Z771,(R (R Z2191 u44 44) u59 59),(R Z3260 u123 123),Z771⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z2404 u39 39),Z3665,(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u71 Z320 71),(R u32 (R u28 Z1407 28) 32),(R u101 Z2732 101),Z3959⟩,⟨Z573,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3052,Z4141⟩,⟨(R u1 Z828 1),Z2259,Z3321,(R u1 Z828 1)⟩,⟨Z1116,Z2464,Z3756,Z1116⟩⟩,⟨⟨Z387,Z1535,Z2784,(R (R Z4005 u36 36) u100 100)⟩,⟨Z628,Z1957,(R u121 Z3132 121),Z628⟩,⟨(R u84 Z892 84),Z2333,Z3384,(R u84 Z892 84)⟩,⟨(R u71 Z1169 71),(R u121 Z2519 121),Z3787,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1232 u96 96),(R Z2615 u59 59),Z3873⟩,⟨Z477,Z1592,Z2847,(R (R Z4038 u36 36) u100 100)⟩,⟨(R u71 Z739 71),(R (R Z2138 u44 44) u58 58),(R Z3210 u122 122),(R u71 Z739 71)⟩,⟨(R Z969 u67 67),Z2375,Z3615,(R Z969 u67 67)⟩⟩,⟨⟨Z264,(R (R Z1388 u89 89) u92 92),Z2675,Z3942⟩,⟨Z525,(R (R Z1735 u33 33) u36 36),Z2910,(R (R Z4110 u36 36) u100 100)⟩,⟨(R u32 Z778 32),Z2200,Z3292,(R u32 Z778 32)⟩,⟨Z1032,Z2418,Z3696,Z1032⟩⟩,⟨⟨Z334,(R Z1470 u30 30),(R u101 Z2742 101),(R (R Z3968 u36 36) u100 100)⟩,⟨Z581,(R u101 Z1901 101),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4147⟩,⟨(R u65 Z847 65),Z2268,Z3328,(R u65 Z847 65)⟩,⟨Z1124,Z2477,Z3760,Z1124⟩⟩,⟨⟨(R u65 Z422 65),Z1545,Z2794,Z4011⟩,⟨(R Z649 u69 69),(R (R Z2034 u36 36) u39 39),(R u121 Z3142 121),(R Z649 u69 69)⟩,⟨(R u84 Z901 84),Z2344,Z3433,(R u84 Z901 84)⟩,⟨(R u71 Z1175 71),(R u121 Z2532 121),Z3828,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u28 Z1302 28),Z2632,Z3877⟩,⟨Z481,Z1598,(R Z2858 u103 103),Z4044⟩,⟨(R u71 Z746 71),Z2152,(R (R Z3233 u59 59) u64 64),(R u71 Z746 71)⟩,⟨(R u84 Z1003 84),Z2382,Z3619,(R u84 Z1003 84)⟩⟩,⟨⟨Z284,(R (R Z1392 u92 92) u123 123),(R u84 Z2682 84),Z3951⟩,⟨(R Z540 u67 67),Z1758,(R u57 Z2925 57),Z4132⟩,⟨Z795,(R Z2220 u123 123),Z3298,Z795⟩,⟨(R Z1072 u69 69),(R Z2434 u103 103),Z3713,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1495 u89 89),Z2755,Z3974⟩,⟨(R Z596 u92 92),(R u37 Z1908 37),(R u57 Z3106 57),Z4151⟩,⟨Z864,(R u101 Z2304 101),Z3337,Z864⟩,⟨(R u7 Z1132 7),Z2486,Z3775,(R u7 Z1132 7)⟩⟩,⟨⟨(R Z436 u89 89),(R Z1550 u96 96),Z2807,Z4017⟩,⟨(R Z678 u30 30),Z2064,(R u121 Z3150 121),(R Z678 u30 30)⟩,⟨(R u84 Z905 84),Z2356,Z3483,(R u84 Z905 84)⟩,⟨(R u32 Z1196 32),(R Z2562 u58 58),Z3835,(R u32 Z1196 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u84 Z1209 84),Z2583,Z3860⟩,⟨Z459,(R u32 Z1558 32),Z2817,Z4028⟩,⟨Z702,(R u121 Z2096 121),(R (R (R Z3181 u30 30) u58 58) u64 64),Z702⟩,⟨Z917,Z2366,Z3550,Z917⟩⟩,⟨⟨Z178,(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2646 u123 123),Z3882⟩,⟨Z486,(R u32 (R u28 Z1612 28) 32),(R Z2885 u64 64),(R (R Z4053 u36 36) u100 100)⟩,⟨Z759,(R Z2168 u122 122),Z3257,Z759⟩,⟨(R (R u84 Z1018 84) u92 92),Z2392,Z3651,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R Z294 u69 69),(R u32 (R u28 Z1401 28) 32),(R Z2694 u100 100),Z3956⟩,⟨(R u28 Z552 28),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u121 Z2940 121),Z4137⟩,⟨(R Z808 u96 96),Z2253,(R Z3313 u96 96),(R Z808 u96 96)⟩,⟨Z1092,(R (R Z2461 u44 44) u64 64),Z3722,Z1092⟩⟩,⟨⟨(R u71 Z368 71),Z1532,Z2771,Z3979⟩,⟨Z606,(R u101 Z1937 101),(R u57 Z3118 57),Z4162⟩,⟨Z884,(R u101 Z2320 101),Z3373,Z884⟩,⟨(R u71 Z1163 71),(R u57 Z2497 57),Z3783,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z1221 84),(R Z2592 u122 122),Z3864⟩,⟨Z472,(R u32 Z1563 32),Z2837,Z4032⟩,⟨(R u7 Z723 7),(R u121 Z2109 121),(R Z3205 u122 122),(R u7 Z723 7)⟩,⟨(R u84 Z948 84),Z2372,Z3589,(R u84 Z948 84)⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u28 Z1342 28),Z2652,Z3886⟩,⟨Z520,Z1729,Z2906,(R (R Z4107 u36 36) u100 100)⟩,⟨(R u32 Z772 32),(R (R Z2193 u44 44) u59 59),(R Z3262 u123 123),(R u32 Z772 32)⟩,⟨Z1023,(R Z2408 u39 39),Z3670,Z1023⟩⟩,⟨⟨(R u71 Z321 71),(R u28 Z1410 28),(R u101 Z2736 101),Z3961⟩,⟨Z574,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4142⟩,⟨Z833,Z2261,Z3322,Z833⟩,⟨Z1117,Z2465,Z3757,Z1117⟩⟩,⟨⟨(R u1 Z404 1),Z1536,Z2788,Z4008⟩,⟨Z631,Z2011,(R u121 Z3136 121),Z631⟩,⟨(R u84 Z894 84),Z2340,Z3385,(R u84 Z894 84)⟩,⟨(R u71 Z1171 71),(R u121 Z2523 121),Z3791,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1242 57),(R Z2616 u59 59),Z3874⟩,⟨Z478,Z1594,Z2850,Z4041⟩,⟨(R u71 Z740 71),(R (R Z2140 u44 44) u58 58),Z3211,(R u71 Z740 71)⟩,⟨(R u84 Z997 84),Z2376,Z3616,(R u84 Z997 84)⟩⟩,⟨⟨Z267,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u84 Z2677 84),Z3943⟩,⟨Z529,Z1755,Z2911,(R (R Z4111 u36 36) u100 100)⟩,⟨Z785,Z2203,Z3293,Z785⟩,⟨Z1051,Z2420,Z3707,Z1051⟩⟩,⟨⟨(R u7 Z337 7),Z1475,(R u101 Z2745 101),Z3971⟩,⟨Z590,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4148⟩,⟨(R u65 Z849 65),(R Z2270 u100 100),Z3331,(R u65 Z849 65)⟩,⟨Z1125,Z2482,Z3762,Z1125⟩⟩,⟨⟨(R u65 Z424 65),Z1546,Z2796,Z4013⟩,⟨(R Z651 u69 69),Z2051,(R u121 Z3143 121),(R Z651 u69 69)⟩,⟨(R u84 Z902 84),Z2345,Z3452,(R u84 Z902 84)⟩,⟨Z1182,(R Z2537 u97 97),Z3829,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1313 u30 30) u58 58),(R Z2641 u123 123),Z3878⟩,⟨Z482,(R Z1600 u96 96),Z2859,Z4045⟩,⟨(R u71 Z748 71),Z2158,(R (R Z3234 u59 59) u64 64),(R u71 Z748 71)⟩,⟨(R u84 Z1006 84),Z2383,Z3620,(R u84 Z1006 84)⟩⟩,⟨⟨Z287,(R u32 (R u28 Z1395 28) 32),Z2684,Z3952⟩,⟨(R Z541 u67 67),(R (R Z1759 u97 97) u100 100),(R u57 Z2926 57),Z4133⟩,⟨Z797,(R Z2221 u123 123),Z3301,Z797⟩,⟨(R Z1073 u69 69),Z2435,Z3715,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z362 71),(R Z1496 u89 89),Z2764,Z3975⟩,⟨(R Z597 u92 92),(R u37 Z1912 37),(R u57 Z3110 57),Z4152⟩,⟨Z871,(R u101 Z2307 101),Z3339,Z871⟩,⟨(R u7 Z1139 7),Z2487,Z3776,(R u7 Z1139 7)⟩⟩,⟨⟨Z440,(R Z1552 u96 96),Z2808,(R (R Z4022 u36 36) u100 100)⟩,⟨Z681,(R u57 Z2067 57),Z3155,Z681⟩,⟨(R u84 Z906 84),Z2358,Z3495,(R u84 Z906 84)⟩,⟨(R u32 Z1197 32),(R Z2563 u58 58),Z3837,(R u32 Z1197 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1212,(R Z2588 u122 122),Z3861⟩,⟨Z467,(R u32 Z1559 32),Z2821,Z4029⟩,⟨Z704,(R u121 Z2100 121),(R (R Z3183 u30 30) u58 58),Z704⟩,⟨Z935,Z2367,Z3566,Z935⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z1339 u89 89) u122 122),Z2647,Z3883⟩,⟨Z487,(R u32 (R u28 Z1623 28) 32),Z2886,Z4063⟩,⟨(R u32 Z768 32),(R Z2169 u122 122),(R Z3258 u123 123),(R u32 Z768 32)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2394,Z3661,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R Z298 u69 69),(R u28 Z1404 28),(R u37 Z2712 37),Z3957⟩,⟨(R u28 Z558 28),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R u121 Z2942 121),Z4138⟩,⟨Z811,Z2255,(R Z3314 u96 96),Z811⟩,⟨(R Z1098 u30 30),Z2462,Z3724,(R Z1098 u30 30)⟩⟩,⟨⟨(R u71 Z369 71),Z1533,Z2780,Z4000⟩,⟨Z609,(R u101 Z1938 101),(R u57 Z3123 57),Z4165⟩,⟨(R Z885 u20 20),Z2329,Z3375,(R Z885 u20 20)⟩,⟨(R u71 Z1165 71),(R u57 Z2503 57),Z3784,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1224,(R Z2593 u122 122),Z3866⟩,⟨Z473,Z1590,Z2841,Z4033⟩,⟨(R u71 Z733 71),(R Z2112 u97 97),(R Z3206 u122 122),(R u71 Z733 71)⟩,⟨(R u84 Z952 84),Z2373,Z3596,(R u84 Z952 84)⟩⟩,⟨⟨Z247,(R u28 Z1347 28),Z2658,Z3939⟩,⟨Z522,Z1732,Z2908,(R (R Z4108 u36 36) u100 100)⟩,⟨(R u32 Z774 32),(R (R Z2194 u44 44) u59 59),(R Z3263 u123 123),(R u32 Z774 32)⟩,⟨Z1025,Z2411,Z3689,Z1025⟩⟩,⟨⟨(R u71 Z330 71),(R u32 (R u28 Z1413 28) 32),(R u101 Z2738 101),Z3962⟩,⟨Z576,(R u101 Z1891 101),Z3095,Z4143⟩,⟨(R u65 Z840 65),Z2262,Z3325,(R u65 Z840 65)⟩,⟨Z1121,Z2466,Z3758,Z1121⟩⟩,⟨⟨(R u65 Z415 65),Z1543,Z2790,Z4009⟩,⟨Z635,Z2025,(R u121 Z3137 121),Z635⟩,⟨Z895,Z2341,Z3388,Z895⟩,⟨(R u71 Z1172 71),(R u121 Z2525 121),Z3826,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1248 57),(R Z2618 u59 59),Z3875⟩,⟨Z479,Z1595,(R Z2855 u103 103),Z4042⟩,⟨(R u71 Z742 71),(R (R Z2143 u44 44) u58 58),Z3231,(R u71 Z742 71)⟩,⟨(R u84 Z999 84),Z2377,Z3617,(R u84 Z999 84)⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2678,Z3944⟩,⟨Z535,Z1756,(R u57 Z2923 57),(R (R Z4112 u36 36) u100 100)⟩,⟨Z788,Z2205,Z3295,Z788⟩,⟨Z1054,(R Z2430 u103 103),Z3708,Z1054⟩⟩,⟨⟨(R u7 Z338 7),Z1477,Z2748,Z3972⟩,⟨(R Z593 u92 92),(R u37 Z1906 37),(R (R Z3104 u92 92) u122 122),Z4149⟩,⟨(R u65 Z856 65),(R Z2271 u100 100),Z3333,(R u65 Z856 65)⟩,⟨Z1127,Z2484,Z3763,Z1127⟩⟩,⟨⟨(R u65 Z428 65),(R Z1547 u96 96),Z2803,Z4014⟩,⟨Z652,Z2057,(R u121 Z3144 121),Z652⟩,⟨(R u84 Z903 84),Z2347,Z3454,(R u84 Z903 84)⟩,⟨(R u32 Z1184 32),Z2541,Z3830,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1331,(R Z2642 u123 123),Z3879⟩,⟨Z483,(R Z1603 u96 96),Z2865,Z4046⟩,⟨(R u71 Z749 71),(R Z2164 u122 122),(R (R Z3236 u59 59) u64 64),(R u71 Z749 71)⟩,⟨(R u84 Z1009 84),Z2385,Z3635,(R u84 Z1009 84)⟩⟩,⟨⟨Z290,(R u28 Z1397 28),(R u84 Z2686 84),Z3953⟩,⟨(R Z544 u67 67),(R (R Z1760 u97 97) u100 100),(R u57 Z2928 57),Z4134⟩,⟨Z799,(R Z2222 u123 123),Z3302,Z799⟩,⟨Z1076,(R (R Z2456 u44 44) u64 64),Z3716,Z1076⟩⟩,⟨⟨(R u71 Z365 71),(R Z1498 u89 89),Z2766,Z3976⟩,⟨(R Z598 u92 92),(R u101 Z1932 101),(R u57 Z3111 57),Z4155⟩,⟨Z873,(R u101 Z2310 101),Z3341,Z873⟩,⟨(R u7 Z1149 7),Z2488,Z3778,(R u7 Z1149 7)⟩⟩,⟨⟨Z444,Z1553,Z2811,Z4025⟩,⟨Z690,(R u57 Z2070 57),Z3158,Z690⟩,⟨Z907,Z2361,Z3528,Z907⟩,⟨Z1198,(R Z2565 u58 58),Z3854,Z1198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u84 Z1215 84),(R Z2589 u122 122),Z3862⟩,⟨Z469,(R u32 Z1560 32),Z2824,Z4030⟩,⟨(R u7 Z710 7),(R u121 Z2102 121),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u7 Z710 7)⟩,⟨(R u84 Z945 84),Z2368,Z3568,(R u84 Z945 84)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1340 u92 92) u122 122),Z2648,Z3884⟩,⟨Z488,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2889,(R (R Z4105 u36 36) u100 100)⟩,⟨(R u32 Z770 32),Z2170,(R Z3259 u123 123),(R u32 Z770 32)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2401,Z3663,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u32 (R u28 Z1406 28) 32),(R u101 Z2729 101),Z3958⟩,⟨(R Z568 u44 44),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4139⟩,⟨(R u1 Z823 1),Z2256,Z3319,(R u1 Z823 1)⟩,⟨(R Z1102 u30 30),Z2463,Z3752,(R Z1102 u30 30)⟩⟩,⟨⟨Z386,Z1534,Z2781,Z4001⟩,⟨Z626,(R u101 Z1939 101),(R u57 Z3124 57),Z4167⟩,⟨(R u84 Z891 84),Z2330,Z3382,(R u84 Z891 84)⟩,⟨(R u71 Z1167 71),(R u121 Z2516 121),Z3786,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u84 Z1227 84),Z2594,Z3868⟩,⟨Z476,Z1591,Z2843,Z4034⟩,⟨(R u71 Z736 71),Z2117,(R Z3207 u122 122),(R u71 Z736 71)⟩,⟨Z958,Z2374,Z3614,Z958⟩⟩,⟨⟨Z261,Z1384,Z2674,Z3941⟩,⟨Z523,(R (R Z1734 u33 33) u36 36),Z2909,(R (R Z4109 u36 36) u100 100)⟩,⟨(R u32 Z777 32),Z2197,Z3291,(R u32 Z777 32)⟩,⟨Z1030,Z2414,Z3690,Z1030⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1469 u30 30),(R u101 Z2740 101),Z3963⟩,⟨Z579,(R u101 Z1892 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4144⟩,⟨(R u65 Z843 65),Z2265,Z3327,(R u65 Z843 65)⟩,⟨Z1123,Z2468,Z3759,Z1123⟩⟩,⟨⟨(R u65 Z418 65),Z1544,Z2793,Z4010⟩,⟨Z637,Z2031,(R u121 Z3138 121),Z637⟩,⟨Z899,Z2342,Z3390,Z899⟩,⟨(R u71 Z1174 71),(R u121 Z2529 121),Z3827,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1288,(R Z2620 u59 59),Z3876⟩,⟨Z480,Z1597,(R Z2856 u103 103),Z4043⟩,⟨(R u71 Z745 71),Z2145,(R (R Z3232 u59 59) u64 64),(R u71 Z745 71)⟩,⟨(R u84 Z1000 84),Z2379,Z3618,(R u84 Z1000 84)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u84 Z2680 84),(R (R Z3948 u36 36) u100 100)⟩,⟨Z538,Z1757,(R u57 Z2924 57),(R (R Z4113 u36 36) u100 100)⟩,⟨Z791,(R Z2217 u123 123),Z3296,Z791⟩,⟨Z1058,(R Z2432 u103 103),Z3710,Z1058⟩⟩,⟨⟨(R u7 Z343 7),(R Z1494 u89 89),Z2753,Z3973⟩,⟨(R Z595 u92 92),(R u37 Z1907 37),Z3105,Z4150⟩,⟨(R Z859 u89 89),(R Z2273 u100 100),Z3335,(R Z859 u89 89)⟩,⟨Z1128,Z2485,Z3764,Z1128⟩⟩,⟨⟨(R u65 Z431 65),(R Z1548 u96 96),Z2806,Z4015⟩,⟨(R Z675 u30 30),(R (R Z2060 u100 100) u103 103),(R u121 Z3149 121),(R Z675 u30 30)⟩,⟨(R u84 Z904 84),Z2348,Z3458,(R u84 Z904 84)⟩,⟨(R u32 Z1191 32),Z2557,Z3833,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2644 u123 123),Z3880⟩,⟨Z484,(R Z1604 u96 96),Z2869,Z4047⟩,⟨(R u71 Z751 71),(R Z2166 u122 122),Z3246,(R u71 Z751 71)⟩,⟨(R u84 Z1012 84),Z2388,Z3644,(R u84 Z1012 84)⟩⟩,⟨⟨Z291,(R u28 Z1398 28),(R u84 Z2688 84),Z3954⟩,⟨Z546,(R (R Z1761 u97 97) u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4135⟩,⟨Z802,Z2250,Z3304,Z802⟩,⟨Z1079,(R (R Z2458 u44 44) u64 64),Z3718,Z1079⟩⟩,⟨⟨(R u71 Z366 71),(R Z1499 u89 89),Z2768,Z3977⟩,⟨Z602,(R u101 Z1933 101),(R u57 Z3112 57),Z4158⟩,⟨Z882,(R u101 Z2311 101),Z3351,Z882⟩,⟨(R u71 Z1158 71),(R u57 Z2490 57),Z3780,(R u71 Z1158 71)⟩⟩,⟨⟨Z447,(R u32 Z1554 32),Z2813,Z4026⟩,⟨Z699,(R u57 Z2074 57),(R (R Z3179 u58 58) u64 64),Z699⟩,⟨Z909,Z2362,Z3531,Z909⟩,⟨(R u32 Z1202 32),(R Z2566 u58 58),Z3858,(R u32 Z1202 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487461 ok2487461)
