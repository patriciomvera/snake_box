import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2295879 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 8389369933) (lf 17314234372) (lf 17314234372)) (node (lf 1279072873855795212) (lf 1657386792527724592) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 3557187603) (lf 3522841) (lf 3557187603) (lf 3557187603)) (node (lf 100344827939109294114897932) (lf 3539313) (lf 100344827939109294114897932) (lf 100344827939109294114897932))) (node (node (lf 1425552) (lf 140202833862871) (lf 1425552) (lf 1425552)) (node (lf 53330676293649) (lf 8389615723) (lf 53330676293649) (lf 53330676293649)) (node (lf 139100906021045) (lf 3408193) (lf 139100906021045) (lf 139100906021045)) (node (lf 132505178579089) (lf 3383707) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 1677893651) (lf 196820501119046) (lf 1677893651) (lf 1677893651)) (node (lf 15570641032) (lf 139104060407996) (lf 15570641032) (lf 15570641032)) (node (lf 21475369008) (lf 3211601) (lf 21475369008) (lf 21475369008)) (node (lf 1531274456545656852) (lf 1638472) (lf 1531274456545656852) (lf 1531274456545656852))) (node (node (lf 1261025489527668744) (lf 139104396091597) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 11216124835161333678096) (lf 3350935) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839069255) (lf 3514795) (lf 5839069255) (lf 5839069255)) (lf 119311441666201))) (node (node (node (lf 40134926082057) (lf 123709890928845) (lf 40134926082057) (lf 40134926082057)) (node (lf 1318945) (lf 1085497268139327664) (lf 1318945) (lf 1318945)) (node (lf 169328347856916) (lf 3309867) (lf 169328347856916) (lf 169328347856916)) (node (lf 13758931085) (lf 3252619) (lf 13758931085) (lf 13758931085))) (node (node (lf 5435957257) (lf 1585320401457250336) (lf 5435957257) (lf 5435957257)) (node (lf 123708011454609) (lf 8523833435) (lf 123708011454609) (lf 123708011454609)) (node (lf 16980123837) (lf 3547567) (lf 16980123837) (lf 16980123837)) (node (lf 5839167571) (lf 3506559) (lf 5839167571) (lf 5839167571))) (node (node (lf 1677893637) (lf 16108036264) (lf 1677893637) (lf 1677893637)) (node (lf 15839133836) (lf 1720444884832141422) (lf 15839133836) (lf 15839133836)) (node (lf 175926222913568) (lf 3424597) (lf 175926222913568) (lf 175926222913568)) (node (lf 120960574849172) (lf 138553498501216) (lf 120960574849172) (lf 120960574849172))) (node (node (lf 153933775577096) (lf 1957999) (lf 153933775577096) (lf 153933775577096)) (node (lf 106114751783081) (lf 3547567) (lf 106114751783081) (lf 106114751783081)) (node (lf 1477224663142154308) (lf 3457381) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 123709622395033))) (node (node (node (lf 110512261177481) (lf 1135028616763703500) (lf 110512261177481) (lf 110512261177481)) (node (lf 2214797329) (lf 1007699) (lf 2214797329) (lf 2214797329)) (node (lf 1540277) (lf 3424565) (lf 1540277) (lf 1540277)) (node (lf 62127843418185) (lf 3375485) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 10805715085) (lf 1013431976714698912) (lf 10805715085) (lf 10805715085)) (node (lf 2751766533) (lf 208915598884972) (lf 2751766533) (lf 2751766533)) (node (lf 1581231) (lf 3424585) (lf 1581231) (lf 1581231)) (node (lf 5839151123) (lf 1245208) (lf 5839151123) (lf 5839151123))) (node (node (lf 3556941829) (lf 7449960491) (lf 3556941829) (lf 3556941829)) (node (lf 1450159) (lf 14093884496544902529118) (lf 1450159) (lf 1450159)) (node (lf 5704851525) (lf 3424599) (lf 5704851525) (lf 5704851525)) (lf 1540295950055694406)) (node (node (lf 88520954912905) (lf 8523735147) (lf 88520954912905) (lf 88520954912905)) (node (lf 16174686377) (lf 3326221) (lf 16174686377) (lf 16174686377)) (node (lf 8560262142083443769540) (lf 3424615) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 68725987057755))) (node (node (node (lf 1207006482650996740) (lf 69825498701855) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 6509830161) (lf 1040503) (lf 6509830161) (lf 6509830161)) (node (lf 1414197357163462698) (lf 3359035) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 62128917192721) (lf 3473789) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 14027071633) (lf 23891640388) (lf 14027071633) (lf 14027071633)) (node (lf 26940786663433) (lf 16980476124) (lf 26940786663433) (lf 26940786663433)) (node (lf 2089135) (lf 3293515) (lf 2089135) (lf 2089135)) (node (lf 1531274456545771588) (lf 1523770) (lf 1531274456545771588) (lf 1531274456545771588))) (node (node (lf 12080840853) (lf 8389533805) (lf 12080840853) (lf 12080840853)) (node (lf 35737416572945) (lf 3195139) (lf 35737416572945) (lf 35737416572945)) (node (lf 117111747322053) (lf 3318163) (lf 117111747322053) (lf 117111747322053)) (lf 119311441764553)) (node (node (lf 2214813709) (lf 62129856946225) (lf 2214813709) (lf 2214813709)) (node (lf 106114751733905) (lf 3293455) (lf 106114751733905) (lf 106114751733905)) (node (lf 181426532859980) (lf 3309933) (lf 181426532859980) (lf 181426532859980)) (lf 68725987057749)))) (node (node (node (node (lf 1409392645) (lf 123709890978005) (lf 1409392645) (lf 1409392645)) (node (lf 1279072873855746060) (lf 1085498367919587536) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 3959840787) (lf 3490077) (lf 3959840787) (lf 3959840787)) (node (lf 14027432133) (lf 3359091) (lf 14027432133) (lf 14027432133))) (node (node (lf 1187857) (lf 139652943790294) (lf 1187857) (lf 1187857)) (node (lf 106113677861009) (lf 8389615707) (lf 106113677861009) (lf 106113677861009)) (node (lf 16980091067) (lf 3440961) (lf 16980091067) (lf 16980091067)) (node (lf 132506252353737) (lf 3408255) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 46730922074131) (lf 196820501119014) (lf 46730922074131) (lf 46730922074131)) (node (lf 127555161366664) (lf 139104060407996) (lf 127555161366664) (lf 127555161366664)) (node (lf 21475368992) (lf 3342673) (lf 21475368992) (lf 21475368992)) (node (lf 120960776315076) (lf 1736788) (lf 120960776315076) (lf 120960776315076))) (node (node (lf 1261025489527668744) (lf 16980517101) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 11879702697) (lf 3449251) (lf 11879702697) (lf 11879702697)) (node (lf 179226167279687) (lf 3375461) (lf 179226167279687) (lf 179226167279687)) (lf 123709622493385))) (node (node (node (lf 9740061028098951421956) (lf 139103322218709) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 2214846489) (lf 1007735) (lf 2214846489) (lf 2214846489)) (node (lf 1387137825643986964) (lf 3309873) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15906611405) (lf 3449251) (lf 15906611405) (lf 15906611405))) (node (node (lf 3288604689) (lf 1585320401323032608) (lf 3288604689) (lf 3288604689)) (node (lf 105563922038928) (lf 8523833403) (lf 105563922038928) (lf 105563922038928)) (node (lf 16980091061) (lf 3227975) (lf 16980091061) (lf 16980091061)) (node (lf 6107603027) (lf 3539327) (lf 6107603027) (lf 6107603027))) (node (node (lf 3556974613) (lf 15638003880) (lf 3556974613) (lf 3556974613)) (node (lf 129754989985932) (lf 1720444884832141406) (lf 129754989985932) (lf 129754989985932)) (node (lf 106115489988768) (lf 3490133) (lf 106115489988768) (lf 106115489988768)) (node (lf 12618104422856248672326) (lf 1966192) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 1261025489527668744) (lf 69826572574827) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 132503030849705) (lf 3178761) (lf 132503030849705) (lf 132503030849705)) (node (lf 1477220814650114056) (lf 3506533) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 1008925627905638600))) (node (node (node (lf 110512261243017) (lf 1826911) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362346521) (lf 1007667) (lf 4362346521) (lf 4362346521)) (node (lf 12617949332) (lf 3473717) (lf 12617949332) (lf 12617949332)) (node (lf 62128917192777) (lf 3391869) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 10805715081) (lf 1013431976446263456) (lf 10805715081) (lf 10805715081)) (node (lf 3557072901) (lf 208915598884956) (lf 3557072901) (lf 3557072901)) (node (lf 2089153) (lf 3457353) (lf 2089153) (lf 2089153)) (node (lf 1744981) (lf 1376296) (lf 1744981) (lf 1744981))) (node (node (lf 5704687637) (lf 1941613) (lf 5704687637) (lf 5704687637)) (node (lf 1450033) (lf 17114718431) (lf 1450033) (lf 1450033)) (node (lf 4899512325) (lf 3473751) (lf 4899512325) (lf 4899512325)) (lf 12618104422856248672326)) (node (node (lf 3959676955) (lf 8523735087) (lf 3959676955) (lf 3959676955)) (node (lf 12953460881) (lf 3162383) (lf 12953460881) (lf 12953460881)) (node (lf 7969930299079227113608) (lf 3457383) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 6510321755))) (node (node (node (lf 13691388045) (lf 69825364451415) (lf 13691388045) (lf 13691388045)) (node (lf 6510092321) (lf 8523800663) (lf 6510092321) (lf 6510092321)) (node (lf 1414197357163462682) (lf 3522875) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 12396716465226405969936) (lf 3506557) (lf 12396716465226405969936) (lf 12396716465226405969936))) (node (node (lf 14027202705) (lf 23891640356) (lf 14027202705) (lf 14027202705)) (node (lf 1333091880732491784) (lf 16980476092) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 139650863153326) (lf 3342667) (lf 139650863153326) (lf 139650863153326)) (node (lf 1531274456545771540) (lf 1572928) (lf 1531274456545771540) (lf 1531274456545771540))) (node (node (lf 14228324501) (lf 68727060930637) (lf 14228324501) (lf 14228324501)) (node (lf 62126769446953) (lf 3227907) (lf 62126769446953) (lf 62126769446953)) (node (lf 13691846853) (lf 3375457) (lf 13691846853) (lf 13691846853)) (lf 119311441764505)) (node (node (lf 6241394715) (lf 62129856716849) (lf 6241394715) (lf 6241394715)) (node (lf 132503030800529) (lf 3408153) (lf 132503030800529) (lf 132503030800529)) (node (lf 1786060) (lf 3375473) (lf 1786060) (lf 1786060)) (lf 6510321749)))) (node (node (node (node (lf 1122313) (lf 139103322218715) (lf 1122313) (lf 1122313)) (node (lf 6375612447) (lf 1085498367919390896) (lf 6375612447) (lf 6375612447)) (node (lf 1482805) (lf 3522845) (lf 1482805) (lf 1482805)) (node (lf 14832738501) (lf 3391859) (lf 14832738501) (lf 14832738501))) (node (node (lf 3288473613) (lf 1843297) (lf 3288473613) (lf 3288473613)) (node (lf 123705863905425) (lf 8389615675) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953559221) (lf 3506497) (lf 12953559221) (lf 12953559221)) (node (lf 123709085524113) (lf 3441023) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 3556941843) (lf 132506789159081) (lf 3556941843) (lf 3556941843)) (node (lf 163834346455083) (lf 2089087) (lf 163834346455083) (lf 163834346455083)) (node (lf 175926222913568) (lf 3375445) (lf 175926222913568) (lf 175926222913568)) (node (lf 990910679573102740) (lf 1753174) (lf 990910679573102740) (lf 990910679573102740))) (node (node (lf 153933775577108) (lf 16175177933) (lf 153933775577108) (lf 153933775577108)) (node (lf 12953460911) (lf 3482023) (lf 12953460911) (lf 12953460911)) (node (lf 1638599) (lf 3391845) (lf 1638599) (lf 1638599)) (lf 123709622493337))) (node (node (node (lf 92919001391241) (lf 139103322218701) (lf 92919001391241) (lf 92919001391241)) (node (lf 4362346527) (lf 974931) (lf 4362346527) (lf 4362346527)) (node (lf 1387137825643986964) (lf 3375413) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8707854109071898083468) (lf 3187075) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 5436088337) (lf 1013431976714764496) (lf 5436088337) (lf 5436088337)) (node (lf 29139809902597) (lf 2072701) (lf 29139809902597) (lf 29139809902597)) (node (lf 1581243) (lf 3375433) (lf 1581243) (lf 1581243)) (node (lf 5704933395) (lf 116558433779736) (lf 5704933395) (lf 5704933395))) (node (node (lf 5704458261) (lf 7449976939) (lf 5704458261) (lf 5704458261)) (node (lf 3288719403) (lf 1720444884832075870) (lf 3288719403) (lf 3288719403)) (node (lf 1613893) (lf 3539285) (lf 1613893) (lf 1613893)) (node (lf 1540295950055694418) (lf 2064508) (lf 1540295950055694418) (lf 1540295950055694418))) (node (node (lf 10268876937) (lf 8523751535) (lf 10268876937) (lf 10268876937)) (node (lf 132504104607919) (lf 3227913) (lf 132504104607919) (lf 132504104607919)) (node (lf 1477224663142154248) (lf 3539301) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 14967087323))) (node (node (node (lf 92369178460297) (lf 69825498701915) (lf 92369178460297) (lf 92369178460297)) (node (lf 6509830169) (lf 679987) (lf 6509830169) (lf 6509830169)) (node (lf 1482900) (lf 3506485) (lf 1482900) (lf 1482900)) (node (lf 53331750363153) (lf 3416479) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 14026940553) (lf 1013430876934635680) (lf 14026940553) (lf 14026940553)) (node (lf 3154452519) (lf 1711436586065690716) (lf 3154452519) (lf 3154452519)) (node (lf 1532079) (lf 3195211) (lf 1532079) (lf 1532079)) (node (lf 46734814781461) (lf 123157382692916) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 46732801122309) (lf 68727060930667) (lf 46732801122309) (lf 46732801122309)) (node (lf 35737416622121) (lf 17114710238) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704884293) (lf 3490135) (lf 5704884293) (lf 5704884293)) (lf 122060287959238)) (node (node (lf 3959644179) (lf 140203907735727) (lf 3959644179) (lf 3959644179)) (node (lf 16174817457) (lf 3211535) (lf 16174817457) (lf 16174817457)) (node (lf 8560262138234951729288) (lf 3506535) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 68725718605909))) (node (node (node (lf 148437157003280) (lf 69825364418591) (lf 148437157003280) (lf 148437157003280)) (node (lf 35736342700049) (lf 974935) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953559227) (lf 3350935) (lf 12953559227) (lf 12953559227)) (node (lf 12396716473473078755344) (lf 3539325) (lf 12396716473473078755344) (lf 12396716473473078755344))) (node (node (lf 3422724115) (lf 23891312676) (lf 3422724115) (lf 3422724115)) (node (lf 11812544648) (lf 16980345020) (lf 11812544648) (lf 11812544648)) (node (lf 1581121) (lf 3490125) (lf 1581121) (lf 1581121)) (node (lf 1531270608053633044) (lf 116561655005256) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 1761433) (lf 8389501005) (lf 1761433) (lf 1761433)) (node (lf 62126769446929) (lf 3252619) (lf 62126769446929) (lf 62126769446929)) (node (lf 14228750533) (lf 3408225) (lf 14228750533) (lf 14228750533)) (lf 123709622509769)) (node (node (lf 6241345557) (lf 1657386792662171696) (lf 6241345557) (lf 6241345557)) (node (lf 132504104607889) (lf 3424537) (lf 132504104607889) (lf 132504104607889)) (node (lf 5436448837) (lf 3408241) (lf 5436448837) (lf 5436448837)) (lf 8389402717)))) (node (node (node (node (lf 22541666164741) (lf 139103053766869) (lf 22541666164741) (lf 22541666164741)) (node (lf 6375596059) (lf 1085498367650955440) (lf 6375596059) (lf 6375596059)) (node (lf 169328347856932) (lf 3457321) (lf 169328347856932) (lf 169328347856932)) (node (lf 15906480325) (lf 3539315) (lf 15906480325) (lf 15906480325))) (node (node (lf 5435957261) (lf 1585320401457348640) (lf 5435957261) (lf 5435957261)) (node (lf 123708011454617) (lf 8523833451) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472885) (lf 3522881) (lf 139101174472885) (lf 139101174472885)) (node (lf 132506252353681) (lf 3473791) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 46732801122323) (lf 16108036296) (lf 46732801122323) (lf 46732801122323)) (node (lf 15839232176) (lf 14093884496544902529118) (lf 15839232176) (lf 15839232176)) (node (lf 175926222913568) (lf 3391829) (lf 175926222913568) (lf 175926222913568)) (node (lf 120960776315028) (lf 1835104) (lf 120960776315028) (lf 120960776315028))) (node (node (lf 153933305774088) (lf 16980484301) (lf 153933305774088) (lf 153933305774088)) (node (lf 16174686383) (lf 3514795) (lf 16174686383) (lf 16174686383)) (node (lf 1753287) (lf 3424613) (lf 1753287) (lf 1753287)) (lf 119311307448473))) (node (node (node (lf 110511187435657) (lf 139103053717709) (lf 110511187435657) (lf 110511187435657)) (node (lf 53330676293663) (lf 974899) (lf 53330676293663) (lf 53330676293663)) (node (lf 169328347742228) (lf 3391797) (lf 169328347742228) (lf 169328347742228)) (node (lf 1712209) (lf 3219847) (lf 1712209) (lf 1712209))) (node (node (lf 5436219409) (lf 1013431976714764448) (lf 5436219409) (lf 5436219409)) (node (lf 3557105701) (lf 1711436586065690716) (lf 3557105701) (lf 3557105701)) (node (lf 12953542831) (lf 3408201) (lf 12953542831) (lf 12953542831)) (node (lf 6107619411) (lf 123155503644696) (lf 6107619411) (lf 6107619411))) (node (node (lf 46732801155093) (lf 7315742763) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468971) (lf 1720444884563640414) (lf 7449468971) (lf 7449468971)) (node (lf 5167980613) (lf 3359063) (lf 5167980613) (lf 5167980613)) (node (lf 1540295949585891398) (lf 2080894) (lf 1540295949585891398) (lf 1540295949585891398))) (node (node (lf 14563877013) (lf 69826572574767) (lf 14563877013) (lf 14563877013)) (node (lf 11879653521) (lf 3195149) (lf 11879653521) (lf 11879653521)) (node (lf 1477224663142137864) (lf 3359079) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 1810525))) (node (node (node (lf 109961364504713) (lf 69825498701911) (lf 109961364504713) (lf 109961364504713)) (node (lf 4362346513) (lf 1666398940255895602) (lf 4362346513) (lf 4362346513)) (node (lf 12617949332) (lf 3522869) (lf 12617949332) (lf 12617949332)) (node (lf 62127843385361) (lf 3441021) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 11879587985) (lf 7315431461) (lf 11879587985) (lf 11879587985)) (node (lf 1384489) (lf 208915598770268) (lf 1384489) (lf 1384489)) (node (lf 2089147) (lf 3244363) (lf 2089147) (lf 2089147)) (node (lf 51132995510293) (lf 1474612) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 117110136316053) (lf 8389501035) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446959) (lf 3162371) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704818693) (lf 3539287) (lf 5704818693) (lf 5704818693)) (lf 123709622509781)) (node (node (lf 6107389979) (lf 1974385) (lf 6107389979) (lf 6107389979)) (node (lf 16174686353) (lf 3244303) (lf 16174686353) (lf 16174686353)) (node (lf 8560262142083443769480) (lf 3539303) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8389369947))) (node (node (node (lf 1433745) (lf 140202833862875) (lf 1433745) (lf 1433745)) (node (lf 53330676293657) (lf 8523849851) (lf 53330676293657) (lf 53330676293657)) (node (lf 12685107381) (lf 3375425) (lf 12685107381) (lf 12685107381)) (node (lf 132506252353741) (lf 3359103) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 1220629) (lf 195720318058532) (lf 1220629) (lf 1220629)) (node (lf 15570698409) (lf 139104060407996) (lf 15570698409) (lf 15570698409)) (node (lf 175926222913568) (lf 3178833) (lf 175926222913568) (lf 175926222913568)) (node (lf 12544200348022960848916) (lf 131954818023496) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 1253401) (lf 13429788193594314408012) (lf 1253401) (lf 1253401)) (node (lf 11216124826914795094032) (lf 3326211) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1630279) (lf 3490145) (lf 1630279) (lf 1630279)) (lf 123709622509721)) (node (node (lf 1279072873855795220) (lf 1657386792661942320) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 3959857203) (lf 3490073) (lf 3959857203) (lf 3959857203)) (node (lf 6241787981) (lf 3482023) (lf 6241787981) (lf 6241787981)) (lf 8389369941)))))
set_option maxRecDepth 524288 in
private def p2295879 : Prog := (q (q (ReplayFast.packedGroup 6 0x10ea217c14d085d117605983550002103e0228108850f068c143401f82aa103a00bc01f002d1036165840d044d09f613e82c883e307c415b445585460aca0d0c2130341113600480af0897012c049830f861e043a21dc257066d10a6057823f08760b7a0e4c14d0391095612a82a105610ffe137826b08150fce0d481f908b90e4e1c982b285bb050c16e8068858f0b1c1ae428184b20a021bac29906e90a5e14d826d089908de14b8383062e0d141c8810d046e06fa0c9c19304510dd61368240839b073416642a9854e0aa4205436f86de0d8a1b8c29d08990cf60c582bc858f0d1c0dd429184820dd41b8833d074a072c14882c680930544024439980a6043a024c04f00910cee04a8064852b10a40ad41a186760b52001c0030031023e047814281f70ffc08440eb81f603aa035c14d02e501260578294800f001c024806a81ef03dc0d0846e867709a412042df87ba0e6415842c78536085c16341b984b202bc15883f3020d06d60fc82b3072e10441a48151089611540fa81b904ba095c0d681b5067602c416f41f5835607d424682b2881f07e420782ae891f01cc045807e88a3054422843ed83f20fb2207c40f072d12361cb83490371122e0d681bc891302bc087448782ae02c411e4103820604621bcc2570561038618580e0829305e41bc409d81b202740a4448587d20c02076c0ed0295040e08182da8907036c0a04481813208aa1d3c2ff064a050a06ac0d50281021604282ca86730e9c19c824088ff02cc11e43f182520fc223ec4570802050a1bdc26d05320b1a13ec37b04f90a5611e836d06d60c5c1a5810b052a11221f8c0e502950cae19583f0883702bc11d432b8836050a0b1c32b06aa058c085824106720c4a197c32f02d5115e15583668807036c20143a1809a07ec0dd432f865e05dc11e439585560e3a0bac175029a08f2181c30304750d9e14d8366871f0a6413682c8871b054411e438b82520b0a1c4c1ad03750e1e0258108870b013c084437f83fa026c03f4373826a00841b0c00d06b303bc05e435582020b6a18ec2db04ba0cda178c31d05e105e61ac8178803b0d6400e432b87120caa19ac38f066900061c7800085df0e3c17742f3871a0bca198c38b06610be61ca82f883030d840c0433d86c20d5219cc37f06e50cce1bf8332852f0e1c14b42f9870a0a5a0c0c33d030105e619c8178803b0be400e42f385e6007217bc2f700390ca622b82b285b3013c1f8400185b2000218dc32906350c661d0831881a300dc068447b83ba08b223cc0f701ce008223bc30d07070e841c1437d86fa042223ac3f3021d0dbe1d0836f048111ce10e821b081511c614f82b2846f08dc157446f84ca0a120dac1b5047911b60d481ba82e3057c0b842cf853e0b3a235c289031605ea234c131004105c60a6817081f3116c1f140e981f203a2233c1390041118e0d481ce86230a3c1468462859f0c4416782b288cb0a7c16542d7871a0b5c00042ed87120bb2130c261057101c601980710029118e08483ff03751186152845f83fa0aca19dc33b02f102ee05780ba88bb116421a82b288b70a4c15a836586ca08ea22cc1f90375115e14881ba88ab054411c445382160df614a81ba85030ac41be828081cb03cc072802088a30ac4227c36504710da604a822a86cb0d941b4430184b20ac217ec38b05f90ba6174830085eb0bd400e430f861e01aa226c16104810c1e02b811285cb0b941834337866e05e2210c1510841112e0a881c08893013c0de42ff86c20bfa16ec2dd05f9111e172836904751116027810e869f0e841a7439f806e008207ec39f07420c32075c0eb004103b607e80ed0041110e130817a88830a7c15842cf87160e5a014c16b005205a2166c2cf05160b3221fc2ab023110f61478293059510ee149823d08730f7c0834437815e0eda21ac39706930e2c1a4443385260aca19ac33502f10c0e12982b885cf0b9c181443181fe0432097c12f00410d9e10b82ca85c70b8c1b3823c885f08f41b482e50626043a08bc12b022d10b620d810e8587098c161442b81e2098c1444429830e061415c442784c60ae2212c1ff08470a94159436586fe0e62182c05b02290346068802083070ba418240e981d200820bbc39506c905760bb817503060572210c1a90379107e0ff82b4883b042c18982e506d208f220dc3d1064110660928110882f04ac0884415834605da0f3c1e70785104e0d1823488230e2c1b3440f85c60d240e041e183c20f12206c40706b5102e00e817905ea0e3c19a44098416071a1afc36106bd0e4e1138393072a0d721bec3e906f90dee203837a880310041cf437187160dc2203c3a1073d10161b8838b0749100e0498148839b07341d2835187160d42200c3a1063d0c5e1748316861f0c3c1ca82fa87ff0d2c18a43fd83fe0aca1c1c383052d0fee04d814287f303fc057810687ef027c0a143f581fe0ad408483f387aa0e5a1a5c2e706950fc607f810887df080c104817a87d70fac0a143ed813e050c15983eb86420fa61ca839287cf024c0a143e587420dba16ec38b06450b6e00082dd05b50f8e08383e184760f7e18983dd86fe0da21edc0ff020d0c9e1748326868f0e541a343d9800205e416d8389066d0f5e10582b887ab0b8c18843d3854a0ac2170c1a701f60a1a16fc00105c20b7a1e8c395061d) (q (ReplayFast.packedGroup 6 0xf12017c1230371000604d8217026a0ee415580ff08ae10341d583a307520c9c18b831b05f20d7c0a2811b087e06c4114807300fa0334017810d05ea02cc0004135826a0d64010409980aa01741e280b701320f020c9c1ff022e0e74238408f81fe023a0bfc29307c5041e0a1831f0642101c1e8843d020d015602a83c6822f0c9c18b811702430a6c080840e822f0354158814280ab01541dd40e383fa0e2202ac0550772017413583c480ab015407180570766026c0bf40e380ba0f14143803d00ba0ecc02a81b30242038a02ac055007e01741e2846f0785015602a805d07860f340e983c480ab015408b83b680ab041402e8055078905fe1db803f02860c841e880ef886e043a06fc0df0745038e04d814306420c940bb835f078a0f0c04d8217044e07bc0e2814d086e08f206fc3e9032d00f601e83ce814302f407180ef004100f61e3803d00de045201ec3bb007a02dc05083c303ce076c1e083c50133058410b81d106a20e9404d8217032a05840e88357069e0d6c0f9809902fe0c9c16582cd028a0a9c13981790616037a050c1b3051e06cc02e81ea807b0f3c1dd83c7007a02841458193050f085c14383cc832702840c9428b8786078602b811683270f140ed83c28143028405681d30799028601e80ad042e06a409580a0815b01741e240a1822600fc163403d877600f41e3408f88ee0f6a01ec3b703260f3c01e83c3079a076c14583c4807b0ecc1e6829f03a607e40f0847107820e441ce83970736101c193834906be102404780a1007a0bd417b80ad08520bac0d6845883270f3c170809b03ce0f0c1e081db078a085c0c9847d0771064e156812303250b8604d81fb00a60b0c190814285870f441a3837c856f0aac07f8382856b07ec029846c8133026420942b1811a025c17b429b8852014214ac053091101460288106851f078402ac21700a906f60d481bc8517085c143c09b03b909ae1fd840108ad064e0a1832506be089c0c981ef0585077614f826a80ab0edc1e181a903b900f614f81f905660e7418b8391080e041c087803d00aa000417a821908c9030e0f280c283bb014c16341d986ca0ac2051c0a3004106f60a880af071a0dac1a58053037906ee132817a82170ae41518294806f00dc1d8805d0921003e007802080b304cc1e7403783760a641e784910442042c146828b051e01641e6803707860e1418a83d506960e5c22482b707820f2c0ee8245034608b40f782b504a603c41444037850e01640dd8299079e1244110810b0366075c18181d904ea09140d18021006e080c116428780b20f340dd8299079e042c146828f050e0f0c1c2831507aa0d2c1cb8449056e0f041e5824505350a1e02c81bb05320f3c08581b3060607640758245050d07661e6828f03b101660dd8299079e1244110805f020a0a3414780590786119c1c28315069611241e081dd034a08b4106820502f50a6e170846683b30c041e541bb888e04cc0dd415982b205ea0ddc04b078e0eec04f828f02120c5417f80648217042c099844683730af419e849280b3016414d410b82160f341d981d9088e06e41e58387009e012418883c103de06ea1c3c10b079a0ecc0ec81b90796111c18183c303c6068c14e83c504420fbc11643038786059414e83c5044211aa0ddc1a3053a0f14110847a82170ecc0ec8105086e0a3c1c383c3009e042c18983dd051a0c541a5830303750e1e14783d7070e041a0ecc1d9020a0a3414783b3078e0f0c02784370742042a0ecc3b303b20f1c1e68105051e10dc08383d5072e117a0ecc3b303b204141dd83c1001210dc22541d9876612440ec8105086e10d42404493840e05ea248c29d0789111e14c83ce807707e401d43878626094c223430383de0c0a061c20b01850c0618083d5070d0c061458397060112360e1826702b5117e145845e886b081c14ac20f02f5030e14a81c2807710d422c4035806a00ec0614481851e070c24081c6859f0b3c0834481807e053420e43a1862a0d2c1d041b985160a3c0dc417f844e05fc11442c3879a0b0c1e5444982a21122160c123058111fe09182ba8867048c15e4199833212020e5c16103950ade12c843284b7096c10082b680a30144087446f8352085c1634435886a0aba090c121022511ae0eb81d487bf02bc20d83df07b510e60578439083509b613683ce85d7011c00042d785ae0baa22ac4370765114e1e5825907990d9e14f8366847f096411f433d867a0aea219c28b05610e261e883e908660422028c05106a906ee02781ba8087010c1c4444f868e114a214c0ad05b50a8e10382b883a707e414f82b30722101c1b341af835e074a0e7c29d039d07d615181f4839f05840d48151047a0d8c1a781ce8523054c23f422b84b210a201bc1a7046608b401b846a832b09b414840a1832a02841154413832a08a21d6c44f05690b7e12c82df0759102614c827305910b1e04d81fb058d07360d4829d042e09b40e643ad84b208ea163c2c7044d0a6e0eb840883a70d3c14d821b03a50e4e208823a850307fc236427d80a6012c1d6426b83fa0e4a0cbc29f08bd064614f829b04b209f4135826f05620a041c88191032e101c23982ca8523058414d821705210de60f18412842b0a841bc41f383e60854113443b83ee1152022c10f020e0114028829308660b6c15881f70402) (ReplayFast.packedGroup 6 0x1540a1832305fa0edc025806480ab045401f8093014200141d38060809f02cc16d4029809a0a0200bc09302860c8c17e81b68017099c15c4007868e0fa41944001802e0edc000809300960cac1dc8007005e002a00bc0070016004e09581b8801700041e18013076e00dc09e82c5000e013c03c83cb002e068c005844507aa0c8c18683e5012604fc22580d3006e098c1448285048a09a412180b90765004e1e18013000e0f0c03c8029079500ae0af8172801710dc00583b280270a64089400780020f340038013076d001e1e68017000203f41dc800707660f9c0158054800f0f3407e83b9053e000404983e7063e0c841918319080e0fa417e847108760854100833702f20c2400340558796091407880be804b00940414051832e012c23a40078812001c062810280570aac2428320802f005c01581b9005601541db8037002e0b1409e83c3028a01e40a483ca805701541db805100550156088812b002d00ae1dc802b000101460918016805304ac0a44017800200a4028805f058a04f409d8017014100a61e680fd076e0004009c029002501461d983c10002024c00482dc808f0bcc19f819c8057024c025832a805302cc049804b02860c841e883e90212110410a843b02020c72009c093009610b40a1400b848a10aa000c00100aa004c1e58029076210dc06083b2800301541d883b7006e0b1409e8001001600ac00983cb01e2011c1f78055076e0ec401b82c5027a000400581e50385011e0c4815b030e0322015c05508aa00a2009c02900aa00ac21b8013076500ae1d88055076e00dc162813d0002002c0f2802b0416123416083b905560f0402e81b1078900ae02a83b7005210dc1e0827707620f34229844107220e5c20383310822017403d83c4805300a401580138762004c050402980aa0edc015800b006e0b1409e83b1000200a410581e5008e0f2c0d18379045a02241098106808f01541db802b0766002c01b82c5027a0ec400081e501b6045c1c0837706da09dc162826d04920dd413f8099047900ae014800b00aa0edc01b82c5027a0ec40618000805300ac01483b1002601541db8037058a04f4000800b03ca025c1e68055008e0eda015c3c1079a01541db83b100ba00ac1e2404781ae0f2a015c29f006e058402381f70402014410a8045061a0f54203832308ca10240a08143005611ca028c03707220e741cb83e5062e1044120805101d608ea023c471031e0b3c1c8814f02a6116c1aa8257035e0cda014c3b3079a0ec402a83b700e602b2005c3c300f20f2c02a83b7006e0b1409e83b10002011c1e6807d02e20ec403e80b700aa0f0c1db83c102a201741e28161011e0cb41a2836302d600a4066829105ae002a047c03702b9011e03e83c300f20f2c02a83b7006e0b1409e83b10002023c0238013012f051c02e8166808f0ec414f8055076e0f040a8845100ba095c1e281cf0166011c0fa831c811f0ec414f8055076e0f0c03c8037058a04f4000822503d2077c1e083c502a211440ae816103ea097412b832d02d200a419a819480fb01541db83c3076602bc03e8399061a0c4c18c83dd083608f40aa825300f201541db83cd08fe0ee415580ff0236046403b824f011d01f602a83b703260f0a03dc29f006e11941648191043a086c137827b01ba026c17b814f05da08fc059800b02dd01ce14f8037022e0db41ce83ab083608540228465081209741ea8473064601f202ac10500e60ec402a83c280e70a640e583b1015a01ec1dc82ab079a01cc1fe809707220e5c203841105920b2c204827108e6055412e823880f703f41db407980f2013403d83b701de0c7c190840707a20424149838e81df0f9c03c407b80f2017c0d9830480f30a6403c400f801e05ca03cc27701de01e418f8407072a0ee203cc277023e03bc0a08143011a00ac1dc82ab082e0edc07f805302120c3418a8319080e046c164807b00ee01e413c827b07fe05540c0403d806e00f20b1c03702c5073601b8236808f04040234135853a04d20c4c18902b503be1d8837301dd072e20b83b681df047c1d980db02820c841e88417076e014c07741b781260134032411f879a047c1e540d7836e035c1ce41b788a6110208fc29f07fa0e44203838e81fb047c08840d981fa0b6206bc327062e05040a180dd01ae03620d8c38f080a0a5a0cac3410339063e14f82b305c60e5a058c0b105b503e612c80af045603e41f081b7021d05c612281a3085503061228013018105760b0834f08c5052615e82bb040a110a0a3c245082904d60d481ca82270b1409e81b3028a044c1da8001075e051c09581350791051e08982c5027a06cc0a281110769044e162813d036600040a383b1079a0a7c1f6405b80b6044a0a3c417076e051602783ba826b024c039c1ff00e504361e8844e809f0f1c1e181fb00020ec41e383c3009e0b0c07dc32107ed03ae1268336808f011c07d80cc81b3023417a82f708ba0142066c0470915026e1ff82a9059102660c78170811f052412f407d81b2025c0a3407387d611c201ec2a5011d00061e7803d000201b408a403d800200f402ac057022900f6039803d00aa01740b3807d078e0f141e181cd079501f6122815c80e70f1c02a805d00e60f1403e83bd039a0efa03ec195079501ce07580bc80030f1c1dd83b700aa0264009805d0002))) (q (ReplayFast.packedGroup 6 0xd2002c3c300fa00cc02e8004807f0e341e04005878600fc1dd83b7015e0e6418a834b00a6003c18982e507ba0f1421083c10796036c05d800502ce09240ba403f81e60edc1e281bd078100c608e80eb01560184018817b02b209940c64039807e040c0a2817b020e046c01c80aa80cb002c1d8404f81ee05ea01ac033076d00b601681128037006c065402d802a048c14281ed00de019200ac18b02f6005405f804f005a00d41db401580c60f341298083076e015c00a83b8809f018c1e6802d076e094c0f781bb020e013c13e807f00ea0ee201ac107006a0f0a041c18b005a05ec019807d020e0f0a016c125005901f61d88017077501ce053806308d203c409181ed04220334053805908d203c4091805d00df0b14111406d85aa0f3a035c139079d019616983ce80af04dc1e7405583f6015a011c125060d00560f7810700fe014c1e1400b80160f3409e80550046017c00a83ca80ab023c07d402380aa008c201406181be0f3a005c0170786017c00582a30016081c0308433077101861d880ff04a610e402a400b801605ea02bc04d012a020a027c0f301d6029c030402380460c8201fc0dd079d00ce20c8033020a072c1e680fd0772045402b83c303fe02fc1e7842508ce0e5c1a48057078600fc02e83c502ce01b403781a9084206fc03583c0807b074c0564033820a072c1e6811501fa0ee41528057078600fc1f980ac805b049c076401181720ec2007c0bf079e004400a800f020203740bd80d70246045c052818b04ea0344142400f817e0f3c00680b7002205ec06b83c5001e0f04125802d04d204dc0458282805b058403e825308f20a22007c167002205ec06b8015017e0f3c079802d04ea02940a58185001d00b605f83cf001a02bc008817b01ae0f1403183cd026e0ee41ef803d04a606a414283c301ce034c060401580220eec1d88017078601ec1dd8065002200541e0844d076100561dd83b1002e0f0c05780bf079e03ac061811d022e037400a803302ce012c2178172802b02dc1dd80150762005c1e1816702b205ca008c0bf079e0eec06f802d009e0ec400b83c3020e030c008404f817e0f3c06f80f3025e119a016c0bf079e037c01a83c3020e00b40668072805b02fc1e783c1006a0f0c0b280a1009e041c06f83bb0762019400480af061e02240168466809f0f140b08107077600fc02780cd0762019400480af03920cba027c107038d00d601a8053068a0f040a88063079a07fc0e040358782054403183cd00a6013c1e780bf025a00d2027c3c1018a0ec40b28149009e0f12062c0490019018e0318109084d03061cf814a817f00041dd402387a2008a05ec3f90771028e1f88131014500d601a83b88167001405d408f8096038a045c25307be0ee203dc0d302f501e6095813e806b07fc0e0834d062e10c41a48397068a02cc01b82a501fe107c1c1825704ba00d200ec01d01c1008e1f4802280e700e4233406382f6033c130406180c207b4091406181d604ea027c29d02c20d3c1f281a10269002e107800a808707e41a3817707d2010c0f88078808f02dc0064035835a06ac1ec402d81e2047a011c25b0876048412a8336802303ac08b400d876603a40a7800d02aa008c1e183b704fa0ec40088133025a0ee401683cb076e0f3c06c8394805b04a413180c680230edc09683b901fe0f3400880bf006a07bc016401188d2004405e4035848e0e2c1e681ff005b0a941e08151039a0eb420e81ab035a095c12e804e8047053c01180c10799008e0aa83b70766053c074800d076211a4099812d079e0ee40308023015200d408f81130426040c06183c5005a0f0201ac0ef0069008e0fe8023008d0186096813308d2008c0f78047877203fc1e7829f006e108c1c88319080e01cc08c80610592094400e8309018900b603d804b054a00dc0b081d106ae0d4c1a882e906660e9405e8005011e05b40b58063005a05f4045837b008d055620c814e81d30ecc074814f87760194006c3b3001a0eec0008155079d03be077814e82ab0d84233415381e2044a0a7c0f1048d0036074800c800f07fc003400d817a003423440a182060282052c0a5004104be05280ef0245047606180eb022501e603c8239090e05541ec406b81de01aa064c0c90571028606e81d480ff0a941fa4075823a0284054812e808301d4020807e8297035c0894127815211a2088c1270221052606e810103a9051e083817a828b035c06981168073046c01c81168287033c15f4141857a0cf4084817a827f032415e413b81e6029c089408f853a023a030c2ab00c101ce1558072824708cc1e3411f84620f1a08dc22f078d045e11683c6822708d41e340a5814a0f1a054c0a9078d042610283c6820f080c1e340a7814e0f1a081c1d7078d04060ef83c681e707a41e340f1834e0f1a077c1a5078d03ae0d183c681bf087c1e340dd84420f1a06bc19f078d034e10483c6819f08341e340cd83ca0f1a064c20b078d030e0f183c6811b02340a140c1825206e2047c2ab04e6023a03dc21700f5021610c8085044d02e6025833a809f013c19b40a1829603cc097409b83f60da204cc037056d025e06f8366811f0ce4168408784b202bc0bf81d880fb00dc1b7841a80f702540ee40798542095c15740738236021c165406580aa0ec2030c119019e0b2202ac0930766) (q (ReplayFast.packedGroup 5 0x2408883b680130014004800d009a07ec02f80af021a0bec0084009800e0ec41e680030002028c1dd40078012003400281f900060a7c1d8804d001e004c13b81b50566001c1ce839706ba060c1a4809b00aa0704013819b06860bc40ab8018802700241d88005000601340fc800f001a0a7c15683cb08a600ec021828d03560d741d1808503320ffc164400f800a000c14f825d003d0026002803d000500160028009078500160018001077604b40028033001a10dc1db800300020eec05380bd06260f741f883cd004203d401f80f300ba00b2002c00300020eec09683b9001a003c0ff8013076e014c07c80bd00fe0ec418683150626094c12b825d00920d2c1ee80290782000c00083bb015e0f2c07a80eb050a121c04c826903560012009c003001200041dd812500b5003e006800300020eec00780af017a0c4c1ee823b000600041dd8253079a04a40a183f1000600041dd80a901ca006a007c3b7024a05041e64009800602fc00480a7019a00340098015079600c4007401580060a7c011843705bd002620c83b7002e0f2c0048419076e005c03a83b9001a0ec4057804b021e0c4c1ee82e5062a0b9c18683e5006e030c09e80f501d600940f78015050a09a41208243047a057c05a814d02e60074059402581d602bc01b80c3016e047420d823d04a6053414281c504d201c401582408013002420c83b6801300341d883c1001200ba00ec48f003a0244012402f809602bc087831505fe019a00bc00d010e004e1e68129027d003e234807302a5002e0dc83c280070164001400582c60cda001c0470766001400183bb0016005c1e18013076d001600180050786003c0f083b0801f001400183c3076e042c017808a800b003c00283b7052a0c541a582b5015a0ec2001c3b3079a00d41dd8005013e015c1dc8461073a0c9c04e808d01aa00e417a82ef08c20e740c181fd04ae097420580770102000c1bf4039813e07f4230839d0306010419380d5013a023417b80b106ca118201ac3b3079a003c1dd83b7000a00d41ce832707f500d6057804507aa0c8c1fd402d81d600b2018c0d30295001602c8004804303e41e5400f80660ec2002c04707660eec0078021000a00d403c83cc80430eec00780630776003c1d88093000a0f2c01c83c5004209a401883c106e20ddc17480608063030c0758031009d01860048068809f05140a38116804301ac010804f00c201b2018c06100f600c2031c2590762100c19083e907a6015c1dc403580ca0eda007c00f006a0f3403183ca806b00cc1dd8005001e0edc05783cd0192094c1c983230905003e0198035076e003c1e54035810e) (ReplayFast.packedGroup 1 0x3017e00141e681290002002a002c003017e10641db800d000e0ec4002805d012e0f12003c0af000a01440014001800600041dd8007079a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295879 : (runProg 5 (evenMask 217) (s2295879,get4 s2295879 0) p2295879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h22 h27 h28 h30 h44 h50 h52 h58 h60 h64 h66 h73 h92 h113 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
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
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u86 := (R (R (R Z4014 u22 22) u60 60) u124 124)
  have u91 := (R (R (R Z4047 u27 27) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u95 := (R (R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92) u123 123)
  have u75 := (R (R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92) u123 123)
  have u31 := (R u95 Z1553 95)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have u11 := (R u75 Z493 75)
  have u79 := (R u95 (R u75 (R u71 Z748 71) 75) 95)
  have good : Claims4 f s2295879 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R u14 Z2349 14),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R (R u14 Z676 14) u30 30),(R (R Z2885 u52 52) u64 64),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u57 Z1245 57),Z3439,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1931,Z3832,Z1931,Z1931⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),Z2414,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103)⟩,⟨Z778,(R u57 Z3110 57),Z778,Z778⟩,⟨Z1533,Z3615,Z1533,Z1533⟩,⟨Z2053,Z3881,Z2053,Z2053⟩⟩,⟨⟨(R u14 Z441 14),(R (R u51 (R Z2615 u49 49) 51) u52 52),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨(R (R (R Z1020 u82 82) u83 83) u92 92),(R (R Z3209 u122 122) u125 125),(R (R (R Z1020 u82 82) u83 83) u92 92),(R (R (R Z1020 u82 82) u83 83) u92 92)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z3690,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2143 u44 44) u58 58),(R (R Z4111 u60 60) u124 124),(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z567 u11 11) u28 28),Z2793,(R (R Z567 u11 11) u28 28),(R (R Z567 u11 11) u28 28)⟩,⟨(R Z1206 u22 22),Z3328,(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R u51 Z1773 51),Z3763,(R u51 Z1773 51),(R u51 Z1773 51)⟩,Z2258⟩⟩,⟨⟨⟨Z161,Z2366,Z161,Z161⟩,⟨Z758,(R Z2911 u128 128),Z758,Z758⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3524,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u101 Z1938 101),Z3854,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z2460 u44 44) u64 64),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z804,(R u57 Z3117 57),Z804,Z804⟩,⟨(R u86 Z1541 86),Z3620,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u57 Z2067 57),Z3885,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨(R u14 Z451 14),(R (R (R Z2695 u114 114) u115 115) u124 124),(R u14 Z451 14),(R u14 Z451 14)⟩,⟨(R u86 (R (R Z1125 u82 82) u85 85) 86),(R (R Z3233 u31 31) u64 64),(R u86 (R (R Z1125 u82 82) u85 85) 86),(R u86 (R (R Z1125 u82 82) u85 85) 86)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3710,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2168 u105 105) u122 122),Z4151,(R (R Z2168 u105 105) u122 122),(R (R Z2168 u105 105) u122 122)⟩⟩,⟨⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z2806,(R (R (R Z571 u11 11) u28 28) u44 44),(R (R (R Z571 u11 11) u28 28) u44 44)⟩,⟨Z1213,Z3339,Z1213,Z1213⟩,⟨(R (R Z1839 u44 44) u52 52),Z3780,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z2267⟩⟩,⟨⟨⟨Z186,(R Z2380 u78 78),Z186,Z186⟩,⟨(R u14 Z769 14),(R u57 Z2924 57),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),Z3566,(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨Z2023,Z3873,Z2023,Z2023⟩⟩,⟨⟨(R u71 Z362 71),(R Z2485 u128 128),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u50 Z880 50),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u50 Z880 50),(R u50 Z880 50)⟩,⟨(R u95 (R u91 Z1584 91) 95),Z3654,(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,⟨(R u57 Z2080 57),(R (R Z3957 u60 60) u124 124),(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨(R u14 Z457 14),(R u37 Z2716 37),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z3237 u31 31),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u50 Z1726 50),Z3719,(R u50 Z1726 50),(R u50 Z1726 50)⟩,(R (R Z2195 u11 11) u44 44)⟩,⟨⟨Z583,(R u51 Z2817 51),Z583,Z583⟩,⟨(R u86 Z1221 86),Z3380,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z1865,Z3787,Z1865,Z1865⟩,Z2332⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z2392,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,⟨(R u14 Z773 14),(R u57 (R u51 Z3010 51) 57),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R (R Z1469 u30 30) u31 31),Z3589,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2031,Z3877,Z2031,Z2031⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z976,(R (R (R Z3205 u122 122) u125 125) u128 128),Z976,Z976⟩,⟨(R u95 (R u91 Z1597 91) 95),Z3668,(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,⟨(R (R Z2138 u44 44) u58 58),(R (R Z4062 u60 60) u124 124),(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u78 78),(R u50 Z2764 50),(R (R (R Z487 u66 66) u73 73) u78 78),(R (R (R Z487 u66 66) u73 73) u78 78)⟩,⟨Z1199,Z3319,Z1199,Z1199⟩,⟨Z1749,Z3756,Z1749,Z1749⟩,Z2251⟩,⟨⟨(R u14 Z654 14),Z2863,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1225,Z3388,Z1225,Z1225⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3816,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,Z2341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2356,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u14 Z678 14) u30 30),(R Z2906 u128 128),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u57 Z1254 57),Z3456,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u101 Z1932 101),Z3833,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z334,(R (R Z2434 u79 79) u103 103),Z334,Z334⟩,⟨Z801,(R u57 Z3111 57),Z801,Z801⟩,⟨(R u86 Z1535 86),Z3616,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2054,Z3882,Z2054,Z2054⟩⟩,⟨⟨Z444,(R (R u51 (R Z2616 u49 49) 51) u52 52),Z444,Z444⟩,⟨(R (R Z1021 u83 83) u92 92),(R (R Z3210 u122 122) u128 128),(R (R Z1021 u83 83) u92 92),(R (R Z1021 u83 83) u92 92)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3696,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2164 u105 105) u122 122),(R (R Z4137 u60 60) u124 124),(R (R Z2164 u105 105) u122 122),(R (R Z2164 u105 105) u122 122)⟩⟩,⟨⟨(R (R Z568 u11 11) u44 44),(R u86 Z2794 86),(R (R Z568 u11 11) u44 44),(R (R Z568 u11 11) u44 44)⟩,⟨(R u86 Z1209 86),Z3333,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),Z3775,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩,Z2260⟩⟩,⟨⟨⟨(R Z162 u3 3),Z2367,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u14 Z759 14),(R u57 Z2919 57),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R (R Z1312 u28 28) u58 58),Z3550,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u101 Z1939 101),Z3861,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z2461 u44 44) u64 64),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z805 u78 78) u79 79),(R u57 Z3118 57),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R u86 Z1544 86),Z3645,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u57 Z2070 57),Z3886,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨(R u14 Z452 14),(R (R (R Z2697 u114 114) u115 115) u124 124),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u86 (R Z1126 u85 85) 86),(R (R Z3234 u31 31) u64 64),(R u86 (R Z1126 u85 85) 86),(R u86 (R Z1126 u85 85) 86)⟩,⟨(R (R Z1658 u92 92) u128 128),Z3713,(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩,⟨(R Z2191 u44 44),(R (R Z4162 u60 60) u124 124),(R Z2191 u44 44),(R Z2191 u44 44)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z2808,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1215,Z3351,Z1215,Z1215⟩,⟨(R (R Z1842 u44 44) u52 52),Z3782,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R Z2270 u124 124)⟩⟩,⟨⟨⟨Z187,Z2382,Z187,Z187⟩,⟨(R u14 Z770 14),(R u57 Z2925 57),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z3568,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨Z2028,Z3874,Z2028,Z2028⟩⟩,⟨⟨(R u71 Z365 71),(R Z2486 u128 128),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u50 Z884 50),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u50 Z884 50),(R u50 Z884 50)⟩,⟨(R u95 (R u91 Z1586 91) 95),Z3656,(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,⟨Z2117,(R (R Z3996 u60 60) u124 124),Z2117,Z2117⟩⟩,⟨⟨(R u14 Z459 14),Z2753,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1182,(R u95 Z3257 95),Z1182,Z1182⟩,⟨(R u50 Z1728 50),Z3721,(R u50 Z1728 50),(R u50 Z1728 50)⟩,(R Z2196 u11 11)⟩,⟨⟨(R u14 Z602 14),(R u51 Z2824 51),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u86 Z1222 86),Z3382,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z1866,Z3789,Z1866,Z1866⟩,(R u14 Z2333 14)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z2394,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,⟨(R u14 Z774 14),(R u57 Z3011 57),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R (R Z1470 u30 30) u31 31),Z3596,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R Z2034 u39 39),Z3878,(R Z2034 u39 39),(R Z2034 u39 39)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u95 (R Z1603 u79 79) 95),Z3670,(R u95 (R Z1603 u79 79) 95),(R u95 (R Z1603 u79 79) 95)⟩,⟨(R (R Z2140 u44 44) u58 58),(R (R Z4076 u60 60) u124 124),(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u78 78),Z2767,(R (R (R Z488 u66 66) u73 73) u78 78),(R (R (R Z488 u66 66) u73 73) u78 78)⟩,⟨Z1200,Z3321,Z1200,Z1200⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z3758,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,Z2253⟩,⟨⟨(R u14 Z656 14),Z2869,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1227,Z3433,Z1227,Z1227⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3826,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117)⟩,(R u14 Z2342 14)⟩⟩⟩,⟨⟨⟨⟨Z141,Z2358,Z141,Z141⟩,⟨(R u7 Z714 7),(R Z2909 u128 128),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1288,Z3458,Z1288,Z1288⟩,⟨(R u101 Z1936 101),Z3835,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u7 Z337 7),Z2435,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z802,(R u57 Z3112 57),Z802,Z802⟩,⟨(R u86 Z1537 86),Z3618,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2055,Z3883,Z2055,Z2055⟩⟩,⟨⟨(R u14 Z446 14),Z2692,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R (R (R Z1046 u5 5) u17 17) u22 22),Z3211,(R (R (R Z1046 u5 5) u17 17) u22 22),(R (R (R Z1046 u5 5) u17 17) u22 22)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z3707,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R Z2165 u105 105),(R (R Z4144 u60 60) u124 124),(R Z2165 u105 105),(R Z2165 u105 105)⟩⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R u86 Z2795 86),(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨(R u86 Z1210 86),Z3335,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),Z3776,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115)⟩,Z2262⟩⟩,⟨⟨⟨Z184,Z2369,Z184,Z184⟩,⟨(R u14 Z761 14),(R u57 Z2921 57),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R (R Z1313 u30 30) u58 58),Z3563,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z1957,Z3866,Z1957,Z1957⟩⟩,⟨⟨(R u7 Z343 7),(R Z2482 u128 128),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z878,Z3158,Z878,Z878⟩,⟨(R u95 (R u91 Z1580 91) 95),Z3652,(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,⟨(R u57 Z2074 57),Z3951,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R u14 Z453 14),(R u37 Z2703 37),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u7 Z1132 7),(R (R Z3235 u31 31) u64 64),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1712,Z3715,Z1712,Z1712⟩,⟨(R (R Z2193 u11 11) u44 44),(R (R Z4165 u60 60) u124 124),(R (R Z2193 u11 11) u44 44),(R (R Z2193 u11 11) u44 44)⟩⟩,⟨⟨(R u75 Z574 75),(R u51 Z2811 51),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1217,Z3353,Z1217,Z1217⟩,⟨(R (R Z1843 u44 44) u52 52),Z3783,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u101 Z2304 101)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z2385,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u14 Z771 14),(R u57 Z2928 57),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),Z3569,(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨Z2029,Z3875,Z2029,Z2029⟩⟩,⟨⟨(R u71 Z367 71),(R Z2487 u128 128),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u51 Z924 51),(R (R Z3183 u30 30) u58 58),(R u51 Z924 51),(R u51 Z924 51)⟩,⟨(R u95 (R u91 Z1590 91) 95),Z3663,(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,⟨Z2126,Z4027,Z2126,Z2126⟩⟩,⟨⟨Z460,Z2755,Z460,Z460⟩,⟨Z1187,(R (R (R Z3258 u123 123) u125 125) u128 128),Z1187,Z1187⟩,⟨(R u50 Z1729 50),Z3722,(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u14 Z605 14),Z2841,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u86 Z1223 86),Z3384,(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨Z1868,Z3791,Z1868,Z1868⟩,Z2335⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2401,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z775,(R u57 (R u51 Z3013 51) 57),Z775,Z775⟩,⟨(R u86 Z1528 86),Z3613,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2035 u39 39),Z3879,(R Z2035 u39 39),(R Z2035 u39 39)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1017 u82 82) u83 83) u92 92),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z1017 u82 82) u83 83) u92 92),(R (R (R Z1017 u82 82) u83 83) u92 92)⟩,⟨Z1606,Z3677,Z1606,Z1606⟩,⟨(R (R Z2141 u44 44) u58 58),Z4105,(R (R Z2141 u44 44) u58 58),(R (R Z2141 u44 44) u58 58)⟩⟩,⟨⟨(R u91 (R u75 Z529 75) 91),(R u50 Z2770 50),(R u91 (R u75 Z529 75) 91),(R u91 (R u75 Z529 75) 91)⟩,⟨Z1202,Z3322,Z1202,Z1202⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z3759,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,Z2254⟩,⟨⟨(R u14 Z659 14),(R (R Z2881 u52 52) u64 64),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1228,Z3434,Z1228,Z1228⟩,⟨(R u37 Z1906 37),Z3827,(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u14 Z2345 14)⟩⟩⟩,⟨⟨⟨⟨Z155,Z2361,Z155,Z155⟩,⟨(R u7 Z720 7),(R Z2910 u128 128),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3512,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u101 Z1937 101),Z3841,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z2458 u44 44) u64 64),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z803,(R u57 Z3116 57),Z803,Z803⟩,⟨Z1539,Z3619,Z1539,Z1539⟩,⟨Z2057,Z3884,Z2057,Z2057⟩⟩,⟨⟨Z450,(R (R (R Z2694 u114 114) u115 115) u124 124),Z450,Z450⟩,⟨(R u86 (R (R Z1124 u82 82) u85 85) 86),(R Z3232 u64 64),(R u86 (R (R Z1124 u82 82) u85 85) 86),(R u86 (R (R Z1124 u82 82) u85 85) 86)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z3708,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R (R Z2166 u105 105) u122 122),(R (R Z4150 u60 60) u124 124),(R (R Z2166 u105 105) u122 122),(R (R Z2166 u105 105) u122 122)⟩⟩,⟨⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R u86 Z2799 86),(R (R (R Z570 u11 11) u28 28) u44 44),(R (R (R Z570 u11 11) u28 28) u44 44)⟩,⟨(R u86 Z1212 86),Z3337,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z3778,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115)⟩,Z2264⟩⟩,⟨⟨⟨Z185,Z2372,Z185,Z185⟩,⟨Z768,(R u57 Z2922 57),Z768,Z768⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3564,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2011,Z3868,Z2011,Z2011⟩⟩,⟨⟨(R u7 Z344 7),(R Z2484 u128 128),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u50 Z879 50),(R (R Z3179 u58 58) u64 64),(R u50 Z879 50),(R u50 Z879 50)⟩,⟨(R u95 Z1581 95),Z3653,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u57 Z2076 57),Z3953,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨Z456,(R u37 Z2710 37),Z456,Z456⟩,⟨(R u7 Z1145 7),(R (R Z3236 u31 31) u64 64),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u50 Z1724 50),Z3716,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R (R Z2194 u11 11) u44 44),(R (R Z4166 u60 60) u124 124),(R (R Z2194 u11 11) u44 44),(R (R Z2194 u11 11) u44 44)⟩⟩,⟨⟨(R u75 Z576 75),Z2815,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R u86 Z1220 86),Z3373,(R u86 Z1220 86),(R u86 Z1220 86)⟩,⟨(R (R Z1844 u44 44) u52 52),Z3784,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z2329⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z2388,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u14 Z772 14),(R (R u57 (R Z2929 u49 49) 57) u58 58),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z3570,(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨Z2030,Z3876,Z2030,Z2030⟩⟩,⟨⟨(R u71 Z368 71),(R u50 Z2560 50),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z970,(R (R (R Z3184 u30 30) u58 58) u64 64),Z970,Z970⟩,⟨(R u95 (R u91 Z1592 91) 95),Z3665,(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,⟨Z2135,(R (R Z4031 u60 60) u124 124),Z2135,Z2135⟩⟩,⟨⟨Z482,(R u50 Z2758 50),Z482,Z482⟩,⟨Z1191,Z3317,Z1191,Z1191⟩,⟨(R u50 Z1732 50),Z3724,(R u50 Z1732 50),(R u50 Z1732 50)⟩,Z2250⟩,⟨⟨(R u14 Z609 14),Z2859,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u86 Z1224 86),Z3385,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z1869,Z3792,Z1869,Z1869⟩,(R u14 Z2339 14)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z2411,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z777,(R u57 Z3106 57),Z777,Z777⟩,⟨(R u86 Z1531 86),Z3614,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2051,Z3880,Z2051,Z2051⟩⟩,⟨⟨Z440,(R (R (R u50 Z2567 50) u52 52) u58 58),Z440,Z440⟩,⟨(R (R (R Z1018 u82 82) u83 83) u92 92),(R (R Z3208 u125 125) u128 128),(R (R (R Z1018 u82 82) u83 83) u92 92),(R (R (R Z1018 u82 82) u83 83) u92 92)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),Z3689,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨(R Z2142 u58 58),Z4110,(R Z2142 u58 58),(R Z2142 u58 58)⟩⟩,⟨⟨Z546,(R Z2777 u22 22),Z546,Z546⟩,⟨(R Z1205 u22 22),Z3327,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z1765,Z3762,Z1765,Z1765⟩,Z2256⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R Z2884 u52 52) u64 64),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u57 Z1242 57),Z3437,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u37 Z1907 37),Z3830,(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u14 Z2348 14)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2295879 ok2295879)
