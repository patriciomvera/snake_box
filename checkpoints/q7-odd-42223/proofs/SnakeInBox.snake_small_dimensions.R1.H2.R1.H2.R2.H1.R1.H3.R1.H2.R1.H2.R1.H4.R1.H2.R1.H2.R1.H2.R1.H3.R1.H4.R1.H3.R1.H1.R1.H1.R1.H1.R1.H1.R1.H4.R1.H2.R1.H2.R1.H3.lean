import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2470950 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139650460008506) (lf 286725) (lf 286725)) (lf 10773348923200854310916) (lf 8560262138234951729288) (lf 17114718443)) (node (lf 139271) (lf 486415151055323172) (lf 14832836757) (lf 17114587327)) (node (lf 30238247673875) (lf 34088551858214) (lf 69825498701855) (lf 3342667)) (node (lf 4228128799) (lf 140200551866543) (lf 468430992672604198) (lf 10201096216))) (node (node (node (lf 2483101701) (lf 1695939) (lf 2483101701) (lf 2483101701)) (lf 56628540137507) (lf 1925315) (lf 17248886961)) (node (lf 1187857) (lf 12819243183) (lf 14967054551) (lf 3227907)) (node (lf 6715326495144419672198) (lf 12819325099) (lf 1843297) (lf 3162479)) (node (lf 12819095703) (lf 17248559295) (lf 15638241481) (lf 13087637548))) (node (node (node (lf 1105927) (lf 123158724870216) (lf 1105927) (lf 1105927)) (lf 15637815461) (lf 15906480325) (lf 2089143)) (node (lf 1204243) (lf 1450159) (lf 8255152219) (lf 3260687)) (node (lf 119307817394327) (lf 138551351476396) (lf 123709622460577) (lf 12214255623)) (node (lf 35736342700049) (lf 55530236715013) (lf 130857723322538) (lf 12080242740))) (node (node (node (lf 110510650499205) (lf 17047347326) (lf 110510650499205) (lf 110510650499205)) (lf 129204361715875) (lf 53331750395977) (lf 8389607532)) (node (lf 29138736029715) (lf 3691405347) (lf 8389402717) (lf 3309867)) (node (lf 10404369013426501148690) (lf 69823216672815) (lf 55531981545509) (lf 14362402902)) (node (lf 6644080675) (lf 98531217821735768159698950) (lf 15906676941) (lf 123157516910646)))) (node (node (node (node (lf 1106053) (lf 12885549120) (lf 1106053) (lf 1106053)) (lf 125906229436579) (lf 876621) (lf 17114718383)) (node (lf 647215) (lf 11611185293) (lf 14765719700) (lf 141304359002337)) (node (lf 47832447000599) (lf 105015642742935) (lf 105784551419033653416149022) (lf 3342673)) (node (lf 6375596059) (lf 9371810785588751483038) (lf 1071984270166769830) (lf 13892780056))) (node (node (node (lf 4630683653) (lf 15033983072) (lf 4630683653) (lf 4630683653)) (lf 11745419427) (lf 5436448837) (lf 1153052362329948336)) (node (lf 5435957257) (lf 12819226791) (lf 14564384921) (lf 3293443)) (node (lf 18143619768341) (lf 12953542829) (lf 53332622835744) (lf 3285391)) (node (lf 2214846489) (lf 17248559265) (lf 1925227) (lf 117659287601196))) (node (node (node (lf 581639) (lf 139651399532616) (lf 581639) (lf 581639)) (lf 1044931881714614408) (lf 15906480269) (lf 139653413519542)) (node (lf 5570207763) (lf 1450157) (lf 6376087579) (lf 3211543)) (node (lf 119307280490633) (lf 35738356244511) (lf 9445746397716005126304) (lf 12885426183)) (node (lf 106113677910169) (lf 13758963909) (lf 68726792478765) (lf 125356405981236))) (node (node (node (lf 10268844169) (lf 138552827412566) (lf 10268844169) (lf 10268844169)) (lf 1053944579064430763) (lf 12396644407632502292496) (lf 17249050861)) (node (lf 29138736029701) (lf 1482805) (lf 16980353243) (lf 3326257)) (node (lf 119857371898002) (lf 96114251522628260181950494) (lf 486444291670442020) (lf 15301927012)) (node (lf 3615787041520735256611) (lf 1646665) (lf 15906480301) (lf 139650191573046)))) (node (node (node (node (lf 1204359) (lf 125357211287616) (lf 1204359) (lf 1204359)) (lf 12148056197) (lf 12175328519692063703106) (lf 17248936173)) (node (lf 1433745) (lf 3288719399) (lf 1761367) (lf 17249050849)) (node (lf 84023517438318590189256710) (lf 104465886920854) (lf 140202833862875) (lf 3342675)) (node (lf 3468267126628559306774) (lf 35738289045536) (lf 7047274569) (lf 126454038577176))) (node (node (node (lf 11074084997) (lf 15436636262) (lf 11074084997) (lf 11074084997)) (lf 15503581351) (lf 6241755205) (lf 1007699)) (node (lf 10805715085) (lf 1450033) (lf 15101272265) (lf 3211529)) (node (lf 17593863946260) (lf 16980074669) (lf 123710025212065) (lf 3187075)) (node (lf 53328528793625) (lf 581699) (lf 7315742763) (lf 138550008840236))) (node (node (node (lf 1630343) (lf 15034081376) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 647239) (lf 8389615675)) (node (lf 5570256915) (lf 1581233) (lf 14967070875) (lf 3195163)) (node (lf 972865490711134356) (lf 69823350956087) (lf 7181475939) (lf 1105987)) (node (lf 123705863905425) (lf 15369609413) (lf 68726792233005) (lf 102266795671606))) (node (node (node (lf 7379382255801213173892) (lf 138553498501216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26941055131661) (lf 15101206729) (lf 2089087)) (node (lf 10268876947) (lf 29140413874196) (lf 16980353229) (lf 3227973)) (node (lf 17593931038732) (lf 140200686117051) (lf 127558718357668) (lf 16912539772)) (node (lf 1351717) (lf 468414498119122952) (lf 139104127393965) (lf 109963645616186)))) (node (node (node (node (lf 1597603) (lf 13422362691) (lf 1597603) (lf 1597603)) (lf 125905692565637) (lf 1925325) (lf 17248919785)) (node (lf 1433759) (lf 4228243495) (lf 51682885648454) (lf 1157564759124213952)) (node (lf 118207768879251) (lf 549473243359494186) (lf 140202833862815) (lf 3318163)) (node (lf 14966595743) (lf 35738289045536) (lf 15638257893) (lf 100067101294636))) (node (node (node (lf 13221601413) (lf 17047249022) (lf 13221601413) (lf 13221601413)) (lf 11879637157) (lf 14027432133) (lf 679987)) (node (lf 11879587985) (lf 1369129474381430800) (lf 1008925627905540248) (lf 3195149)) (node (lf 88520954929301) (lf 16980025517) (lf 123709890961617) (lf 11543085063)) (node (lf 6509830169) (lf 1630403) (lf 4501501009324950700074) (lf 105565196386356))) (node (node (node (lf 9739988966106397196292) (lf 15436734566) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 96218878664867) (lf 1695943) (lf 8255266875)) (node (lf 10403111059) (lf 3959857203) (lf 6510321755) (lf 3211559)) (node (lf 1269787) (lf 34638576148511) (lf 1876069) (lf 1695751)) (node (lf 1008911880453079184) (lf 1630279) (lf 15906726061) (lf 109963377180726))) (node (node (node (lf 9887797121270329483268) (lf 139653278580836) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26941055082509) (lf 6107619411) (lf 69827176546366)) (node (lf 12147957909) (lf 1499191) (lf 69825498701915) (lf 3162443)) (node (lf 50579682525196) (lf 140200686117039) (lf 61029808365607) (lf 98966247473176)) (node (lf 29140078338053) (lf 119311039013001) (lf 69826438291503) (lf 123157785346106))))) (node (node (node (node (node (lf 548869) (lf 12885450816) (lf 548869) (lf 548869)) (lf 11611185315) (lf 8560262142083443769480) (lf 16040943791)) (node (lf 253969) (lf 486415151055323148) (lf 14564237461) (lf 140203773386943)) (node (lf 47830433718291) (lf 34088551858198) (lf 69825364451415) (lf 3178833)) (node (lf 6375612447) (lf 140200551866527) (lf 495453140528185382) (lf 13087473688))) (node (node (node (lf 4630585349) (lf 14362001475) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 1925339) (lf 1153052362330144976)) (node (lf 3288473613) (lf 16040468655) (lf 999917878962077846) (lf 3252619)) (node (lf 7895918115861830975622) (lf 12819325083) (lf 53332622934096) (lf 3211631)) (node (lf 14966579351) (lf 141300197744817) (lf 1908965) (lf 109962706092076))) (node (node (node (lf 73735) (lf 125357748158536) (lf 73735) (lf 73735)) (lf 15637717129) (lf 13758931085) (lf 1892567)) (node (lf 1543675923) (lf 12953460911) (lf 6241869851) (lf 3293455)) (node (lf 119307280507017) (lf 1564735) (lf 9445746397716005191888) (lf 12214919222)) (node (lf 53328528744465) (lf 55530505150469) (lf 1941613) (lf 13893009460))) (node (node (node (lf 10268778629) (lf 123159664394326) (lf 10268778629) (lf 10268778629)) (lf 129205167022243) (lf 53331750395921) (lf 8389607516)) (node (lf 3556941843) (lf 3691405331) (lf 8389369933) (lf 3178801)) (node (lf 102815008776339) (lf 69823216672799) (lf 486445941139456068) (lf 15033171975)) (node (lf 2886000675) (lf 7896134315035445444742) (lf 15906676909) (lf 125356540198966)))) (node (node (node (node (lf 1204357) (lf 13893107776) (lf 1204357) (lf 1204357)) (lf 12148121765) (lf 745551) (lf 140203773485231)) (node (lf 9961593105864873607174) (lf 8707655931444491223180) (lf 14497120404) (lf 17249067233)) (node (lf 47832446984211) (lf 12819292327) (lf 105785658228184424664121374) (lf 3195219)) (node (lf 4228112407) (lf 9371806279240076607646) (lf 1908841) (lf 117657945423896))) (node (node (node (lf 4630814725) (lf 15301640259) (lf 4630814725) (lf 4630814725)) (lf 12282290339) (lf 6241787981) (lf 1153052362061512880)) (node (lf 3288604689) (lf 16040452263) (lf 123709622509769) (lf 3326211)) (node (lf 13745439023113) (lf 16980123835) (lf 53332488618016) (lf 3309935)) (node (lf 4362346527) (lf 1153027620231053472) (lf 7449976939) (lf 123156845821996))) (node (node (node (lf 1122439) (lf 14362001487) (lf 1122439) (lf 1122439)) (lf 127554490237064) (lf 8707854109071898083468) (lf 8523849851)) (node (lf 1812127763) (lf 12953460909) (lf 6107586587) (lf 3227927)) (node (lf 119307817394313) (lf 69823350956091) (lf 9445746397715736690848) (lf 12886007872)) (node (lf 123705863954585) (lf 125907840344261) (lf 68726792429645) (lf 126455917625396))) (node (node (node (lf 110511187435657) (lf 139652339056726) (lf 110511187435657) (lf 110511187435657)) (lf 1053944579064422562) (lf 12396644407632502259728) (lf 17249050845)) (node (lf 3556941829) (lf 3557179428) (lf 15101305037) (lf 3277119)) (node (lf 119859250970779) (lf 106115691405495) (lf 128108474179749) (lf 15435874311)) (node (lf 11208532131) (lf 44535120453701) (lf 139104127590605) (lf 105565599039546)))) (node (node (node (node (lf 1335431) (lf 126456722931776) (lf 1335431) (lf 1335431)) (lf 15369412773) (lf 1695949) (lf 16040960209)) (node (lf 1695889) (lf 4228259887) (lf 52232641470487) (lf 17249050817)) (node (lf 84023517546408279781031942) (lf 1531963) (lf 123710025195679) (lf 3211615)) (node (lf 10805829787) (lf 4362584112) (lf 7047258185) (lf 138548666662936))) (node (node (node (lf 13221568645) (lf 16912449603) (lf 13221568645) (lf 13221568645)) (lf 15503646887) (lf 7315497029) (lf 1007667)) (node (lf 10805715081) (lf 35737416622125) (lf 15101272217) (lf 3227913)) (node (lf 13745371906056) (lf 12953493677) (lf 123710025179345) (lf 3219847)) (node (lf 53330676293663) (lf 680003) (lf 7449960547) (lf 139649520484396))) (node (node (node (lf 1122313) (lf 15301640271) (lf 1122313) (lf 1122313)) (lf 32438613270563) (lf 778319) (lf 8523833451)) (node (lf 3025491222364862709779) (lf 1450129) (lf 122060556427418) (lf 3244315)) (node (lf 972861642219094152) (lf 69823350956079) (lf 6778806307) (lf 1597575)) (node (lf 123708011454617) (lf 13758931077) (lf 13429720636300764741676) (lf 105565330604086))) (node (node (node (lf 3020038157) (lf 139653010145376) (lf 3020038157) (lf 3020038157)) (lf 59926672416811) (lf 14027399313) (lf 69827243663423)) (node (lf 12147925139) (lf 3557064724) (lf 1135030266232520908) (lf 3211591)) (node (lf 50579682574356) (lf 106115691372719) (lf 129757741613220) (lf 17046683655)) (node (lf 29140078338083) (lf 468418346611163144) (lf 9298226494919463764140) (lf 12482895930)))) (node (node (node (node (lf 873787397950718084) (lf 13423370312) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436549) (lf 1794255) (lf 15906709713)) (node (lf 1695903) (lf 7449468967) (lf 51682885648406) (lf 3162371)) (node (lf 100615985504407) (lf 549473243359494170) (lf 8265145767599913156766) (lf 3342687)) (node (lf 10671579287) (lf 4362469408) (lf 15638257865) (lf 102266124582956))) (node (node (node (lf 11074183301) (lf 13422420040) (lf 11074183301) (lf 11074183301)) (lf 11208532105) (lf 14832771277) (lf 67076786634802)) (node (lf 14027071633) (lf 11879702701) (lf 1794139) (lf 3162383)) (node (lf 84122774184073) (lf 105565599989932) (lf 123709890961569) (lf 11543830572)) (node (lf 4362346513) (lf 1613893) (lf 16040960235) (lf 12080144436))) (node (node (node (lf 9740205138888510980100) (lf 16912449615) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 102815948431523) (lf 1827023) (lf 8255135803)) (node (lf 84672462880915) (lf 3557187619) (lf 8389369947) (lf 3227943)) (node (lf 3959676955) (lf 69823216705591) (lf 59930430972003) (lf 1105999)) (node (lf 1335331) (lf 56630687899719) (lf 139104127639781) (lf 12214460470))) (node (node (node (lf 95117487743109) (lf 138553901154406) (lf 95117487743109) (lf 95117487743109)) (lf 59926672416805) (lf 5839151123) (lf 69827176415294)) (node (lf 12147925125) (lf 34638307680279) (lf 53332690034719) (lf 3195211)) (node (lf 1302559) (lf 140200686117023) (lf 61029808136231) (lf 100065759117336)) (node (lf 55528894341157) (lf 8560262142083443769540) (lf 13503516619794991923246) (lf 125356808634426))))) (node (node (node (node (node (lf 548899) (lf 13087801408) (lf 548899) (lf 548899)) (lf 12148056227) (lf 8560262142083443753096) (lf 17114718439)) (node (lf 647185) (lf 11879686315) (lf 14832672917) (lf 1153061708313116862)) (node (lf 30238650343447) (lf 30239925518358) (lf 52232909938719) (lf 3211601)) (node (lf 2080595991) (lf 140200551833775) (lf 495452590436827174) (lf 109961363914776))) (node (node (node (lf 1409392645) (lf 14362894422) (lf 1409392645) (lf 1409392645)) (lf 10846928735012479320070) (lf 1053962173398220994) (lf 1153052362330144944)) (node (lf 2214731785) (lf 11745452199) (lf 15101272279) (lf 3260675)) (node (lf 7896026205551422750854) (lf 104466155389082) (lf 436900847076114464) (lf 3244399)) (node (lf 14966841503) (lf 12953460897) (lf 15638241481) (lf 11543371820))) (node (node (node (lf 188423) (lf 126457259802696) (lf 188423) (lf 188423)) (lf 96768164659336) (lf 15906611405) (lf 1892535)) (node (lf 1812111379) (lf 12953460909) (lf 6376087635) (lf 3326223)) (node (lf 88520954912905) (lf 35738356244535) (lf 8302034753247350751392) (lf 12482723847)) (node (lf 53330676293657) (lf 11953832472922519257092) (lf 68726792478821) (lf 117659824472116))) (node (node (node (lf 110511187370117) (lf 125358687682646) (lf 110511187370117) (lf 110511187370117)) (lf 837765199746654370) (lf 53331750363153) (lf 68727664902236)) (node (lf 1677893637) (lf 3959840803) (lf 15101305051) (lf 3244337)) (node (lf 120407194820755) (lf 96111964126363120197550110) (lf 486445941139456036) (lf 15033491552)) (node (lf 3422871587) (lf 8486430125394151096454) (lf 16980484301) (lf 126456051843126)))) (node (node (node (node (lf 1335429) (lf 117660629778496) (lf 1335429) (lf 1335429)) (lf 11611185285) (lf 876623) (lf 9372022478413690945710)) (node (lf 1187975) (lf 1433647) (lf 14765555860) (lf 17249067201)) (node (lf 47832447049751) (lf 12819292311) (lf 105785658223678075989245982) (lf 3227987)) (node (lf 6375596055) (lf 1581121) (lf 7047274597) (lf 123155503644696))) (node (node (node (lf 2508919334607006007301) (lf 15302418532) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 15503515811) (lf 7315529805) (lf 1153051262549885104)) (node (lf 5436088337) (lf 16040583343) (lf 123709622509721) (lf 3350935)) (node (lf 18143619751945) (lf 12550840493) (lf 123710025212121) (lf 3342703)) (node (lf 6509830175) (lf 1597507) (lf 7315742819) (lf 125355869110316))) (node (node (node (lf 1237127) (lf 14362992726) (lf 1237127) (lf 1237127)) (lf 127555161342088) (lf 1695823) (lf 8389615723)) (node (lf 3422740499) (lf 11879686289) (lf 14967087323) (lf 3277079)) (node (lf 720660063086346376) (lf 35738356211759) (lf 9445746396616225063072) (lf 548871)) (node (lf 123708011454623) (lf 15369576645) (lf 68726792429613) (lf 138550545711156))) (node (node (node (lf 13490069641) (lf 125359358771296) (lf 13490069641) (lf 13490069641)) (lf 1417261) (lf 15101206733) (lf 16980484317)) (node (lf 10182836929063844724740) (lf 3557179412) (lf 16980386013) (lf 3350935)) (node (lf 2214813717) (lf 106115691405487) (lf 129757943210180) (lf 15436144742)) (node (lf 11476983971) (lf 40136939708425) (lf 139104127590573) (lf 12482797626)))) (node (node (node (node (lf 1335443) (lf 138551351017536) (lf 1335443) (lf 1335443)) (lf 15369281669) (lf 1679555) (lf 16040960177)) (node (lf 1302663) (lf 7449485359) (lf 47834326425623) (lf 141304224555201)) (node (lf 87421443301523) (lf 34638576050203) (lf 140202833862871) (lf 3244383)) (node (lf 10805829783) (lf 4362584096) (lf 15638257893) (lf 139648178307096))) (node (node (node (lf 10000375941) (lf 16913031292) (lf 10000375941) (lf 10000375941)) (lf 100617059360931) (lf 7315628109) (lf 811091)) (node (lf 11879456905) (lf 35737416605713) (lf 14564270233) (lf 3293449)) (node (lf 17593863946248) (lf 16980123829) (lf 123710025179297) (lf 10200743943)) (node (lf 2214797329) (lf 811075) (lf 8255299691) (lf 100067638165556))) (node (node (node (lf 40133852209157) (lf 15302516836) (lf 40133852209157) (lf 40133852209157)) (lf 58827831877675) (lf 909391) (lf 8523833435)) (node (lf 10134659219) (lf 12953460881) (lf 1810525) (lf 3277083)) (node (lf 972865490711134344) (lf 69823350956063) (lf 7181492323) (lf 13422362631)) (node (lf 123708011454609) (lf 15369543813) (lf 15906726117) (lf 12214362166))) (node (node (node (lf 3020005381) (lf 126459138850916) (lf 3020005381) (lf 3020005381)) (lf 24741897609229) (lf 15101206673) (lf 69826438225983)) (node (lf 99516071190661) (lf 12148056213) (lf 1826911) (lf 3227975)) (node (lf 50579682574348) (lf 106115691372703) (lf 1062977070777794724) (lf 17046757502)) (node (lf 55528357404707) (lf 468418346611146760) (lf 1957999) (lf 13893058618)))) (node (node (node (node (lf 1089541) (lf 1695811) (lf 1089541) (lf 1089541)) (lf 8412526040113556504708) (lf 1925327) (lf 15906513073)) (node (lf 1695919) (lf 7449600047) (lf 47834259308566) (lf 3187075)) (node (lf 118208171548823) (lf 549473243359428634) (lf 9371954918371161129118) (lf 3178861)) (node (lf 12819095707) (lf 12953575601) (lf 1908967) (lf 105564659515436))) (node (node (node (lf 13221666949) (lf 13893173320) (lf 13221666949) (lf 13221666949)) (lf 15637733541) (lf 15906513101) (lf 2089191)) (node (lf 14027202705) (lf 11879702701) (lf 6376104027) (lf 3211535)) (node (lf 119307280507029) (lf 138551351525548) (lf 141302345474257) (lf 12080021511)) (node (lf 6509830161) (lf 55530505183301) (lf 15906726059) (lf 13087703092))) (node (node (node (lf 84122371432581) (lf 16913129596) (lf 84122371432581) (lf 84122371432581)) (lf 129205167038635) (lf 1958095) (lf 2072701)) (node (lf 1220629) (lf 3557187603) (lf 68725987057741) (lf 3309863)) (node (lf 3959644179) (lf 69823216705583) (lf 59930162520133) (lf 1695879)) (node (lf 2617548835) (lf 98530627489893313900199942) (lf 130307900350637) (lf 13893025846))) (node (node (node (lf 112159850864772) (lf 139653412798566) (lf 112159850864772) (lf 112159850864772)) (lf 59926672416781) (lf 12470404365078690807826) (lf 69826371108926)) (node (lf 810731505810817156) (lf 30239992635415) (lf 69825498701911) (lf 3244363)) (node (lf 2214846491) (lf 105015911309487) (lf 495453140528414790) (lf 102264782405656)) (node (lf 55528357404677) (lf 7969930299079227113608) (lf 13503584176538449985582) (lf 126456320278586))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109964048269376) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15369281699) (lf 647245) (lf 16040911023)) (node (lf 647199) (lf 15906218155) (lf 14765719748) (lf 17249067261)) (node (lf 47830836387863) (lf 34088551759894) (lf 69825364418591) (lf 3244369)) (node (lf 4228112411) (lf 7084410014100092207262) (lf 131407143297191) (lf 10201194520))) (node (node (node (lf 2483200005) (lf 15033172035) (lf 2483200005) (lf 2483200005)) (lf 10847144907794593103878) (lf 1679437) (lf 1071986469257216176)) (node (lf 3288473609) (lf 12819226795) (lf 14564384969) (lf 3285391)) (node (lf 1253401) (lf 12953542837) (lf 53332622934048) (lf 3260783)) (node (lf 1318945) (lf 17248559281) (lf 1908937) (lf 13892943916))) (node (node (node (lf 319495) (lf 138551887888456) (lf 319495) (lf 319495)) (lf 127555161342116) (lf 14832738445) (lf 1761463)) (node (lf 3422724115) (lf 11879686289) (lf 8255168603) (lf 3326229)) (node (lf 119307817394325) (lf 35738356244527) (lf 9445746397716005191840) (lf 12483354682)) (node (lf 53330676293649) (lf 11953940561512599404548) (lf 59930565189677) (lf 123157382692916))) (node (node (node (lf 13490004101) (lf 126458199326806) (lf 13490004101) (lf 13490004101)) (lf 1053937981860438178) (lf 12396576851988690042896) (lf 8389492828)) (node (lf 3556974613) (lf 3959840787) (lf 139103322218715) (lf 3309873)) (node (lf 102265185853586) (lf 96114251527134608856825886) (lf 468429893160960036) (lf 15301640199)) (node (lf 6644097059) (lf 8486466157489704943750) (lf 16980484269) (lf 138550679928886)))) (node (node (node (node (lf 1597573) (lf 123158187999296) (lf 1597573) (lf 1597573)) (lf 15369347237) (lf 876635) (lf 16040960233)) (node (lf 1302673) (lf 3288719403) (lf 120960776175764) (lf 141304358772929)) (node (lf 84022336846697872777953286) (lf 12282290327) (lf 123710025195735) (lf 3277139)) (node (lf 6375858207) (lf 35738356162593) (lf 57731273498697) (lf 125354526933016))) (node (node (node (lf 10000343173) (lf 15435874371) (lf 10000343173) (lf 10000343173)) (lf 12282355879) (lf 5436448781) (lf 1007715)) (node (lf 5436219409) (lf 8781505959783715651750) (lf 119311441666201) (lf 3178761)) (node (lf 144128933447761928) (lf 16980074677) (lf 123710025212113) (lf 3252619)) (node (lf 35736342749209) (lf 565315) (lf 8255283307) (lf 126455380754476))) (node (node (node (lf 1368199) (lf 15033172047) (lf 1368199) (lf 1368199)) (lf 127555161325704) (lf 663631) (lf 8389615707)) (node (lf 5570224147) (lf 12953460881) (lf 14832853147) (lf 3326231)) (node (lf 7969714099905612644488) (lf 35738356211743) (lf 6913040483) (lf 1597447)) (node (lf 106113677861009) (lf 13490495621) (lf 59930162339885) (lf 139650057355316))) (node (node (node (lf 13490135177) (lf 126458870415456) (lf 13490135177) (lf 13490135177)) (lf 26941055131685) (lf 14027432081) (lf 140754468831452)) (node (lf 99516071190675) (lf 29140413874196) (lf 139103322218701) (lf 3178821)) (node (lf 6241394709) (lf 106115691405471) (lf 129757943210148) (lf 16912449543)) (node (lf 93469629776035) (lf 468418346611163204) (lf 130307497500845) (lf 13087752250)))) (node (node (node (node (lf 1597587) (lf 139650862661696) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 1794253) (lf 16040730801)) (node (lf 1433735) (lf 7449468971) (lf 52232641372183) (lf 17248821441)) (node (lf 100615582834835) (lf 279255615845777434) (lf 123710025162911) (lf 3277151)) (node (lf 12819112095) (lf 35738289045536) (lf 128108608659657) (lf 98967589650476))) (node (node (node (lf 11074117765) (lf 17046683715) (lf 11074117765) (lf 11074117765)) (lf 8486322024707295297670) (lf 3984911095072614285324) (lf 811059)) (node (lf 14026940553) (lf 1369121227842879504) (lf 123709622395033) (lf 3178765)) (node (lf 17593863929864) (lf 16980123821) (lf 123710025113761) (lf 10201653272)) (node (lf 4362346521) (lf 1614019) (lf 7449960491) (lf 102266661453876))) (node (node (node (lf 40133852274697) (lf 15435874383) (lf 40133852274697) (lf 40133852274697)) (lf 10994736874783114616866) (lf 1712335) (lf 8523833403)) (node (lf 10403094675) (lf 3691421747) (lf 68725987057755) (lf 3178789)) (node (lf 972865490711117960) (lf 34638576148527) (lf 6913024035) (lf 13422878792)) (node (lf 864779649745617040) (lf 8412634141899923931268) (lf 16980484331) (lf 13087719478))) (node (node (node (lf 5167751181) (lf 138553766936676) (lf 5167751181) (lf 5167751181)) (lf 59926403964965) (lf 8265082710607389065360) (lf 69827176546398)) (node (lf 10268876933) (lf 12148048020) (lf 53332690034775) (lf 3342663)) (node (lf 50579279872012) (lf 140200686117047) (lf 1892455) (lf 94568200896536)) (node (lf 55528894275619) (lf 114912455598217) (lf 69826438324327) (lf 117660227125306)))) (node (node (node (node (lf 1409359877) (lf 1597519) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 1794243) (lf 17248886993)) (node (lf 927837191354318982) (lf 11879702699) (lf 51682885550102) (lf 3195139)) (node (lf 118209782161559) (lf 549471593488007194) (lf 9371950412022486253726) (lf 3244397)) (node (lf 14966579355) (lf 12953575585) (lf 15638257865) (lf 11543273516))) (node (node (node (lf 13221798021) (lf 117661166649416) (lf 13221798021) (lf 13221798021)) (lf 11879637129) (lf 14832738501) (lf 2089175)) (node (lf 7674638256168252833928) (lf 12953460911) (lf 6241869907) (lf 3244303)) (node (lf 88520954929289) (lf 138550948823212) (lf 141302345474209) (lf 12080701492)) (node (lf 6510092321) (lf 42336097181701) (lf 16040943787) (lf 109963242962996))) (node (node (node (lf 9731907717) (lf 17046683727) (lf 9731907717) (lf 9731907717)) (lf 102816082649251) (lf 1712209) (lf 68727664902236)) (node (lf 1677893651) (lf 3959873587) (lf 6510321741) (lf 3326247)) (node (lf 6107389979) (lf 69823216705567) (lf 59930162520101) (lf 14362001415)) (node (lf 2885984291) (lf 98531217785703672605851654) (lf 16980484325) (lf 117659958689846))) (node (node (node (lf 112161729912964) (lf 139654889193596) (lf 112161729912964) (lf 112161729912964)) (lf 59926403915789) (lf 14832836805) (lf 17114718399)) (node (lf 1237015) (lf 34638307581975) (lf 53332690001951) (lf 3260747)) (node (lf 2214846487) (lf 105015911309471) (lf 495453140528414758) (lf 105563317338136)) (node (lf 55528894275589) (lf 8560226109437932765320) (lf 16040943847) (lf 138550948364346))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149a440c3cd090d 0xc0a441c4d909ee 0xd3c442c49b0c72 0x1272443c10d09fe) (w 0x108400d48898212 0x1674119824c8843 0x814108801a9117 0x223e2708522911b)) (q (w 0xadc35d87310dc5 0xb2431248918116 0x225632886609127 0x1aae00386ad0d55) (w 0x8da44bc2b10725 0x2266126824f03d6 0x19ba44dc5c30cc1 0x37417b489d89da))) (q (q (w 0x1a8439786fc913f 0xe1a450c0070822 0xe52451c08f0122 0xb5c17748a5837e) (w 0x22a616b82ec914f 0x1a82455c2d905d5 0x1af2350c0070d46 0x1c045869f0e66)) (q (w 0x1d40ae815b0d47 0x18b20adc17902e6 0x168c169824f016e 0x2292457c213115b) (w 0x6dc1ca48b1868a 0x22d623a85489167 0xe5245bc21305ed 0xb6417648b9838a)))) (q (q (q (w 0xb4c034824c9177 0x22fe2f1856e917b 0x23062f182170add 0xb4404f80691131) (w 0xb44123489986f6 0x7340ea809e9187 0x231e1648246918b 0x8da464c21f0491)) (q (w 0x7ec17548cb83da 0x233e0f882ea919b 0x1b12468c4e10a4d 0x1bdc362c08b0d5a) (w 0x234e26a86668def 0x1cc435748d58b86 0x235e045805b0d76 0x4d246cc1b70735))) (q (q (w 0x7241d548db80a6 0xddc44c48dd85a2 0x237e0e8809e9133 0x238617581f1049d) (w 0x1222471c21f048d 0x13d433b48e581e2 0x23a627e852691cf 0x3660cd80d90241)) (q (w 0x149a090c5a30add 0xd441c9419b837e 0x23b6276848891d7 0x1af4477c7330df5) (w 0x19ea478c08b0822 0xb4431548f386b6 0x3e425a815291eb 0x23e62d1884291ef))))) (q (q (q (q (w 0x189247dc5a10f91 0x1a542a648fd85a2 0x12dc0e9815491ff 0x20440e9886c9203) (w 0x1fbc3a3801a9207 0x206c3ab888c8fdf 0x24161e6856c911b 0x241e2a7858d0acd)) (q (w 0x1eb2484c4710805 0x3c40a9490b8416 0xb443ce490d896a 0x82c122490f8592) (w 0x3cc06d42c5858a 0x1b4639986d09223 0x244e23886970c59 0x87248ac1d3029d))) (q (q (w 0x245e127824d03d6 0x93248cc2bf013d 0xc4248dc2bf045e 0x65c04f491d86e6) (w 0x8ac188491f8542 0x248e117891c9243 0xc02492c36f013d 0xee4200492785ae)) (q (w 0x912494c01b076e 0xf342b8492b8456 0x24be4838810925b 0x1982498c6510cc5) (w 0x24d632589338b9a 0x27a49bc5a70f7d 0x8cc12549398c12 0x110421f866e9277)))) (q (q (q (w 0x82c164824e927b 0x15340cc81d6927f 0x179c31649418a86 0x15ba4a2c2c91287) (w 0x83c12749478bbe 0xb0412649498592 0x9340f5824e9297 0xde41bd809e929b)) (q (w 0x11c425b854c929f 0x8bc1be831092a3 0x255627e867a92a7 0x1c021b6c36d1249) (w 0x1ab636784110d5a 0x205a492c0a70735 0x177c408495786b6 0x256e16c82f092b3))) (q (q (w 0x25761c08383013d 0x198a4afc6fb0821 0x17dc33b49618c66 0x25961ad830292c7) (w 0x259e30482c10c55 0xc624b4c6330cf5 0x2a41f7496b8cae 0x134428e496d87e2)) (q (w 0x16cc2b1419f833e 0x6740b3496f8b56 0x25ce325866092e3 0x15924bac7330d3d) (w 0x1be420849778a9e 0xb5448c469d8d3a 0x25e62d3862c9233 0x19603283cf0801)))))) (q (q (q (q (q (w 0x15b24bdc0f70915 0xb0404f497d8baa 0x26060d3839492ff 0x260e34b81d30a99) (w 0x24e24c2c5d70c45 0x261249cc1cd03aa 0xf542b849858c02 0x165c2b84987842a)) (q (w 0x1ca43754989879a 0x22c1b4898b8d82 0x73c16783aa931b 0x133e2678168931f) (w 0x19824c8c4e90919 0xc124c9c5650c5e 0x237a4cac045008e 0x3fc09848df8396))) (q (q (w 0xa940f6826a932f 0x266e10f85809333 0x1a9e20886a70dfd 0x91237fc69110e5) (w 0x69c1cd413f827e 0x16662cc856e933b 0x158a4cfc4f50a49 0x1bf420849a18a9e)) (q (w 0x268e0ce816a8dfb 0xc024d2c1bf0735 0xbb24d3c2df068a 0x26ae16c89a981ce) (w 0x22aa4d6c1b7102d 0xd0c1d549af83f6 0x26ce06e82ec9363 0x153c2be49b5891a)))) (q (q (q (w 0x26e64d58800936f 0x4c235ec6bd0115 0xd1445949bb8212 0x26fe1ed8580937b) (w 0x1a8a4e0c1090605 0xbaa4e1c1050202 0x155c45049c585ae 0x39c09b49c78aaa)) (q (w 0xc4411d82f69393 0x27361a283949397 0x12224e7c4e909a5 0xb5c18249d1894e) (w 0x27562dd862a93a7 0x198a380c7010821 0x276632889d789c2 0x1f24edc5bf0c51))) (q (q (w 0x51403849dd888e 0x19ba4efc0b3005e 0x1cbc35949e18bca 0x278e07f849c8d67) (w 0x1bc24f2c06f0499 0x1a6c00346f18e5e 0x192c33d49e78e62 0x11e427b849893d3)) (q (w 0xb4c036824c93d7 0x27be4b082ec93db 0x198a4f8c747013d 0x16842b649f38c96) (w 0x27de4b082ea93eb 0x27e622e84570c55 0x12724fdc069017d 0x47c0aa49fd87b6))))) (q (q (q (q (w 0xedc1dc83fa93ff 0x146448c86289403 0x27a501c68f0a5e 0x239a502c37506e6) (w 0x16ec2124a078bea 0x2826315862d088a 0x15d2505c1170299 0x13544f94a0d8b46)) (q (w 0x18042ec8628941f 0x28065008a089423 0x1fda504c5e90c51 0x284e3fc880109fa) (w 0x1b0250ac2ff0939 0x262c04546c18e52 0x5421b3c3671317 0x83c2ba4a1781fe))) (q (q (w 0x3740a74a198bc6 0x148c1f584989437 0x141c28188f0943b 0x28862d1862c943f) (w 0x18a2511c0690299 0x15d2512c2d508ea 0x24c43f54a278bc6 0x10ec22286289453)) (q (w 0x28b603781569457 0xc424f8c7f513e1 0x27c517c04d009e 0x28ce00e86a09463) (w 0x18a251ac4d51261 0xd403f4a378c12 0x1a44fd8157088e 0x1bec39987229473)))) (q (q (q (w 0x27a37dc4110bf6 0x1a1215ec2cd057a 0x12ac2a14a3b8c2e 0x18dc17744ab88e2) (w 0x1cc438e85d2947b 0x1b5a37cc4110df2 0x1c100869b0e62 0x1c76325865e8d37)) (q (w 0x247a51fc6370ac9 0x17d42bf491f8172 0x1a7e34f80069483 0x1c4a521c1090fed) (w 0xd92208c41111de 0x1a5c4a843659316 0x1c4ba86c891df 0x22a4bac11112a3))) (q (q (w 0x16443f846c18d82 0x1a341d5498b8ffa 0x13406c4a4586ee 0x67e22d819e81b3) (w 0xf924efc04b13bd 0x117430643e58772 0xf8e1dc83e28c1b 0x146a1f3c3b907cd)) (q (w 0x116c28f451b88b6 0xf5e1db83d68a3f 0x8da28ec45b0a39 0xa944654237809e) (w 0x49602681249197 0x11da091c04d0245 0x12c038447788ae 0x446022811080e3))))))) (q (q (q (q (q (q (w 0x11aa089c0450225 0x113c234446b889e 0xf7602483dc88d3 0xf821efc04907bd) (w 0x10c02c43e18092 0x16e021805a80b3 0xf1a1e2c3af0789 0x114c28543c7875e)) (q (w 0x142622985088a17 0x17ea286c4530a19 0x113c23345fb88aa 0x17f622a85fc88cf) (w 0x89a23ec3b308f9 0x1140874227808e 0x8960238224821f 0x25924a4c5a31291))) (q (q (w 0x16344bb496585be 0x2616343898492ef 0x23ba032c4b500c9 0x169c4f648ef83a6) (w 0x235e02188d693db 0x1bea4e3c3b5138d 0x1144e146fb88aa 0x28064fc8a009387)) (q (w 0x1a501c45b1405 0x1aa400346a58d4a 0x1aa635f808a800f 0x22a35dc6bb0115) (w 0x1c2c23e408b8d86 0x1b0e387847c8d7f 0x11f2385c71108f9 0x1cc4390447d8e1a)))) (q (q (q (w 0x1aee39886ba8e1b 0x1a7a35cc7330d71 0x1ccc4af469f8e66 0x1afe39986be8e1f) (w 0x1b2a37ac72f0de9 0x1cbc36d46cb8e5e 0x11f6397847c8db7 0x1a92388c7290e4d)) (q (w 0x1c6435a46a58e52 0x1e38c80068d6b 0x1b1a045c7190115 0x1bb436746c78dda) (w 0x1b7e37686de8d9f 0x6a374c6ed0dd1 0x105400d43b7876e 0xeb61d6801a882b))) (q (q (w 0x6a1dcc3b90035 0x1d3c00d441f883e 0x1c6640f801a8ddb 0x6a390c8210035) (w 0x1e8400d47279036 0x1cbe41c801a8e53 0x6a398c82d0035 0x209400d47339062)) (q (w 0x1e863de801a8e9f 0x6a3dec8050035 0x1e0c00d47d78fae 0x201641a801a8f07) (w 0x109200dc8290035 0x3c2124017802e 0x6600c8424801f 0xf72212c7530849))))) (q (q (q (q (w 0xec41ef43dd8762 0xf861d883e087bf 0xf7a1eec45107b9 0x11441f043df88a2) (w 0x1c863ae872087c3 0xf8a1f2c45907c9 0x11641f343e388b2 0x1d4e02788ca87cf)) (q (w 0xee21d6c7510759 0x10437643b980a2 0x1c663ad87188ddb 0x1c9a212c75d0849) (w 0x1cec39447278eae 0x1cbe3ba872e8e53 0x1cca398c7690e61 0x1d843a747338eda))) (q (q (w 0x1d7639f87a08e9f 0x1f5a3d0c74b0f79 0x1cdc3c147bd8e86 0x1f5e3b888048f07) (w 0x226200dc7650035 0x172c100480586f2 0x279c35086d70dfa 0x1b5e01c807c8403)) (q (w 0xc0a40dc3b70919 0x12a4092481f85ae 0x1bf2410c157029a 0x198426d84e30c9a) (w 0x58c06d48258cce 0x154c31d4829822a 0x1c0435386c30d56 0x2fa416c4f909fa)))) (q (q (q (w 0x1104246405f80be 0xb743504831888a 0x11cc05f483585b6 0x190c1f2406b80d6) (w 0x1a404f48398946 0x45c414814d12a6 0x8ac0f7489981e2 0x28c2465c25b0406)) (q (w 0x134a163c2c70576 0x3fc50d495f8a22 0x286e16b881f05da 0x28c61d687190d45) (w 0x285e10f8a170609 0x291e23a868b0a99 0x209c42787630d45 0x114437b83e09493))) (q (q (w 0x1bde38b850887c3 0x1fba525c2550df5 0x1ca2526c019002e 0x95a527c0170032) (w 0x16dc12bc0070dc2 0x294632c83188dc3 0x6400b800f0f41 0x5c007875c94a7)) (q (w 0x5c3984a558032 0x293e0078a4e94af 0x7a252cc7a70bca 0x23c252dc2530aae) (w 0x293252ec4f90a02 0x153c2c04a4d801e 0x1aa437a83de94bf 0x11942308a5c94c3)))))) (q (q (q (q (q (w 0x298e4aa87de94bb 0x1ef2532c65712a9 0x1f7400c800f002e 0x29a606a812294cf) (w 0x255252ac7c314a9 0x1c0a535c6570696 0x1aa234ec4670d3a 0x4ca536c35306aa)) (q (w 0x294a537c0450086 0xd2c4594a539016 0x29ce029813694e3 0x29d60ac84f509a5) (w 0x165e1e585970ad9 0x19ea1e5c3cb13e9 0xd2c33d4a7786be 0x195c2808a7694f3))) (q (q (w 0xecc1da863a94ef 0x1154229867694f7 0x6040c1867a94fb 0x2a064a8811294ff) (w 0x205a541c7130a11 0x213a542c6930d0e 0xd241ca4a878d22 0x114c2944a89835e)) (q (w 0x1a1c37f4a8b889e 0x11402181348dff 0x29ec16f87d4951b 0x2a4616c831a951f) (w 0x6c4549c18b0261 0x2a5e0e2839a952b 0x15fa54cc5df0f59 0x177c3e44a9b843e)))) (q (q (q (w 0x640078a56953b 0x294a52bc8550bca 0x177c52b4a9f8bca 0x2a862ef866e94af) (w 0x1f5a551c4f50cf5 0x217400c800f002e 0x2a9e1ac8302954b 0xe52554c2df0635)) (q (w 0xb7c1814aab835e 0x2abe02b8136955b 0x214c415876711e1 0x2ace4ca87409563) (w 0x21e20f0c1e10c75 0xe6a55ac86d0d16 0x209c4784ab78382 0x20dc4784ab98ec6))) (q (q (w 0xd6c33c4abb8ee6 0x2afe31a8580957b 0x2a9e16f8105154d 0x1bea560c5510ac5) (w 0x5f418d4ac3852a 0x17ec388871682fb 0x5f41ca47118a12 0x634293417d8692)) (q (w 0x180c3144ac582fe 0x2ae64278ab8958f 0x1aa2564c5f50ced 0x18ea1acc35906ae) (w 0x86c39445b38b66 0x2b3627e86769597 0x2822567c3510cf5 0x1a7a166c2cd08de))))) (q (q (q (q (w 0x1aa2170c2e105c6 0x2282237c6fd0a0a 0x19e2504c47908f6 0xf41eb4ad18c66) (w 0x2b56243848915a7 0x2b5e16b83510605 0x99a4bfc2d312fd 0x55a152c2a503da)) (q (w 0xe5256cc0dd034e 0x2b761a78adb8366 0x2b7e3e886510fcd 0x5d40b9802500f1) (w 0x9635c870f0992 0x20e235cc5a3128d 0x15d24a3c0ff09ea 0x6e40984ae1887e))) (q (q (w 0x3dc07887ee95c7 0x2b9e0cc851e95cb 0x1832574c3db0af9 0xa8e31686230546) (w 0x4244e086390935 0x2bb61e7897a95d7 0x54a577c4e90911 0x3dc578c48b0066)) (q (w 0x2bd631a857c95e7 0xfca57bc2b10489 0x19544784af980a6 0x2bf61e0883495f7) (w 0x122a57dc65315f5 0xeec2b14aff81ba 0x2c0e07c82f69603 0x43a582c0dd0911)))) (q (q (q (w 0xf6c1f94b078d96 0x2c2e061810e9613 0x2342586c21f0b05 0x14c1264b0f8372) (w 0xbc01d824a9623 0x2c561dd848c9627 0xd4c58bc35511e1 0x7c406e82f29633)) (q (w 0x2a6e2fa8a9a9637 0x1bf21fec0bb07f9 0x28fc1754b1d8b8a 0x20d407082ec963f) (w 0x2c8635e86a90d3e 0xbcc17580e91069 0x2c9626a84889647 0x18bc2b14b2781ba))) (q (q (w 0x13fc27b88f09653 0x2cb60e3839a9657 0x2b741a681c711e1 0x1bf2597c3930736) (w 0x198421a8b3189ae 0x193c3314b338cc6 0x2cba59bc4d7166b 0x37c3504b39966a)) (q (w 0x2cf608481349677 0xc1259fc6390939 0x4241ed849d0c72 0xbb459386629683) (w 0x2d0e26a8b14964f 0x2d1626b84dd0e1d 0x127a5a3c7130a15 0x13744784b4987b6)))))))) (q (q (q (q (q (q (q (w 0x2d362fb88f09697 0x4d25a7c09100e1 0x7743504a439486 0x174415b4b518dfa) (w 0x199c326864f11e2 0x2d4e35d86e30cc6 0x2d5632685c90cc1 0x135c26e8701056e)) (q (w 0x1b1435d86e316a6 0xbaa5a9c34d069e 0x24e43424b5783ba 0x1b41ff49398756) (w 0x2d6e2d3862a96b3 0x24e44628537146d 0x126251bc3ab1273 0x2942944b5d957e))) (q (q (w 0x13745974b5f8152 0x174459c4b6189ae 0x2d8433186670c9a 0x2ca43304b3996aa) (w 0x1a5c238862a9653 0x2d8e1a887d096c3 0xada5b2c5950ad9 0x1aec56086e30b8e)) (q (w 0x119427c8ac191e2 0x2d9e295852708c2 0xfd40c780a71581 0xcea5b4c2930a52) (w 0x1a1c3378b6b8bce 0x119456083551002 0x136426f87ff16d2 0x1fb43f984d509c2)))) (q (q (q (w 0xa4c1c682e90e8a 0x164c4d281bf072a 0xb5c466802496d3 0x1af4560898d081e) (w 0x1184232818f16ce 0xa4c5b4852b0a4e 0x1fcc0df89a5072a 0x962c987450fda)) (q (w 0x1a82560c1fb056d 0x18dc2b34b6783ee 0x1a825b6c2eb16d3 0x154c17680e301d6) (w 0x38c1764b6f8c6e 0x7fc41a869f16e3 0x1a444a24b7383ee 0x251433087fe928b))) (q (q (w 0x1e6c012859d0ff2 0xbac0fd85610abe 0x153c3fe862f0c6e 0xbac2af8b28804b) (w 0x117c0124b758c6e 0xcec15e8942804b 0x2842a689410396 0x1fe4235869109da)) (q (w 0x12c422f87f50e8e 0x2b02235c7f10ff2 0xe5417586e50526 0x38c07580af0d42) (w 0x11ac0df82ed0736 0xe3417487450fda 0x1fc42cd85530c6e 0x962a787fd004a))))) (q (q (q (q (w 0x19842ad855d16e9 0x1c1c012446b8c5e 0x1ffc3a287ed16de 0x23343cd402588d6) (w 0x11ac3ff8637128a 0x1bc127446b88e2 0x39c0f8877d0ab7 0xe6c17682eb0562)) (q (w 0x18dc23587f9037e 0x11ae2a787fd0b3e 0xfd402c81bb1249 0x3ac2b0869f0d62) (w 0xbb417580e301ce 0x9423587f10b26 0x1d143f686370aa6 0xb5c32287d0804b))) (q (q (w 0x170c344866e88d7 0xeec53685631002 0x374071848f0d42 0x12cc276846b05da) (w 0x6dc0dd877d0726 0x1d143f687f30736 0x1fe40ff81f7004a 0x8022a9c593134a)) (q (w 0x20940b785c5166a 0x1fcc07186a10736 0x7fc0fb87450fda 0x11ac176455d83f6) (w 0x154c3ff855d0ac3 0x19145b188008aa7 0x91a2aec7fd0c7a 0x249c2ce87d10466)))) (q (q (q (w 0x6ac0dd86bd0522 0x38c34f855d072a 0x1ff42a982b10ac2 0x1fc43a287ed0fe6) (w 0x154e0ff81f703e2 0x157614a82910afd 0x1aa4350883516e1 0xe540d581bb0aba)) (q (w 0x5e426181608ac3 0x20c0dd80a302e2 0x1b4c3728ac10107 0x7fc17682dd106a) (w 0x157456040a38aba 0x122a344c0250b26 0xeec1ed87f70952 0x2bc05383f507e6))) (q (q (w 0x1c3be86e70d12 0x28c06e80e301ce 0x164c01287450fda 0x1aa2003c1ff03ee) (w 0xe4c0d581bb069a 0x38c35040a38736 0xb5c05182ed0d13 0x1c1e36d86a88147)) (q (w 0x15f42c0829d044a 0x1f4432387f707b6 0xe4c0d581bb0146 0x1d143f687f30736) (w 0x7dc0ff8553000e 0x1e3f88593004a 0x135427689610ffd 0x1df4051c4b3091e)))))) (q (q (q (q (q (w 0x159c06e80e70776 0x26943fc82eb05e6 0x1c3f88593004a 0x2bc0c786a88aa7) (w 0x2496149852b0a4e 0xe5449284d50919 0x1fcc05187f9037e 0xeec350877d0e8a)) (q (w 0xb7406e80e701d6 0xbac179856705b6 0x164c01287450fda 0x1e2a980070fe2) (w 0x159c2b284330789 0x154e32287fc8147 0x279c37780a30b1a 0xb6c16e80eb0fa2))) (q (q (w 0x1fb417582f305ae 0x1c1f480250e8a 0x54c0ca897e8147 0x250e119824d02ae) (w 0x25160ab819502a5 0x2c825b1c11b02a9 0x39c54a8137014e 0x93a54ac293037e)) (q (w 0x6fc1cd82b10b4e 0xe6c54a877d00de 0x1fb43f981bf072a 0x7dc0f880070e8a) (w 0x285a54ac0a303fe 0x1a2c124896711be 0xe6c15884710b4e 0x38c35086a90376)))) (q (q (q (w 0xd34176880101ba 0x1fcc16b834f06a2 0x1fd43a387450fda 0x2b940ab4b6f80de) (w 0x1d1c117822b11be 0x237c5b14ae58fea 0x2b9412282bb058e 0x1d1c1a18b6f0fa2)) (q (w 0xb1e03784b10fea 0x4ba2b0c5610725 0x20c02d8b210316 0x157434f86d30d62) (w 0xbb41cd82dd106a 0xb1c3be80e7036e 0x163454a87f90ac2 0x943a287ed0fe6))) (q (q (w 0x7dc0f8800707d2 0x28c0fd879b03fe 0x9423587fc804b 0x286a02dc0e705da) (w 0x1e6c25a82c71302 0x1bc49d87d103f6 0x1c2cf805b0efa 0x7fc0f880250ffa)) (q (w 0x2002041c0a303ee 0x1f441ca83510c7a 0x20c3fc81bf1276 0x167c02d877d00de) (w 0x28c0f880250ffa 0x1bbc1e24007800e 0x28f42b3402593ce 0x121c24483bb01ba))))) (q (q (q (q (w 0x20e27b8a1c80b7 0x7ec051c3370f35 0x15942e1889c825f 0x1e6c0fd82eb0c6e) (w 0x1c3f58695066e 0x139c258854c858f 0x181c2f28a4d118a 0xb445b089130bfe)) (q (w 0x16343f887fd08e2 0x1a54163858b0b26 0x1c3f587f50e8e 0xbac3198660858f) (w 0x2c72235c1fb0b9a 0x158633084db09c6 0x18cc16d89610d42 0xbcc17580e301d6))) (q (q (w 0x258441a85608da7 0x136c59a45618c66 0x171446fc6fd0e8f 0x38c35088250b96) (w 0x7dc0ff856105da 0x1fcc16387ff0da6 0x1f42163c7450fda 0x93c44581f1138a)) (q (w 0x27ba2b0c2d100de 0x802412c4e101ce 0x27bc0fb81ff01c6 0x17142e682eb1227) (w 0x199c33189610c9e 0x13843a287ed0fe6 0x1df249dc2c70ff2 0x1f4416b89a90ac2)))) (q (q (q (w 0x16343f887fd0c8a 0x1c3f5858b0b26 0x286e09782ea8ac3 0x1fac49d87ff05ae) (w 0x191c3fb4a1d800e 0x9435086fd0106 0x18e416d82dd01d6 0xbac17984330b8e)) (q (w 0x1fcc0fd8977120e 0x28743e887450fda 0x2432041c2c70ff2 0x20c05142c7822e) (w 0x1c3f5893b0ffe 0x20e50e87d10aa6 0x1ffc003812f0fd5 0x37458a40a39276))) (q (q (w 0x28c1798567025f 0x158404184d50c6e 0x1ffc00387eb1436 0x13e429340079276) (w 0xb5c466408389b2 0x154e0fd8b1e8147 0x171433045618b9a 0x3c07e493b8c9a)) (q (w 0x35c2694a1b802e 0x287634988f481af 0x13f42be862f0ced 0x192c4eb4a3d87b6) (w 0x91c05a824a952b 0x5440178154816b 0x2c7612f81ee95cb 0x4da476c4a511d9))))))) (q (q (q (q (q (q (w 0x1a8a59ac0e900aa 0xe3c18c81df051e 0x1b41274b61838e 0x2dd6280867a96df) (w 0x122424380f3076d 0x2de6374870096ef 0x2dee10282110e5d 0x18b25bec2131259)) (q (w 0x8541274b7f8882 0x19e25c1c0671703 0x1a825c2c3530bf2 0x2afc24e4b8783e6) (w 0x2e2606a848c957f 0x9325c5c20d049d 0xbda5c6c2470062 0x13842954b8f83e2))) (q (q (w 0xf5a5c9c1b91723 0x2e562458489087e 0x91257bc1f115ed 0x192c33b4b978066) (w 0x255431884989733 0xf044504b9b89fa 0x153c4df4b9d877a 0x14a25cfc58f137f)) (q (w 0x71c2954ba188ca 0x9542dc4ba388ca 0x297e2c78a5e8b73 0x2d605a80710495) (w 0x2e9604880711235 0x91a1f1c05107c5 0x8bc15f8ba50062 0xf344fa40319236)))) (q (q (q (w 0x2e9e1678b6e974b 0x159257acaf50939 0x1cba5d4c54f0b1e 0x2eae4308019002e) (w 0x2eb61e081ff0acd 0x2ebe27284eb0031 0x23c034812502a9 0x2ece16486269763)) (q (w 0x4925dac10915c5 0x84417b4bb7928a 0x147a5ddc0f51773 0x16d42fe4bbd899a) (w 0x2eaa5dfc63b0afe 0x17025d5c861001e 0xf925e0c2a7055a 0x1441f343e580a2))) (q (q (w 0x1b5e22186d687cf 0x2932414c0f11051 0x1e9c5274a4d8fea 0x2a662f38a98949f) (w 0x29625b2c5df16c9 0x1241f04a598bce 0x257e272895e87c3 0x2e0a1e5c5e10795)) (q (w 0xb9452d4b838b4a 0x2df62d28b7c94b7 0x282255dc85f1575 0xebc0124a098766) (w 0x28c63768a30804b 0x11ba50fc453143d 0x114c595446f88a6 0x29762298a5c9657))))) (q (q (q (q (w 0x250a5cec3af1739 0x1a5c49c49438b3a 0x28de34b8a369273 0x20b2492ca8b1249) (w 0x11742c4482d88a6 0x4444c445988b2 0x20b653d882c9133 0x17025e1c4e90cdd)) (q (w 0x2f1612e85d90bfe 0x2f1e2f485d91549 0x2f262f085d51549 0x44e36086cd0225) (w 0xc5a5e5c5d50add 0x8443de4bcd82b2 0x1cae045872a979f 0x2f4633d829d0ced))) (q (q (w 0x2f4e34686010d09 0x18a25eac1fb05e5 0x19825ebc5d50c02 0xb6418f82eb04ee) (w 0x18ac21e862484ef 0x10f621c848e863f 0xc025ecc0eb1069 0x39c1794bdb86b6)) (q (w 0x298e53187e097bb 0x25525efc2d71381 0x25445854be18c96 0x2f8e4f386ae92a3) (w 0x21825f2c6370601 0xb7c5ed4be792e6 0x11662ce845897b7 0x3d607780f50e41)))) (q (q (q (w 0x2fa62e1868d17cd 0x2fae2d182d113f1 0x2ce44284be997d2 0x116c22e86850d16) (w 0x2fb640e8759089a 0x2fb45f7c3430725 0x2d2a5f6c8eb10c2 0x193c345885115ba)) (q (w 0x199c3308b5510c2 0xacc15a862b12e6 0x115c22e8bed0562 0x168c40e8759089a) (w 0x7ec19787c29697 0x25da5f6c5c312ee 0x7ec2b24bf183f6 0x28742c583350f86))) (q (q (w 0x153c2e1845708ba 0x2fce22c8a1d90b2 0xc641c9826f12ed 0xe1c34288610cae) (w 0x117417c82df068a 0x202c04e809b08b6 0x7745ce4bf58fea 0x25dc2b1847908f6)) (q (w 0x2bd424e8a5f0bee 0x191c07f884d07b6 0x26c33883890622 0x153c3ac844d013a) (w 0x1bc5344bf78b1a 0x25da5fcc24b05ee 0x191c2d38bf903e2 0xe245fb8311107a)))))) (q (q (q (q (q (w 0x2fd43ee864110c2 0x26c3348bf10f86 0x116442c85c3013a 0x107452b8bed17e6) (w 0x2fce22c88590836 0x25cc1a1868510c1 0x116c22e839317ef 0xacc15a86bc97f3)) (q (w 0x84c4614bfb8e1e 0x2d2c3ee4bfd8b46 0x170c4b988610c82 0x2d2e42e8be91016) (w 0x2fa64fc82b117f1 0x10742098b4b0be5 0x2d2e3d38bf30f4e 0x2fce16b83510601))) (q (q (w 0x8ac46c80f50f11 0x2fe61a2839281eb 0xcbc3fa80f50fba 0x27e411c82b105ee) (w 0x191c4df884c81eb 0x20f45f68bf50fba 0x162c2ce85a710b2 0x3d41c6821f0b86)) (q (w 0x1f7415888ea81eb 0x21642ce823313f2 0x21624dfc1fb12ee 0x190431e838717da) (w 0x116c22e88610d0a 0x1f0a04dc09d0136 0x17cc04d80f5137e 0x170c20e84130ab2)))) (q (q (q (w 0x2fa204dc38d0f4e 0x215452b8bc90b46 0x170c20d841d0136 0x167450e409b9696) (w 0x2fac31588550be6 0x117404d880b05a2 0x1e9c20e84570826 0x2762e189728137)) (q (w 0x1a34430869310ba 0x26fe15a88f081eb 0xc0456e8b2f069a 0x214432084dd0fba) (w 0x2184319864f0d16 0x25cc3308b550cce 0x170c40e8759089a 0x21724fcc80b0f4e))) (q (q (w 0x3d410f89f90cd2 0xc1204dcb4b0136 0x1aac3ee80f58186 0x1c040fb81ff0c82) (w 0x193c26e82eb05da 0x1984333893b0c66 0x1d64226868b10a2 0x2f1c2e18be7103a)) (q (w 0x178c42a841b0bce 0x1fd24fcc21f0136 0x170c50ec32d112a 0x179c5e389f90f86) (w 0x249a4fcc09b0836 0x87c22d87dd17ee 0x19044304b4b88ba 0x2fa63308be78c96))))) (q (q (q (q (w 0x27e450e87c31696 0x106c2f38bc70b86 0x170c5f449f98136 0x10c434486fc9697) (w 0x193445485630cce 0x19840fb81ff0c9e 0x113450e87c312ee 0x16342a7881d0eb2)) (q (w 0x116442c8b4b0fba 0x179c5e385c313f2 0x26c2f188550836 0x214454a885c8137) (w 0x1a3434b869310c2 0x117440582d10c52 0x1e9a22cc09b08ae 0x2152344c9350592))) (q (q (w 0x18a434489f98b46 0x115c22e86710d32 0x116432e838d0136 0x157459746898a42) (w 0x2e8c2e5864f11e2 0x1d6422686670cc6 0x2b7449d854f103a 0x14a41ed850c943b)) (q (w 0x17f40e380af0afa 0x157438987230d8a 0x137459787010e1e 0x24ec56e8a1d09ae) (w 0x153c40e8759089a 0x216441e86410fba 0x168c2ce85a710aa 0x1b1250ec8610b16)))) (q (q (q (w 0x1cb42938b4b838e 0xc142c08bbf092e 0x198c4b0862f0c62 0x287224bc759089a) (w 0x2fba344c4590d12 0x1a2c31486850562 0x26c22b845b08ba 0x20f45748858943b)) (q (w 0x171442a85a10b2a 0x2efe2c585ad0b56 0x215416489330f4d 0x7b41454be98b46) (w 0x1c403e8721048a 0xbdc07c80fb01e6 0x2fa449987a70416 0x104c2d185a710aa))) (q (q (w 0x24e5f3809b0126 0x12f453f80ab11e1 0xe542d58295086a 0x19ec33c897313e6) (w 0x2184325835111d6 0x20743ac844d143a 0x214404987dd03db 0x2182049c4590d12)) (q (w 0x802344ca1d13e6 0x249c40f81dd0186 0x9c40e8759089a 0xf6c2d3883c8e43) (w 0x213424b82ff093a 0xd3431e863f10b2 0xbac3ee8add0e42 0x193c3268be710c2))))))))) (q (q (q (q (q (q (q (q (w 0x198c4f989610c62 0x1a2442889ef0cce 0x138442844978b16 0x24c3e1826d092e) (w 0x7dc450468988b2 0x2efc37c80e30e43 0x1d642268647109a 0x142241ec435103a)) (q (w 0x2efc33c867706aa 0x1c54426c6fd0b56 0x113441e82eb106a 0x10d4325881d0eb2) (w 0x1f74290826d0e8e 0x2874430897303da 0x2074226884c83db 0x20d43a387150c96))) (q (q (w 0x20743ac81ed05da 0x21844b984350a42 0x7fc4fc41ed943a 0x1c5407582f28e2b) (w 0x9b424b868903da 0x7b622c80930f86 0x7b43d3846b13f1 0x27e2049c0930f86)) (q (w 0x2cb20f6c9c503f6 0x19ec5368497856a 0x218441a86fd09f2 0x173c2e386410052) (w 0x18cc31b8a3f0ace 0x21540fd82eb05e6 0x11340f687dd0b46 0x21442c5881d0eb2)))) (q (q (q (w 0x1a261978a4c83db 0x18a434388610696 0x11741cd83950562 0x106c20e84570826) (w 0x7b43e181bf0136 0x1164049885d0f4e 0xce442e41ed90a2 0xe540628b608e2b)) (q (w 0x195c18d80270726 0x29dc45588bb0696 0x1d64226883d85b2 0x2bc478484d903a) (w 0x21341988a4c90ab 0x190443087150f86 0x214420d841d0826 0xd44452441390ba))) (q (q (w 0xcc445887f48837 0x21440f684130fba 0x7b6049885d08b2 0x7b404d86911139) (w 0x2692049c09310ba 0x214440581ed8562 0x189c31186930d22 0x24c04d845708ba)) (q (w 0xe9c32086988827 0x115c22e8bb2883b 0x2ce222cc0930136 0xac440e8759089a) (w 0x202a226c7a710a2 0x1164226871585a2 0x188c313841d0fba 0x117422b809b0126))))) (q (q (q (q (w 0x151220ec41310ba 0x27cc1cd84d5034e 0x202c158845708b6 0x1a2c259885d10c2) (w 0x188c313841d0d2e 0x117422b809b0126 0x236440544138826 0x188c31382b10d2e)) (q (w 0x117422b809b0126 0x2a5a20ec4130f12 0x107442887150562 0x115c04d80930c4e) (w 0x24e209878908ba 0x127a04dc2130d71 0x2f64179441381fe 0x11362718666883b))) (q (q (w 0x126222bc1dd0d45 0xeec1ff445987b6 0x11761a5839488b7 0x10ae293842b0a51) (w 0x932351c4a71101 0x2b4a38ac0b7017a 0x1d662438489127a 0xf6243803d0911)) (q (w 0x123a3c4c1f70401 0x27a2b4c5690776 0x24c402409f8126 0xdb6049836c8f4f) (w 0x24623e1c0931189 0x24c15e47dd8126 0x1fd6049894e857b 0x247a402c09312b9)))) (q (q (q (w 0x24c502480b8126 0x660498018903b 0x5a426c0931131 0x24c00740178126) (w 0x2146049897e801f 0x24e242cc0931285 0x24c51b485d8126 0x22660498a1a90c3)) (q (w 0x22fa049c093175d 0x222428648c5841e 0x247e2788a529233 0x87c49cc3430621) (w 0x253e1498b209287 0x2a824aec0dd0261 0x175c54f497f8d0e 0x281600c872693f3))) (q (q (w 0x280250dc0d501f9 0x17bc2ba4a1d88e6 0x17ac33745ef87a2 0x3c3994a3789e2) (w 0xeda51fc0170032 0x109454fc0170032 0x2cb61ea83d115a7 0x5c00780190035)) (q (w 0x226644c848a9673 0x2eaa21ec43d0a99 0x15c25b0c4f109d2 0x8bc04f4baf965a) (w 0x2efe2788b389767 0x2b0a5ecc5db0ae5 0x1740ab4ac38b56 0x17d427a868480bb)))))) (q (q (q (q (q (w 0x2f43124be78686 0x222a5f5c62317d3 0x643984bed90a2 0x1aa25f7c00f002e) (w 0x1a404f4bf596ce 0x4760a88157023a 0x54a5fbc0170f05 0x2f423b4bff8232)) (q (w 0x224e2ce8892817b 0x30060e781c9013d 0x8661ea82190ae5 0xc424bdc3d512f5) (w 0x17742b94c038466 0x301622f83ee8bbb 0x2fda603c3bb0c4e 0x13c45fbc00f0032))) (q (q (w 0xfc44b680589813 0xbdc1088b949817 0x2f4437d8676981b 0x21a453587fe981f) (w 0x304e2c985649823 0xbaa60ac34b1149 0x1144530441d883a 0x43c06682ec94c3)) (q (w 0xd5456d40cd9616 0x2dc616e8b709617 0x305e0d581bb0d51 0x1fea0dec1bd1741) (w 0x29ac3e24ba1800e 0x306e2f28a549833 0x127a60ec2b50735 0x126260fc0450092)))) (q (q (q (w 0xec41d9882309fa 0x2c1e5838a6c9843 0x1ff453cc65714f1 0x30964c0814c9847) (w 0x2ece5178bb30621 0x2e6a613c3db07e1 0x30643db4c2987b6 0x1fc461487f69833)) (q (w 0x1d3a615c67b0cae 0xdfc49087271852 0x12c0318069013e 0x66a612cc2512a6) (w 0x241a0cdc81b09aa 0x21942328b7117ea 0x119a5fac75f107e 0x1c0c2c58059184e))) (q (q (w 0x2e435d824f0d5e 0x33424d4c278142 0x1b1438086cd08f2 0x3c05785a90d82) (w 0x6640c989cf0736 0x2fd460f8c2703b2 0xeec1ea83d3007e 0x14a421584d5091a)) (q (w 0x5340d38a8b0a4e 0x28bc0cd801d00c6 0xd0c1aa83531242 0xbe40938c21184a) (w 0x6f42158b1687a7 0x17dc2fc8b9b13d6 0xf6c2c881bf147a 0x1eec3e087bf0f8a))))) (q (q (q (q (w 0x17dc3804b178e7a 0x2bec36280830cee 0x2e6e2158a8b0ebe 0x1b2c233810f1691) (w 0x307c3628a6d0e12 0xe541aa83531736 0x2a2c05085290856 0x213441481a7013e)) (q (w 0xbe409380110182 0x25a41764bf59842 0xf6c2c88b5c984f 0xc44393874f043e) (w 0x3dc61383431242 0x254c5fa83d301ba 0x2d3451e43d3962e 0x1fdc3a2898b08ca))) (q (q (w 0x2a2c294842b0fe2 0x6fc041834b06a6 0x30841e988a51616 0x21d21e9c6450952) (w 0x7c437386b91582 0x29b41a9841d0116 0x6f41cd8b0b072a 0x20bc42b8845037e)) (q (w 0x19141e987cb0ed6 0x14ac26f89c687a7 0x15541768a5d01d6 0xc4410f857f0c6e) (w 0xe541a183530cea 0x20fc2c881bf16e2 0x219c3e2875f1046 0x13f427c84530952)))) (q (q (q (w 0xf4e32283d31317 0x2bc57d896311e1 0x14a42158b0b06a6 0x6fc041839b072a) (w 0x12d41e9496389fa 0x195c24d87f687a7 0x2d243fb4b4d8c62 0x2d3433d834b0fe2)) (q (w 0x208c41e4b4d9846 0x114c27e87c50ebe 0x2e6a509cb4d1426 0x6f4585839506a6) (w 0x21525aec83f037e 0x17dc1cd85290856 0x19dc5c281bf06aa 0x18c423c84510cf6))) (q (q (w 0x2d7460f849b093e 0x2e1c15b48559842 0xbb417586e701d6 0x18e41a98a6d0116) (w 0x126c5858395037a 0x219c0df8b710736 0x1dac4178857108a 0x28ca42ac8550f96)) (q (w 0x8ac2bf874f0aae 0x10740f88245043e 0x1ea2519c8230ebe 0x29b45cdc2b50662) (w 0xac41ca86751466 0x16440df8b71134a 0x219c3e2875f107e 0x284c42a845309fa))))))) (q (q (q (q (q (q (w 0x47c08b8143096a 0xf4e32283d301fe 0x135c53e85f70d59 0x192c5cc80cd086a) (w 0x3044585897313e6 0x2d346118c191842 0xe6c0578a6c8d5b 0x5340d38a8b0a52)) (q (w 0x2484517819b00c6 0x211a509cc250686 0x12642fb83db1666 0x18cc31c8acd14fa) (w 0x1b2c50980dd05da 0x30845858b5d019a 0xbe40938b1717ea 0x21ea509c04512a6))) (q (q (w 0x1ab442a8a13152a 0x12a44c582f9024e 0x21a2356c3d30c8a 0x215427e898b952a) (w 0x12d435680ff023e 0x16021e9c64507a6 0x18c431a867b1286 0x16441ed86ad8932)) (q (w 0x12a440684b5100e 0x250e1e986451026 0x203425a8b49100d 0x204c4a180ff023e) (w 0x20324a1c3d30c8a 0xf4c4a184fd0952 0x250e19787fc87a7 0x30a44344a1390f6)))) (q (q (q (w 0xa8a5a6c9e9108e 0x12341eb84191062 0x76405d852709aa 0x8f44268829034e) (w 0xd0c51783110336 0x8141978699169a 0xbdc10986450422 0x8f61e984a901f2)) (q (w 0x1fc43fd821f173d 0xd0c1a583110fee 0xbdc109823d1856 0x8f61e984a901f2) (w 0x284a5a6c32f10f5 0x1ebc43a8a6b126a 0x3b40b94a1390ce 0x123438084d50d8e))) (q (q (w 0xeec1de83c10b8e 0x6fc0ac89071752 0x1d3c43280c101b6 0x13f4411883f0f52) (w 0x284c11e845309f2 0x81410582110426 0x49c07c82f703e2 0xf4c25482e90c8a)) (q (w 0x13f40cd40ed896a 0xbdc10282110e9e 0x814108874e8337 0x45c09e819a847b) (w 0xf4c076804d023e 0x87c49c867a81db 0x204424c8a5f0c62 0xf6c07c82f70426))))) (q (q (q (q (w 0x13f425a880d100e 0x204c1e984a9101a 0x1e820cdc0ed0c8a 0xbdc363c2050422) (w 0x3b40cd8117027a 0x1b6411240ed87a6 0x2e142c0819b8d3e 0x3ac319863705b6)) (q (w 0xf4e5b882f305d6 0xc4249cc37f1241 0x284e1a18675161a 0x16042ae81dd1491) (w 0xfc4214802b138e 0x6ec0a6805307e6 0x284c1ca8393034e 0x1ab4281850707a6))) (q (q (w 0x21042c883db16e2 0x1d8c413884f05f2 0xe4a586c4b510c6 0x284c1e9822b15ee) (w 0x3dc07886ad0036 0xbe4420859107b6 0x5244318763104e 0x27b404f4af7961a)) (q (w 0x1d94115892106fe 0x12d457b49ed92a6 0x91257bc86f0952 0x160410f8851119e) (w 0xf6c24e86390c6a 0x1f1c3b288410b22 0x46c0a184b510c6 0x1f1c57b80ff023e)))) (q (q (q (w 0x3b4407864510de 0xcbc4c889a295ef 0x87c1dd88710622 0x36c52f8907126a) (w 0x84c3d5801b10da 0x7c4102820b0422 0x218c1ed80f905ee 0x268e43788410952)) (q (w 0x2c3610282110035 0x191457b84b51345 0x2c3417b49a381da 0x2bdc4d18117027a) (w 0x8bc12240ed81da 0x80c15e8244827b 0x2bde0ee85809347 0x2e6623d80c30939))) (q (q (w 0x127407584ff12a1 0x18d42ab82ed0932 0xc4410f85810c6e 0x6fc5b883950686) (w 0x20dc3b982f9024e 0x9124a8c3db0b22 0x87c467877510a2 0x127431c86350b02)) (q (w 0x164407f811b0286 0x21f425a884907b6 0x21f425a884912a2 0x21cc32284a910d6) (w 0x17f25fac0ed102e 0x171c3878c118e46 0x159c4bb829b077a 0x153c4f58b9f0afa)))))) (q (q (q (q (q (w 0x82c10987b310f2 0xf6c07c82f703e2 0x217c41b88490b22 0x1f3c25a886b10e6) (w 0x1914254887d17ea 0x117c29540ed81da 0x3066057852897eb 0x126a611c4330049)) (q (w 0x16841fd4c2589fa 0x220c4784c27879a 0xcb43d84c298856 0x30b60c5849a9857) (w 0x247a617c25103dd 0x11cc201491f89d2 0x30ce19887969863 0x1fc2209c4130d59))) (q (q (w 0xf6c20946ad94d6 0x30de27e8c358b22 0x2c5e27e8b170f95 0x1d9c415896310c9) (w 0x1a61cc87510a6 0x258a61dc8a50696 0x25344944c3d88a2 0x30c62d38c30987f)) (q (w 0x117c620c5a70805 0x12c0a94c438a52 0x6fc5458962988b 0x311e078874e92c7) (w 0x912624c1531242 0x45c187874f040e 0x312e4bd86471892 0x24845d988290e9d)))) (q (q (q (w 0x27c1038b1c989b 0x45c08d830f0e9e 0x28bc6258069189a 0x1fdc1ca82b10686) (w 0x25ec41e81bf134a 0x191c432884b0ebe 0x13f460f8962963b 0x258e3238c21163a)) (q (w 0x2dc45858b070729 0x13f40de81bf10aa 0x1dac42b8867108a 0x191c17c812712c6) (w 0x215458b87c490ab 0x169420048558c8e 0x1bc61c8963879a 0x191c1f380ed10aa))) (q (q (w 0x2c1e037896290ab 0x7c449284d500b5 0xac43af82451466 0x16e2a7857f043e) (w 0x16c031813b1729 0x15fc10f8311022e 0x15645ae8b710cea 0xd0c1cd854f1046)) (q (w 0x16e0df858d072a 0x932519caf31891 0x1bc519830f0b4e 0xe6c1a182b100b6) (w 0x1f1443381bf072a 0x16e42a864701da 0x169c4288065187d 0x163461e8412861f))))) (q (q (q (q (w 0x2b02209c4fd183e 0x29b435d841d0dc6 0xe6c1ca80af06a6 0x215c0df85291616) (w 0x13f46108c1f0826 0x6fc0378c428827 0x16c27e8413162e 0x215432383e701da)) (q (w 0xc3e037830e80b7 0x1e8202dc64500b5 0x46c187441381ee 0x65c18746e3822e) (w 0x55448687a11242 0x2bb4371806f0e96 0x203427e8c35100e 0x3b4409864707ce))) (q (q (w 0x16e02d86450e96 0x2052371ca950f99 0x27b43fc4855952a 0x26040aa49ed9176) (w 0xe52509ca131467 0x18e433a82ed15b2 0x284c07f849d15ea 0x284e61a83db0b22)) (q (w 0x15f42c085f716a1 0xfcc214802b138e 0x140c509805307e2 0x16441ed8c3507a6) (w 0x6a1e9cb7105f2 0x243406e80f713da 0x218a214c06f02a6 0x213c42083d30c8e)))) (q (q (q (w 0xf4e4378763104e 0x45c08d83e7061d 0x3b41e98429023e 0x16c3e3880f0eca) (w 0x45c0a9405b8c8a 0xedc245430f81de 0xbdc5dd804d040a 0x2e521e9c0f902a6)) (q (w 0x18c07c82f70426 0xc3c1e9442980de 0x3b402d830f8852 0x198c5a286bc80b7) (w 0x7ec5b6476596aa 0x774350892493db 0xbac2c084d501d6 0x18e431a848905da))) (q (q (w 0x1dcc4a880ff093a 0xf6c5b889a5106e 0x1f3c0df8591072a 0x278c4904951861e) (w 0x3dc176872f0c72 0xd0c4a880dd01e2 0x191c43583db072a 0xc3c3e781bf1092)) (q (w 0x2ec620495190fa 0x1bc0ab894503b2 0x1cbc0f8892a93c7 0x37407880f705e6) (w 0xf9c1cd82b113c6 0x6fc4a8806f0c8e 0x3b418787cf10e6 0x16e322805b102e)))))))) (q (q (q (q (q (q (q (w 0x3b65ca803f0915 0x25461a8834b0fa1 0x278e2fa821f0b11 0x3062509ca5d07dd) (w 0xe41eb4ac18156 0x11402383068073 0x6ce0d98b4a95b3 0xe62579c4e9177d)) (q (w 0x2b441804b17856a 0x2cb258ec291052a 0x2f43124b4589d2 0x1cb423186c4817b) (w 0x29ea231c5fb0df6 0x19ea5a5c8330c96 0x3c42094947928e 0x2d4606e88a88827))) (q (q (w 0x2d7641a81f305d5 0x1af25dfc2070f79 0x2f3a24bc69f092e 0x1bc41c4bcf840a) (w 0x3066077811902a6 0x2efa61cc20f0add 0x114c33e4bbf842a 0x2bc2954c3d88aa)) (q (w 0x26de2c689b6987f 0x1e2620c5930aa5 0x5d4075842f04f2 0x1b5435b816102e6) (w 0x2bc20e86c10d76 0x107203cc52b124a 0x10be35e86a916e6 0x1f8c35bc1f10d71)))) (q (q (q (w 0xad4354842f083a 0xd4c4a883310f32 0x1d041ca839b06aa 0x16c0df87db0faa) (w 0x29ac3e846d58836 0x2dce3da87df065e 0x2dca621c3510729 0x1b5402d84a90836)) (q (w 0x312620d87b496e7 0x2c0a36ac05b0daa 0x19ec27a8c19179e 0x1f4432b89510e86) (w 0x1f4432b8a63065e 0x55a531c32f12a2 0x30325e7c0f90852 0x1472625c2f70426))) (q (q (w 0x4460c4c4d8332 0xf4e21483d29833 0x2f3c6268c199832 0x2f3e07c848909d2) (w 0x2dcc02d841b14c5 0x26040ab46d58daa 0x298e07c8c4a9303 0x106c5b9ca950fcd)) (q (w 0x306236ac05b0daa 0x122421f84f3099a 0x306607c84a90916 0x207c0ee8ac512e9) (w 0x7ec3ce4975924e 0x12a44bd88110662 0x1c2e355870a92f7 0x207c33d80cf098a))))) (q (q (q (q (w 0x131616b854f0c76 0x195c26286431025 0x7ec3ce83310fd6 0x200c4e281ff03ee) (w 0x2e52262c4910e92 0xd6c3f5897b0d72 0x3ac175897503e2 0x200c09382ed16e2)) (q (w 0x1f4c24882d70e92 0x122436a805b09aa 0x98c19249758952 0x1e841a1835b0fd6) (w 0x204408c8169098a 0x2bb41e68153128a 0x13c4529897500de 0x1f4c245848909d2))) (q (q (w 0x26cc36a84a900b6 0x16c36a87d305ae 0x1a7c0de86bc82d3 0x774085810d0536) (w 0x13f4493881f0cfa 0xcc43ce44c5804e 0x2dc435e869f03e6 0xd8c1b087eb037a)) (q (w 0xbac01384c506b6 0x1d24401880905da 0x5a440684fd05ae 0x131636a805b0fa6) (w 0x201a4bac59312dd 0x12d436a897b898a 0x31365a887d2958b 0x167c4bd4c4f80b6)))) (q (q (q (w 0xf642bd88130b12 0x87c31885f50932 0x13f449389550cfa 0x5a4406805b0fa6) (w 0x2b4217459f8daa 0x135440885230a4e 0x201c2458489079a 0x167c1b18361098a)) (q (w 0x200c4048c4f158a 0x13f402d87d30e92 0x215436a8169101a 0x20320b4c6d50f72) (w 0x167e25484c594ca 0xd6c2cf8bcf0989 0x16c3e9832f0fd6 0x1b5442a81690daa))) (q (q (w 0x131607782f682d3 0x6ac05580eb1491 0xbb406181dd0522 0x207c5f98393072a) (w 0x167e16b8351138a 0x1f8236ac1f11389 0x5a4407805b0b3e 0x80c11682488b3f)) (q (w 0x14c1df802c90ab 0x69c0a68a4911e2 0x9bc0af816d056a 0x3fc08585b704e2) (w 0x19e41c983950442 0x25ac18d817d170a 0x209c4278bdb12ca 0xb7c32b83510ec6)))))) (q (q (q (q (q (w 0x2f6c4f1867884df 0x9bc43786570b3a 0x12d443183e31082 0x1eac3fc83510952) (w 0x9be19780f90672 0xd4413784291301 0x167c3e3880f01f2 0x9be02d81690fc2)) (q (w 0x18ec5f985790cf1 0x27a2138c2d706a2 0xd44138881f0926 0x16ac55c42718c96) (w 0x25cc0558295086a 0xd444f988eb072a 0x27a433c85070a06 0x218c32587e106a2))) (q (q (w 0x21c42cf87c71832 0x16c0b4880f04de 0x2ac148845682d3 0x9be1c98395124e) (w 0x21ca1dfc1f3092d 0xcc43d94457914a 0x2dc407589c5077e 0x217c41b877305da)) (q (w 0xd341a7887305ae 0x1fa422b83451002 0x115e0b4881700b6 0xcbc24bc8b11001) (w 0x1fa440b88730af3 0x5a422b87cf00b6 0x207c061826e88af 0x1e41cd426f804e)))) (q (q (q (w 0x2cba2cfc1bf16e2 0x25ee56e8b55137e 0x9bc327834d0b3d 0x2b744e289310cc6) (w 0x217c41b877305da 0x21fc270887305ae 0x16c3f4887308ae 0x25ea2cfc169102e)) (q (w 0x1ecc2e88b2f0566 0x19343278801065a 0x1dcc33186670ca2 0x1fa4439885f106e) (w 0x21fc2cf87cf00b6 0x13840b4881708ae 0x5a4439845710fe 0x2b745fd8b2e80b7))) (q (q (w 0x195427c867a82d3 0x167e41a82ea88af 0x260605380211641 0x18ea532c07302e1) (w 0x26fa55cc83508fa 0xa642bf49bf96aa 0x177c2d18626958b 0x2f3e53887f8965f)) (q (w 0x197a5fdcbf50c51 0xcb43be4c198b8a 0x178c3164c4f8eee 0x44e022811298a3) (w 0x1af2629c2090add 0xacc4df4c558382 0x30ae1978c2a937f 0x30ac3ff83390f35))))) (q (q (q (q (w 0x315e33a8af49857 0x242222dc45b0ac5 0x29c1f949098b4e 0x2c5e0dd8b1698b3) (w 0x1fc262dc2050fad 0xcbc3fb4c5d865e 0x31862e1897698bf 0x318e2d185df0ad9)) (q (w 0x2422632c06902ad 0x13bc3374c6787ce 0x2c4e58980b498d3 0x27a635c22b048d) (w 0x2dbe2d3885116de 0x21445b7822f048d 0x1540164c6d8b4e 0x9ba016c07503fa))) (q (q (w 0xed42b1407582fe 0x78c1134c6f875e 0x2812639c31918e3 0x3152502c017001e) (w 0x313c3bc4c55835e 0x22a403a89c498eb 0xc0a03acad7072a 0xb741764ad785c2)) (q (w 0x30ce1978c3298ef 0x2f2201cc4430071 0x179c5e344438bbe 0x2bce2768af2978f) (w 0x288a512c6971449 0x16544624a23839e 0x2f260368c30918b 0x2982576c4b515d9)))) (q (q (q (w 0x13ac21e4a618092 0x268e00989a2887b 0xb2231c45508c5 0x2a2c614402d8782) (w 0x1e614980789853 0xb213bc65104ed 0x7e41df402d81ca 0x30c619787b4877f)) (q (w 0x6240c289690605 0x195c6398bda830b 0x18cc1814c7385be 0x254263cc17f14fe) (w 0x2b444e04c7b865e 0x1fb432b8a8e95a3 0x21a408f879298fb 0x32062e5856298ff))) (q (q (w 0x31cc2fd86df0e59 0x25ac33c829b0b6e 0x1602639c2df17b6 0x316a024c049008e) (w 0x16344214c5b8422 0x3cc3c14c838b22 0x18c5ca4c8581f6 0xeec5b44c8780de)) (q (w 0x3dc02e4b6985d6 0x322606e8aee80bb 0x123a645c03f076d 0x2a82646c3d501ee) (w 0x8d41884c8f8d22 0x169c428894c846b 0x324e2d2892c9923 0xe41eb84410515))))))) (q (q (q (q (q (q (w 0x2b444f183068073 0x11e424c49e38212 0x2dda64bc4bd192b 0x2cfc4e04c99807a) (w 0x195c4a38964967f 0x326e50f8676928f 0x1c4a59fc109167d 0x15f235fc5090d7e)) (q (w 0x6a64ec5ab0aaa 0x15b264fc0fb01e6 0x1c0c2344ca18bc2 0x29a44904ca38d76) (w 0x329e07d82f6994b 0x32a62e885c90e01 0x12ec5964cab89ae 0x10d425e8ac2995b))) (q (q (w 0x2702561c97313e6 0x15c1f94caf85be 0x30a62fb8c289963 0xf424383c915a5) (w 0x2bae27e8aea95a7 0x32ce05382b311ad 0xc0c11182211385 0x2a0c6074cb58602)) (q (w 0x24fa541ca7d0e1e 0x1c3db4cb780de 0x4400487829973 0x290652086249977) (w 0x280265ec5cf0ac5 0x169c65b4cbf89ce 0x2d765ae86a0996f 0x323a660c1f905e5)))) (q (q (q (w 0x7c44834cc389ce 0x331e0538890998b 0x25aa664c22903dd 0x216a129c2e504a6) (w 0x2de2665ca7d0c96 0x2de644882b70e9a 0x199a663ccc7026d 0x18fc4114ccd8b96)) (q (w 0x79c1824ccf906e 0x33462e8866683cf 0x23c22dfc5bf0549 0x18ea669c8230ebe) (w 0xb8428581e70c9e 0x1aa435e87170d42 0x2adc47841e78d82 0x334a55bcb55137e))) (q (q (w 0x6045494cd39096 0x335605388d69527 0x159266bc3450fcd 0xd143f04cd983fa) (w 0x22a43f34cdb8ff2 0x24f42f5856c99bb 0x337e12180be927b 0x2ce2670c5d714ad)) (q (w 0xb643e84ce38bae 0x17946344ce585ae 0x25e6239897898d3 0x2d9a52cc5d714b1) (w 0x7e45904b6783fe 0x339e4e281f3138a 0x1734674c1fb1751 0x33b60f989c499d7))))) (q (q (q (q (w 0x33be17680e116b9 0x33ba678c6831169 0x193c5994835906a 0x3fc40f4cef8dfa) (w 0x33d6103824699e7 0x127a650cb2d1941 0x22a267bc0ff09ea 0xf540384cf981ce)) (q (w 0x168c4a488ad0aea 0x289a67dc20f0bc6 0x33f62d3820f079a 0xe6c15a8b531171) (w 0x17843164cff838a 0x1d9654487649a03 0x114400f80df03cd 0x4c409a849b0762))) (q (q (w 0x138c6698109093a 0x18cc318864f1566 0x4820f3c6610cce 0x1d1c5588cd38426) (w 0x79c2e185cd0ba2 0xd3c5aa85210ce2 0x79e60e8395069a 0x7a410985a31191)) (q (w 0x9ec1398a090fc6 0x198c33084e30b9a 0x14c31c86310c6a 0x2a4c09a849b003e) (w 0xe544c6818b031e 0xe6c15882b50566 0x79c3a087db0fbe 0xe4a0f3cb550ce2)))) (q (q (q (w 0x23261a681e98566 0x18c4327850b0935 0x11e425e849a9a07 0x340c33186611952) (w 0x340e36086c50e2e 0x15d20f3c1b703cd 0x84c2d18bcb165a 0x173465487e30976)) (q (w 0x2a2433086c50b86 0x1f6c1cd82b50566 0x19444e687d50e82 0x22420f3c1e7036e) (w 0xe54053834d069e 0x2702682c1350736 0x3412683c2df068a 0x1e643d48109036e))) (q (q (w 0x18fc0f387390f4a 0xe541a78ce683cf 0x1f141cd82b50566 0x34263af884b1046) (w 0x342e1d883b30939 0x340c2288453093d 0x2a341a78d0b1a07 0xe6c15a82b3072a)) (q (w 0x14843388d090212 0x1f144648ce69a13 0x339e3af884b1046 0x340c39e82d71329) (w 0x339c0848d0b1192 0x19c468481af0382 0x18e447041af8a42 0x63c09a849b00a6)))))) (q (q (q (q (q (w 0xad4159898d0316 0x23861cd83950562 0x20d641a81f91645 0x1f8c2d181b711c1) (w 0x1ed43ef89ab08d6 0x19c40d787410fb6 0x2c840e08d04835f 0x27141a6834f03ba)) (q (w 0xbb40748bdf060a 0x1e5c3d482d70212 0x1ce43cf87a50f32 0x6be31f81e7035e) (w 0x88424e847b0d41 0xc1431e887b07b6 0x1aa435e8cd505c2 0xad4159801f069e))) (q (q (w 0xe6c09a8131072a 0x4243b7883310b6 0x1ec431f81b710d2 0x30720d7c1af0fce) (w 0x42468141e78382 0x2386413876310c6 0xec41d988891045 0x7145458a8d19fe)) (q (w 0x26561a78aaa9113 0x23240f3888911c1 0x7146824889932a 0x1e943d487ab0212) (w 0x19c431f88890e72 0x63c4684889835e 0x19c4189898d11c3 0x1d92555c7db0e82)))) (q (q (q (w 0x1f5455587d115be 0xad40e287db0e82 0x1f8445c8a970566 0x1d960d788890f32) (w 0x1a7c110863d10f5 0x7c17080df060a 0x221c09a81310d7a 0x216c0f3839b0566)) (q (w 0x21a4084876f1066 0x1f9c43881c50c7e 0x6be0d787650f62 0x1cae22a872b0bf9) (w 0x16023b2c4310ac5 0x16a444c3db0b22 0x93a555c1d11802 0x2c8e1098adf8b46))) (q (q (w 0x307607c84b302ad 0xe4c14782731121 0x1944330831902fa 0x339e0ca812299ab) (w 0x1fec682c5cd0ccd 0x342633186510f36 0x343649d8b550f59 0x343e3d689070f5d)) (q (w 0x54a622c04d1889 0x17344c94bb7976e 0xec438b89189a23 0x2bc47886c1131a) (w 0x10b4318864d031e 0x198c587852b1516 0x2a344ec87470cce 0x13844f98a970526))))) (q (q (q (q (w 0x4246854919838a 0x193432888f106d2 0x1bac3338663085a 0x1c5c295850d0d82) (w 0x63c5458a8d0d82 0x288a1b4c1c50a4e 0x1b060058035024a 0x268a375c5a318a1)) (q (w 0xa4c57d47178456 0x298254bc6770cfa 0x298624d8499021a 0x17ca587c0f30d8d) (w 0x121a628c4170846 0x315c24f4d13894a 0xc6414b867898af 0x2c6c3dc429786ba))) (q (q (w 0xa9c132435d961e 0x82435c43218642 0x3456647878c9637 0x2d5433384dd0df9) (w 0x30262748c089a2f 0xd7c18d81890cf5 0xc6410f8c2e8313 0x1be21afc2df0602)) (q (w 0x19843318435193a 0x32762c98b1e985f 0x22941a886450ef5 0x13f424f4d198f1a) (w 0x19e456183929a37 0x15a2561c64b13d2 0xbcc17580dd0c6e 0x34761a58ac28ad3)))) (q (w 0x2eda60cc64d1831 0x2f9c24f40338066 0x2f9e0848b3f15ea 0x2ed240fc35b103d) (w 0x13d45a44d1f81ce 0x1693 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,102261359853621),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(18,22972247214591635689095172),(22,454903697558937605),(24,8560190076241860485272),(25,534854781771470565713586045061),(28,564561111473924030507882152068),(30,14765719685),(36,57181517660167),(44,1188963496839159812),(45,139653010686105),(46,972865490711093381),(47,7674638256168252833925),(50,1044945627757355141),(53,7416383839136856023180),(56,900803498022609028),(58,314460346467232060887276101638),(60,8861379633112344753566131535298844298635716476934),(65,69825498669088),(69,14942214005766452543494),(73,128657961754787),(77,16980418741),(78,15905841277),(79,95668115996806),(81,55529028624429),(90,8560190061397178253444),(94,633897239908289932248034672840),(102,10256632928501460303895),(107,999920078253367443),(108,100065961246871),(118,1026939475719397524),(122,247725469846380563),(135,10256632915856673923090),(136,10256777031044749778962),(137,212949262803023434589264822288),(142,65289927142855976902885510),(144,15839568036),(145,963857191877664914),(146,963870386419851410),(151,14764515349),(158,824255500577439880),(159,6494001601654664929431),(173,125236872338649382154235876181535344427014),(180,17614238560734473457059873699915997190),(190,549474892626935839),(194,571991241227755547),(196,572024226845179935),(205,163424407381511107640194809860),(207,139653010940059),(215,9408974484765070073881),(217,123616244075262640916799494),(222,53332622778385),(240,549484237871685667),(243,35737148006417),(244,35738289037357),(246,11879063617),(256,1393944955634238029669111417706056277599240196),(268,129757741424773),(274,1324087980348203042),(275,1324114368627269666),(282,855784546259722390),(283,1035927981531652258),(286,963869837133758550),(297,571991241496305699),(299,2150098839976533167854894152990724),(311,12961311758887716257744121076692197382),(312,38388006922701498422321205),(315,562982392571469850),(331,572024226845179951),(337,77380624464303882124443856),(338,128654404575399),(350,97318390186118),(354,869294245496012936),(355,905324140684271752),(358,1153052360249286801),(368,14499438109751106387972),(391,118759538204825),(399,1153052362061488304),(400,105014904578210),(428,119686534117683002794442758),(430,105564190449728),(431,6051266209990364848183),(434,1582186424452580546205703156662278),(435,2555776748051376657561661292544006),(436,20937876475001057692959566288476381200),(438,869299743993495686),(470,89070240825411),(475,887298196832829572),(476,109412279795844),(479,132042519677083008819631920249563324235782),(482,1459208065542299652),(483,1459221259950268420),(485,15369609417),(489,118759403757714),(491,1026932878649892996),(494,179226167279687),(495,179227241021511),(496,3763523139640452431888),(497,14362935495),(498,15436677319),(499,15436792007),(510,65289410742128095838478472),(520,12950091770787864870978),(521,864780199165861952),(522,923326993851793540),(525,69825498456119),(526,1787965339506868230),(527,986377388634980484),(528,1058434982672908420),(530,128657491853447),(532,118759403757705),(533,53332622811168),(535,250087464424338234599222149126),(542,9445746394416463216788),(545,130307497607292),(550,8389492813),(555,69825498669118),(556,463922444504809545),(557,4706034071859358215387355275894882),(558,69823350923296),(561,18445188629502782599727253331441336326),(563,1513254010118275088),(564,1513262256791060496),(565,68726255165485),(567,8032096675049588280127517135863814),(571,1008921229187940496),(574,1787978535861379090),(587,9371783728250885775415),(597,9445746397716005183689),(610,99516809420947),(615,121506639339666),(644,12913153249393756520478),(645,12913288357932669026334),(646,12913288357382577635358),(653,1008928926708973726),(654,1144037465621479582),(655,1144036915530088606),(681,486445941139087405),(685,1044945626281050265),(686,468430992672432175),(688,563007134804385837),(692,8117540229332121067556),(700,76776124413251057923661879),(715,1062976521022054601),(716,129757876101284),(719,14647012061240264540164),(729,549500184615862322),(732,36876296268389996135145517),(735,131403183644839),(750,1058471819668201636),(759,1044961021390069924),(765,1648378493627318318),(766,1648386740300103726),(774,1144045712696983726),(836,9335106463470296932410),(845,247607956756579826726766428164),(846,262470492148165809933201719312),(847,14499438098204019703812),(848,14647012050793696116740),(849,125908847091913),(850,14794586003383372529668),(851,14794766178158820032578),(852,14610172612439680614406),(853,15089733908562725355524),(854,60453153741537363517571137),(857,3252489),(858,3318025),(859,16980418597),(860,16980418724),(861,14351918195407746891782),(862,14462598659850004201478),(863,29017724957496356041375762),(864,529896674200265659208277532805),(865,1801489334743490578),(866,15089787958356128956422),(867,864790645331607616),(869,3252503),(871,3350807),(872,3219739),(873,37782658456577109414674438),(874,11073413173),(875,13221625997),(877,3252519),(879,3350823),(880,2251510887994791519974630409420804),(881,1135006070667485236),(884,3350833),(885,1153047412648313005),(886,89070240825351),(888,3252549),(890,3252551),(891,14757827656764711682078),(892,269902968788186869195566759980),(893,33551602663466231138893870),(894,14610298737421724516418),(895,141304223744096),(896,15053020595190753755202),(899,10883930309550351187974),(901,222855202038946936513196244996),(902,3187055),(903,14499618272979467206722),(904,2251609940124814520603068091187230),(906,127557375934609),(907,824253850504642696),(908,89070240825423),(910,69827377856604),(912,144296506903534699018170883200149044117508),(915,900808995714924616),(916,774708206148550700),(917,38085258972452033805811718),(919,1144003375592931454),(920,1026909785281298532),(921,1035916984536039526),(931,1024091),(935,963859390498111574),(937,126456052408487),(940,9445872501804106449096),(942,810737003167514676),(946,3984965149814424313933),(961,729666712316706840),(964,11419197076557505870962197447618498712027061600260),(976,864780198695960640),(979,77077581325616841105809542),(990,819744202422255670),(993,1013416030708703366),(1003,1134996176338190460),(1006,106114751643782),(1015,837758600931737658),(1018,1148524020670529670),(1026,1148522920890466438),(1029,105015240040582),(1037,8117297056945496178820),(1038,869299743725060230),(1039,571989591960494102),(1040,55012028462222078203019400),(1042,68725986730009),(1044,102815008759955),(1046,172883715272957970601425144716768766377988),(1048,15906480276),(1050,14647012061240868675590),(1052,8191327264457475932294),(1054,314466089307601593394048442374),(1062,842273746370896019),(1064,11879563398),(1066,8560329678483788947592),(1068,69823435900427531747131526),(1070,631420754960805335682658869382),(1072,77077728877051432578449542),(1088,125908847100105),(1089,53332421566496),(1090,423386197889835030),(1091,436896996973273119),(1092,463924643527991334),(1093,127005875372168),(1094,900819442350571592),(1095,68725987065936),(1096,23575861470594266571079686),(1097,1153052362330136749),(1098,8389492795),(1099,11878801470),(1100,70730204200761626937688216),(1101,15905824890),(1102,140754468831457),(1103,12148047893),(1104,2150158270771006118228631549427716),(1105,864796144299327633),(1106,6510092350),(1107,30240126828564),(1108,3691421716),(1109,3959857188),(1110,1153051262348198033),(1111,1153051262348337297),(1112,53330676506679),(1113,4362584089),(1114,9445746397716004733073),(1115,15369412756),(1116,53330676531225),(1117,3959857172),(1118,127554490146961),(1119,127558718169252),(1120,127558718234797),(1121,127556302192804),(1122,15504023725),(1123,127554960015524),(1124,35737819275309),(1125,102816619536547),(1126,55528894382125),(1127,11073396786),(1128,68725987065888),(1129,14832083052),(1130,15906611325),(1131,23576710020813959689478148),(1132,4362469401),(1133,75318694191126),(1134,1153027620230914201),(1135,14610384314610737578050),(1136,563003283963379743),(1137,127555161325607),(1138,120960775823507),(1139,122604070322286),(1140,572010485164728352),(1141,69823350890544),(1142,139103322169492),(1143,1013430875927879833),(1144,2150158270771006118235229424582662),(1145,572024229194063927),(1146,1153052362061512897),(1147,905323041172668552),(1148,128106527227976),(1149,1049449226176331828),(1150,1153052362330144961),(1151,76472860116369143835926688),(1152,8301940162807540662408),(1153,8412440461270913384512),(1154,129757943210185),(1155,56631627382820),(1156,1013428676904665224),(1157,1026920231916568620),(1158,905307647808528520),(1159,11878793260),(1160,99516138307731),(1161,1393944955634461170844327495498267018135904262),(1162,68010047216041584393093256),(1163,70126110063690805182267524),(1164,563003284097851417),(1165,1044941228704391304),(1166,869295345141858454),(1167,1139539363417817152),(1168,104465886896278),(1169,106115154436246),(1170,119687235224564391571881990),(1171,34088551882790),(1172,574469467638996418572978274436),(1173,824255499839234184),(1174,127558718398628),(1175,8412580045369423429668),(1176,8389361723),(1177,68727664844845),(1178,69827377799213),(1179,128105184821300),(1180,842273746572271766),(1181,8389484645),(1182,1153060608398893261),(1183,127555496943752),(1184,633893310309008307953238999184),(1185,1139537161709469754),(1186,972864940955304072),(1187,534855084113389746731600011319),(1188,15369347208),(1189,127555094233224),(1190,127555161317512),(1191,106179065888221067641339624942728562917380),(1192,837769594772398143),(1193,102816619552918),(1194,572024229395619902),(1195,9371810715761507786807),(1196,1139541010738348096),(1197,32439150084116),(1198,81915763957782),(1199,140202833830042),(1200,8389361715),(1201,1031443075414147208),(1202,69822948237334),(1203,1153061707910348975),(1204,69825297104947),(1205,571991241496346666),(1206,468414498119122961),(1207,499958389490360388),(1208,105015843971218),(1209,8523849836),(1210,499958389288804420),(1211,59380540940324),(1212,1153051260469248145),(1213,170157302175528129783450955514526300479494),(1214,129208187396292),(1215,140204712960220),(1216,106179065685387067177924971431675125899270),(1217,8302025743848535761049),(1218,1148557008972873936),(1219,15571132549),(1220,127008962584740),(1221,1135024762365157462),(1222,2555776747748960717202868393869318),(1223,1153027620230865041),(1224,139102919360660),(1225,563009334029361188),(1226,35737819144217),(1227,83015275585556),(1228,128655344099495),(1229,752158319288533062),(1230,10805059632),(1231,1004356049392238624),(1232,486445941273698372),(1233,779214005940240520),(1234,6510092336),(1235,35738087776294),(1236,3557179417),(1237,3959857177),(1238,1144019866924359705),(1239,55529297059885),(1240,1153027619291398207),(1241,9999654962),(1242,120959432826930),(1243,60480052568134),(1244,1144016568389640217),(1245,391843406298685460),(1246,35738087776281),(1247,20771013044145257318815120054573842438),(1248,391847256133091353),(1249,1582191373794443236556237485244420),(1250,3691421732),(1251,255045572327589054522597621764),(1252,29139205824520),(1253,7010587006257308270729),(1254,35738087776288),(1255,139103120875674),(1256,120960709107860),(1257,30240126844950),(1258,9445800448059164459184),(1259,8389607521),(1260,8389402683),(1261,9445795944457926213803),(1262,121505699700868),(1263,109961968525449),(1264,140754468700365),(1265,574474000999981850562608422937),(1266,1044945626281066649),(1267,14351864145614343290884),(1268,69827377741886),(1269,53332421566534),(1270,468429891147571245),(1271,68725651185684),(1272,837765198806908986),(1273,8523849820),(1274,129757741654212),(1275,68725651185700),(1276,1139541012483932224),(1277,7674638256168789745804),(1278,463918595878494230),(1279,7969961814378463568008),(1280,633895425966095133300089233584),(1281,631421359829687645951894233222),(1282,1053962173263970376),(1283,131406605836410),(1284,262469585527588075253608267780),(1285,6752228991040648011912),(1286,129757741613220),(1287,14832099453),(1288,9445881512850846253229),(1289,172881056776391677436787119654297764478982),(1290,3210102802482041643047),(1291,65288156192370657375739954),(1292,127558718357677),(1293,810731505945059460),(1294,633895425966095133299619266705),(1295,2576128491667288936085706539925510),(1296,1153051262348558512),(1297,869278850789572753),(1298,1071986468787331217),(1299,1044961020786090148),(1300,864793391425880128),(1301,1153052361323290800),(1302,972888031169290388),(1303,12752183431),(1304,3286111874179291240596150509764612),(1305,7969682573058013405246),(1306,14832083003),(1307,140754468774093),(1308,547234787033035534247176380561),(1309,9445881505704087896241),(1310,38387453524891685003911241),(1311,1053968771273293926),(1312,633896635297553904786826084390),(1313,64684393799417097904922632),(1314,1148524020133920928),(1315,9408852908468805566609),(1316,554626153516774707917492453380),(1317,2251600032976984778332598683672619),(1318,1053962173263855674),(1319,1053962173263740972),(1320,481919248948936746),(1321,1053962173263904832),(1322,1053962173263806516),(1323,1139541013557887076),(1324,139104127500332),(1325,3800295016303744548899),(1326,2576128492272047016320048250077190),(1327,463926291855884326),(1328,252568180981081323446043262992),(1329,118760679055513),(1330,202679577162711057),(1331,1053962173263822902),(1332,963857191877664917),(1333,572010484829003835),(1334,119688341966159519812812806),(1335,1677885447),(1336,69823350923289),(1337,75318694191124),(1338,120960976674843),(1339,69825498406943),(1340,69825297129531),(1341,8187830322),(1342,8523825231),(1343,69827175915551),(1344,1744450650320982405170890815881220),(1345,21103969149531304465220683371974770718),(1346,141304223744064),(1347,141304223498319),(1348,35738087579673),(1349,6510207008),(1350,2147688455),(1351,100063745957947),(1352,549473243359518746),(1353,34636696854548),(1354,8523849825),(1355,21103725730898245409430911948840632326),(1356,139104126533676),(1357,1076452127142633570),(1358,1139541009933041716),(1359,8634058123378244501636),(1360,140754468774108),(1361,122604070322238),(1362,1135035763589218428),(1363,32439284260889),(1364,549473243359535130),(1365,9371729704300569567366),(1366,34088820334614),(1367,328780366661976081),(1368,564532698138107373520033136656),(1369,12214222855),(1370,1157550457016320096),(1371,170156138857637947955733449976270035296262),(1372,65965413987461547400656257359443705860),(1373,628911625031406149845175746576),(1374,572024230267805751),(1375,3837386685926659637270),(1376,53332622581777),(1377,4686036000755170156606),(1378,4058752127208773902383),(1379,9445795944457926213807),(1380,131400163344478),(1381,69217681669002059599462444),(1382,572024230268117079),(1383,572024229194113079),(1384,4685968438514153873433),(1385,1053963273715253449),(1386,1026941675816714440),(1387,118779397026608461018873860),(1388,4161200135),(1389,53330676531231),(1390,53330676473887),(1391,125905893884040),(1392,8707908163813372436644),(1393,53327991848980),(1394,972865490711134341),(1395,1144036915530088609),(1396,4058752127208774099017),(1397,4685909891718998056985),(1398,13490135173),(1399,139102919524500),(1400,972861642219094149),(1401,139103926198368),(1402,4058752127208035762198),(1403,3837386691973973581859),(1404,617050328923709510),(1405,2576170576490284032236265043787782),(1406,982954919263072627079889969158),(1407,14497120277),(1408,887268507200036962),(1409,12148048025),(1410,14765719573),(1411,1031443075414147225),(1412,3837386685927331012616),(1413,69825498456095),(1414,1008905833407463520),(1415,864790645331632192),(1416,127555161341961),(1417,8560190061397178253461),(1418,14765162565),(1419,35738289020945),(1420,21103644591356310488466182758950109190),(1421,139103590326435),(1422,571991241227903023),(1423,486445941139087396),(1424,12961311729172318836749695477174288388),(1425,125906229526664),(1426,14496727133),(1427,972846247176478770),(1428,563009334029361220),(1429,2150175607069896720337866078683142),(1430,128658230165701),(1431,1139541562978074800),(1432,980486293957030778804621639746),(1433,119688268377364150849486914),(1434,328791912003870725),(1435,8389402715),(1436,1053965472738410592),(1437,119988322720105807885680644),(1438,391843406298685448),(1439,391851654649405465),(1440,3800421132487614578713),(1441,9932873797),(1442,1139539363954925765),(1443,14462814860124271362078),(1444,1004359347591520278),(1445,138546988474418),(1446,1035930730780131430),(1447,900816142943199364),(1448,9999671349),(1449,20771155021009460529056559064525438982),(1450,8389484589),(1451,29140413898787),(1452,8560226109437932765329),(1453,1153052360450842800),(1454,119988322805685195720671236),(1455,53332622319625),(1456,1144053409278304382),(1457,7969817686545936883848),(1458,139103724937412),(1459,119989614136321549866778630),(1460,887266307975061540),(1461,1139541010739052724),(1462,468429891147571236),(1463,905319193620234374),(1464,434195),(1465,1135007170179113014),(1466,572024229395415071),(1467,8117540269468389785732),(1468,2150158270771006041674036698923024),(1469,1144013822228578430),(1470,15369576629),(1471,9445777915215808602288),(1472,1044961019443609733),(1473,125907571703941),(1474,572024229798092847),(1475,982944340424173133789904551940),(1476,120959433629843),(1477,1044931882184147077),(1478,127555161342085),(1479,12147916837),(1480,68725986951200),(1481,68725986951193),(1482,1026939475719258244),(1483,887305894756647045),(1484,47833453600787),(1485,76472454139309256669011985),(1486,2150185509078721673959301611405318),(1487,463926292795432998),(1488,125356808290357),(1489,436899746289295377),(1490,15839568073),(1491,1044945627421900945),(1492,486445391383437348),(1493,1144042962843959422),(1494,3837377684774920298501),(1495,1053969871523233956),(1496,65289890285396626502729873),(1497,855784545118765200),(1498,436896996301938708),(1499,65289890285392777876488328),(1500,12147916933),(1501,12147957893),(1502,1144036915731415198),(1503,1031424381300129846),(1504,129758144225455),(1505,140754468831451),(1506,129208119943341),(1507,130306759041148),(1508,118760746303633),(1509,129208187396260),(1510,698092031062720554),(1511,8264979084378001383449),(1512,69827176415279),(1513,1148547112495489214),(1514,55528894341140),(1515,9445881512852255801520),(1516,1139539913710534820),(1517,69822948237350),(1518,3557064729),(1519,391847256133115929),(1520,572025878663061566),(1521,9777071615334374490116),(1522,54429986775078),(1523,633902372972501819284898897945),(1524,9445804952208547651729),(1525,1153052362330144913),(1526,1040432129840840838),(1527,1053967671761666148),(1528,486445391383273517),(1529,571992890495377446),(1530,114905475416096),(1531,1053962173263577112),(1532,35738087776304),(1533,77380034168461628520759328),(1534,125907034874022),(1535,7969961797884983795848),(1536,869290396399902854),(1537,127006345191574),(1538,941309501624598596),(1539,589330793883374830065117896774),(1540,1139539363417489432),(1541,79792941346134117385961476),(1542,1026939475719528596),(1543,314473646127153998485709750338),(1544,1765480330611736622),(1545,486444291670482980),(1546,69825498456123),(1547,14610172622886114959366),(1548,68726658211932),(1549,9335119983066211582004),(1550,1013409432699347080),(1551,6308945927),(1552,117656267792451),(1553,32945885226412326380421124),(1554,572010484829143062),(1555,1031443075883933894),(1556,1416248422593385538386665881712020217504333830),(1557,99514124288044),(1558,423386199232077855),(1559,20771662145633617718882062355829112876),(1560,1139513522276188212),(1561,139100770697260),(1562,6752080344761529720905),(1563,6752080344761731047497),(1564,129757943210157),(1565,6862760808104476549173),(1566,8523472958),(1567,436899744678412305),(1568,486444289992597549),(1569,69823350890528),(1570,118757524668551),(1571,7895936130809961939030),(1572,6715425560588701933620),(1573,118760679055508),(1574,864791194013007925),(1575,815235099330445336),(1576,1135037413527871660),(1577,1062977070777671843),(1578,118477608307068424572575750),(1579,38387232159450402956763158),(1580,3837283095438648811537),(1581,1135006622973837436),(1582,1139520669034807354),(1583,1139528365616316474),(1584,130299040931876),(1585,16980418756),(1586,972865490711117969),(1587,8486515702584170848392),(1588,140754468741325),(1589,1044935730676400291),(1590,905324141422559366),(1591,59380608049219),(1592,1324114368627302439),(1593,4686022489956019560503),(1594,684579032687542296),(1595,3556933651),(1596,571991241227771935),(1597,9334872255943540219967),(1598,102266796236867),(1599,9297983254902872915992),(1600,4612154448320548937796),(1601,125357748199527),(1602,815240603197677592),(1603,1026939472565141641),(1604,139102919524373),(1605,887299847174111366),(1606,1031445275443667077),(1607,139103590686940),(1608,905313145903448198),(1609,15369576612),(1610,51683154124870),(1611,51133398310982),(1612,990910677425340550),(1613,21103969159436033373218885481657401350),(1614,486444289992597540),(1615,1008905833206161504),(1616,1053969871523233997),(1617,237708971168674583382570696710),(1618,64684541936379023087304853),(1619,12148048005),(1620,123315045777652445849600045),(1621,1010196855010560369844457848877),(1622,128658229993563),(1623,391847256401567769),(1624,3837283095438648614929),(1625,193140409191569816914415919108),(1626,2089281327771814240621441486815236),(1627,110513066713241),(1628,102266661806138),(1629,89070643503128),(1630,3837377684775188856877),(1631,5192923326320705598845535582232752),(1632,29140078198789),(1633,139103590686939),(1634,90716622331972),(1635,1582149281112950643513230092304390),(1636,96218677280931),(1637,16912474191),(1638,68726255485005),(1639,8456421443),(1640,68725651382317),(1641,15839568053),(1642,309508586273183539191775100934),(1643,9297978736455878959163),(1644,3984965149814423920645),(1645,8264979114614571147327),(1646,1135007169977425940),(1647,70427603630811067465212044),(1648,139104127500388),(1649,9335119977568653639776),(1650,102266795630643),(1651,963858841145106578),(1652,3984960646213118894125),(1653,4612149944719243649069),(1654,30240126902307),(1655,119688268305301607734149186),(1656,633902377953672231466661314705),(1657,83017289097269),(1658,1044961019443855523),(1659,122605680648262),(1660,3691421721),(1661,1153047412111417496),(1662,15369576621),(1663,2535541384400568912233950777384966),(1664,9445777926760882086064),(1665,171523084062913868362424267772336674045958),(1666,68726255484973),(1667,391848905669009433),(1668,1026922981165604956),(1669,5839020054),(1670,125355869315179),(1671,8486529189183997968420),(1672,563007134804320292),(1673,123709823836356),(1674,9335083946568181350424),(1675,980486294030817753450192322605),(1676,8523404651941750906904),(1677,572010484829044758),(1678,4686036000755170156603),(1679,436896996302168089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2470950,get4 s2470950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2470950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251a55ec6571579 0x9c590494786b6 0x87400a80fc9a43 0x214448b8c6d00de) (w 0x15342a181990b4e 0x12c434884ed08e2 0x14446478775007a 0x22742f384710a86)) (q (w 0x348e25884ed0d22 0x66469182f518d9 0x150c28887750a9a 0x12c434884ed08e2) (w 0x25040488b6e9a47 0x66407c833505ea 0x150c28887750a9a 0x12c4276869108e2))) (q (q (w 0x1f3c0fd88a69283 0x1ecc69187e91282 0x150c647851110f2 0x1a44238889d0bce) (w 0x229e06e84b109da 0x3c00b83b7090d 0x2bba4a0c4250032 0x31a42eb8941114e)) (q (w 0x13b42588691113a 0x31a64d5879a914f 0x2a7e1e783c9153d 0x2892691c0f31895) (w 0x289634787f519e2 0x19e406181dd0dc1 0xd6c4b28bdb12d6 0x95a061c297004e)))) (q (q (q (w 0x19e42db81df018a 0xa5c013896b0636 0xc040c5811083bf 0x2e746404111860a) (w 0x95e23d84791412 0x2e54245800b0065 0x18ec5d682568067 0x320621d84768dc3)) (q (w 0x542678c7dd0755 0x18ea692c39f061a 0x244a693c2d90cae 0x1734331864d0e8e) (w 0x12fc31d49138cce 0x34ae0708c769a53 0x2f9e2c883db17cd 0x1d2696c5e3067d))) (q (q (w 0x139444c407586a2 0x136c55b8cc69133 0xd4c4f9839b09c6 0x39c0db88b306aa) (w 0x34be42b882f0ed6 0xb6c1798981026d 0xbb41cd835506a6 0x26060db80e71166)) (q (w 0x32ae3318cab0cc1 0x2272698c32d0f5d 0x12ac2878a9f0bae 0x1a443ac84ab8d22) (w 0x22762ac8d130eda 0x227644e8c8f10e9 0xa44055870718e1 0xe54180831902fa))))) (q (q (q (q (w 0x19441a282df17f2 0x9ba383c8570ed6 0x2292638c34515ba 0x190443e49199232) (w 0xcbc60a87fc9a67 0x21ea69ac8131a66 0x16c3c88d351232 0x204c2908d330ce2)) (q (w 0xd5455b8d309a6b 0x1d1c4b984350526 0x6dc4f9839b072a 0x20bc3b58d1d0ffa) (w 0x34c6409887d10ae 0x34c443d8a711285 0xc3a4a1c81310fa 0x21bc4a187910966))) (q (q (w 0x139459649439a6a 0x250a698c4890916 0x3bc50549438c82 0x2ca62e68b289417) (w 0x1ff269ac33510f5 0x84c43a4d37864e 0x1ebc32886610b9a 0x1cca69cc9430666)) (q (w 0x3cc17b4ca7994e 0x168c6294ca7994e 0x19842e685c310ea 0x329c4a183330f5e) (w 0x250a653c6511a72 0x250c69b8ca71a6a 0x329e34b886e9287 0x192c3fe837110f9)))) (q (q (q (w 0x24cc3d74d358ca2 0xcd443d86510666 0x1a12499c3270ffa 0x18042e08a030642) (w 0x86c5bb8d310baa 0xccc3b682f70412 0xe745eb421b8d2e 0x14b429c8a3f17a6)) (q (w 0x280e34b84eb09ca 0x17842ea8511147d 0xe7c3fa8a25116a 0x33c245ac6970eda) (w 0x289634b85350a32 0x1f0c1d586170a91 0x22d451286850c12 0x280e34b876d1406))) (q (q (w 0x1a141d2861310b9 0x217634b85470a86 0x21842f085d5147d 0x217428885190fba) (w 0x15ca42ec76d116a 0x217424280930baa 0xbd407d80f30e66 0xeaa049ca030436)) (q (w 0x152c23a87f51476 0x24c43a421b8d2e 0x2a0a049c86f1266 0x136c4e08aa716aa) (w 0x194416f89f309c6 0x20bc049887d06b6 0xc9c3fe89430fca 0xccc3d7833510f6)))))) (q (q (q (q (q (w 0xcd443d865113ae 0x259a049c3270ffa 0xeac04f81a717ea 0x1e9c34688dd131e) (w 0x27643fe47a785a2 0x217619a887b064e 0x95437d84e313e5 0x194433c896b052e)) (q (w 0xb7c41789e90a06 0x21ec19987af06b6 0x1f9419387fd066a 0x28e452348619286) (w 0x1f741d587f508ea 0x1a5c0e9821b0a32 0x24c3c8885d10de 0x21f4259876d0666))) (q (q (w 0x21bc049879110c2 0x145410d486190ba 0x9540af87108437 0xa5c18d89e90cf2) (w 0xd6c328896b0312 0x219c256821b10fa 0x217443781d310c2 0x1ebc3b680930f22)) (q (w 0x250c3f282df0666 0xc9c3fe833510f6 0x4140d481308127 0x2a4c0c188848353) (w 0x1c7210dc1050262 0x12c461347118b86 0x195c479485d88e2 0x1f9445887fc90c3)))) (q (q (q (w 0x22d604988131286 0x23ce27684b30911 0x219c47989c10f21 0x21ec1a282df11da) (w 0x204c4a187e50e0e 0x129444e48ed8126 0x3e43c889c110ce 0x13b41a282df11da)) (q (w 0x250c3f2870710f6 0x22d443780931026 0x84c2ba489d8ffa 0x23b6343866e916b) (w 0x21d2479c32d1139 0xbdc10984e11a0a 0x1ebc67f879101f2 0x215c417876b11e6))) (q (q (w 0x24c40989430fca 0x24245ff83e691e7 0x3e4531842907a6 0xcb40d744298966) (w 0xe541a8887d1213 0x1f942148791036e 0x21bc32e8943113a 0x24e049881311e6)) (q (w 0x2d32214c21f03dd 0x1e2049c89d0126 0x22942708b710e8e 0x21ec38389a5037e) (w 0x2b7442b882f0ed6 0xbaa44ec0930f96 0xcc43d78b71077e 0x22941a683450ffa))))) (q (q (q (q (w 0xb5c42b882f0ed6 0x227404987cb15ba 0x23ce4d78874913b 0x62c0538021129d) (w 0x4c409b83950736 0xbb416d82f3038a 0x227432087e49267 0x250e0738932913b)) (q (w 0x1e4244ec89d10f9 0x2274338805b1302 0x148442b882f0ed6 0x227604987cb071a) (w 0x1a3443d8a9510f9 0x253e44e88130d26 0x209443e87a70f21 0x1f2c3b68a9509c2))) (q (q (w 0x1e9e44e88130126 0x180421d8bc3147d 0x1894316887d1542 0x177c44e881305a2) (w 0x253c2d187a710f6 0x219c32387e492cf 0x195c33c8acd06b6 0x18943fe85f512ce)) (q (w 0x1e9c43d85df0656 0x168c44e881305a2 0x33023d3c875129e 0x12a4244494f81d2) (w 0x280e1158cf492cf 0xa02512c0631701 0xae40fd85ab04aa 0x1cb437387af0bf6)))) (q (q (q (w 0x2b34362808b066e 0x195c53b829710f6 0x215c3b582d913b2 0x1f2c3d3889d1026) (w 0xfac4b742818126 0x220c2158d1b181e 0xd940d6818b0a52 0x6f44aa8acd17a2)) (q (w 0xcac43d41ad89fa 0xa043fe81ad0c96 0x191c43384fd037a 0xbe442b882f0ed6) (w 0x21142c9889d1026 0xdc10e41ad8f4e 0x12d45b142818512 0x3004140806b013e))) (q (q (w 0x169c127894d1236 0x1e9c2ac809300de 0x1db444e881305a2 0x1ae320887d035a) (w 0x6b63fe89af0f5d 0x1e4404988250f95 0x26ac3fe428180d6 0x1f2c140887b0656)) (q (w 0x1e4444e88130126 0xca43fe406b80d6 0x1e9c46687af13b2 0x1f2c16b889d1026) (w 0x1ae03587e50126 0x1e9c19583370359 0x24c3e5889d1026 0x2182035c06b10f6))))))) (q (q (q (q (q (q (w 0x12bc4ff41ad89ea 0xa265b386fc8503 0x248a15cc4b5160d 0x24aa0a0cc010282) (w 0xac17846e7840e 0xfca1e3c3c70052 0x12140ab40a5814a 0x195c0ef47a788fe)) (q (w 0x30e32b80c283bf 0x47c14089231801 0x1ac653428180de 0x1f0c4cb8922908b) (w 0x1ac437876d034e 0x1f2c16b87e50f22 0xb441d548678126 0x1ff41b58867113b))) (q (q (w 0x1f2c16b82d90fca 0x1f2c17688450126 0x1f2c3c880e70126 0x26ac3c848458126) (w 0x21d2433c0930f96 0x323c07387af17aa 0x1f2c43387fd0662 0x21bc27687910126)) (q (w 0x198443d486780d6 0x136c4f7492b90ce 0xbcc16d81ff1142 0x17142e58d2b05da) (w 0x1dac495896f81ce 0x1f2c3c88857105e 0x24ae433887b0126 0x1e4449586331351)))) (q (q (q (w 0x6ba495c0930f96 0x217467d89978c82 0x21f4345863f07ce 0x1e4449588751a5e) (w 0x219c43d88451026 0x24c3e5806b10de 0x2116156860c8f23 0x219e04988f30f95)) (q (w 0x1d6403784ab18cd 0x12cc3b68c8f090e 0x1ac43784ed0f22 0x12ae035886f0d22) (w 0x12cc64688e50e65 0x1cce3c8806b10de 0x12ac43d89f31a65 0x1b4c49d828891e7))) (q (q (w 0x1354271873310ea 0x232c5b888f30e8e 0x21ec42b882f0ed6 0x12ac04983410f96) (w 0x138c4504733871a 0x3ac071891303ee 0x24ec3a388a9138a 0x215c417876b11e7)) (q (w 0x12ac43d80930f96 0x83c2d188be8ed7 0x1ccc3f2876b10ea 0xe3425580930682) (w 0x190468e887c8127 0x21ec41787070fca 0x24e04987fd0956 0x1e4403584b310dd))))) (q (q (q (q (w 0x1c1e11f83108957 0x1fd43f28c7310f9 0x1db41d58343103a 0x1e44049881303a6) (w 0x198a399c06b10de 0x74c16883ab1a6a 0x204c34b887b0f22 0x1ac43784d50126)) (q (w 0xdb439987fc8ed7 0x1db416883ab1a6a 0x12ac4c1847510f6 0x204c0e986970ed6) (w 0x1e44035886f0126 0x10e455083d68e67 0x3dc0e988ff0d2a 0x1e44255873309da))) (q (q (w 0x1ac43780931026 0x1ac43784ed090e 0x13b447787330956 0x24c40987330f22) (w 0x1ff23b5c06b10de 0x19bc2ed832b10ce 0x1dac577843d147e 0x74c27683370f5e)) (q (w 0x1ccc34a84ab0f22 0x1ac43780931026 0x24e336862880d7 0x1cfa21ec0dd1265) (w 0x28bc3a144ab865e 0x1342598a328e67 0x22cc65d476b8096 0x1dae009876b0edb)))) (q (q (q (w 0x1e843b5805b0ed9 0xdac00980110012 0x27c432087330686 0x1d0c04a808d012e) (w 0x78c2d888a08e67 0x2e7c5d480eb077a 0x1da43ab82f1120e 0x9142d185a703e2)) (q (w 0x1d6c02082d1049a 0x191c3b0804b0ea2 0x5744b5864500d6 0x195c16c831b02be) (w 0xc441a186410eea 0x1ccc3a1804d009e 0x2ff449a876883c7 0xb1439d83350ee2))) (q (q (w 0x1dd402581e30e7e 0x78e3a1804f0c82 0x2540f18389145d 0x25c39983130c82) (w 0x177c45a41e38e86 0x16c607c8c44858b 0xcac39f80750f41 0x4c0048011065e)) (q (w 0x78c3a8875b0082 0xbb406e8c448e67 0x16c40f1873f05ae 0x1d5e5da81e28e87) (w 0x1d2c192832904cd 0x25c009834306a2 0x1ccc3b8476b83c6 0x108c4f8876b13d2)))))) (q (q (q (q (q (w 0x1dd428e819f10c2 0x25c04a808d0c7e 0x13425184f503c6 0x39c255419f80a2) (w 0x147619787708957 0x67c3b08b050ead 0x24008801b09aa 0x67e00987431976)) (q (w 0x1dc2267c4cf0911 0xc9c19a87ef13b2 0x1cce00980090022 0x4c00480110036) (w 0x1d5c68f873e8eaf 0x24008801b0e96 0x4c3a18cbb03c6 0xda425587708ed7))) (q (q (w 0x2341a2834d13e2 0xda60f18097012a 0x2b5c1cc82910d79 0x13dc0548369060e) (w 0x4d4293852b003e 0x71444388e90262 0x1d6c02081090ed6 0x24008801b0ea2)) (q (w 0x78c00987431976 0x1ccc3a54369833e 0x6e42934399838a 0xda43b084a309ea) (w 0x4400d8051009a 0x4c3a18cbb0012 0x11ec069419f833e 0x25dc015856281a7)))) (q (q (q (w 0x12ae19a877086d3 0x4c1ccc3990035 0x28c2399c0090022 0x4cc07480e116ae) (w 0x1ccc39f81b10386 0x78c18183050532 0x24008801b1976 0x4b445440e18026)) (q (w 0x78c399873f01c2 0x22a2070c0131976 0x4c65d80e10252 0x85c2ee40e183c6) (w 0x2400883988253 0x38439f80131976 0x4b6168824481c3 0x27c419789190ee1))) (q (q (w 0x2540468395068a 0x32ec00d81e3012e 0x4400487a101c2 0x1cfa070c7570026) (w 0x4c65d80e11352 0x18cc4eb851c81c3 0xb7c4f882d70e7e 0x4400d81e301c2)) (q (w 0x25c04a80130012 0x7640a640e1811a 0x254046804b009a 0x70e3ab80e101f2) (w 0xefa10bcb7100f1 0xd34198873b16e2 0xbac63889f104de 0x1d6c0f182d705da))))) (q (q (q (q (w 0x23404b80410ea2 0x138410b4399812a 0x9bc0df89a51106 0xbb41758c71110e) (w 0x1d443ad81e305ae 0x221c1cc87710082 0x24008801b0f42 0x38425487610026)) (q (w 0x78c0e1873f033e 0x13c025812c81c3 0xb5c17581f101c2 0x3860f181c30e7e) (w 0x27c2096c32713e1 0x192c32b8771065e 0x128c27a81e3159e 0x18fc3ba8051009a))) (q (q (w 0x23404b8095094a 0x2184096419f81c2 0x13d43ba819f0e96 0x13425284a30c7e) (w 0x25407081e300a2 0x3072028c08d012e 0x2ff43b4412d83a6 0xccc330873b0b9a)) (q (w 0x424027849b0c62 0x12c070812d1976 0x1443b081e30026 0x142c2718410809f) (w 0x2a9c5aa87470cc6 0x1fbc39d89650ca2 0x2400883270666 0x78c3a8875b0026)))) (q (q (q (w 0x32ec0848521009e 0x12c070874b025a 0x1443b081e30026 0x340a027c74b0956) (w 0x23240f3839506a2 0xcb44ca873b036e 0x341c4f8832f0ee2 0x14843a880410212)) (q (w 0x23404b809501c2 0x78c02780510ec2 0x25400884ce809f 0x1cdc25985b080a3) (w 0x1e82027c0e1009e 0x53c0d381d3139a 0x1cdc17684b301ba 0x2402680111356))) (q (q (w 0xb5c070804b0026 0x1fbc0f1804f0e7e 0x23600480110026 0x245204ac17f0729) (w 0x13407387370966 0xb5c17680dd0096 0x384027873f03c6 0x13ac24440978e96)) (q (w 0x12cc028895f084a 0x1d439780e70e6e 0x3743ad80410ea2 0x24008801305da) (w 0x13c39f82d7012e 0xd02004c0e103c6 0xc94244825d09da 0xe541a180510012)))))))) (q (q (q (q (q (q (q (w 0x1cdc259814f034e 0x13417680dd01ce 0x1cfc16b80e10096 0xe3404681e3009e) (w 0xb445104009812e 0x4e16886288023 0x1aa020c5770c91 0x222c035404b8b2a)) (q (w 0x13e2bb83e4809b 0xf9a028c5770c19 0x181403540758aee 0x25e2c4806a811b) (w 0x1d4a070c577046d 0x166c035412d8aee 0x70e322806a833f 0x1aa0f1c59d00d5))) (q (q (w 0x18f403542178c86 0x8ce119806a846f 0x1aa1a0c5ff00d5 0x8b403543998c0e) (w 0xf962c3806a845b 0x1aa118c23100d5 0x165c03543e79312 0x10965b2806a8823)) (q (w 0x1aa255c59900d5 0x15dc15144cf90b2 0x14765e2806a8547 0x1aa2c3cc0300d5) (w 0x2314035458997da 0x165e449806a8b2b 0x1aa2ccc85500d5 0x15dc687459b93c6)))) (q (q (q (w 0x1ae68c806a8b3b 0x1a122bbc5771089 0x1f5a2d8c60906f2 0x326426a8af313e6) (w 0x18fc39785210842 0x2d622eec009094a 0x1ef22ffc5a708e6 0x260439786411152)) (q (w 0x39c38c86ed075a 0x1d3a302c75d0f42 0x190431f87bd1a0e 0x12cc57989408c0f) (w 0x26ec3a7460d8a42 0x6dc320863f0f7a 0x18f63c180dd0e5e 0x41c0538ab71121))) (q (q (w 0x4c409b83950526 0x3740db88d90e8e 0x25cc26a84351036 0x1c6437683ad13e6) (w 0x246400d46438012 0x1f5c321874f0bba 0x206c21e801a8bbb 0x1d744f984d51a26)) (q (w 0xedc321874f0bba 0x1f5c38c86ed075a 0x29c4344443d8012 0x2420a841f0842) (w 0x10f61c6843d0c0a 0x24093863d1035 0x132430381608bbb 0x1b440b981310196))))) (q (q (q (q (w 0xa4c29580af0d7a 0xe540c786ed0736 0x71426a85270e5e 0x108421e85dd15e6) (w 0x1ef2065c0090e32 0x108457986411162 0x108440d86890012 0xe343028415083e)) (q (w 0x37406541618012 0x2422065c72f02c2 0x105420f8a4d0c82 0x1e220b0c0090842) (w 0x170c2b987310b9a 0x3a40f8864d0c9e 0x271469586630cce 0x1ef40b0875d13de))) (q (q (w 0xedc40d864109aa 0x1cbc38c86ed075a 0x28d400480cb0fae 0x18f4004843d1036) (w 0x32a074c43d024e 0x32e07487d7087a 0x1084338860d00b5 0x1e0c1c68415083e)) (q (w 0x1e2074c0090196 0x12a426a874f1106 0x2b7406e848b1036 0x19043de82d705da) (w 0x1bb41d683b70626 0x6fc06587830e32 0x2445289a516e2 0x10bc35c873082c3)))) (q (q (q (w 0x12d426a87271746 0x3740f8848b1036 0x1fbc45d88ab0692 0x2694452829302c2) (w 0x1c6437683ad076e 0x183400d80e90e5e 0x105421080cb0f06 0x1ef20b0c009083e)) (q (w 0x22c4344443d8c82 0x1cbc0b0875d087a 0x1e0c306801b01d2 0x107c20a84210196) (w 0x39c57141618012 0x140453f8526887b 0x18160228a808bbb 0x2a24690834703d1))) (q (q (w 0xb6417581f305da 0x9dc2618ca883d3 0x9de32886611262 0x344a0f3c1e703d1) (w 0x138433341e989da 0x181e00487dc8987 0xdb204fc009013d 0x243e1436d8012)) (q (w 0xaf600482bc8c1b 0x201231ec0090fe9 0x2440546438012 0x1926004881c8c8b) (w 0x1052344c0091071 0x2421044158012 0x1ae600489288843 0xeda20fc009083d)))))) (q (q (q (q (q (w 0x2442843b78012 0x133e00484ce8da3 0x4722c4c0090b11 0x24600411d8012) (w 0x1cce0048c6c8ddb 0x2dba39bc0091931 0x24648473b8012 0x1d0e0048c8a8e7f)) (q (w 0x2a7a3a5c009128d 0x2455547518012 0x50600481408ea7 0x27ea004c0090501) (w 0x97c6644281859e 0x1d5e07c8966859f 0x1d6e1238231013d 0x9ba3b0c10912c9))) (q (q (w 0x46c04f4095812a 0x1da608d831084df 0xeaa1d1c3a30c0e 0x26ac3fc476b8c92) (w 0x26bc3fc476d8656 0xd240d583948ee3 0x209c42789808eeb 0x26ac3c647898ec6)) (q (w 0xe4a3c8c38d00b6 0x1dd421783470aba 0xe1c34247af8a9e 0x23c31f851b0c82) (w 0x18942d384770122 0x2bcc2788a110c02 0x1e4434388ed1786 0xb242f3838d0ff2)))) (q (q (q (w 0x1e243c643878662 0x18045d280bc8f13 0x25fc51b8af3130a 0x1bfc43985df0b46) (w 0x2f45ea886c817b 0x1eac3c680e70f12 0x98c35c4789870e 0x1b4441485c115da)) (q (w 0x169c25a806f0c4a 0x27143f042638c02 0xe1c3d581fb0c82 0x16c33880bd10da) (w 0x21b205ec789071a 0x2f443843878ee2 0x1dc619b880e817b 0x4dc09981b51385))) (q (q (w 0x21c405e87708f13 0x1e4634989e08ee3 0x203a3e1c6ed02a9 0x2f6443647cb8f22) (w 0xb5c4e288cd03e2 0x1a4c671866e8fbb 0x1f2e40787cb0fcb 0x181c3f7c66b0755)) (q (w 0x1fd6490811b0272 0xc34376806902a9 0x6c3fa83730c92 0x1fd624580f101ee) (w 0x1204324830d1445 0x46c383814c8ffb 0x5043fe87ef0c0e 0x1892383c7f50902))))) (q (q (q (q (w 0x1a4c16885d70682 0x1ff6301809e8feb 0x2bcc38387dd0fc1 0x1f760f187f48e0f) (w 0x1f2a2edc5db1749 0x1c1e3d5880f0e0e 0x233417586b710d9 0x18a235bc2d70f56)) (q (w 0x263c16888dd0ffa 0x203a3e5c98f1902 0xaba3f2c4190fca 0xe7c1d2822f0c06) (w 0x121464387a70dda 0x34943e547f588fe 0x121432380750572 0x1d0c12247cb88fe))) (q (q (w 0xe9408b822f04c2 0x1fd43d381530dda 0x11fc33687cb190e 0x203c3f28693090a) (w 0xe9435b87e0874b 0xe9640787dd0e0e 0xb44316890703c5 0x10e443681fb0d26)) (q (w 0xe9459c8b2d0882 0x1eac40787070776 0x11fe1e68424874b 0x1dc405e83a510e1) (w 0x1ade5798ad2874b 0xe943c6876d101d 0xe1a1d2c0bd10e2 0x13a43498aa10656)))) (q (q (q (w 0x1dc41d287ab101e 0x1f1a05ec871017a 0xe1e43880bd066a 0x24421d2ca7110e5) (w 0x25dc07f8273179a 0x1c1e16f83030722 0x1f843c68d0710c5 0x18fc320880f0ff2)) (q (w 0x2f43e3832f070e 0xcbc3fc83a510e2 0x1e3443880bd0f8e 0x25a1d2c387101e) (w 0x87c2bd876d83c6 0x2b4418383d90bea 0x1dc60848351167e 0x2f43e38b030749))) (q (q (w 0xe1c320805a8f4f 0xf0442047cb874a 0x6ec0a68a4900de 0x3fc38381a70356) (w 0xc0c48382230442 0x8dc16f80c10602 0x7c419c87ab0ff2 0x84c4368b0d05ea)) (q (w 0x21c41978cdb0f4e 0x16c40780bd0f8e 0xe1c1d287cb0fc2 0xe1e2ef84aa817b) (w 0x21b21d2c48305ed 0x120e3d582d7119a 0x19840f885c30955 0x8dc439864b138a))))))) (q (q (q (q (q (q (w 0x122a383c483017a 0x81c10a86b901e2 0x1e9e1e6806f1926 0x10123e5c9b312cd) (w 0x21ca21fc43f0876 0x1f2c26a89f30c7e 0x17f23e5c2d7017a 0xeec2b847e5853a)) (q (w 0x2e6434f86b11816 0x7c40fc81f305da 0x21042c883db138a 0x1f2c43180750572) (w 0xb5c4138763024e 0x33e43c647cb8b46 0x1eac24187070f96 0x1c1e32087e08907))) (q (q (w 0x174446f47cb8906 0x1f2c439897316aa 0x213c4138763106a 0x1fd63c680bd0f56) (w 0x17340fd858d1325 0x280c5c1801a8ffb 0x202e2d288058c0e 0x1bc41e3c3c712d9)) (q (w 0x18e42e886fd143e 0x12742fb85f912e6 0xf6c61a850315ea 0x21b440588410b22) (w 0x47c43181c3126a 0x1d8c07f81170236 0x202e05e884f104e 0x17e431c83c7143d)))) (q (q (q (w 0x3341ed8af5093a 0x1bc465486cf0a0e 0x2d544b985d10dfa 0x30d4066c5030b22) (w 0x213c413876310c6 0x21043f080bd024e 0x70c3f088730c8e 0x24321e3c5590fc2)) (q (w 0x21cc02d880b00de 0x1fd43e583c70fc2 0x16c40287ab0906 0x1f2c1e385a50fc2) (w 0x20163d584830fea 0x8cc00480750571 0xf1c40283750622 0x1f2c439805b1016))) (q (q (w 0x1eac24187e10fea 0x2449a886c8013 0x1eac05e87cb10e6 0x19244e5814c8013) (w 0xf1e4918a230dda 0x120e32883270ff1 0x1eaa3e5c4a914c5 0x138c66847e1926a)) (q (w 0x2f424186608feb 0x2f446984888907 0x158c2a78236900b 0x21040f88c129017) (w 0x201431784b505ee 0x243e380bd0cc2 0x204e0e78c64900b 0x206e00488b70f8d))))) (q (q (q (q (w 0x206c43685cd1009 0x1f1c07c87ab017a 0x327c17b48058012 0x2424187c69037) (w 0x1f1c109881a8907 0x81417b481b8012 0x8b40f188c2903b 0x314c40d482f840a)) (q (w 0x170c00487c70b46 0x2f43d585cd10da 0xd4456144838906 0x1f863f080bc9037) (w 0x2f241acb8f12ed 0x19744cb483992e6 0x1e34241880f017a 0x1445f54841900a))) (q (q (w 0xf341e884770122 0x20e42e185750546 0x2f2c42088730d32 0x2f432e82130b46) (w 0xa8e00487c70906 0x21b449a899710e5 0x20143c687ab0546 0x2f432e8483101e)) (q (w 0x84c04e84aa8547 0x2f43f0886d0907 0x2615180090f8e 0xa8c004823710e5) (w 0xa8e66d88b28013 0xa8a3d5c32d0011 0x2f3a151c7ab0c82 0xa8c4398009065a)))) (q (q (q (w 0xa4c0c58cc68547 0x24136839b072a 0x39c3b1884f0262 0xa8e0db82a30f8e) (w 0x7c410588ab0f8d 0x2d9a3d5c7f90012 0x1d8c17682eb01c6 0x2c0c3e347e1904e)) (q (w 0x24ec37e87e1100b 0x10d43d5884f104e 0x1d1c32886630cc2 0x1fe405e82a30f1a) (w 0x20e64cc828a8fc3 0x1a451382470dae 0xb244a485a31796 0x1f8416c88049083))) (q (q (w 0x1eac004884110da 0xa8c3c686610b86 0x1eae05e87f90ca2 0x3823f0c5a70ab5) (w 0x1d8c47948058556 0x1c1c05e884f104e 0xe34151878d00b6 0x254181470790da)) (q (w 0x25616b89c505da 0x1c1c10785a3118d 0x1b5c14548458012 0x18c034801b04b6) (w 0xb243d589490012 0x289c2f182a30f1a 0x24383820f0b46 0xa2c04886d68037)))))) (q (q (q (q (q (w 0x1654320812d01c2 0x16c164801b002a 0x289c1c682a30f1a 0x1c1c2f185a3041e) (w 0x1f1a00dc8450012 0x1eac004801b065a 0xa8e19980088037 0x2400d8329101d)) (q (w 0x22ac3a387208daf 0x172c2e280eb01c6 0xb64328866105da 0x2f442788270ec6) (w 0x2f63e386d70ff2 0x6e00d82a3101d 0x21043c640bd817a 0x83c2f182ed01ce))) (q (q (w 0x1f1c05e82d910da 0x1b5c3fc80090036 0x8bc09f89228013 0x3407e401b8dda) (w 0x2a543ca40bd802a 0x4fe02d8009104a 0x26fa144c2890df1 0x27cc26b84dd1616)) (q (w 0x2b340fc8ab88547 0x2bec2fb8555083a 0x1ddc15a88f10d52 0x1e414984df0662) (w 0x2dc445289a51616 0x1e4c03581bf0106 0x1e5441e877d027e 0x243c087350f0e)))) (q (q (q (w 0x2a2c4c0406b80b6 0x2403581c5151a 0x4dc053811280f3 0x308421e80e70922) (w 0x34ac149835100f2 0x2a2c58588b90736 0x1e6004806b038a 0x2a2c03c88371285)) (q (w 0x2403581c5151a 0x1e65498b7480d7 0x25545af8bd106c9 0x8403c860509fa) (w 0xbcc454863305b6 0x39c0dc82ed026e 0x1e6695843d1356 0x205c40187491012))) (q (q (w 0x16c004806b0efe 0x118426e852a80b7 0x149c0578b2a80d7 0x137459841138a56) (w 0x15f209fca8b124a 0x1a8a1b2c45108aa 0x12c44be80751132 0x121a21ec3cd10ba)) (q (w 0x10f41e684b109d6 0x135e1a88c3c887b 0x15562d184b70f4d 0x2792302c2d113c9) (w 0x168c302880903da 0x113c0dc85288daf 0x1b5c3c3800908a6 0x155421e46d78012))))) (q (q (q (q (w 0x168c17486d7087b 0x16142c8821f1076 0x155622a845106ca 0x1554429858d06c9) (w 0x15543178a7c8aab 0x1b5e35880588b0b 0x20ec22c863f1095 0x161442f863508a6)) (q (w 0x12d43d345858aaa 0x16142d0843c8e0f 0x15542a7885305d2 0x18dc4678c92887b) (w 0x16162aa854f10a6 0x113c29184d51369 0x16441f783bb08a6 0x10f400485851076))) (q (q (w 0x114422785550c6e 0x5be0b782ec887b 0x12642aac63506c9 0x12cc27684868b0b) (w 0x2a2c319816e8e43 0x1c840048a7d0a46 0x1c86229844f1996 0x114c227816f0a45)) (q (w 0x19043ed416f9516 0x5be42f816f05ae 0x1d8e228844f07dd 0x29f432b832b0fe5) (w 0x19c402d878d9996 0x2cb20b7c52102de 0xbba3d3cc631986 0x127c0fd86390256)))) (q (q (q (w 0x1e1c42587a50932 0xeec39081e9066e 0x214c2c983f307de 0x114422787dd0f4e) (w 0x5bc0048ccb08a6 0x70c3ed412b887a 0x4ac0b7c80909ae 0x8dc42f412b887a)) (q (w 0x12aa095c43d0256 0x229c41d41e9841e 0x207c3f942ef8256 0x1f6c480832b01fe) (w 0x4ac41d806f0386 0x2c4409b4721887a 0x181c11880e7034e 0x20ec0cf81cd0c1a))) (q (q (w 0x23fa306c43d0256 0x183423882d1197e 0x10f4095883b033e 0xbbc39087870d2a) (w 0x5bc095883b0962 0x8da0b7c43d05de 0x217a177c05b087a 0xbbc21e82370f1a)) (q (w 0x3c38c416f82de 0x16a177c019002e 0x2b8202dc6870d22 0x12c4004460d888a) (w 0x1a3e34780088963 0x22348c6910011 0x12cc00444ed89da 0x1a5634b80088967))))))))) (q (q (q (q (q (q (q (q (w 0x22296c52d0011 0x13bc004468b8d16 0x13ae275800889df 0x22236c46d0011) (w 0x144400445158a2a 0x144e28980088a23 0x2228cc5190011 0x14bc00445178a2e)) (q (w 0x14c629880088a5f 0x22238c4710011 0x11d400445378a6e 0x15062a0800888eb) (w 0x2229cc5390011 0x14f400445338a66 0x12de25b80088a7b 0x22256c4ad0011))) (q (q (w 0x14d400444a5894a 0x74e0e980088a6b 0x2229dc53b0011 0x14fc00444e589ca) (w 0x139e27380088a7f 0x22287c50f0011 0x72c00441cd839a 0x7560ea80088397)) (q (w 0x220e8c1d10011 0x150c004454d8a9a 0x151e2a380088a87 0x222a4c5490011) (w 0x152c00445458a8a 0x146e290851a8013 0x12e223bc52108ed 0x148427944b98a42)))) (q (q (q (w 0x76629081d889e7 0x16a290c5210d31 0x168c50c405b8d26 0x1a5e04887528a97) (w 0xa022d8c68d0b61 0x169c3024281839e 0x1a6625886b68c0b 0x66a35bc4171941)) (q (w 0x60463c419b808e 0x62632b81888303 0x153214bc657052d 0x18aa390c4b703a6) (w 0x1d4e04f86070732 0x150c2a6819903aa 0x5bc19a87c08f0f 0x217c26b87da82df))) (q (q (w 0x5bc40482370386 0x122c28d84b289af 0x6fc545478d9322 0x114c2aa84588f4b) (w 0x1e9e238862c8aab 0x161622984510b09 0x1d622aac5910aa9 0x13b42a184710bbe)) (q (w 0x212c2c284d68f57 0x2ac41e682c48b0b 0x162c2c8858d1076 0x22404380850b0a) (w 0x1f04206840b080e 0x2022042c4d7087a 0x10f43e087a5066a 0x1294042408789ae))))) (q (q (q (q (w 0x3e40eb4089810e 0x128c0ca82c58912 0x150c05d8471009e 0x135c21e87c10a8e) (w 0x2a1c044816f010a 0x175c337416f810e 0x16443b144078d32 0x121c1dd84071076)) (q (w 0x143c543808909ae 0x13b4043808502de 0x332c42f4085810e 0x2260428237010f) (w 0x12c4425883b0aaa 0x11d431e416f894a 0x11b427585428817 0x16342a78364881b))) (q (q (w 0x332a044c8530112 0x13941774365810a 0xf342d0854312fa 0x2240b7840d08e2) (w 0xa843218264887b 0x18946298beb1182 0x180434285c10b46 0x9962ea812b0f82)) (q (w 0x21a150c2131795 0x10f441d808504ca 0x187462940878112 0x12244ef85a31646) (w 0x13942a385430e6e 0x4ac3e0808705de 0x1034044843d1076 0x16442c1408782de)))) (q (q (q (w 0x2c4c38c821f045a 0xbdc07d80f901e6 0x84c1f4845508a2 0x4ae2d1812b0f82) (w 0xbba0b7c4cd090d 0x16844be816f0796 0x20ea0b7c4b1079a 0x21e043816f0256)) (q (w 0x222095c1d302a1 0x1a2c42f4087810e 0x223a043c08706ca 0x216c0438453089e) (w 0x84c2624085810a 0x22619a87e6810f 0x22220b7c2131215 0x3a2132c63705fa))) (q (q (w 0x294c00b8019001e 0xbf6155862885df 0x56a1b2c46d0a99 0x21446b415b810a) (w 0x10f6042898c8797 0x271a227c0851385 0x2141004451810a 0x114e04286a88403)) (q (w 0x1aea22ac0850df9 0x21404544d7810a 0x155604286bc8117 0x1c022c1c0850d89) (w 0x2143874585810a 0x1a9e04286a68d33 0x23c2354c0850df1 0x21453646bb810a)))))) (q (q (q (q (q (w 0xd6604283588d7b 0x28221b3c08506cd 0x2145a946c5810a 0x1bf60428b208df3) (w 0x1b4a380c0851665 0x2145ce46d3810a 0x1c660428c168e1f 0x2bea0d9c0850365)) (q (w 0x2144bd4763810a 0x5a604281688f4b 0x26fa3e0c0851121 0x2141df47c7810a) (w 0x10be042842e877f 0x2c623edc08518a9 0x21465a47f3810a 0x20260428ca28ff3))) (q (q (w 0x2282407c08516f1 0x214654481f810a 0x20ee0428cb2904f 0x1a7241ec08519a9) (w 0x21454b469d810a 0x21160428c2e9083 0x345a370c0850dc1 0x21412b484b810a)) (q (w 0x213e042893284af 0x9da0f3c08503cd 0x2144c04277810a 0x214e042896e90a3) (w 0x1eba42ac0851955 0x2143c447af810a 0x33604280cc8f13 0x25242bc08511e5)))) (q (q (q (w 0x2141444095810a 0xa8e04282a28513 0x33ba03cc08500f1 0x1a842294085810a) (w 0x259c4728bb690b3 0x2176378845490b7 0x37c0b9485f878a 0x13945d5417382ba)) (q (w 0x1a8c4be886389d6 0x13944404867879a 0x21be5e58bae90db 0x1a540ea81cd0ea5) (w 0x21c607c8c0c8ea7 0x21ce27384ef05dd 0xbb22fdc7250bf5 0x157c16e863b0192))) (q (q (w 0x169c3d3487596ce 0x87c57c82448f4f 0x20f243dc3db173e 0xd145fc83950156) (w 0x24423b483d85be 0x11d4004487d80a2 0x223e23884029117 0x1892448c5cd12ed)) (q (w 0x143c2a148938b4e 0x22861a686ba9133 0x229e0e681d5013d 0x70a15ec2bd0c51) (w 0xd2456d48b592ee 0x8cc0f188c6917f 0x57c40f48c18416 0x2cac22c48c582ba))))) (q (q (q (q (w 0x127212bc54f04ae 0x193c38788c78216 0x158c330893b0c62 0xf6c2c6854f0b9a) (w 0x7f41e08566919f 0x235e385863a91a7 0x237e2d382d11401 0x145e0e685170011)) (q (w 0x1522477c3511165 0x275c26a84751546 0x1eba478c64b0cc6 0x195c18d47af8b1a) (w 0x23fe1a2809491e7 0x18a2480c59115d1 0x13b433749098da2 0x24360fc8b5c9217))) (q (q (w 0x244e015802905e5 0x12ca48ac2131605 0x24a61f480ed13ae 0x12d40ab89d703a5) (w 0x200432889291092 0x2c0c19a887f064e 0x212403780f9122a 0x21fc40086511252)) (q (w 0x3e448a8335064e 0x341443f492b9606 0x135434b81d909da 0x12d408a88e502ae) (w 0x2dec07c806f11ee 0x21e4581820b0f66 0x21fa08ac92b122a 0x164c2598d110af2)))) (q (q (q (w 0x205c08a884901da 0x7c407c87e91256 0x21e4581820b0f66 0x1a646084115922a) (w 0xa6c2e785ab0af3 0x27ac5cf857d12ee 0x21242c6854f07b6 0x12cc25a886b0386)) (q (w 0x20dc08a830f0c8e 0x1ecc0f8891510f2 0x207a08acb030416 0x23140ba48f783ea) (w 0x21fa495c27f03ea 0x171c47b4933866a 0x8c44a548f78b9e 0x169c23884049287))) (q (q (w 0x252e542887e928f 0x2aea4afc335102d 0x2d543a38827089a 0xad43b98583106e) (w 0x6dc1cd89951192 0x21fc3f481150f2a 0x25be19687b3065e 0x1cee0eb80910e75)) (q (w 0x20024bdc9bd0f29 0x45440b897b12de 0x139446f496f8fd2 0x20024bdc47111bf) (w 0x26064b78327112a 0x170c2e68cd310f1 0xccc3d989811307 0x24ce4b7893312de))))))) (q (q (q (q (q (q (w 0x17ca4b7c9d90d29 0x1ccc5fe82f51062 0x16ec0288099045e 0x70c23887a70c56) (w 0xb4432e89330b4e 0x16f44ed49818d2a 0x1c4048847504d2 0x1cbc115824503de)) (q (w 0x45417b80fb01e6 0x22d443c49859266 0x24cc4c281f10426 0x1ecc4c1898105a2) (w 0xccc40089d90d2a 0x257c43f8327102e 0x29cc122495f902e 0x8ac4c0c8d90562))) (q (q (w 0x3ec07980cb036e 0x1e544af82f701ba 0x24ca4c1c933022a 0x1ecc2e681f1116a) (w 0x260c10988790416 0x26160e189329307 0xbd406e81b71301 0x3ec07980cb0456)) (q (w 0x257c08a87951303 0x13540ba49339266 0xd2455d848d02be 0x171c2e7827d0776) (w 0x241c45982b3056a 0xbdc0f8839b12ee 0xce43d989851266 0x21fc0db832f1002)))) (q (q (q (w 0x257c08a87951306 0x123425883d69267 0x2c00a80f30e6e 0x3cc58d80ca930b) (w 0x24cc43c88b701f6 0x1e544af898310fe 0x17d44804115822a 0xbac43586250c6e)) (q (w 0x70c4d286470562 0x2f2c5d281f11092 0x177c5508b6109da 0x4543e7805b0b46) (w 0x198c32681129267 0x16b42d5890092bf 0x262632686610b5b 0x1e5425a806f099d))) (q (q (w 0xb5c06e80e70fd2 0x164c42482eb05e6 0x2122267c99312ee 0x1b4c43c498d80de) (w 0x1bc127894903e2 0xb242d388370ee6 0x214c33049978f66 0xbb467e863310f2)) (q (w 0x1dcc4cb879501ce 0x189a429c7b3106e 0x173426743e587ca 0x9b4429499783f6) (w 0x38c387485390fe 0x193432782ed0ac6 0x164c33086330c5e 0x266442988489333))))) (q (q (q (q (w 0x21fc3b984cf03ee 0x1d1c5b88288899f 0x1b4c144c5cb0b8a 0x265c3d984cf10a7) (w 0x133e43f88370ee6 0x38c218870f0049 0x193c17685630cce 0x1984319862f0c9a)) (q (w 0x12c4431854c932f 0x133e32e84ce90c7 0x23f24ccc1150f9d 0x173464e48fd8d2a) (w 0x2bf404249b383f6 0x264c2e282eb16da 0x26fe30d866e810b 0x13b237bc6a70ded))) (q (q (w 0x10524e1c4d51746 0x25220ac0f301f6 0x13f456049c786a2 0x1a540e983aa9397) (w 0xf7c37a85fa93b7 0x19f431886530932 0x148a1efc4fd12aa 0x10c437d45fb815a)) (q (w 0x162c1ef8b5f07ea 0x87c2fa83d9012e 0x12642bd84630a46 0x25a4180829b0c62) (w 0x19f43298885021a 0x195456c84911842 0x89a1efc4fd12aa 0x10c41fa80590002)))) (q (q (q (w 0x29843b186af0dba 0x148c1ef84d70116 0x15ec04b84630b16 0x126410f829b07b2) (w 0x195432985f50602 0x19f44b4810d0c62 0x2b64610888512aa 0x657584fd0922)) (q (w 0x55a113c6931541 0x20121efc06f096a 0x118e312806f129a 0x126619783350fd5) (w 0x102291c32b0f71 0x194e17c86710922 0xbee31c82fb0935 0x18c456685f50ed9))) (q (q (w 0xc1410f86530936 0x127c1ec800105f6 0x149a33ec4fd0212 0x256425545fb8bf6) (w 0x263c3ad46af9022 0x1bd634982d111ba 0x1bee3bf832b0ef9 0x12640f889c50f6d)) (q (w 0x1bec19581e30dea 0xd441ad86530cfa 0x1aba33ec0010686 0x1e7417588cd03e2) (w 0x1fac24c83310f72 0xd6c32982fb0cfa 0xbee27e800106a2 0x1bb2329c4d50e21)))))) (q (q (q (q (q (w 0xbec37142bf857e 0x1abe19387fe8cfb 0x41ad8351102a 0x19f633e8a9505f6) (w 0xb0c0f18231048d 0x324c0de88468deb 0x7cc350887708a6 0x38c07581f1119a)) (q (w 0xca417682eb0f62 0xd4427e88150ffe 0x41b0836306b6 0xb5c55982fb1696) (w 0x654a867d05f2 0x28b237dc4710c45 0x13b44724711896e 0x13b4247475b8966))) (q (q (w 0x201610f8bda8ec7 0x25a625884710a99 0x1f0238cc6a10e31 0xa244cb49e38522) (w 0x1222144c1f703fe 0x135427089978966 0xacc22949f18cce 0x9b419d49ff856a)) (q (w 0xa2614486d29413 0xae4508c0750385 0x72c04f42b98c8e 0x207a510c1d11433) (w 0x28b65aa8a2783f2 0x10b41f74a2f85e6 0x21d438044338866 0x137433085c5010a)))) (q (q (q (w 0x213a042c6630b26 0x2a4c21e4a3181ce 0x6c034876a9467 0x3dc3eb4a35848a) (w 0x222431a849c946f 0x31fc423863587b6 0x20a46964a3b81fe 0x15bc2b88669076e)) (q (w 0x50c0a4809f078e 0x93c512822f00d2 0xe9c2d182471406 0x36c0b284f2947f) (w 0x1c9c61b872e948f 0x12345238a498e9e 0x52404f883107ae 0x1864127806300d2))) (q (q (w 0xe9c0e1866913b6 0x24844918a3f0c8e 0x20e20a4c3a10c82 0x27c52389dd0832) (w 0xe420c826a8c33 0xcfc30c848d07ae 0x2924349809f1052 0xf1c0a68a2300c6)) (q (w 0x191c1d381c30282 0xc4432089211246 0x292201cc4b30742 0xe407b826b81e2) (w 0x248432381c30966 0x28fc0a486410742 0x52654a886a8073 0xf1e5cf8c3710f1))))) (q (q (q (q (w 0x210c42489350f45 0x1ec51d8149078e 0x1a4c30f89fb1492 0x8ac4ed809f148a) (w 0x914127821f045e 0xe408b811b0286 0x70c0a08127147e 0x12d41d08647074e)) (q (w 0x1ee323826a8073 0x30dc34a414981ee 0x9ac349884684d7 0x31fc3f78488874f) (w 0xf1e1c6894b074e 0x225425e86df104d 0x2afc331849f044a 0x200412c86510f66))) (q (q (w 0xf6c0ed82cf03de 0x21ac41b88490e5e 0x2c943314619851a 0xe41e386190c96) (w 0x4ec08d809f024e 0xc4407f81170036 0x18c03486410c92 0x91c2c5824500de)) (q (w 0xbe40e186470746 0x204c13781508747 0x187c02f43c78dda 0x27c3a7824f006a) (w 0x46c08f813b0c0e 0xf1c376822b022e 0xd601c83a3045e 0xd45728647188d)))) (q (q (q (w 0x8bc1e386ed0456 0x1d3a01ac0390746 0x9ac0e1411f81ee 0x3c4393426b806a) (w 0x554572806f04d6 0x8bc1e386ed0456 0x1c9a135c0390746 0x124403a83b70bfe)) (q (w 0xd411581c301ee 0x27c01c83c7022e 0xe8c117826b0236 0x18661ed8abe8bff) (w 0x181c127858b0bfe 0x9ac07f811b0276 0x8bc1e3821f006a 0xd60e180390746))) (q (q (w 0x190457280f10e5d 0x8ac10f863501fe 0xe8c11783c70dda 0x9ae01a81c30072) (w 0x17fe320898d02a9 0x17fc08d86070fc1 0x8bc376803504d6 0x1c9a30fc0390746)) (q (w 0x17fc08b861f01ee 0xf1c376822b04d6 0xd401c83a3045e 0xe4346886a8073) (w 0x6a01ac647006a 0x524511401b857e 0xeac11586490612 0xd40e182d1146a)))))))) (q (q (q (q (q (q (w 0x27a01cc01b0c82 0x52608d8309131e 0x9ae303839d0ed1 0x52215fc035146a) (w 0x52615f822f006a 0xe403784b502a9 0x1daa01cc1490036 0x6c01a8069047e)) (q (w 0x18bc2bf4035857e 0xafe2d187c8847f 0xd40aa80390965 0x47a00dc01b0292) (w 0x1924188403581e2 0xe600d823b00d2 0x47e49186ed0299 0x1c9a0a4c9230f85))) (q (q (w 0x256c3f843a38076 0x1e8c49a88470656 0xec07887270406 0xe9a1e3c1f101ba) (w 0x50425983ab152a 0xf1c08f80ed061a 0x90442186411092 0x70c323883f0036)) (q (w 0x45c078811e861b 0xc3618687be878f 0x17fe00d8207040a 0x1c9c10882150619) (w 0xc3600d83c70bfe 0x17fe0e984b302ad 0x20b40a089b10cf5 0x349c17880c901da)))) (q (q (q (w 0x171c3fb82d90cae 0x25dc1958693077a 0x153c49a8c7f120e 0x30dc3af88650f52) (w 0x191c12081f1024e 0x854106803b003a 0x127230fc1c30036 0xef465e466988f2)) (q (w 0x1acc02c83f28ed3 0xc623b5c3db08aa 0x1da43b5865904aa 0x200422f82d90cd2) (w 0x19241b580a100be 0x162c09383ab0686 0x20dc01b801d0482 0x153c1ed820d0f66))) (q (q (w 0x190400d821510f2 0x33ac43f40378386 0x504076405f8d26 0x21e43d9805f006e) (w 0xec323861f10d6 0x6c10a8641041a 0x1f3a01bc1c301fe 0x17fc01b87c5186e)) (q (w 0x84401d811f0c82 0x70c323830d0036 0x17fe61b81c2806f 0x11d430fca390a99) (w 0x80c4ed86950c92 0x1dae0e9801b0482 0x276c34a888b0c91 0x1dac20f851f03a6))))) (q (q (q (q (w 0x17fc0e984b316c6 0xf1c323801b0482 0x12cc3b547c38ce2 0x1a840de84528ed7) (w 0x38c1de85c7105a 0xbc44838977175a 0x195c3b5829714ee 0x21a419587f705b2)) (q (w 0x1ea443289350a9e 0x1f140ed8203040e 0x1d7c411874f047a 0x162c00d81f10f86) (w 0xf1c0e18647061a 0x4e45ca42f1806e 0xdac49083ab0282 0x50600d82070482))) (q (q (w 0x17c0a088ab1001 0x19043d988790f9e 0x7c41018207040a 0x1cba02fc1c30036) (w 0xdc178805f0c82 0xde2d3830d078e 0x2d8c35c86071299 0x246c37684b500ca)) (q (w 0x70c3238075078e 0x1d3c10f863480bf 0x181c4a6824d0e4e 0x1bb40a48b6301fe) (w 0xf1c0e186471236 0x190403d414180be 0x1c9c31a80ff023e 0xf1c0e186470e9e)))) (q (q (q (w 0x504259824d043e 0x253203dc2d100be 0x50600d81eb04d6 0x210c4248935074d) (w 0x21a20a4c6350f46 0x21943d489350d26 0x263c320814910d6 0x27c126821f0612)) (q (w 0x47c07f811b0c0e 0x1ec10a803b041a 0x6c0e1864700be 0xde01b81411236) (w 0x45c02fc7430915 0xdc01c813b0286 0x50c076407b8036 0x4ec00d807b040e))) (q (q (w 0x6e01b806f0072 0xc441bf8bcb04d1 0xa7c36882c90236 0x8ac10381ef1406) (w 0x67407880da806f 0x27a01cc1170da2 0xe40ce8247045e 0x594437403980d2)) (q (w 0x3c406d80391766 0xdc393811700d2 0xb64479403980c6 0x67404f837d0fe2) (w 0xd0c07880db02b2 0x212401c823b0622 0x21c08b87bf0c82 0xdc03180690e4e)))))) (q (q (q (q (q (w 0x1ee32086968073 0x1b44126822f013e 0x3c406d814d0326 0x210c08b858b0072) (w 0x532076c5910b1a 0x1b4408d80f7133a 0x3b43938a250562 0x201c42180370072)) (q (w 0x6c2c585910b1a 0x1c9c0f68a2481db 0x47e00d8807006e 0x50616d80c71845) (w 0x27b417589771226 0x1d540a4c1fb17aa 0x8ee0318b8a82cb 0x8ac135c203048d))) (q (q (w 0x5943d1823b0e4e 0x3b408f884303da 0x1d8a08fc01b100e 0x241c25988470776) (w 0x19043d18849126a 0xe439388430406 0x91c1268b8d03e2 0x47c368809f045e)) (q (w 0x72c259815083db 0x7b608f81ed0236 0x170c423805b1481 0x1e8c2a789770ffa) (w 0x87c10a820d1086 0x253412681f10e4e 0x83603482d3049e 0x5943d182c904d5)))) (q (q (q (w 0xe439388430456 0xe8a11dc0ed00c6 0x552135c24f129a 0x1b4408d81cb0966) (w 0x7b408f823b04d6 0x92a08fc0ed041a 0x1c9a0f6c22b040a 0x2c0a106c1ed1776)) (q (w 0x8340318727040a 0x2c0a08fc11f0f7e 0x1a2c485420d911a 0x22ac0ef88ba8477) (w 0x9ae16c834b03bf 0x1d543d183310fe2 0x5044bb42f19032 0x7ec5ea88cd13da))) (q (q (w 0xbc414488468283 0x7432088490282 0x23e440c875501da 0x201c10687bf023e) (w 0x9ac42441418036 0x1e8c46586410fe2 0x201c40c87550ffa 0xbc4423426b8036)) (q (w 0x1904424826b0292 0x8343df81410e4e 0x201c076811f11f2 0x4f208fc7550036) (w 0x1ec5d9413d8576 0x69c0c983950686 0x201c07880db029a 0x1ee08f81170036))))) (q (q (q (w 0x59442188f90071 0x1ab201cc07b01da 0x20fc0a584b3109a 0xe43df8647061e) (w 0x201c03d86411092 0x131201cc11f0036 0x254c04f407b8416 0xd2c548414182c6)) (q (w 0x1a5c0a041498cae 0x19c40a487f1109a 0x36c0ac801b100e 0x21220b1c0f1022e) (w 0x1ec3df81630c82 0xe608f80390f46 0x53203dc2db0d35 0x45c320869701e2))) (q (q (w 0x24cc43f411f80d2 0x9c0f986ab04ee 0x26bc45d88ab10f2 0x190441b87730182) (w 0x5060a080da82c7 0x190408b81631002 0x1a6a0b1c0f1023e 0x5964448b9f0aae)) (q (w 0x66c0ce828d0711 0x59410f81dd0622 0x3ac32380db10d6 0x45c060801b05f2) (w 0x22ec45588370ee6 0x58c07881411002 0xe408b811f0c82 0x183))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69825498636343),(3,102261359853621),(4,9445732883617782431840),(7,128657491853445),(8,1153051262348558529),(9,1153052362329948353),(11,128657491853459),(12,128657491853475),(13,12953510041),(18,22972247214591635689095172),(22,454903697558937605),(24,8560190076241860485272),(25,68916741675353989119680660),(26,963859390968012886),(27,1044961019913592985),(28,900820541056540744),(30,14765719685),(32,139652339515495),(36,57181517660167),(37,15638241382),(38,100617126215782),(39,13423403111),(40,1144045712696524903),(44,1188963496839159812),(45,17249050677),(46,972865490711093381),(47,972868240094167186),(50,1044945627757355141),(53,563003284903239712),(56,900803498022609028),(58,14362927207),(60,38386973738387539285450758),(61,2028404384470501588559092529545220),(65,69825498669088),(66,309521885785522507104397991942),(67,125906229338259),(68,869294795788353590),(69,1823983139865886726),(70,17114718310),(73,9445872507301731631280),(74,2435262985793991778310),(75,1071984267951915110),(77,16980418741),(78,15905841277),(79,11678236816),(81,55529028624429),(82,3837283095438648680465),(90,8560190061397178253444),(94,98966986490005),(96,495231329715765264220884049973),(97,2576029445582633020405649082851334),(101,729663412841750553),(102,11602063183101902525606388716474940692308470988806),(105,3209958663101958225939),(107,999920078253367443),(108,100065961246871),(112,819750800901554279),(116,9334782164709875376193),(118,900820541056557159),(122,247725469846380563),(135,10256632915856673923090),(136,84023517550922875531362322),(137,17614238565688953697295518918458474502),(138,17047134334),(142,7969961809430661243028),(144,15839568036),(145,963857191877664914),(146,963870386419851410),(148,1058471819668267181),(149,7969862718693315870816),(150,100067035111527),(151,14764515349),(158,824254950687408264),(159,8032143720095996018362022384369670),(160,6899906524772486504592),(164,571992890763812890),(173,15287460736651202491602309000133214214),(176,1139499775965560897),(178,17115575196125504194137196443079852036),(180,2150175605558333572413412574863366),(183,99516876095532),(185,414363603458793491),(190,549474892626935839),(192,69822679621663),(194,571991241227755547),(196,69822948196383),(205,19949268479188367631859716),(207,15638012006),(212,30238650343444),(214,122604069806135),(215,9408974484765070073881),(217,15089873537195483340806),(222,53332622778385),(225,1499238),(229,88521357598816),(230,106113677910112),(232,88520954880096),(233,106113677860960),(234,106113677795424),(236,864779649745551457),(239,314456719542172237864173404166),(240,549484237871685667),(241,1908838),(243,19949674366112481717460998),(244,129757741424742),(246,1044935731011936392),(256,170159296342070068353503555246717845684228),(267,1761382),(268,129757741424773),(269,391843406231576596),(274,1324087980348203042),(275,139103590645953),(278,11208515686),(280,11745419366),(281,12282290278),(282,855784546259722390),(283,2089062),(285,140204713017440),(286,963869837133758550),(287,554003234286264358),(297,571991241496305699),(299,766327098550714920461138449639992085228683463467408080900),(305,77380661357792577218633881),(306,3800421132487614685207),(311,824254399589310608),(312,38388006922701498422321205),(320,936854835633987724),(324,37782769240624343101571078),(331,69822948196399),(336,129208187396277),(337,314474552489315170598563192838),(338,128654404575399),(348,125907571761305),(350,9445804952206936744094),(351,128105185050676),(354,66498889937035092198408336),(355,905324140684271752),(358,1153052360249286801),(359,102816082591907),(368,14499438109751106387972),(375,9335106463470297022591),(381,1139480531223371831),(382,9445795929612371746983),(391,118759538204825),(399,1153052362061488304),(400,105014904578210),(416,16040943718),(428,14610105065593773359110),(430,105564190449728),(431,6051266209990364848183),(434,9445723876418326364256),(435,311980235037580650697946431494),(436,3984965150914137309189),(438,106115691405456),(451,139103590187110),(460,16040452198),(466,119310233542820),(470,89070240825411),(475,108312768168068),(476,109412279795844),(479,16118228248874171040719107805424009222),(482,1459208065542299652),(485,2656538328690782707716),(489,118759403757714),(491,1026932878649892996),(494,179226167279687),(495,110511657263252),(496,3763523139640452431888),(497,14362935495),(498,71335183583371458252169318),(499,125907571605606),(510,65289410742128095838478472),(515,9445872497405925597280),(517,1148532816898154592),(518,1153043564894724192),(520,1062975419899781222),(521,864780199165861952),(522,112712089878677),(525,69825498456119),(526,1787965339506868230),(527,120407396073604),(528,129203489095812),(530,139103590449254),(532,93469495549991),(533,53332622811168),(535,30527812154203187353616390),(537,490949539156009030),(542,311979932621640291905047756806),(543,8560284664479895593096),(545,130307497607292),(550,8389492813),(551,163424709612943488351884935172),(552,31133492715769044853112836),(553,1783450743219552262),(554,1783483732595408962),(555,69825498669118),(556,463922444504809545),(557,4706034071859358215387355275894882),(558,69823350923296),(561,5192881236358484276538272501669991),(563,1513254010118275088),(564,1513262256791060496),(565,68726255165485),(566,14027432032),(567,8032096675049588280127517135863814),(568,14027399264),(570,14026940512),(571,941364485729419361),(574,1787978535861379090),(575,139103590490214),(577,1031423828994007142),(587,9371783728250885775415),(588,139100368142394),(594,14564384864),(597,129757741351014),(598,119311441272928),(600,14564270176),(601,14563876960),(603,119310501748832),(604,977398780306587745),(609,8389492833),(610,99516809420947),(615,1143983582974091317),(619,1751925545827958790),(626,14832853088),(627,139103053766752),(629,14832738400),(630,16980353120),(631,139103053652064),(633,1135028616763637857),(644,12913153249393756520478),(645,12913288357932669026334),(646,12913288357382577635358),(647,122610245099616),(648,140202699612256),(649,122610244640864),(650,140202699579488),(651,77379222417164391754752096),(652,140202699120736),(653,1004422578033639521),(654,129205167038566),(655,1144036915530088606),(656,1157564759123951713),(657,1139513522142052404),(662,122610379333728),(663,122610379268192),(664,122610378874976),(665,122610110832736),(666,122610110439520),(667,122609573568608),(668,121510599204960),(669,121510598811744),(670,141302076940384),(671,141302076547168),(672,119311038685280),(673,9445732885817342951520),(674,8191345279406278180960),(675,9445732885817342558304),(676,9445732885816805687392),(677,15369535661),(678,9445723876418527690848),(681,486445941139087405),(682,1765436344710070278),(685,1044945626281050265),(686,468430992672432175),(688,563007134804385837),(692,8117540229332121067556),(699,1144045712696664167),(700,38085258972476226149040174),(705,1841997538375368710),(706,1837526928123854914),(707,104465886789734),(708,100615918256230),(714,15369347174),(715,1153052362329661542),(716,8560081978854344818790),(717,574464024742419781414476505113),(718,8412489973376875855908),(719,14647012061240264540164),(726,490951190168395849),(728,140202632290479),(729,549500184615862322),(732,36876296268389996135145517),(735,131403183644839),(749,139103993372873),(750,572024229395660831),(759,1044961021390069924),(765,53332622934033),(766,1648386740300103726),(767,824228557307437129),(770,110513871962265),(771,12953460894),(774,1044961022464073892),(780,3837386685926860963862),(783,5192831711502435561391022704566368),(798,140200686117008),(801,140200551866512),(802,12819243169),(804,106115691372688),(809,130306959990909),(820,50033618108438),(830,572010484828921908),(836,999917878962094230),(837,17249067104),(839,141304358510688),(840,17249050720),(842,17248559200),(843,139648782508177),(844,1769972933713297474),(845,247607956756579826726766428164),(846,32039854998554296940249104),(847,14499438098204019703812),(848,14647012050793696116740),(849,125908847091913),(850,14794586003383372529668),(851,1806001730732261442),(852,32947139744651717296799788),(853,15089733908562725355524),(855,1135013221117165626),(857,3252489),(858,3318025),(859,128658431582413),(861,262470491963644309505084358662),(862,14610393299268996825094),(863,29017724957496356041375762),(864,529896674200265659208277532805),(865,1801489334743490578),(866,32039744327097051387052036),(867,864790645331607616),(869,3252503),(871,3350807),(872,1450142),(873,4612140918277193105414),(874,11073413173),(875,1765424249142583300),(877,3252519),(879,3350823),(880,1393962650317601929158577436838118042936557574),(881,1135006070667485236),(883,1031424931794280584),(884,3350833),(885,1153047412648313005),(886,106114550341785),(888,3252549),(890,106114617475174),(891,262472306053458114634186244126),(892,2535541380773754550894716847783942),(893,9445804952208547586144),(894,1338770269389075937576639440928772),(895,141304223744096),(896,14610384323408709820482),(899,127558718398617),(901,222855202038946936513196244996),(902,3187055),(903,262473817026188621641226010630),(904,905311496300560480),(906,127557375934609),(907,824253850504642696),(908,163427731927492529322532585476),(910,69827377856604),(912,77379369959587935748825184),(916,774708206148550700),(917,38085258972452033805811718),(919,1144003375592931454),(920,1026909785281298532),(921,110513200857246),(923,120960776052898),(925,7416455898930454184088),(927,110511858630792),(929,108312969625746),(931,1024091),(933,7969961823722097041463),(935,963859390498111574),(936,128657491828933),(937,8560226105037402456160),(939,120960708944025),(940,9445872501804106449096),(941,139098489774176),(942,810737003167514676),(944,572004985391734809),(946,3984965149814424313933),(948,3837377684775188897837),(950,130855172620390),(952,572004985794387993),(954,4362559519),(961,729666712316706840),(963,633895425929192633554361434208),(964,163424709612943488351683543044),(966,76472786302360252761448596),(968,139102986543297),(976,864780198695960640),(978,20771155050723043823357217581513940998),(979,1153051260469248096),(981,9445872506752042991712),(983,255046175904996590160470736902),(990,819744202422255670),(992,1807988108997664309254),(995,2535524052635556007099489067450374),(997,118210923241625),(1003,1134996176338190460),(1005,14462540113055049785350),(1006,139103993077862),(1008,110512731095193),(1010,1648386740300103743),(1015,9335047902930306203808),(1017,2576128490155725788161253572739078),(1018,8389238829),(1020,255035597656455968619560566788),(1022,563006585048571949),(1026,91817744228407),(1028,29017208385589903601303558),(1029,1148477285587525700),(1031,262470491963567748312358699024),(1033,972883632652976273),(1037,4686036000755170156599),(1038,12148039828),(1039,262470491963644302907209203716),(1040,55012028462222078203019400),(1042,68725986730009),(1043,15053106174029839482925),(1044,102815008759955),(1047,106115020120166),(1050,815232903663116389),(1053,21763063050494030152540164),(1054,562985691509088262),(1056,2576138394884965890809283632824326),(1058,2535603289261916225449469965516844),(1061,119688268314308807794114605),(1062,842273746370896019),(1063,29318886388635601662541830),(1064,4685770268035317440518),(1065,37782953708065080197087238),(1066,15053106181177134825517),(1067,4612140918277327462406),(1068,163421989087109479419942584324),(1069,8117540270017541734536),(1070,1463728159052103746),(1071,32039854976034099578814468),(1072,69825297080375),(1073,633902075537673315431165706336),(1075,76775349866221679483535456),(1078,1031444725688246368),(1079,127558718537892),(1080,1026939475719528601),(1081,9335106465118758625376),(1082,982961267451935292378220634118),(1085,435804463624444750185036906569),(1086,628945781908712744723743039585),(1088,125908847100105),(1089,53332421566496),(1090,423386197889835030),(1091,436896996973273119),(1092,463924643527991334),(1095,8560262138234951237728),(1096,563006585048506404),(1097,1153052362329890992),(1098,8389492795),(1099,11878801470),(1100,77379370009135779463954528),(1101,15905824890),(1102,140750441922720),(1103,12148047893),(1104,17614096549201299612075528564729053190),(1105,864796144299327633),(1106,6510092350),(1107,106114550341728),(1108,3691421716),(1109,3959857188),(1110,1153051262348198033),(1111,1153051262348337297),(1112,53330676506679),(1113,4362584089),(1114,100612562526244),(1115,15369412756),(1116,53330676531225),(1117,3959857172),(1118,127554490146961),(1119,53330676506655),(1120,100617462063206),(1121,127556302192804),(1122,262466260354309245034119086084),(1123,391858252256043027),(1124,35737819275309),(1125,102816619536547),(1126,55528894382125),(1127,2535556246633138598861260141641734),(1128,68725987065888),(1129,3837377684774920232965),(1130,15906611325),(1131,20272714834716326337170184912934846468),(1132,4362469401),(1133,75318694191126),(1134,1153027620230914201),(1135,77379406889108729014788192),(1136,563003283963379743),(1137,127555161325607),(1138,120960775823507),(1139,122604070322286),(1140,572010485164728352),(1141,69823350890544),(1142,140204713017564),(1143,69823350890521),(1144,9445453621402786570302),(1146,1153052362061512897),(1147,2211032737889233837254991509766148),(1149,1049449226176331828),(1150,1071986469257093216),(1151,2435262984144724336646),(1152,495452590436966473),(1153,8412440461270913384512),(1154,129757943210185),(1155,56631627382820),(1156,1153052362329948318),(1157,140754468831328),(1158,119988322805685196995837958),(1159,11878793260),(1160,99516138307731),(1161,4630945797),(1162,15369412761),(1163,70126110063690805182267524),(1164,68725986828313),(1166,869295345141858454),(1167,1139539363417817152),(1168,104465886896278),(1169,106115154436246),(1170,119687235224564391571881990),(1171,34088551882790),(1172,68914859832710302348034121),(1173,1215534909826863055777139390102380245076197380),(1174,127558718398628),(1175,8412580045369423429668),(1176,8389361723),(1178,69827377799213),(1179,128105184821300),(1180,842273746572271766),(1181,8389484645),(1182,1153060608398893261),(1183,127555496943752),(1184,1053963273715253452),(1185,127555093987430),(1186,972864940955304072),(1187,972888033585070176),(1188,15369347208),(1190,127555161317512),(1191,29140078239749),(1192,837769594772398143),(1193,102816619552918),(1194,572024229395619902),(1195,9371810715761507786807),(1196,1139541010738348096),(1198,81915763957782),(1199,20771155055678128895442060686624292870),(1200,8389361715),(1201,1031443075414147208),(1202,69822948237334),(1203,120960708714644),(1204,1153042464376094816),(1205,571991241496346666),(1206,468414498119122961),(1207,141300197204027),(1208,105015843971218),(1209,8523849836),(1210,499958389288804420),(1211,59380540940324),(1212,1153051260469248145),(1213,9445728380017685569632),(1214,129208187396292),(1215,140204712960220),(1216,824258247610867737),(1217,139650124464253),(1218,8412706201691910987872),(1219,15571132549),(1220,563008784206323785),(1221,1135024762365157462),(1223,1153027620230865041),(1224,139102919360660),(1225,563009334029361188),(1226,35737819144217),(1227,120956547924064),(1228,17046683700),(1229,752158319288533062),(1231,1004356049392238624),(1232,486445941273698372),(1233,779214005940240520),(1234,6510092336),(1235,35738087776294),(1236,3557179417),(1237,3959857177),(1238,1144019866924359705),(1239,55529297059885),(1241,563005483657895981),(1242,120959432826930),(1243,60480052568134),(1244,1144016568389640217),(1245,391843406298685460),(1246,35738087776281),(1247,1153060608465928401),(1248,391847256133091353),(1249,1139532206659084305),(1250,3691421732),(1251,4685770268035451887622),(1252,29139205824520),(1253,572010484828872721),(1254,35738087776288),(1255,139103120875674),(1256,120960709107860),(1257,30240126844950),(1258,9445800448059164459184),(1259,8389607521),(1260,8389402683),(1261,869299193499557984),(1263,109961968525449),(1264,140754468700365),(1265,1807979099049630498822),(1266,1044945626281066649),(1267,14351864145614343290884),(1268,69827377741886),(1269,53332421566534),(1271,68725651185684),(1272,84122572660844),(1273,8523849820),(1274,129757741654212),(1275,68725651185700),(1276,1139541012483932224),(1277,7674638256168789745804),(1278,463918595878494230),(1279,14610114067294798987270),(1280,633895425966095133300089233584),(1281,1044961019913699491),(1282,1053962173263970376),(1283,131406605836410),(1284,105565599989805),(1285,6752323570481449033864),(1286,129757741613220),(1287,14832099453),(1288,14362927287),(1289,172881056776391677436787119654297764478982),(1290,3210102802482041643047),(1291,65288156192370657375739954),(1292,783714856117338208),(1293,810731505945059460),(1294,633895425966095133299619266705),(1295,2576128491667288936085706539925510),(1296,95668317397088),(1298,1044961019443748997),(1299,17614096549201299169272596107070947334),(1300,864793391425880128),(1301,1153052361323290800),(1302,20771013039190474367419137875236765702),(1303,20771013039190474367419136225029799942),(1304,3578965623612744343558),(1305,2555739608036477271283402713202694),(1307,9297888680411887976572),(1310,38387453524891685003911241),(1313,64684393799417097904922632),(1317,2251600032976984778332598683672619),(1318,1053962173263855674),(1319,1053962173263740972),(1320,481919248948936746),(1321,1053962173263904832),(1322,1053962173263806516),(1323,1139541013557887076),(1324,139104127500332),(1325,3800295016303744548899),(1326,2576128492272047016320048250077190),(1327,463926291855884326),(1329,118760679055513),(1330,202679577162711057),(1331,1053962173263822902),(1332,963857191877664917),(1333,572010484829003835),(1335,1677885447),(1336,69823350923289),(1338,120960976674843),(1339,69825498406943),(1340,69825297129531),(1341,8187830322),(1343,69827175915551),(1346,141304223744064),(1350,2147688455),(1351,100063745957947),(1353,34636696854548),(1354,8523849825),(1356,139104126533676),(1357,1076452127142633570),(1358,1139541009933041716),(1360,140754468774108),(1361,122604070322238),(1362,1135035763589218428),(1363,32439284260889),(1364,549473243359535130),(1366,34088820334614),(1367,328780366661976081),(1370,1157550457016320096),(1374,69826370822199),(1375,3837386685926659637270),(1377,4686036000755170156606),(1378,4058752127208773902383),(1379,9445795944457926213807),(1380,131400163344478),(1381,69217681669002059599462444),(1382,572024230268117079),(1383,572024229194113079),(1386,1026941675816714440),(1387,118779397026608461018873860),(1390,53330676473887),(1391,125905893884040),(1394,972865490711134341),(1395,1144036915530088609),(1398,13490135173),(1399,139102919524500),(1400,972861642219094149),(1402,4058752127208035762198),(1403,3837386691973973581859),(1407,14497120277),(1408,887268507200036962),(1409,12148048025),(1412,3837386685927331012616),(1413,69825498456095),(1415,864790645331632192),(1417,8560190061397178253461),(1418,14765162565),(1419,35738289020945),(1421,139103590326435),(1422,571991241227903023),(1423,486445941139087396),(1425,125906229526664),(1427,972846247176478770),(1428,563007134804508717),(1430,128658230165701),(1431,1139541562978074800),(1434,328791912003870725),(1435,8389402715),(1437,119988322720105807885680644),(1438,391843406298685448),(1439,391851654649405465),(1440,3800421132487614578713),(1441,9932873797),(1442,1139539363954925765),(1443,14462814860124271362078),(1444,1004359347591520278),(1445,138546988474418),(1447,900816142943199364),(1448,9999671349),(1450,8389484589),(1451,29140413898787),(1453,1153052360450842800),(1454,119988322805685195720671236),(1456,1144053409278304382),(1457,7969817686545936883848),(1459,119989614136321549866778630),(1460,887266307975061540),(1461,1139541010739052724),(1462,468429891147571236),(1464,434195),(1465,1135007170179113014),(1470,15369576629),(1471,9445777915215808602288),(1474,572024229798092847),(1475,982944340424173133789904551940),(1476,120959433629843),(1479,12147916837),(1480,68725986951200),(1481,68725986951193),(1482,1026939475719258244),(1483,887305894756647045),(1484,47833453600787),(1485,76472454139309256669011985),(1487,463926292795432998),(1488,125356808290357),(1489,436899746289295377),(1491,1044945627421900945),(1492,486445391383437348),(1493,1144042962843959422),(1494,3837377684774920298501),(1496,65289890285396626502729873),(1497,855784545118765200),(1498,436896996301938708),(1499,65289890285392777876488328),(1500,12147916933),(1501,12147957893),(1502,1144036915731415198),(1503,1031424381300129846),(1504,129758144225455),(1505,140754468831451),(1507,130306759041148),(1508,118760746303633),(1509,129208187396260),(1512,69827176415279),(1513,1148547112495489214),(1514,55528894341140),(1515,9445881512852255801520),(1517,69822948237350),(1518,3557064729),(1519,391847256133115929),(1520,572025878663061566),(1521,9777071615334374490116),(1522,54429986775078),(1523,77380660758732454326886425),(1524,9445804952208547651729),(1527,1053967671761666148),(1528,486445391383273517),(1529,571992890495377446),(1530,114905475416096),(1531,1053962173263577112),(1533,77380034168461628520759328),(1534,125907034874022),(1535,7969961797884983795848),(1538,941309501624598596),(1539,589330793883374830065117896774),(1540,1139539363417489432),(1541,79792941346134117385961476),(1543,314473646127153998485709750338),(1544,1765480330611736622),(1546,69825498456123),(1548,68726658211932),(1549,9335119983066211582004),(1551,6308945927),(1552,117656267792451),(1553,32945885226412326380421124),(1554,572010484829143062),(1555,1031443075883933894),(1556,1416248422593385538386665881712020217504333830),(1557,99514124288044),(1558,423386199232077855),(1560,1139513522276188212),(1561,139100770697260),(1562,6752080344761529720905),(1563,6752080344761731047497),(1564,129757943210157),(1565,6862760808104476549173),(1567,436899744678412305),(1568,486444289992597549),(1569,69823350890528),(1572,6715425560588701933620),(1573,118760679055508),(1574,864791194013007925),(1575,815235099330445336),(1576,1135037413527871660),(1579,38387232159450402956763158),(1580,3837283095438648811537),(1581,1135006622973837436),(1582,1139520669034807354),(1583,1139528365616316474),(1584,130299040931876),(1588,837764092248031257),(1589,1044935730676400291),(1591,59380608049219),(1594,684579032687542296),(1595,3556933651),(1597,9334872255943540219967),(1598,102266796236867),(1601,125357748199527),(1602,815240603197677592),(1603,1026939472565141641),(1604,139102919524373),(1606,1031445275443667077),(1609,15369576612),(1610,51683154124870),(1611,51133398310982),(1613,21103969159436033373218885481657401350),(1618,64684541936379023087304853),(1622,128658229993563),(1623,391847256401567769),(1624,3837283095438648614929),(1627,110513066713241),(1628,102266661806138),(1634,90716622331972),(1638,68726255485005),(1639,8456421443),(1640,68725651382317),(1643,9297978736455878959163),(1644,3984965149814423920645),(1646,1135007169977425940),(1647,70427603630811067465212044),(1648,139104127500388),(1650,102266795630643),(1651,963858841145106578),(1652,3984960646213118894125),(1653,4612149944719243649069),(1654,30240126902307),(1657,83017289097269),(1659,122605680648262),(1660,3691421721),(1662,15369576621),(1664,9445777926760882086064),(1666,68726255484973),(1667,391848905669009433),(1668,1026922981165604956),(1669,5839020054),(1670,125355869315179),(1672,563007134804320292),(1674,9335083946568181350424),(1678,4686036000755170156603),(1681,118760679055507),(1683,572011034249224245),(1684,549493036850831410),(1685,3556974611)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2470950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254c08fc37f013d 0x83614d819a82c7 0xa6c0cd863916ad 0x3ac55f8af5093a) (w 0x127431c847b05da 0x2bc2135c3db1a16 0x1fda13bc74f006a 0x1a406e88bb02c6)) (q (w 0xe540d3815502a2 0x58e13b89210686 0x97c0f78207190d 0x5b445d425f8456) (w 0x27a0a4c45d0292 0x5b60ab825f00d2 0xb740fc8b850e31 0x37417682f30c66))) (q (q (w 0x5b60ed81a702da 0x10bc43285a31405 0xac415a82b306aa 0x1ea40b6839b072a) (w 0x1fdc411875f1196 0x17c122416d8292 0xe6c04f82b1045e 0x18c0ab81a70d2e)) (q (w 0x46c0b6874f006a 0x5020b1c86b02c6 0x3c442681530166 0x5243fb8163022e) (w 0x11dc314416390d6 0xa9420c85bd02db 0x64c19283310b7e 0x16c15886971766)))) (q (q (q (w 0x3a212fc3110c82 0x97c426814d00c6 0x21a41a18921006a 0x12d44d28a95114a) (w 0x262a074c64110d6 0xc4c07487c518be 0x9da074c64110d6 0x1a40a081d91272)) (q (w 0x2034074815302a2 0x1a450c425f8036 0x97c259815302a2 0x3a4259425f92a6) (w 0x27c034869702aa 0x97c01a892106fe 0x6c406864112a6 0x20340b181c2806b))) (q (q (w 0x2e6c21740e98036 0x1fdc4528b0b06a6 0x6fc0a488690736 0x1d7c07484b3152a) (w 0x6c406886b1046 0x1d3c2d18a2481d3 0xd408b81430dce 0x5244d287f70562)) (q (w 0x21940e181630966 0x6c406886b01d2 0xe5c139897681d3 0x1fdc32b834b063a) (w 0x36c01a81c302b2 0x8f40df87a9022e 0xbdc25981f10416 0x245443280f9061e))))) (q (q (q (q (w 0x203443580e90f8a 0x1d411940358036 0x191c320803481d3 0x1a40e88154806b) (w 0x58e53587b68287 0x97e01a823d8f9e 0x55425a8c370f7d 0xdfc04f80690d2e)) (q (w 0x70c32087cf04be 0xe1411e425f806a 0x8f601a825f06fa 0x97e18b86330639) (w 0x17e42fb817b0d75 0x28f45d9842b037a 0x1eec3e7869709fa 0xd444185870e7a))) (q (q (w 0x12d43df85910c82 0x18c07b814d02a6 0x5ee0df823d0b0e 0x6f603486970299) (w 0x1f3c0de814102c5 0x5ec3ae80f10c82 0x58e01a823d1242 0x100c3ae822b0e29)) (q (w 0x5ee03484b500ca 0x2e7c10f82d30499 0x124403a817b0f7e 0x1f2401a8163022e) (w 0x1b44126417b80d2 0x17fc3df41bd845e 0x6f601a81bd00de 0x8f60e18c37126d)))) (q (q (q (w 0x1f3c0b1811b037a 0x1f3a0dec0350c82 0x8f601a8641047a 0x1a411e817b0b11) (w 0x58c08d81bd013e 0xdc512875c82f7 0x5ec2d181bd8da2 0x58e0b181170236)) (q (w 0x5ee0b184b30285 0x8f603784b7111d 0x5040e584e502d5 0x3c406d81510912) (w 0xafc01b875d0966 0x5060bd855902c6 0x45c08d82bf0379 0x2b920a0c5590282))) (q (q (w 0x6f408d81cb0966 0x2c2ac8163057e 0x1a645a341418282 0x190449a87ce82d7) (w 0x1e5c24484ed0f9a 0x5043e4813d02f7 0x25140ab81d1013e 0x3402f81630966)) (q (w 0x58c2598153022e 0x1d7438b817a80bf 0x54c4a2811700be 0x58c25981410f92) (w 0x5ee49a87cc80bf 0x58c2598141190d 0x1b7c2c2405f80be 0x17dc1de8225037b)))))) (q (q (q (q (q (w 0x297c2be83f10bf2 0x163c1ed8c350a06 0x19040e187cf0a9e 0xbe4029806f0f7e) (w 0x5043e487bb006a 0x3dc078875d03b6 0x254c19d427380be 0x5540e5809f0e2e)) (q (w 0x58c259801b0286 0x17c07b80f10eba 0xa7c0f7427784e6 0x121c1dd8cc5048a) (w 0x1f34276822b0966 0x19043e7809f126a 0x9dc08d87170f2e 0x17c07b80f10eba))) (q (q (w 0x58c0a087c904e6 0x1a442a6429f8386 0x1f3c49a87cd09da 0x1e5c14f84750c82) (w 0x9dc08d81390e2e 0x3dc078875d04e6 0x1f240b184b300be 0x74430f405f8282)) (q (w 0x58e1dd8c048283 0x241a06dc19301b5 0x13b424781d18776 0x1d0c24742738966) (w 0x9de259875b09da 0x17214fc2c90fc1 0x17625a83cf07fa 0x2e5a11ec5a70479)))) (q (q (q (w 0x1ccc038403f807e 0x2c00a821d048a 0xeac67381d5032a 0x16ec2bb42a58622) (w 0x168c23a862b0c5a 0x286c24442bb8d2a 0x229c1d542f1807a 0x129c03a43098d2a)) (q (w 0x12cc095430d880a 0xc4e27687588257 0x1d6218bc4e9090d 0x42c228431d89d2) (w 0x42e55f89eb0b02 0x1e5c187c4b5061d 0xeec2ce81c286ff 0x2df417b81f10916))) (q (q (w 0x1ec448c89810962 0x1e741bf87770f2e 0x190422e87b2870b 0x1ddc0db832f0f36) (w 0xd1c05787c0872f 0x2b2a1d1c8bf0a56 0x11c42a143a78412 0xdfc1cb8384878f)) (q (w 0x1e6a1bfc79d0f2e 0x30dc13b43859866 0x9de07c82f7040a 0x9dc3bb8a710709) (w 0x1ecc0e186470f52 0x1e5c1bf87a30c82 0x192c49442778f3a 0x1e5c2ac80f905ee))))) (q (q (q (q (w 0x1e5c07c82f702de 0xe5e32087b2870b 0x1ec41bf87a3070a 0x4bc1fa438584ee) (w 0x1f0402b80af026e 0x6dc0e1839b0b22 0x1ce4459835506a6 0x1ddc1cb89f309aa)) (q (w 0x1e8c13b87b1070a 0xcea097c79d06fe 0x83213bc12f05d2 0x2e7c1ed89011732) (w 0x9c0fb81c30a9e 0xbe43cf82ed05d6 0x240219dc12f006a 0x70c106cb9f041a))) (q (q (w 0x18dc16d82dd175a 0x164c17c879f0676 0x19219dc12f006a 0x1d411587290b4e) (w 0x1bc16380350922 0x10040f88b6880cb 0x244c611437f8496 0x2db458f82db05ba)) (q (w 0x169c1bf438585d6 0x163403a84b500ca 0x1bc01a8491025e 0x1960e1833b0f46) (w 0x47e4a9811f0621 0x27c3948207059d 0x22f408f811b022e 0x1943d68277130e)))) (q (q (q (w 0x45e03287ad0b46 0x47e03285a30f59 0x288442689870e51 0x1eb40e18035186e) (w 0x8bc115827700ca 0x1e8a08bc11f022e 0x1943d681170572 0xb6c5ab4065872e)) (q (w 0x1dda08bcd2b0336 0x1ce43cf879d10a2 0x1960328397025e 0x1b6408fc29b0449) (w 0x4be34f857d0b02 0x47e2be811f0b01 0xe4a13bca591215 0x121a14ac29d052a))) (q (q (w 0xa542fe42cf894a 0xcee25a8880852b 0x19ba1bfc3db0865 0x2964527839789e2) (w 0x10064ec879a87fb 0x114645581f10ae5 0x1a342d888a70a91 0x39c4f887768aef)) (q (w 0x198431982ed01ba 0x16264b987b28b0f 0x140c64a459d8c82 0xf6c2d684330d52) (w 0x1a543d345bf8f3e 0x1ddc2e188250c3f 0x1941c6890f0036 0x1a5410f82a48c6b))))))) (q (q (q (q (q (q (w 0x16fc61b8a5f0ab2 0x164432387a907b6 0x243c0e186350f46 0xba41c6859d0036) (w 0x167632087b300ca 0x6c1958c690eed 0x16762ce87b100ca 0xb643cf873903bd)) (q (w 0x1941b5879b0686 0x77e320859d0f66 0x276426a84750a91 0xe7c1d087b10cc6) (w 0x195c33d84f5066a 0xdac3cd86490686 0x1e5c03283770f66 0xeec662459d83be))) (q (q (w 0x29a43d68b8905ee 0x248c32385a30246 0xc2430f80990062 0x27642ce81c30036) (w 0x198c26a86610b86 0x1ec4193879b0ca2 0x1940ef8797066a 0x196032838d121e)) (q (w 0x77e3cb816f1419 0x1e5a2cec16f0955 0xc9c68445bf9152 0x3d617180f48c6b) (w 0xb8e326864f08a9 0x1dda34bc0c31155 0x129425987a917ce 0x1dda356c0650f32)))) (q (q (q (w 0x2f9c3d446b9835e 0x13ac2728a4e8dcf 0x37407c85be8e4f 0x16fe032879912ce) (w 0x2fa3acca950f65 0x2a8205fc1cf05aa 0x2d443cc42d580b6 0x10cc354476380ca)) (q (w 0xf6c2c387471312 0x16fc3d4879f0b22 0x2a544cb44338ab2 0x10cc11b87b30b0f) (w 0x265a219c7b10ec6 0x5bc17b47638002 0x10cc3cb80f90ab2 0x10ce07c899682df))) (q (q (w 0x25d42e5802104ad 0x159c2b183f112da 0x8842be848d0776 0x153c5cf83db0446) (w 0x1e7c39c8433046e 0x16fc3d480650f32 0x5bc3d685930f62 0x1eca12bc79701f2)) (q (w 0x1e5c07c82570ec6 0x16fc3d480650f32 0x24ec2af86e084af 0x7dc2c9864b12e6) (w 0x38c5f18c0a8867 0x123c1dd823707b6 0x374093879f0966 0x1ecc0fb88a9004e))))) (q (q (q (q (w 0xb5c2c982eb0866 0x1ec40b787ad04ae 0x1943cc85bf0f52 0x38c10044338e72) (w 0x24ec32780270986 0xbac0fb8433010a 0x1eb412b82d71152 0x1e7c39c87b102de)) (q (w 0x202a042c0650f32 0x170c52c89910776 0xc7413b416f8cde 0x1ecc17d84b30403) (w 0x164c45480dd02de 0x1e6416a805b0f5a 0xfa42df87a900ca 0x1a44100416f810a))) (q (q (w 0x22c43cd42018966 0x80419a832f0f3a 0xfa403287990ab2 0x5be0b78797010a) (w 0x25fc34880010f65 0x80603287991542 0x214100816f0f59 0x12e2042c5bf0f52)) (q (w 0x5be04283e90c7e 0x1a3c3ce8687035d 0x5bc11b86ad0403 0x19404287770912) (w 0x11ec02a885882df 0x86c24e813312da 0xf6c5a082210446 0x18fc2c887a90212)))) (q (q (q (w 0x1e643cf8739046e 0x1ddc0b780dd00ca 0x1e620b7c3bb010a 0x30ca10dc0651382) (w 0x12843a5425799f2 0xfa418d8159139e 0xd6c10d87a90cae 0x1ddc032879905be)) (q (w 0x95c3cd4277810a 0x1943cc827704af 0x5bc3d980850eee 0x1a2406c84d284ef) (w 0xfa43ac84a50a1e 0x1ec40208065010a 0x33e43cb40d980ca 0xbee0328799064e))) (q (q (w 0xd6c1a8879b0f3a 0x12c3d483e30b36 0x1ecc13b80d9042e 0x1ddc1f48b2d02de) (w 0x3660328799010a 0x1e720b7c04b0ae1 0x1943cc82fb11de 0x2f9a13bc0850eee)) (q (w 0x2143bb82370402 0x1ea425c80650f32 0x2141f484870c7e 0x80606c82770f66) (w 0x16743ce868f17cd 0x1e642f089d91a0e 0x10a213bc55900ca 0x5bc04c8b4104d2)))))) (q (q (q (q (q (w 0x3ec1d381670e52 0x144424680d709a6 0x275c16787a9149e 0x1ec4100879b0ca2) (w 0x1943cc80850eee 0xb3c3d4827701b2 0x364042877713ae 0x8043cd87b10ca2)) (q (w 0x226c22840d792fe 0x1e5c4bf87b10ca2 0x8043cd80d901ae 0x5be4ec87b081af) (w 0x29c413bc3350f39 0xb543cb42fb82de 0x1ea4167816f05f6 0x35c3d9835b0436))) (q (q (w 0x364100879b05be 0x1943cc80850eee 0x2144d5877681af 0xcd44de879c81b3) (w 0xf82100c0650f32 0x22cc3ce421b8af6 0x1ddc032879906b6 0x15c10d42fb810a)) (q (w 0x25d452e83f507de 0x1e5a10dc29b0b26 0x2143bb80d90402 0x1e64042877704ae) (w 0x1a2c2c440d980ca 0x23bc3cc42018f62 0x2f9c11b425780ca 0x1e643d489730f66)))) (q (q (q (w 0x11043d882cf00ca 0x3642e182010be6 0x806042877701ae 0x1ddc0328cf90f31) (w 0x142a1d3c797010a 0x4244e0849b031e 0xb3c34c87a90e26 0x193c2b183bb077a)) (q (w 0x1984319862f0c62 0x164c3cf8d0d12e6 0x2143bb80d70f5a 0x3643d880650f32) (w 0x15402b844e87c3 0x4c409b828d0853 0x1a542a681a7114e 0x1d1c55786ba8867))) (q (q (w 0x1e74459834d036e 0x76c06e81a90866 0x1cdc2448ad50872 0x1e7c39c84a5059e) (w 0x1e64042877707d2 0x172c2e283a700ca 0x1ec406b87ad07c2 0x27f441741a981b2)) (q (w 0x6dc0ed879d0d8a 0x3ec07981310e52 0x1e64084873901ba 0x1e6a02ac05500ca) (w 0xeac1938343195e 0x326a219c0650f32 0x18a43d985f50c96 0x14d42a0828d0b62))))) (q (q (q (q (w 0x207439b8433114e 0x1ce43ce890f0d2a 0x6bc3d944338f3e 0x15421987710883) (w 0x1e64042877700ae 0x17141d3820100ca 0x35c3d683e10b96 0x6a43d480d90f62)) (q (w 0x172c100843280ab 0x4d409980dd036e 0x1e643d4810900aa 0xe9c2e281a900ca) (w 0x1eb41f080850eee 0x6d406c87b101ae 0x1ea40848055026a 0x1e6404287770352))) (q (q (w 0x3640b7405580ca 0x5be193879a8267 0x161202ac0550266 0x4ce60c865f0b96) (w 0x21845ed821b1579 0x6d6034836c8353 0x3643d584b10f45 0x1a1c4768a590a22)) (q (w 0xe540d389688403 0xe3417d87a30437 0x1ecc0328799068a 0x22c427686910402) (w 0xf7a100c0650f32 0x1ce441e42fb81f2 0x8043d880650f32 0x153c58089b48403)))) (q (q (q (w 0x2a6433682370b1a 0x1e6c61982d70b86 0xe9e03287990402 0x22a407382630eed) (w 0x8043cd80650f32 0xd3c5d187c084c7 0x1e8c4d280950526 0x2f0c26a83fd04c6)) (q (w 0x30cc1d388ed1216 0x1943cc879f0e72 0x242a131c2010f36 0x98c3d98351114a) (w 0x32221d3c0650f32 0x22cc3bb88a9096a 0x13a406c8c330f46 0x1ecc1a883a714b2))) (q (q (w 0x1e6c032879904c6 0x8c09b40d98402 0x642011c3c50052 0x41608281850a02) (w 0x1e6c06c805b1865 0xd3c18140d98402 0x6462da85b2830b 0x1e8c100c4b110d9)) (q (w 0x98e21184e501ae 0x15d40f889c503bd 0x1943cc85a1079a 0x1ac35441df8ab2) (w 0x198c333864d037e 0x77c3d180d709aa 0x156406c87b10f3e 0x77e13184bb0846)))))))) (q (q (q (q (q (q (q (w 0x77c1d3c5c30985 0x77e06c87b104c6 0x43d9833b0d71 0x1e6406c86a30f52) (w 0x1934354426380ca 0x109c3a389d70cce 0x13542d0897d149e 0x15643cf83cd04c6)) (q (w 0x98e06c87b103be 0x13ca19dc59106fd 0x16bc32786a9084e 0x15643cf86670cc6) (w 0x135406c87b103be 0x22e41a8844086ff 0x1e8c1bf80850eee 0x364032879904c6))) (q (q (w 0x13ac2ea8a4e84c7 0xf344fa81df04c6 0x98c259888103bf 0x1ea419d823686ff) (w 0x1ecc33386a90c7e 0x198c4f9864d0c9e 0xdfc3d1808509aa 0x156406c87b10f3e)) (q (w 0x1ea406e89ba8677 0x77c0db86a3091e 0x12c43bb80650f32 0x77e19d83cd04c6) (w 0x8da1bfc4a50911 0x1a2c1f0c63f0dce 0x1e8c45983510f66 0x98c19d877703be)))) (q (q (q (w 0x1dda0efc0650f32 0x8dc3568be714c6 0xfa403287990d16 0x1ddc26a808484c7) (w 0x3643d8825713e6 0x95c13187b284af 0x1ce43cf82890f2e 0x1ec40ef87ad0b26)) (q (w 0xd344af425781b2 0x2694452806b04c7 0x1ce412b84e1037e 0x1ec403287990f3e) (w 0x172c131425781b2 0x6fc26188a50736 0x1d411e877684c7 0xd443d98237035e))) (q (q (w 0xcee032879901b2 0xa4417d89270f2d 0x2ac0d587770f82 0xe4c1ca88b3034e) (w 0x1eb43cf82630676 0x1ce4032879903be 0x95c3d180d90f62 0x27a43d942638f52)) (q (w 0x25a42a2868b09ea 0x12c426a8395034e 0x3643d884e108e2 0x1e5c05082c48523) (w 0x66468682890d76 0x8dc4b485430b1a 0xd3c1a687b30d16 0x12c4238829106a2))))) (q (q (q (q (w 0x135427084e309b6 0x1ec43cf838d04c6 0x1e640ef87ad01b2 0x95c3d1873900ca) (w 0x1aea12bc63f0f52 0x2e1427180ab0356 0x23ac4f98ac3072a 0x95c3d983510c96)) (q (w 0x1e7c39c87471a1a 0x3643d880650f32 0x34a422a40d983be 0xbac4f988750abe) (w 0x192c4b985c50b96 0xb5c3cf873903bf 0x1dda12bc0650f32 0xa26042826381ce))) (q (q (w 0x13544da83cd0f46 0x95c3d688a913e6 0x95e032879905ae 0x1e6c06c832b0f39) (w 0xb5c3cf87390186 0x95e45482570f62 0xbaa148c42314b1 0x1943cc82d704ae)) (q (w 0x1ecc2c8823684af 0x207c230887a858b 0x7744f5890f0d36 0x1e7c39c816507b6) (w 0x1ea219dc1f101b2 0x8dc19dc33b0c7e 0x13b42788a4f0b52 0x38c3bb808509d2)))) (q (q (q (w 0xbac45480e701d6 0x1943cc82d7058a 0xb163d182570f66 0x198c32680e30675) (w 0x22a401382c50f62 0xb5c3d1859105d6 0x95c3d980650f32 0x33dc0a742c589aa)) (q (w 0xfc422f80530012 0xeec245414f87de 0x74c1ed814f0677 0x39c31f87770f52) (w 0x22a406e82c50d5a 0x1943cc87a30b22 0x1e7412b87b30d1a 0x1e8c454828901b2))) (q (q (w 0x1ecc11b80650f32 0x156c131414f84ae 0x53c06c890f0b4e 0xb5c17581f105da) (w 0x224a0a7c0650f32 0x10b43544257921e 0x275c261852b0c9a 0x1e7c2ac81b909c2)) (q (w 0x12c425a8777166e 0x36431a879c84c7 0x53c3cb826309c2 0xcd43d842638962) (w 0x1e5c06c879d04c6 0x10043d84263829e 0x3643ce8335064e 0x25ea144c14f0f2e)))))) (q (q (q (q (q (w 0xa2406c879d0d2a 0x27431442c584c6 0x293c20386030f62 0x150c45383c90a1e) (w 0x181c1628969090e 0x98c31f85170f66 0x11c406c879d0d2a 0x257424442c58512)) (q (w 0x1a544b481a707e3 0x1ea408480d90f3a 0xb1446f80650f32 0x3643ce869504c6) (w 0x1c42131c28908e2 0x98c3bb80f903a6 0x1e5c06c879d0512 0x15ac3164263829e))) (q (q (w 0x122c43882f70baa 0x2452781a30c0e 0x74c09584eb09ca 0x1e8c07c80850966) (w 0x4ae06c879d0d2a 0x1ecc28c860717ad 0x13ac27289f3149e 0x1e5c19a87b109aa)) (q (w 0x3643ce8695029e 0x17543038ac68513 0x153406b81cd114e 0x1a5413187a30512) (w 0x2b5206bc0d90f3a 0x1e7429880550832 0x1eca144c7a301b2 0x13b43d889f307c2)))) (q (q (q (w 0x35c144854d09aa 0x3643ce86950f46 0x1e5c131812b0eee 0x35e0328799029e) (w 0x8dc3d9835b02dd 0x3643ce80650f32 0x1e64442849f07b6 0x4243d484f500ca)) (q (w 0x1e8c06b84a50f52 0x1e5c131812b0eee 0x35e0328799029e 0x5ba13bc0d904ed) (w 0x15dc3d9828992ca 0x3643ce80650f32 0x1ecc3568236858b 0x35c16284d513e6))) (q (q (w 0x1ec403287990212 0x3643ce869504ee 0x4ac3bb84a50f52 0x98c3d1814f0f2e) (w 0x15639380548257 0x13542d889f30f65 0x4ac0048543114e 0x1a5413b87b101ae)) (q (w 0x53c3cb80d90f3a 0x1ecc31e8bd281af 0x1ec426a852f13e6 0x1e5c06c879d04ee) (w 0x35e06b8475029e 0x1e8c03283e10f31 0x4ae06c879d0d2a 0x1e743d981090511))))) (q (q (q (q (w 0xa26032879901b2 0x1ea4252874b02dd 0x3643ce87b30512 0x1943cc80850eee) (w 0x2143bb812b0f46 0x1e5c13187a301ae 0x3643ce8055029e 0x98c3d1814f0f2e)) (q (w 0x364193879c80ab 0x152032c14f0f2e 0x1943cd865113ae 0x15413b87b080ab) (w 0x218202ac14f0f2e 0xd6c32b831b14ea 0xd8c082406585be 0x8c44f240858362))) (q (q (w 0x1ed433e87c481af 0x41602d87b881b3 0x8ac0f686210489 0x1dfc0dc813700a6) (w 0x1f4c1ad835e8257 0x2a1434886570256 0x3cc07d8b0f0f42 0x1ee424c80dd01f2)) (q (w 0x2140d4412b80b6 0x201c246877f0776 0x440689d112ce 0x24ba042c8030e92) (w 0x1f4c2ac81c3162a 0x2a143488b8f010a 0x16c3dc84990256 0x26c08240858cd6)))) (q (q (q (w 0x11da042c0851022 0x84c3dc410597d2 0x177c09081f1138a 0x18cc0fc82ea8257) (w 0x53e425866116ba 0x195c18d82531189 0x6a6252874a82df 0x6c6320863f0fbd)) (q (w 0x47c60586b50db9 0x8c614c822483db 0x159c131c27b0735 0x9de2a785930ac6) (w 0x9da144c29d1589 0x63422c4277837e 0x1b7423d808b093a 0xa6c024811f0336))) (q (q (w 0x642045c3db0afa 0x155434f82e108f6 0x124045888702d2 0xf6c2be829b13d6) (w 0x14a41f5811e82d3 0x14a214cc18f069e 0x2e8c232829d897a 0x1c9435e85fc858b)) (q (w 0x18ec0f28a5e86bf 0x14a426084bf07d6 0x153c27d82990a4e 0x79408f42998b26) (w 0x12fc1f5863b14be 0x19cc1a885270a52 0x1b6c14c872b0cea 0x103c2a7804906be))))))) (q (q (q (q (q (q (w 0xe5414cc593058a 0xb8411242c584ee 0xa7429541e583ca 0xd7e1f5857c853b) (w 0x14321b1cc310fa1 0xfac16285290cea 0x9dc52f8b9f0afe 0xacc2c1871b037e)) (q (w 0x164c02489a5056a 0x3440b842c58a9e 0xfac2be81910192 0x5a41a8850d0a52) (w 0x7d413c82250d42 0xef435d85c712ee 0xb140f285830e36 0x114c36d8555037e))) (q (q (w 0xf044d282b3056a 0x164c0248277075e 0xa641af40d18a9e 0x5a62c9854f053a) (w 0x31c06481910d31 0x8940cd81710db2 0x1f92063c1f504f2 0x25dc2e386990e46)) (q (w 0xfac52f857d018e 0x2b740c781870a52 0x153c0b480d11616 0x9dc1e083bd075e) (w 0x269415981bf0b26 0x3461b187e6818f 0x234a063c0c71149 0x173c34c41698b26)))) (q (q (q (w 0xd43c0419b8b8e 0x12943c541e58faa 0xa660fd859e84ef 0xa7601a86470f15) (w 0x1e2c1a8863f0f29 0xd444cc42c58ef6 0xa64068435f8146 0x1fa435e89350696)) (q (w 0x1f120f2c35f03ca 0x1f7c25980a314c6 0xa7416281e50c7e 0xa6632387e683cb) (w 0xa7625285590626 0xa6614e86910531 0xa7606383e9126a 0x4543e789b30531))) (q (q (w 0x31c1f4835f053a 0xcbc0d742998c7e 0x28c1a287c50fee 0x6be13686410362) (w 0x1fdc19788510f89 0x21ac49a834b10d2 0x79414c8823035e 0x5a41cd8395056a)) (q (w 0x153c2c983e90092 0xb6c10641af818e 0x7ec4e282eb05ba 0x6c62a788330f9a) (w 0x7d432088cf0f69 0x12467585cd1326 0x1ed20f2c5930a9e 0x12cc24342998c82))))) (q (q (q (q (w 0xeec14c8be70ef2 0x19bc2e18ce90ac6 0x31c0f281b109da 0x6bc2c9854f02d2) (w 0x31c1ca835f0d16 0x13b4348866e83cb 0x22442e181b10533 0xad404581f512ee)) (q (w 0x31c3dd81e50736 0x164c2a78169173e 0xad404541b1835e 0x241c1cd82db075e) (w 0x164c0fd89c505d6 0x153c0d78169173e 0xa7633a8c3483cb 0x242c3f38641022a))) (q (q (w 0x21fc14e87e6858b 0x170c162868b0d22 0x15f406389771122 0x6c40d7854f07b6) (w 0x7962c9839503ca 0x7d413d8c6f0115 0x164c1cd82b503ca 0x153c0d78169173e)) (q (w 0x19541aa867a835f 0x171c0cd85fd0a0a 0x1242be89771012 0xacc1ed854f0b26) (w 0x1c0c3868705075e 0x79606383bd08d2 0x66c237847908b1 0xef41d786b10d66)))) (q (q (q (w 0x41c35d429d8b8e 0xf6c22c849f08f2 0x1c8c282819a820f 0x41c50f82950e56) (w 0xfcc2e3829d00b2 0x164c024857d12ee 0xebc15983db0a9e 0x241c0f283c1077a)) (q (w 0x164081849c83cb 0x16602186b30d42 0x1b1402c846f08b1 0x10c1de83af07b6) (w 0x1a84086845280b3 0xf6c22c849f08f6 0xc0c1a78452852b 0x18e423d84930d42))) (q (q (w 0x644132849c853b 0x10c02c8295053a 0x2e7c04583db0afa 0x10e2c9854f075e) (w 0x63c0c68ad70e09 0xfcc404829508d2 0xebc1de808b0086 0x164c0248b9f07b6)) (q (w 0x7d413d85630a9e 0x164c15981e503fa 0x1162021c0c70a9e 0x16623c863b098e) (w 0x15c1f980ad0269 0x1f3429187b683cb 0xca419b87fe84cb 0xa760738bd4852b)))))) (q (q (q (q (q (w 0x152162c9ab1741 0xcc402a4303866e 0xca619480548627 0x306a1b1c4f10f21) (w 0xb2c02a43e18bae 0x2f442fd85548597 0x11c444c840687d7 0xb7c1ad896a87fb)) (q (w 0x101e33187cc8803 0x23243d284dd19a1 0x22213cb37081f 0x12f43e344339442) (w 0x27cc1ca8a7f0ba2 0x192c4b989e911d6 0x18fc3e2444186a2 0x1ee43dd84410f9e))) (q (q (w 0x1a2c2a144518e7a 0xd3c3e3446988e2 0x1aea237c3950736 0x1eec23781ab0376) (w 0x1ee44648b550e7a 0x1f2447d890488f3 0x130433085c30b9a 0x124c27184788927)) (q (w 0x1de403a823c88f3 0x1a6423787db046e 0x101c3e785d10c9e 0x232423c89f30cce) (w 0x114421384910cba 0x1ee45aa873d0f76 0x18c450a8888880f 0x29223cc3db0c5e)))) (q (q (q (w 0x1aec23780a5815a 0x198c3308c970ba2 0x8dc2c883db08f2 0x23241a8834f0f9e) (w 0x114420387bf16aa 0x2b639e87bb0f72 0x1d1c413844d0b09 0xe4c15a8b550b06)) (q (w 0x60c0bf8884880f 0x23240568395080e 0x1eec39e87b908a2 0x5fe27f8c2c815b) (w 0x2dc0c1c94d01c1 0x113623b87150122 0x15218fc62b063e 0x5c1dc420f841e))) (q (q (w 0x25a228c019001e 0x11be1a0821707c6 0x2a82249c4710e41 0x21c2212c425168a) (w 0x15e448044a1895a 0x168c61c44bb8446 0x11b409c85448983 0x23b2263cad506fe)) (q (w 0x17c3da44fb89e2 0x10ce238843289ff 0x152280c4e514a9 0x2fd431645058bc6) (w 0xe6c26a850b8562 0x26c3bc805b05aa 0x26e0df85df0b46 0x1de402a82b5085d))))) (q (q (q (q (w 0xd2c3be832f0662 0xe6c585839506a6 0xcc60df87350f02 0x143626a866b17f5) (w 0x152198c3310f29 0x2c5c04541298252 0x1df4444834b00ca 0x12c413b832f0f0a)) (q (w 0xeec5f883170ef2 0x154177802b03ea 0x179c2f289770ac6 0x1a4448585c30bae) (w 0x153c276838d0f02 0x12c43c2402b8b1a 0x7ec58f85690b26 0x13d4567877a8a2f))) (q (q (w 0x12c423885430386 0xcbc3be86570056 0x179c02a85170ef2 0x13b4348890b0b86) (w 0x17d411980968a47 0xf8c03286790ef6 0x78c291831d094a 0xcbc3be86570696)) (q (w 0x15417785170ef2 0x170c2eb85e70bca 0x156401586911216 0x2a82015c4ed071a) (w 0x34543c745178d22 0x2d2015c4ed0056 0x3214649822b0b46 0x148e10988b701f6)))) (q (q (q (w 0x207a293c4b11101 0x7c40fc8bcb195a 0x37416e82db05e6 0x15062438489164e) (w 0x33c08786cf104d 0x116424f8c9706aa 0x70c06683db13d2 0x149c3c2854104ee)) (q (w 0x1e042d185230ef2 0x192c33184d50e6a 0x174449a878f16aa 0xbe4015879312e6) (w 0xe540d58406819b 0x11043bd45239192 0x1e4c39a8781019a 0x26243c240cd8056))) (q (q (w 0x19dc2848cfd03d2 0x1c6c2e285ab0f1e 0x6ac0dd85830d76 0x33402a87350f02) (w 0x136c4b984350b86 0xac3c9864b0cc6 0x154260878e83d3 0x31d2220c9730b86)) (q (w 0xe541a5844110a6 0x1e4c066897303d2 0x3363c087350056 0x192c5c283531585) (w 0x1e4c3c080cd03d3 0x6cc1cd402b8056 0x7a432582a310aa 0x192c4eb802a819b))))))))) (q (q (q (q (q (q (q (q (w 0x175c2f282ee8367 0xcc404d878e83d3 0x6cc3c9802b0ce2 0x6ce16680548137) (w 0xe12151c3db136d 0x163406382cd83f6 0xa3e14787c08663 0x26142fa89710d09)) (q (w 0x1de43c28901065e 0x153c05184b104ee 0x144411b87ab139e 0x179c02a866d0d0e) (w 0x17945fb85df0f1e 0x22c43be42778bae 0x1540518779065e 0x9dc2ef878f0bce))) (q (q (w 0x143213bc09b0f2a 0x1dfa220c39b0562 0x190431e877b04ee 0x1a4423a86130d0a) (w 0x17942eb8bf70a22 0x9dc320877a8a13 0x144428485770efe 0xa642f285d717ee)) (q (w 0x26bc3be427789da 0x154550878f0656 0x13b419a8779066e 0x9dc3ca802b0efe) (w 0x67c3a9402b8d22 0x143c2a3427788e2 0x142616f863a866f 0x1dfa19cc33900a9)))) (q (q (q (w 0x87c04b450d8136 0x15062c187088a4f 0x11a21fec4ed07f9 0x242a234c4e70a22) (w 0x72c28f45458bbe 0x3e44b4854315de 0x11c425b869109da 0xcce19980548ab7)) (q (w 0x5560aa80d502ad 0xdfa2afc34512ad 0x27e4485456781f2 0xd43e94569902a) (w 0x15e61db848a8ad7 0x4722c4c5a50e0d 0x7ba08ec0990392 0x34a0e4c22904c2))) (q (q (w 0x34e173815d01be 0x289a114c32d00a9 0x17442e482f30e8e 0xbb44b982dd05b6) (w 0xb6c517426181ce 0x17445ae82e2865b 0x2cfc1ec859a85c7 0x82e10580548b3b)) (q (w 0x152164c2c900a9 0x17b402a42038406 0x16ae2f380548b3f 0x1522d7c5e900a9) (w 0x9b419f45b18bb2 0xcf6136833c867f 0x15210ec26d0439 0xa2c02a45b38be2))))) (q (q (q (q (w 0x9a613682688517 0x152133c26d04cd 0x9b42f9425b84b6 0xa1e14380548b6b) (w 0x1fa12ec25d00a9 0xa1402a407f84da 0x96612c8054850b 0x1522dfc26d122d)) (q (w 0x252402a45c9927e 0x178e46580548bb3 0x1522f3cbc700a9 0x17bc02a45958b2a) (w 0x17b64d180548bd3 0x1522f7ccb700a9 0x152c02a45f199fa 0x17ce37580548a97))) (q (q (w 0x31422fdc71700a9 0x9b4190462184da 0x165e2cb80548643 0x15228ec51d00a9) (w 0x230402a45998b32 0x86610c80548c6b 0xa9215ec2bd00a9 0xa7c02a42a584da)) (q (w 0x4f609e8054853f 0x50214ac29500a9 0x130402a414184da 0x1f64683883e80ab) (w 0x3c065878284db 0x1f414544c1802e 0x8a419987ea8cab 0x19f62738a528ce7)))) (q (q (q (w 0x17ae2f584ef0cdd 0x130234cc5a31795 0x6c3ca44c18032 0x32436146a3902e) (w 0x60e0c1824c8193 0x242a356c3b70ae1 0x13ec26046b38b56 0x18840b644fb9786)) (q (w 0x4340c2416d882e 0x616282856c821b 0x11b42068ae70a99 0x1ad601e83d7082e) (w 0x121a1d2c3a50ae1 0x17d429346b58d6a 0x1d42f084108a4f 0x804433897d1756))) (q (q (w 0x11c42d083cd184e 0x3a412444118962 0x7ec02982c90806 0x1fa4179813703e2) (w 0x12c423880e71152 0x1602074c41110f2 0xb2437983dd11c6 0x7dc0ff81fb0d3e)) (q (w 0x153c695838503e2 0x3a424882170b1a 0xfa420888790b4e 0x2722074c8370ee6) (w 0xe5414982b7014e 0x2d9c37281fb0736 0xf7641b87731a56 0x178625284e515a9)))))) (q (q (q (q (q (w 0x205c35cc3290589 0x2f742ac81fb07ba 0x2a4c02b87c087bb 0x1af60738293026e) (w 0x39c45d83291001 0xe6c35e83948d9f 0x21243b986cf102e 0x39c54946bd81d2)) (q (w 0x10f467686fc8db3 0x2cd436c88370ee6 0x79c15a82b3072a 0x212441b87730736) (w 0x2b7a074c6bd01d2 0xbcc0f8813700a6 0x168c01883088d7b 0xb4435e403185a2))) (q (q (w 0x3a440b83dd10f2 0x11b468040e981ce 0x2d74171870087bb 0x20020a7c14f16aa) (w 0x205a35ec9ab0656 0x1dcc07386bd109e 0x4fa36cc0e9106e 0x21fa09fcb5516ba)) (q (w 0x266407486d9104a 0x40c06f813081d3 0x6dc35e88168db3 0x1af608a87cf01d2) (w 0x21fc4c18cf90f9d 0x6dc07446dd8d7a 0x192415d81c28dc3 0x1b8440b82d10062)))) (q (q (q (w 0x49c20886dd0fd2 0x21244d986ce8577 0x18ac2dd88628823 0x104423887a70b4e) (w 0x3a40d3869505a2 0x260c3e782bb10f2 0x3a44d686bd10fe 0x124a074c0e90372)) (q (w 0x6340b542bb8d2a 0x63616487a682d7 0x3cc07d80cb1909 0x5ac24e40cb81f2) (w 0x3e410582f682d7 0x7f40fa80248823 0x110235ec5650ac6 0x253c0a746cf838a))) (q (q (w 0x1a4c48546dd9a56 0x1b9616c81de8dc3 0x1e4c4348caf0ffd 0x1bae07487948dcf) (w 0x9ba379c7e90036 0x28840ab815100d2 0x45426787ce84df 0x198c26a89968dfb)) (q (w 0x21e2380c87f0ca2 0x70c267807512c6 0x124443f84b700de 0x4543e787e9006a) (w 0x254c07f826a8e07 0x70c01a84b304de 0x1c0440081c301da 0x1fa4381884901ba))))) (q (q (q (q (w 0x21e2380c1150f9e 0x325c0de4703899e 0x3b41ed8989023e 0xb6c33084350386) (w 0xbb44f786330c6e 0xd443f88371092 0x1c0408a87cf0fd2 0x3b415c87e881db)) (q (w 0x4543e7887f0e06 0x9cc0e140ed8dd6 0x1f3c0fd87e901da 0x1e545ea80dd022a) (w 0x47e08a87cf01d2 0x47e08f831301d9 0x22ec06e84ed132d 0x3a43ca811f1002))) (q (q (w 0x4543e7887901da 0x47c2a280ec823f 0x1fa2076c0ed0dfe 0x26e4351411f8386) (w 0x1f3c3f4838d0656 0x1dcc5184273822a 0x151608a87cf106e 0x1cbc4ff859f0431)) (q (w 0xd0c08789210d96 0x269445280ff0316 0x16443b98b7104d6 0x1fa407681150f9e) (w 0x205c2a287950182 0x1f3c323886b04e6 0x47c07687e9022a 0x270c3d740c19092)))) (q (q (q (w 0x16ac189866f1002 0x212406388370ee6 0x16c43c81150f9e 0x4543e78273102e) (w 0x30608f80c101da 0xf7c4a280a103b1 0x22ec3ba80dd085e 0x22944d2829300de)) (q (w 0xcc4189410f896a 0x43c40081c3023f 0x205c07688370ee6 0x1f3c06087e90036) (w 0xae443c410f822a 0x1bac06087e9021e 0x21fc15c87028183 0x1e5408a87cf0182))) (q (q (w 0x44a087c7e901d2 0x1384326806b0526 0x275c0df89a5114a 0x1e5401a810f1092) (w 0x1fa441b877301d2 0x21fc07686f3102e 0x4b432a406b8182 0x53c2ca85050bd2)) (q (w 0x91c034821f01ea 0xbe41688a25049e 0x168c1768027166e 0x1ac16b82eb03e2) (w 0x20dc3b981150f9e 0x21f431240c190f2 0xb2428285e90be6 0x103c34c85a30b2a))))))) (q (q (q (q (q (q (w 0x24b406088170a42 0x2cdc17581f10b46 0xb5c41b877310f2 0x4543e7865d00d6) (w 0x30608a87cf099e 0x3a6060830310fd 0x3a440b8313092d 0x4543e782d7119a)) (q (w 0x3a6060887f00d6 0xbac0f8869916c1 0x1f3c16a806b05ae 0x3a443c80ed822a) (w 0x1aca060c0c110fe 0x1ac08a87cf0146 0x30437f80ed10f2 0x3a615582488183))) (q (q (w 0x3b606086fd10fd 0x3744f885c30add 0xb5c17588a903e2 0x1f3c060887f00d6) (w 0x3b443c85a3022a 0x306273833680d7 0x22035c06b0dd5 0x2ec2076c54d177a)) (q (w 0x70a07ac06902aa 0x8dc035410f8a9e 0x1a445b5890a8227 0x4b630389da822b) (w 0xe6c3a387f50f8d 0x158a10cc523069e 0x138c0fe862f10be 0x17346828d110cc2)))) (q (q (q (w 0x1f32135c74716aa 0x8ea056c7b5015a 0x17ac33e42738bae 0xae613986910a2e) (w 0xcde27384ef14a5 0x12cc2a4819703ad 0x228a0cbc69109da 0xc8c4e7440f8c82)) (q (w 0x17942608323881e 0x1a4427d819704e6 0x15a2207c4b304e6 0x19740cb840f0646) (w 0x2cc22d41978d22 0x64c480809f100e 0x294c2e1860f09a6 0x2784337854f0b1a))) (q (q (w 0xcdc408880d0a92 0x8dc03a82730572 0xae630485f50d22 0x59e197898502cd) (w 0x2cc337860f0305 0x190411b853b0172 0x65c34886850c12 0xc8e27685488173)) (q (w 0xc8a05cc6910172 0x134c26043238d22 0x14ec510819313c2 0xae405c809f0646) (w 0x65c31f86850c12 0x282205cc2730d22 0x190c0cbc19d02ce 0x1acc4e786130d0a))))) (q (q (q (q (w 0x14e455084750476 0x11b413984c10d22 0x18fc406419d8172 0x2044403854f1202) (w 0x2a8411b8471033a 0x67634880b90a72 0x65c26984c10ad1 0x17d434286430d66)) (q (w 0x11b4139865d033a 0x2e429c8aa108ea 0x184c33740b98d22 0x12cc05c41978d0a) (w 0x27e425984c08173 0x2e428882990bca 0x14443d540b984e6 0x13041dc823c833b))) (q (q (w 0x11a400c800f002e 0x1a4418e42b984e6 0x3c00b81608647 0x9cc15c83230032) (w 0x5862f285df0172 0x17940b0819d14a5 0x8ec05c82730d22 0x295c2c682368173)) (q (w 0x15dc205819682c3 0x65e27680b90d22 0x295c1f081610aa5 0x16ac19a81970a22) (w 0x9cc05c82990b86 0x13b425989408173 0xcac4d58a4c82c3 0x58652a81610056)))) (q (q (q (w 0xb7c200825502dd 0x13bc4f0419786b6 0x58619a869102c2 0x6762a885c70ac9) (w 0x5860b085d70dc1 0x8de34885d71215 0x8dc177887313c1 0x1a440b080b900d6)) (q (w 0x8de0fe88f682c3 0x153c2c6892f0ac6 0xf8a139c7491006 0x157c5564299842e) (w 0x64c4e742b98212 0xc8e29a81610da2 0x6642a1861d0cdd 0x58427383230da2))) (q (q (w 0x28c3e943238d22 0xc721dcc7b9066f 0x1b42205c54308e2 0x242c30e85490a26) (w 0x1a440b084e70646 0x159c2ad86b48647 0x2a8405c802b0966 0x103e348816109ce)) (q (w 0x7bc1228b4f04d1 0xbdc07d841f0456 0x1f4c45a842303e2 0x49c24c880d0572) (w 0x1fc40d781c284d3 0xe54538835f12a2 0x9a60358269036e 0x9a44088a710ff5)))))) (q (q (q (q (q (w 0xbd439d426980d6 0x12c42a184890a26 0x2614134847112d2 0xc8c05c8aa1082e) (w 0x19bc2e1832f0672 0x49c348816109ce 0x64c0b34269881e 0x59c25280c082cf)) (q (w 0x139c28784d3082e 0x5842738aa104d2 0x2a8420540c18d22 0x59e348816109ce) (w 0x107a0c9caa10639 0xf41be8139046a 0x288447281150912 0x139c0c9847101da))) (q (q (w 0x191c06080b90d22 0x5840b385130056 0x162c119824881db 0x1ee40fd8553120e) (w 0xc941a183951022 0x87404880b304ce 0x134450480bd03ae 0xeec2a181a70a26)) (q (w 0x170c2d5847112d2 0xc7418b8489007a 0x108c07681271216 0x139c55080c10646) (w 0x1f22059c69102c2 0x214205ec7bf0362 0x2a3405e8bf11056 0x2a8406081c3036e)))) (q (q (q (w 0x16ac2e184b109ce 0xac0b086911216 0x2e403580b30966 0x1ee4620880681db) (w 0x170c2d580ed1022 0x2a84060890b0962 0x2cc348816109ce 0x3041dc88108167)) (q (w 0x16ac05984e71542 0x3b60b086911216 0x23bc3ea874110a1 0x2e403580ed0166) (w 0x5140e5873e822b 0x122401e841f12d2 0xac25988e5063a 0x1a442738aa1022a))) (q (q (w 0x86c18e411582c2 0x5842738aa10966 0x4543da83510d22 0x2e403580b30182) (w 0x22cc015413981da 0x4543da83510272 0x1ac06080b301da 0xb435040b38172)) (q (w 0x102060c2e705ca 0x7541cf82771766 0xc741788969039a 0x2a8405983350172) (w 0x106348816109ce 0x1fec43287610fc5 0x45619582c481db 0x5842738aa10166))))) (q (q (q (q (w 0x43c2b141398d22 0x22c08181e4828b 0xf6c5cf8593041a 0x43c5cf8ba903ba) (w 0x1ed40a283c10386 0x1efc3e285930ec2 0x4e43dd87c90f6e 0x1b842e180410962)) (q (w 0x2e4035802b0656 0x139c55080b3066a 0x2b52020c69102c2 0x2a8420b84a507fa) (w 0x104348816109ce 0x124c259831c8083 0x5842738aa10082 0x1a020c0b30d22))) (q (q (w 0x7ec045c32b1156 0x4e61cc86248173 0x1f620a2c55715ed 0x8ac58941618c8e) (w 0x64e34b88ba82cf 0x1f9a0d8c041108d 0x24b20e5c8690002 0xc341ff42098412)) (q (w 0xe7423a862c841b 0x171c2dc421b8c92 0x99e2a08466846b 0x12cc134c4e50911) (w 0x41608286228573 0xeac1eb814b0915 0xb96035863d06c6 0x443284a91729)))) (q (q (q (w 0xb44172801b0fc6 0x2ffa172c06300d2 0x12bc108873101de 0x27143e440ef80de) (w 0x1f844a681f101de 0x6c3f182d10b4e 0x145403540ef80de 0xb9e05387c08423)) (q (w 0xe6c09b8a930526 0xbc607381b71166 0xbd603586410fa9 0x309c4be86b708a1) (w 0x12c41e684710b42 0x12fc0f0430d8402 0x193c38f86630d42 0x1aa0f0c6a90ba6))) (q (q (w 0x9742e043238d16 0x2f9466c82e084bb 0xefc4e242e18602 0x38c38c430195ba) (w 0xc9601381f3069a 0x1aa1afcb8713fd 0x274c3a0437d8d0e 0x1ada023c045008e)) (q (w 0x11b45bf43b98832 0x3ac071881e877f 0x190447f877a8783 0x1b3c39a87810efa) (w 0xc4c11d88ed0c02 0x1d14428423b8522 0x1ac04d89ab0fda 0x19ba11dc3130476)))))))) (q (q (q (q (q (q (w 0x16cc278829180b6 0xa4211dc23b0982 0x8ee11d84e90b56 0xb9a148c4e50981) (w 0x2f5409b8a9314de 0x6dc07388b30526 0x2142173c1b70736 0xff6173882b0ece)) (q (w 0xad415982d71465 0xe6c45982ed03ce 0xff40f3c1b701ce 0xff6173882b0ece) (w 0xb9c1fe876705e1 0xbc6288806a85cf 0x170c17981f10241 0xb9c17686330cc2))) (q (q (w 0x1a844ff412181ce 0x8ee093823a87fb 0x39c0bc827905e5 0xb540e284d50736) (w 0xb9c1c680b30476 0x20cc42881e68167 0x79e09080b30ede 0xbb409b802100f5)) (q (w 0x6dc0f38d2b05e6 0x1dbc173855901ce 0x8609080b31066 0x205203dc4eb0981) (w 0x3ec5dc40b38082 0x15628280548243 0x17ca0f3c2d312f1 0x78c4a1423b8592)))) (q (q (q (w 0xa862d182a085a7 0xda173c2d10c3d 0x192c33c40378b46 0x36e0ca80da87ff) (w 0x10ca02ec06100b9 0xebc42f4061896e 0x8d632c8234832b 0x10a205c01b0d81)) (q (w 0x40c0694043856a 0xc600d803081a7 0x1e2081c3a10435 0xd8458e40798042) (w 0xd862a783688437 0xfaa1b4c4b3098d 0x110402043a18bba 0x41e60f810687d7))) (q (q (w 0x1aa207c64100d5 0x1a3403544178c7e 0x10ce341806a883f 0x1aa220c67f00d5) (w 0x1804035408d811a 0x119e304806a88b7 0x1aa234c68100d5 0xdc4035437786ee)) (q (w 0xde61bc806a86e3 0x1aa1bdc37b00d5 0xe0403543838706 0x124e305806a8703) (w 0x1aa24bc68f00d5 0x1a1403544af8a32 0x12fe338851e80d7 0xe2a028c67100a1))))) (q (q (q (q (w 0x19c41c4438b8ce2 0x131e33885208713 0xbc436889d50ea1 0x25a42d385430332) (w 0xa8c04644cf88e2 0x16c415e42a38bea 0x134e3688b5a89a3 0x1bea273c5f500d5)) (q (w 0x2343b644ef833e 0x2d8c322831089f7 0x1bc2f682450236 0x17ea287c22b096a) (w 0xc6208dc11b0276 0xc441a181ef04a2 0x1fac32882d90236 0x104c115835d0bc6))) (q (q (w 0x205449a88108237 0x15ac61b8041006e 0x104c20781c305f2 0x1bc2d3824a8277) (w 0x8ac1ae813b100e 0x46c059413b8826 0x201c0e1840f186e 0x104c3dc813b0a1e)) (q (w 0xd7417c80f90ad6 0x23c1c48ca48237 0x96c12c824500e2 0x3408d864703de) (w 0x36164822b06ba 0xd4409dc8a50081 0x10406381c28497 0x1ed2125c24b0f6a)))) (q (q (q (w 0x1edc03282518386 0x2192032c4e90656 0x6c3f18001042e 0x1d9c41580790f1e) (w 0x10434987dd084a 0x24f41a0810484b3 0x10421285df0096 0x2e605c825884b7)) (q (w 0xc0a12cc32b000d 0x2af412840b98172 0x78c16886250bea 0x1dc1de84368623) (w 0xc4203bc5cf09be 0xcd43db806507c2 0x19605c86930656 0x44a05cc2c30271))) (q (q (w 0x1c743f3413980ca 0xc4638e8aa48587 0xe7423a80510c55 0x2218cc64906e6) (w 0x191c25f435d8966 0xdd423a8009099a 0x1a540e983770c92 0xe762608a528713)) (q (w 0x48a212c46700d5 0x914038800b0c8e 0x734117891d0e66 0x1a541d5830903aa) (w 0x12b4092443785a2 0x91401d8157029a 0x23d2092c00b00c6 0x5362d384710d2a)))))) (q (q (q (q (w 0x13061bd8379013d 0x82a288c4b310e1 0x1302289c2130b6a 0xab4028818300d2) (w 0x184c308835c8a2b 0x14b40d1815086bb 0x1a404f80f906ba 0x68e510860f0b92)) (q (w 0x68c1558513048d 0x16ec30784450082 0x20f463a41a38c2a 0xccc272839c86bb) (w 0x68e2dd84450346 0x183c272821310dd 0x10422281a30b6a 0x5c2bc41a38b76))) (q (q (w 0x12cc07c800f0032 0xc44089451389ca 0x13942e184d50082 0x4842104311888a) (w 0x18aa188c311105e 0xb440a68c4b0a72 0x68c18880f303c6 0x68c0a643118d2a)) (q (w 0x5dc13a825e8347 0xbdc21b80dd0686 0x2aa20bbc1f109aa 0x23140bb82c306b6) (w 0x1ffc2b18657077a 0xb42d481f5064e 0x179c641854f12ee 0x110c43b8847154a)))) (q (q (w 0x170c3c9876f1066 0x135418884e5088a 0x170c26a871d0082 0x14442ea851282ef) (w 0x229a0bbc177088a 0x97e34a8531084a 0x1a84112847b118d 0x17f40fe87250db6)) (q (w 0x24044bb81dd0536 0x105c4348b9f07b6 0x20cc42381130a9e 0x9d62e180410ede) (w 0xf6c1de816b08b1 0x2d7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69825498636343),(3,102261359853621),(4,9445732883617782431840),(6,495234050905736111799132487724),(7,128657491853445),(8,1153051262348558529),(9,1153052362329948353),(11,128657491853459),(12,128657491853475),(13,12953510041),(16,4362510361),(17,11953832472922518978585),(18,22972247214591635689095172),(21,139098422247448),(22,454903697558937605),(24,8449509611800073003104),(25,68916741675353989119680660),(26,12282175574),(27,125906363637913),(28,900820541056540744),(30,14765719685),(31,108313707856005),(32,2072672),(33,31133566489232894696235053),(35,12214247431),(36,57181517660167),(37,15638241382),(38,100617126215782),(39,13423403111),(40,1076488965479981159),(42,1876012),(44,3800470681981268074546),(45,17249050677),(46,905332387021463685),(47,824257698123489332),(48,9445732875369163464800),(50,139101173964902),(53,1153052361390276734),(56,900803498022609028),(58,14362927207),(59,3726679196038817456173),(60,4685909880173521739782),(61,8634071641870687797313),(63,112159649464365),(65,69825498669088),(66,141304224284736),(67,125906229338259),(68,869294795788353590),(69,1139516815375245348),(70,16040050790),(73,9445872507301731631280),(74,2435262985793991778310),(75,1071984267951915110),(77,83571407069208),(78,15905841277),(79,11678236816),(81,55529028624429),(82,468414498118836241),(86,9298023804345707298861),(89,105561438552128),(90,8560190061397178253444),(92,9445795942807652130918),(94,564561110846405909847411630112),(95,7674714813513627435144),(96,8052366698602980249047719064313862),(97,2576029445582633020405649082851334),(99,3800484196077745479725),(100,1801489334743490581),(101,99516675170369),(102,38388006895668355785924614),(104,819723305795108916),(105,47832715436051),(107,8560194570495101968486),(108,7896026217644439642164),(109,88521357557907),(112,819750800901554279),(116,8818588599115484266632),(118,68916667762267005419028505),(119,8412683682045312049252),(122,7969957310229080383633),(129,8707908144020149690464),(130,77380034168492422027870305),(131,17614360265098335764491118244803059728),(133,17282053273579747031963931282394628100),(134,391848905400533023),(135,12281749603),(136,84023517550922875531362322),(137,1032294),(138,1139536063002746905),(139,19949268510717413649752068),(141,864791744037953600),(142,7969961819875954598036),(143,626454180960953599090082881542),(144,1482885),(145,963857191877664914),(146,450663373160981159030606045280),(148,1058471819668267052),(149,1139536612691542071),(150,869299192291598432),(151,17282053276050488806794379043757146116),(153,123315045836205289259089986),(156,16980123750),(157,16979075134),(158,824254950083199020),(159,170157301688713154142681561764282606075908),(160,633890589783012143043747512365),(161,972861642219069536),(162,468430990793285667),(164,69823350923317),(166,130855374168160),(167,2535541388027346317029143402823684),(170,972865490711109768),(173,15287460736651202491602309000133214214),(176,118210922348598),(177,941360630995689542),(178,17115575196125504194137196443079852036),(179,70125077059526878655873173),(180,454917443333496837),(181,171519927288435417802454954613876768415810),(182,42540407621665803706002426328181907501),(183,21103644556690362094476323665446223876),(185,414363603458793491),(187,71637009173873398717079648),(189,9297969730908307488813),(190,549474892626935839),(191,436896998114189343),(192,69822679621663),(193,8560109002102114680935),(194,127558718357548),(196,69822948196383),(198,1153051260468592684),(200,61030076661810),(201,314456719431473759023406612486),(202,3911115109379162546180),(203,314459742004295228125962354692),(205,14499631789826468495405),(206,481942341511651364),(207,15638012006),(209,8744752096969848430688),(212,7933000741446012592183),(214,122604069806135),(215,31133566426178101128306720),(216,109959485063240),(217,1153052360249057324),(218,869299743993569417),(222,1328620170230988866),(225,1499238),(228,129204361658531),(229,9298122883533953269857),(230,106113677910112),(232,108308808376356),(233,106113677860960),(234,106113677795424),(236,864779649745551457),(239,38388006913682753490141190),(240,1393944955634440848813387998661230381689257988),(241,1908838),(242,3837251568588969656337),(243,140753327693969),(244,1139541012483932287),(246,17282053276051395648796103996287942660),(256,125908779868256),(257,11074297900),(260,1044961021121700003),(261,12148056108),(262,8560226109437798056039),(263,15369281580),(264,122609975935072),(267,1761382),(268,37781367125939106739388422),(269,69822679752751),(270,8412526036265064235053),(274,1324087980348203042),(275,139103590645953),(276,12550840364),(278,11208515686),(280,1324092928687398946),(281,12282290278),(282,4058765636908144353325),(283,269901457261869364899290955782),(285,140752857989164),(286,110514207400032),(287,554003234286264358),(293,626452066226212975832946081837),(296,98962892046388),(297,571991241496305699),(299,9445804952206466089004),(300,1139516815375286325),(301,1153060608197328998),(302,1071986469458370604),(303,8154330179772114518112),(304,38388006756049619169517574),(305,490928096531488800),(306,810716106943053876),(307,24483552076579908591157254),(308,120411019968608),(309,4612154448318804017197),(310,64684910866706863630016537),(311,7969817694242115584096),(312,38388006922701498422321205),(313,4624864789741232945426479289049106),(314,586844029561388992970416193581),(315,905329638778912864),(320,936854835633987724),(322,11879669804),(323,15906201644),(324,468430992672546863),(325,8707655929794820931628),(327,1807979101248653754374),(328,8634071634174106402881),(330,106111194054700),(331,69822948196399),(332,13423403110),(334,55528894341145),(335,110511925698604),(336,15772459189),(337,1076429586952806473),(338,2854805758491315520767784835422093813304000557),(348,120406792110176),(349,990902431893364832),(350,9445804952206936621100),(351,128105185050676),(354,125356808249369),(355,905324140684271752),(356,1450028),(357,12953460780),(358,3837377670479926894598),(359,120960709066848),(361,11745165414),(362,139103590645813),(368,65300516050693242620359145851237744646),(369,2535605766651786799972926737137668),(370,42540427879308143131785565964212142177),(371,129755862540384),(375,9335106463470297022591),(376,122610244370528),(378,8456265782),(381,110513066606745),(382,9445795929612371746983),(384,1967557159286471650621074236915718),(385,16980123692),(388,869299193499730016),(390,15369576544),(391,110513200996505),(393,16980074540),(395,139102919524548),(396,5192876284598032027648235804614752),(398,9445872501804039340232),(399,633897239760571841378322800737),(400,105014837395501),(401,17248010336),(402,10967449477846862945569134746712317958),(404,12953542700),(406,20771013039190474367446163870107975686),(408,31133566534264492118089734),(409,12953493548),(411,7084369434966281855021),(412,16980025388),(413,14496727109),(414,138551351525421),(415,138550948823085),(416,16040943718),(428,14610105065593773359110),(430,376371553272943016883045728262),(431,10967449453086248475948169479298531332),(432,486445941273698309),(433,16980222145),(434,9445723876418326364256),(435,311980235037580650697946431494),(436,564567761414657793586715877472),(438,106115691405456),(440,106115691405438),(443,106115691372670),(444,106115691307134),(445,106115691176062),(446,17249050750),(447,120960708673632),(448,105015911243902),(449,105015911112830),(450,3837377670479926820870),(451,139103590187110),(452,66801121396447848153948256),(453,7047494005754975993983),(459,140754468831437),(460,16040452198),(462,1053962173263904920),(464,118479416344720868509450246),(465,1967621532168809665323795308871686),(466,1044961022195441828),(467,15905824865),(470,89070240825411),(475,108312768168068),(476,15571132621),(479,9445777913566004117600),(480,262470491963644313353643532294),(482,1459208065542299652),(483,9445732885817342894176),(485,2656538328690782707716),(489,118759403757714),(491,1026932878649892996),(494,9445777926760680521824),(495,110511657263252),(496,1139541012483833908),(497,14362935495),(498,71335183583371458252169318),(499,125907571605606),(501,9335124487765550964768),(504,990910667424997398),(510,1338799980857118997800977933844484),(511,69827377872958),(512,69822948237354),(515,309504959495724688157089972230),(517,64684652504247976229707909),(518,1153043564894724192),(519,1499262),(520,12147957804),(521,864780199165861952),(522,112712089878677),(523,1761406),(525,69825498456119),(526,1787965339506868230),(527,17248559230),(531,37782510828580774588293126),(532,180759195041038193900940091401),(533,53332622811168),(535,30527812154203187353616390),(537,131406606360702),(542,311979932621640291905047756806),(543,8560284664479895593096),(544,16040583294),(545,130307497607292),(550,574467352129663713993913327713),(551,163424709612943488351884935172),(552,128657491853511),(553,1783450743219552262),(554,1783483732595408962),(555,69825498669118),(556,463922444504809545),(557,16040943742),(558,69823350923296),(561,5192881236358484276538272501669991),(563,16040452222),(564,14966841470),(565,68726255165485),(566,14027432032),(567,1058473469204021350),(568,14027399264),(570,14026940512),(571,941364485729419361),(572,4538362960727824130103),(574,1787978535861379090),(575,139103590490214),(577,1031423828994007142),(585,131407411535998),(587,141300197212256),(588,139100368142394),(592,8412683681494750928992),(594,14564384864),(597,129757741351014),(598,119311441272928),(599,122606217838688),(600,14564270176),(601,14563876960),(603,119310501748832),(604,977398780306587745),(605,171519927288427988348719782901297181024295),(607,1004422578033639551),(608,106115691053182),(609,8389492833),(610,99516809420947),(611,1157563655585259617),(615,633896937086467147992807751776),(616,9445804951657180807212),(617,1153052360450842782),(619,1751925545827958790),(626,14832853088),(627,1153043563149246575),(629,14832738400),(630,16980353120),(631,9445804952206466400352),(633,1135028616763637857),(637,108862792253542),(639,810732049928732724),(640,8634071634175985451060),(642,15906676780),(644,549493036112371767),(645,77379960363427504127877152),(646,105563317854232),(647,7416415366533942026284),(648,1026930678351208544),(649,8634071634176053026912),(650,4848075321335953630440586065682535),(653,1004422578033639521),(654,129205166456876),(657,37781367125942955701280774),(659,1044943972651024423),(663,122610379268192),(664,122610378874976),(665,122610110832736),(666,122610110439520),(667,122609573568608),(668,121510599204960),(669,121510598811744),(670,141302076940384),(671,141302076547168),(673,9445732885817342951520),(675,9445732885817342558304),(676,9445732885816805687392),(677,15369535532),(678,9445723876418527690848),(681,486445941139087405),(682,1765436344710070278),(686,468430992672432175),(688,563007134804385837),(693,864775246866546742),(705,1841997538375368710),(706,1837526928123854914),(707,990876040594186365),(708,15369576601),(714,15368765484),(715,1153052362329079852),(716,8560081973354974461996),(717,574464024742419781414476505113),(718,70122383470058209267867673),(725,16980484140),(726,490951190168395849),(727,15906480172),(728,15906725932),(730,9298226494919463764013),(735,70126110063690802766315565),(748,15369044012),(749,139103993372873),(752,8412701704141141508192),(753,102816619454508),(755,130306758639660),(756,1044961021389996076),(759,110513066549292),(760,15369576492),(766,1648386740300103726),(767,824228557307437129),(770,110513871962265),(771,12953460894),(774,1044961022464073892),(780,3837386685926860963862),(784,1135037413527871533),(794,100617461481516),(802,12819243169),(804,106115691372688),(809,130306959990909),(820,50033618108438),(825,99510097756204),(836,999917878962094230),(842,17248559200),(844,15772459172),(845,247607956756579826726766428164),(846,32039854998554296940249104),(847,14499438098204019703812),(848,14647012050793696116740),(850,14794586003383372529668),(851,1806001730732261442),(852,32947139744651717296799788),(853,15089733908562725355524),(854,8560320664686726103172),(855,1135013221117165626),(860,1026926821469683737),(861,262470491963644309505084358662),(862,2190757759251544614304473008979974),(863,29017724957496356041375762),(865,1801489334743490578),(866,32039744327097051387052036),(867,864790645331607616),(872,1450142),(873,4612140918277193105414),(874,11073413173),(875,1765424249142583300),(876,47830903496723),(878,309514329593181923465471664134),(879,3350823),(880,139104060186720),(881,1135006070667485236),(882,38388006913682753892818950),(883,76170222679938287591211063),(884,3350833),(886,106114550341785),(888,3252549),(890,106114617475174),(891,262472306053458114634186244126),(892,2535541380773754550894716847783942),(901,222855202038946936513196244996),(903,262473817026188621641226010630),(906,127557375934609),(917,38085258972452033805811718),(921,110513200857246),(923,120960776052898),(929,108312969625746),(931,1024091),(933,7969961823722097041463),(935,963859390498111574),(936,128657491828933),(939,120960708944025),(941,139098489774176),(942,810737003167514676),(944,572004985391734809),(946,3984965149814424313933),(948,3837377684775188897837),(950,130855172620390),(963,633895425929192633554361434208),(964,163424709612943488351683543044),(966,76472786302360252761448596),(976,864780198695960640),(979,1153051260469248096),(990,819744202422255670),(992,1807988108997664309254),(995,2535524052635556007099489067450374),(997,118210923241625),(1003,1134996176338190460),(1008,110512731095193),(1015,9335047902930306203808),(1017,2576128490155725788161253572739078),(1020,255035597656455968619560566788),(1022,563006585048571949),(1026,91817744228407),(1031,262470491963567748312358699024),(1033,972883632652976273),(1037,4686036000755170156599),(1038,12148039828),(1039,262470491963644302907209203716),(1040,55012028462222078203019400),(1042,68725986730009),(1043,15053106174029839482925),(1044,102815008759955),(1047,106115020120166),(1050,815232903663116389),(1053,21763063050494030152540164),(1054,562985691509088262),(1056,2576138394884965890809283632824326),(1058,2535603289261916225449469965516844),(1062,842273746370896019),(1067,4612140918277327462406),(1068,163421989087109479419942584324),(1069,8117540270017541734536),(1070,1463728159052103746),(1072,69825297080375),(1079,127558718537892),(1080,1026939475719528601),(1092,463924643527991334),(1096,563006585048506404),(1098,8389492795),(1099,11878801470),(1102,140750441922720),(1103,12148047893),(1104,17614096549201299612075528564729053190),(1105,864796144299327633),(1106,6510092350),(1107,106114550341728),(1108,3691421716),(1109,3959857188),(1110,1153051262348198033),(1111,1153051262348337297),(1112,53330676506679),(1113,4362584089),(1115,15369412756),(1116,53330676531225),(1121,127556302192804),(1122,262466260354309245034119086084),(1124,35737819275309),(1126,55528894382125),(1128,68725987065888),(1130,15906611325),(1131,20272714834716326337170184912934846468),(1132,4362469401),(1133,75318694191126),(1134,1153027620230914201),(1136,563003283963379743),(1138,120960775823507),(1139,122604070322286),(1140,572010485164728352),(1143,69823350890521),(1144,9445453621402786570302),(1150,1071986469257093216),(1152,495452590436966473),(1153,8412440461270913384512),(1155,56631627382820),(1156,1153052362329948318),(1158,119988322805685196995837958),(1159,11878793260),(1160,99516138307731),(1162,15369412761),(1164,68725986828313),(1167,1139539363417817152),(1168,104465886896278),(1169,106115154436246),(1170,119687235224564391571881990),(1171,34088551882790),(1173,1215534909826863055777139390102380245076197380),(1176,8389361723),(1178,69827377799213),(1181,8389484645),(1186,972864940955304072),(1187,972888033585070176),(1190,127555161317512),(1192,837769594772398143),(1194,572024229395619902),(1196,1139541010738348096),(1200,8389361715),(1202,69822948237334),(1203,120960708714644),(1204,1153042464376094816),(1205,571991241496346666),(1206,468414498119122961),(1207,141300197204027),(1209,8523849836),(1211,59380540940324),(1214,129208187396292),(1219,15571132549),(1223,1153027620230865041),(1226,35737819144217),(1229,752158319288533062),(1231,1004356049392238624),(1232,486445941273698372),(1234,6510092336),(1235,35738087776294),(1236,3557179417),(1242,120959432826930),(1243,60480052568134),(1247,1153060608465928401),(1248,391847256133091353),(1250,3691421732),(1251,4685770268035451887622),(1253,572010484828872721),(1254,35738087776288),(1257,30240126844950),(1259,8389607521),(1260,8389402683),(1261,869299193499557984),(1263,109961968525449),(1265,1807979099049630498822),(1267,14351864145614343290884),(1268,69827377741886),(1271,68725651185684),(1273,8523849820),(1275,68725651185700),(1276,1139541012483932224),(1277,7674638256168789745804),(1279,14610114067294798987270),(1280,633895425966095133300089233584),(1282,1053962173263970376),(1283,131406605836410),(1285,6752323570481449033864),(1287,14832099453),(1288,14362927287),(1289,172881056776391677436787119654297764478982),(1291,65288156192370657375739954),(1294,633895425966095133299619266705),(1295,2576128491667288936085706539925510),(1296,95668317397088),(1298,1044961019443748997),(1300,864793391425880128),(1301,1153052361323290800),(1302,20771013039190474367419137875236765702),(1307,9297888680411887976572),(1310,38387453524891685003911241),(1313,64684393799417097904922632),(1317,2251600032976984778332598683672619),(1320,481919248948936746),(1321,1053962173263904832),(1322,1053962173263806516),(1325,3800295016303744548899),(1327,463926291855884326),(1329,118760679055513),(1330,202679577162711057),(1331,1053962173263822902),(1336,69823350923289),(1339,69825498406943),(1340,69825297129531),(1341,8187830322),(1346,141304223744064),(1350,2147688455),(1351,100063745957947),(1354,8523849825),(1356,139104126533676),(1357,1076452127142633570),(1358,1139541009933041716),(1360,140754468774108),(1361,122604070322238),(1362,1135035763589218428),(1363,32439284260889),(1370,1157550457016320096),(1374,69826370822199),(1380,131400163344478),(1382,572024230268117079),(1383,572024229194113079),(1386,1026941675816714440),(1390,53330676473887),(1398,13490135173),(1399,139102919524500),(1402,4058752127208035762198),(1407,14497120277),(1409,12148048025),(1412,3837386685927331012616),(1413,69825498456095),(1418,14765162565),(1419,35738289020945),(1421,139103590326435),(1423,486445941139087396),(1425,125906229526664),(1428,563007134804508717),(1430,128658230165701),(1431,1139541562978074800),(1435,8389402715),(1437,119988322720105807885680644),(1438,391843406298685448),(1439,391851654649405465),(1440,3800421132487614578713),(1441,9932873797),(1444,1004359347591520278),(1445,138546988474418),(1450,8389484589),(1454,119988322805685195720671236),(1459,119989614136321549866778630),(1462,468429891147571236),(1464,434195),(1465,1135007170179113014),(1470,15369576629),(1474,572024229798092847),(1476,120959433629843),(1480,68725986951200),(1481,68725986951193),(1487,463926292795432998),(1489,436899746289295377),(1491,1044945627421900945),(1494,3837377684774920298501),(1498,436896996301938708),(1499,65289890285392777876488328),(1501,12147957893),(1503,1031424381300129846),(1504,129758144225455),(1505,140754468831451),(1508,118760746303633),(1517,69822948237350),(1518,3557064729),(1519,391847256133115929),(1520,572025878663061566),(1527,1053967671761666148),(1528,486445391383273517),(1529,571992890495377446),(1531,1053962173263577112),(1534,125907034874022),(1538,941309501624598596),(1539,589330793883374830065117896774),(1540,1139539363417489432),(1541,79792941346134117385961476),(1543,314473646127153998485709750338),(1544,1765480330611736622),(1546,69825498456123),(1551,6308945927),(1552,117656267792451),(1554,572010484829143062),(1556,1416248422593385538386665881712020217504333830),(1557,99514124288044),(1562,6752080344761529720905),(1563,6752080344761731047497),(1565,6862760808104476549173),(1567,436899744678412305),(1569,69823350890528),(1572,6715425560588701933620),(1573,118760679055508),(1574,864791194013007925),(1575,815235099330445336),(1579,38387232159450402956763158),(1580,3837283095438648811537),(1581,1135006622973837436),(1582,1139520669034807354),(1584,130299040931876),(1589,1044935730676400291),(1591,59380608049219),(1595,3556933651),(1597,9334872255943540219967),(1598,102266796236867),(1601,125357748199527),(1603,1026939472565141641),(1606,1031445275443667077),(1611,51133398310982),(1623,391847256401567769),(1624,3837283095438648614929),(1628,102266661806138),(1638,68726255485005),(1639,8456421443),(1643,9297978736455878959163),(1646,1135007169977425940),(1647,70427603630811067465212044),(1648,139104127500388),(1650,102266795630643),(1652,3984960646213118894125),(1657,83017289097269),(1660,3691421721),(1667,391848905669009433),(1678,4686036000755170156603),(1681,118760679055507),(1683,572011034249224245),(1685,3556974611)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2470950 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d42d488d504e9 0x21da13ac041088a 0x170c26a82750cce 0x5ac08942758082) (w 0x18c4326864f0ac6 0x1d3c2c986650c5e 0x5c5028417075a 0x179c5f7800f0032)) (q (w 0x170c26a82750b62 0x110a007c4e5088a 0x3e00788d509ca 0x5e453837904bd) (w 0x2200cc5a7001d 0x12bc03586450962 0x18ac238832309a6 0x6400784710646))) (q (q (w 0xc8c2588a008033 0x1854307800f08e2 0xa0200cc4e50032 0xcfc03f836d08ea) (w 0xbec1698a2082d7 0x194c00c425f80de 0xa6614c876c84eb 0x129424581ef0195)) (q (w 0x240433a83928587 0x153c02186c508b2 0x21a416187cc85a7 0xeec1de82d319d2) (w 0xd842b181f103ea 0x1dbc14c854f12ee 0x10442385930b52 0x1f9c3c4850c8533)))) (q (q (q (w 0x122c32380dd01f2 0xfb42fc83bb094a 0x297c2bf856310d2 0x164c419854f173e) (w 0xacc0c085548587 0xb841c98395162e 0x7d4161418186a2 0x33a44bb83610f9a)) (q (w 0x87c0c087e70386 0x20cc3b788150532 0x60602088470b26 0xcfc1b684750281) (w 0x154c3e6429993b6 0x211c2c9818102ee 0x21dc2f380190b86 0x2a942de85bb0886))) (q (q (w 0x10422284e504ea 0x2a942dd814c8303 0x10422284e504ea 0x28c3f342c38302) (w 0x10412f81c30f9a 0x97c2c689a084bf 0x11c403784050776 0x110c43b85a70962)) (q (w 0x1042e184e50bce 0x1a820c0c18104ea 0x114c0ba8179018a 0xd4c1aa82b504f2) (w 0xe541cd81f503fa 0x310c3f3425f92ee 0x14340db825f0386 0x21dc16188150302))))) (q (q (q (q (w 0x1dbc41984430bce 0x170c00c84e504ea 0x189a0c0c4d50082 0xb0e0c086250a7a) (w 0x70c3f38351112e 0x1394552834103c6 0x23f2169c04109d6 0x604169881503c6)) (q (w 0x13ac2728aa50682 0xcfa169c1130082 0xb9c2ac836f0a22 0xb441d580410302) (w 0x1f32170c1d30d2a 0xc4643b80a310e2 0x1f43e686d50515 0x168c09283110666))) (q (q (w 0xa9c154846d05f2 0x27c15686250082 0x1a540e983ab08ea 0x10ca188c6070302) (w 0x2431484cd097e 0xe243f343ad8302 0xeac02083ad0622 0xc460e986950c0e)) (q (w 0x27c1c581410651 0x243148211055a 0x181c0e986950302 0xcfc1014009825a) (w 0x4643eb81ef040a 0x4940f1804f0946 0xab415482a70c4a 0x14bc23a809f06da)))) (q (q (q (w 0xeac0c082e70012 0x6c0e9869505a2 0x68434440098082 0x6041738009034a) (w 0x74c34a82d10756 0x37417687cc8013 0x1ffc0a8833305be 0xc441b781a105c2)) (q (w 0xeac0c082e70012 0x1f9c0e9869505a2 0x12cc02088770036 0x544242856c8013) (w 0xdb4156838b0342 0x11d429c88fd0982 0xeac00480110b46 0x1a540c082d10036))) (q (q (w 0x12cc1e9400983a6 0x7c448382d2825b 0x1314472848b0776 0x4b625980f9025a) (w 0x104096891510ed 0x5060e187e6825b 0xbec3c9415186a2 0xe540d0c1a7036e)) (q (w 0x81463542ad82a2 0x25dc2e7802285c3 0xbdc0f88023920e 0xc3c3c982e10196) (w 0x8a44ff86f10b4e 0xd2c15887e70ffe 0xe541cd835506a2 0xfa43b782ad0342)))))) (q (q (q (q (q (w 0x76c21441a190ee 0x37406581370262 0xc460db8792855b 0x6fc259436f872a) (w 0xe541b780f91896 0x6bc615436f8342 0xd441a58151071e 0x684423887706de)) (q (w 0x31c096831086df 0xd2c0a887ff0452 0x211c1b7839b0726 0x99a096c8770342) (w 0x22944e582b306aa 0x1d6c5db41a1934a 0x99e25880f900de 0x762188cc7b1171))) (q (q (w 0x19ac336836f83ce 0xbec0378489128a 0xc4428684b501f2 0x1040e18311871a) (w 0x4b418880408713 0x32c0cd88348623 0x169c17085550106 0x1fb41cd82b1056a)) (q (w 0xd541a587fb0e8a 0xcbc0e288a506a6 0xc4419c830f0136 0xc4609680410712) (w 0x1fc43fd80c70081 0xd2c19c81c3065e 0xc4409682e901a2 0x4b2068c34b06a2)))) (q (q (q (w 0x2292068c0d10276 0x29e4003412d92a2 0x4b401a805f09fa 0x1f240a487fa825b) (w 0x1f8a096c0d1025a 0x1d9c01a813b938e 0x3443e484911056 0x210461481c28623)) (q (w 0x269421583531396 0x20ac3b381bf114a 0x2c2c00087e309fa 0x10ba188c31110ca) (w 0x2c2c45289cb06a6 0x13f41cd8c21183e 0xd41a9c1bf0922 0xe2420d87de8713))) (q (q (w 0x47c10b438986a6 0x310c01a87410712 0x312408fc1bf06a6 0x13fa1c4c491006a) (w 0x47c1c487c50002 0x47e068812d0622 0x14a421581a10625 0x1cf40e287c509fa)) (q (w 0x98c2b1412d8042 0x85c2c6854f120e 0x68625384870776 0x16a405785cf0fe5) (w 0x20c4d288a504be 0x13a4295821705de 0xe340d084d509e2 0xfa40968313038a))))) (q (q (q (q (w 0x4b6010873d0f76 0x4b40d0c45d0f6d 0x26c01081c50f92 0x26e02080d1023e) (w 0x20fa08fcc3b0081 0xc742548b1f0b26 0x4b602d85c303d2 0x7a6063834107d5)) (q (w 0x1d5441f8331042d 0x13c427482ef03d2 0x6fc1a9812d0cde 0xc4c0fd80210a1a) (w 0x10408f838d00b6 0x1f8c2ff8034823f 0x8428688a506a2 0x10408f8843071a))) (q (q (w 0x4b61a88250823f 0x1eda0f4c24b0f7d 0x1040f48313182a 0x34404d811f0f92) (w 0x25ac055828e8137 0x11741c9817d119a 0x47e16c86570696 0x1f020a4c1490f99)) (q (w 0xb5c086821b0146 0xac4055804d0fce 0x1bc3b783950726 0x164c423821710d2) (w 0x1f342c680210f26 0x1f020bec58d02a2 0x7a60218c350a0e 0x7c40fd850f146d)))) (q (q (q (w 0x7a4423838507be 0x21340e1854f0aba 0xe541c981a70156 0x1f9c01a81490ffe) (w 0x1dbc419817d138e 0x7a63e680210f26 0x1f5c4a2805d013d 0xb1c09e85e3146e)) (q (w 0x12d403781f103f6 0x1763b78847070a 0x17461a86751201 0x7a40a8854f00ea) (w 0x271c3f380350922 0x1e4c0a487ff02fa 0x20cc43b87cd0042 0x176068809b0ede))) (q (q (w 0x2e7c48085f9022d 0x191c434409b8a9e 0xbe400d87930136 0x2eb402e88151066) (w 0xa5204dc8770a9e 0x22a446682eb0186 0x26c061c7e705ae 0x17440a88330ede)) (q (w 0x6c061409b90ee 0x17440a88330ede 0x26a43c940c390ee 0xb5c0a040c38186) (w 0x211a04dc09b0186 0x39c3c940c38fc2 0xb2c0f882ed0186 0xa52061c81503f6))))))) (q (q (q (q (q (q (w 0x20540fd80c305b2 0x1743b7809b070a 0x35c376409b90ee 0x1ffc1a288148187) (w 0x843e240d18dce 0x116c1ce40d7901a 0x21dc41e87e2822f 0x52666b87fe827b)) (q (w 0xd5c1ac8b3b02b5 0x231432d831a82a3 0x118403b415b903e 0x5f620b886880ef) (w 0x119462c41e980ba 0x27145b38453134a 0x8a424e87cd08f6 0x1f9c0a4834f05fe))) (q (q (w 0x7a45cf83db081e 0x156402e88330ede 0x16342a78289018e 0x8a4207814883d3) (w 0x103c5be805c8437 0x7c41d839a8497 0x4240e28131026a 0x4d2128c41710d2)) (q (w 0x7d40fe844f1076 0xad44ff86f10046 0xd3c128822884bf 0x92c3f3814906a2) (w 0x211c3c980210f9a 0x1d44aa823c8497 0x1d9409942518922 0x140c50f85830b96)))) (q (q (q (w 0x255402041338a0e 0x27604e88fc84c7 0x152c1648505180d 0x168c04e87b9080e) (w 0x151a04ec73d0f76 0x74c147c695141e 0x29425983950f72 0x2743e4854f0266)) (q (w 0x17dc2fc84f50a0e 0x2f841ff867b0bea 0x9443df859107b6 0x98c3e6873d0f76) (w 0xfcc22f8012813b 0x164434a877900ae 0x1de4084849e8027 0x1a541d540a58f6a))) (q (q (w 0xd0c1ff84c084a3 0x1f342fa847504a2 0xc43da42518082 0xffc08487c90686) (w 0x16441ed8af5136e 0x98e3df80410f9a 0x14042a4861704a1 0x98c1cc8341114e)) (q (w 0x1a5425884b30ef2 0x151a128c7c50bea 0xe641a088a70a02 0xa3c3e642958d2a) (w 0xf1c131428f8082 0x74c30187790a02 0x94414a828f114e 0x239c3e285f50d2a))))) (q (q (q (q (w 0x17d402087cd0c96 0x11ac28e87ea84a3 0xa3e40187490dca 0x1fb44e381c30fa1) (w 0x34743a2411f823e 0x24d412e811f0e9a 0x47e4b985c30682 0x412ec1c30fa5)) (q (w 0xa3c40688150082 0x4ea147c811042e 0x47c3b3882b0386 0xe4a08fc28f00ba) (w 0x269209dc92713c6 0x2bc5c8428f8df2 0x20ac14781c70736 0x2ac09d41c78ece))) (q (q (w 0x2b740e38393072a 0xce443b40ab8ece 0xb8414281ee838f 0x82c17b80cb0456) (w 0x6dc22e840e83df 0x4f417b80f90f1e 0x19743b382290ff6 0x1f8a09ec20b038e)) (q (w 0xcbc3fd840f1162 0x109a0e3c87700ba 0xa1609e882b0ece 0x1f8c147ca95081d) (w 0x1fea0e3c1c7050a 0x21dc0df832f139a 0x103c10c87e2850b 0x6dc4158767052b)))) (q (q (q (w 0x283c43b42ef8f1e 0x1f8a188c1c709da 0xc4414a434b881e 0x20ac3b3878f036e) (w 0x71c2768877027a 0x1d411e8a62852b 0x71c14a84b30226 0x13b443b89f3082e)) (q (w 0x1f1a0e3c4d5038e 0x138c26d88b306aa 0x20ac3b388d913e6 0x161a14ac05d027a) (w 0x71c14a878f01f2 0x109c142429580ba 0x1224259840f0fc6 0xa5409e882b0ece))) (q (q (w 0x105a0e3c1c701f2 0x341c1a54285852a 0x1e3c14a832f0ff6 0xa161428865038e) (w 0x4f414282ef10ed 0x1fea09ec1c7052a 0x204419381c793b2 0x19d41294285827a)) (q (w 0xf6c61a822515ea 0x191c07f88650c32 0x70c184828d1246 0x4f440882d10fc6) (w 0xe7c4788648844b 0x1b7c42182250686 0x170c41382d10f4e 0x20ac4f984db12e6)))))) (q (q (q (q (q (w 0x204419387fb0666 0x1cda112c7e3027a 0x1e9c25882e10346 0x162c0e18c8305a2) (w 0xa1409e8811044a 0x123a112c7e3081e 0x2fbc1df84b1082a 0xb9c2dd81810c42)) (q (w 0xb4432e814d0b4e 0x105a14ac13d1022 0x139a177c4a50e96 0x127c57a831189ea) (w 0x27041ed83538686 0xbbc43280ed0212 0xb7c17c88431906 0x14426042ef8ff6))) (q (q (w 0x1b412382ab0612 0xa542dd894d040a 0xbbc0a685a705ce 0x89414283270666) (w 0x81609e881105a2 0xb9c13b818112d1 0x3b213bc13d1022 0x44c17c87fb0352)) (q (w 0x2044193820504ee 0x3b61128285027a 0x3b2102c1090609 0x3b609e881112de) (w 0x204407683270ff5 0x9d431440ed827a 0x10cc2a442258a92 0xa561d6854c84ef)))) (q (q (q (w 0x1e3c14280ef0941 0x3be09e881101da 0x3e417d84b30065 0xa140e9801b01de) (w 0x4f440880ed0f1e 0x4f419a88108067 0x2fba019c03310ee 0x1812076cbc3072e)) (q (w 0x320c168801b08c6 0x1b5c1f940ef8b16 0x38c1ed80a10d3e 0x117c454884308ee) (w 0x7e40f986290fc2 0x4175845b03e2 0x10643e4882b0ece 0x16fa09ec1270066))) (q (q (w 0xa162d38aed00de 0x91404f847705f9 0x37408e82e51026 0xa1417581f11152) (w 0x3bc09e88650952 0x6c3f1813905a2 0x3b418186e10832 0x1f2419587fb05b2)) (q (w 0xb143c740ed8066 0xcc3e4832b01da 0x3be1108a5a81db 0xfbc10f84610215) (w 0xeec1eb83db007e 0xbac4da886503f2 0x210c18e8c830952 0xb442f28ce1050a))))) (q (q (q (q (w 0x3394181866d0272 0x1d9c00d832b0fc6 0x10401980ed0f92 0x3b408a878e81db) (w 0x3b634980330f92 0x2841a383490f81 0x169c23b83950736 0x116c16486250c52)) (q (w 0x2f0c33784f117de 0x1d9c18987fb1532 0x1040df865d00ba 0x1f2402d80ed1022) (w 0xc944e241158066 0x4f61cd80951152 0x10407689a51021 0xbbe5b8830085cb))) (q (q (w 0xd3c07180eb06bd 0xbf604a88a9138a 0x1d9c17282b305dd 0xcc02087c91056) (w 0xd2c08a80ed1022 0x3b4408865d00ba 0x1d9c4e3881081db 0x45601987c91056)) (q (w 0x1a6a030c4af00c1 0x22a45b88027028a 0x219464183db138a 0x1f2442184170226) (w 0x9e41587670066 0x9d40a2c4cf128d 0x9c172c18d00de 0x1e3c25980ed10ee)))) (q (q (q (w 0x9e01987c90042 0x1d9c01382fd0279 0x9e41580330f92 0x9a09ec2750a85) (w 0x204c2604027956a 0x1e3c48184b30756 0xcc3e480dd01ce 0xb444548811092e)) (q (w 0x9c40880330f92 0x8f2013c40f0fc6 0x1e3c01a84911422 0x6b42a342ef8042) (w 0x1354259838d1206 0x45419487fb1262 0x1f8c0768877004e 0x1f8c01381150d2a))) (q (q (w 0xc0667c878e835b 0x1f8c01987c9035a 0xb442598298835b 0x9c08a81ad0d2a) (w 0xc0407687e30066 0x4563f180330f92 0x6b635485ad0385 0x2d5422a890d0839)) (q (w 0x138c26d8973035a 0x1e3c01a89f316e2 0x1f2441587670042 0x9c07688770066) (w 0xca20d6c843022a 0xb6c3fd82f3145a 0xbb427184db05b2 0x1e3c07389f316e2)))))))) (q (q (q (q (q (q (q (w 0x1d9c0d688110036 0x21dc01987c91056 0x9e08a802701da 0xcc3e482ef1021) (w 0x1f220d6c027022a 0x6c3c78033058a 0xa9216cc115035a 0x53418482ab0c8e)) (q (w 0xdac19482d10d2a 0x9c0d6801b05b2 0x1a72013c033022a 0x7843334115885a) (w 0x3ac23082eb029e 0x27bc29586330c9a 0x138459b8b710cc6 0x2ac3f141ad837e))) (q (q (w 0x204401380ed10ee 0x1f8c21380330f92 0x1d9c41580ed10ee 0x203a055c811004e) (w 0x2bc09f829302fe 0x18c432680eb085a 0x27bc295839b114a 0x130c59b8b710cc6)) (q (w 0x6fc3c780ab006a 0x20ac3b388110042 0x9c27080330f92 0x71a055c0ed10ee) (w 0x3b443b80270652 0xa140b6851a827f 0x27c233806b082e 0x107c1b8898f11ba)))) (q (q (q (w 0x1e3c09f833f05a2 0x21dc01987c9104a 0x2a54055802701da 0x9e0768877004e) (w 0x182015c02b0f25 0x14bc26840338132 0xe72030c45b095e 0x112a04cc4d10366)) (q (w 0x116c1ce87510b5e 0x75c17880b10132 0x2664b484710332 0x642f382f10a85) (w 0x144a055c2bd0033 0x138c66640b189d6 0x1fb43a286ba81db 0x5b62db85fc827f))) (q (q (w 0x1ee178807b0131 0x1ec20682910a85 0x1aea03dc4b108e2 0x19841a485c50e8e) (w 0x5fe32880ed072a 0x24ec40f83c118ed 0x1b4c0fb81ff0e8e 0x2342cb419981da)) (q (w 0x71e11984fa8367 0x87c0358b490ed9 0x6643dc41e18686 0xa163a482339006) (w 0x7841024291804e 0x42433982df1382 0xfa41f1880d0546 0x9d404c854283c3))))) (q (q (q (q (w 0x201c2588471031a 0x105c20787d303c2 0x9c581877f0646 0x78605982910416) (w 0x1ee469186c71605 0x12cc0f080270146 0x105c40642758fa6 0xce01984d28523)) (q (w 0x14c41c0849300d5 0x216c19e8a210162 0x1ee407c826705f6 0xc8c03784b3066e) (w 0x9c13a82910922 0x188a0f0c40f03c2 0x99e0c08a5308b6 0x13d424f83db0225))) (q (q (w 0xf6c10f876c84eb 0x1ac1a18b3f060e 0x201c1f182a304ea 0x99a152c80d0212) (w 0x79a133c4eb09ca 0x12bc0eb806d028a 0x11c413389690a86 0x105c15284b10b4e)) (q (w 0x7843e9877f004e 0x1e9a036c40f0646 0xb2425b84710032 0x11c409e87a68033) (w 0xce2388032827b 0xe61f18039038d 0x6320a2c0a30159 0x215a0c6c07b0b62)))) (q (q (q (w 0x4ea0e3c8230ebe 0x206453d847912da 0x4340cc83b1075e 0xb5c17c858d008e) (w 0xb92086c1c70226 0x105c086413b8966 0x43603680270276 0x222449d87470975)) (q (w 0x3b42a784170f8a 0x1eec09d87bf0226 0x4361918027021a 0x12bc244852f0155) (w 0x2aa0e3c32300d6 0xe041c1809f08ea 0x2942055c323038e 0x88c48085fd02da))) (q (q (w 0x269c10f84fb0a9e 0x1cb405587ff0292 0xbb406e80e30d56 0xa8c4e281f703fe) (w 0xb5c17c886907c6 0x105c423876f1066 0x4343e683230032 0x66259806d004e)) (q (w 0x62055c0a3004d 0x6617c8027028a 0x124c03581811781 0x2c4510853f0a62) (w 0x3e4643848902ae 0x7b440c40b18966 0xec40018005075e 0x16342a780490332)))))) (q (q (q (q (q (w 0x662002c1130007 0x4ec002410d8e82 0x1f9a002c0270646 0x13fc002813b881e) (w 0x1603680b10032 0xe63ec84170071 0x22442c9808d0066 0x4ec19181fb0ac2)) (q (w 0x2c400c84ff000a 0x9a002c06d004e 0x1cd43c080198332 0xd7400287930067) (w 0x1b400287930e6a 0x6ec0d588a08163 0x86429184db0c9a 0x1e0433380ed0cc2))) (q (q (w 0x1b405885cd0e6a 0x2c60028793004e 0x14058840f0ef5 0x15c59e87c4800b) (w 0x843df87c1082e 0x290a058c1b7151a 0x1fc43e0841700ae 0xd341a280b10452)) (q (w 0x22cc4ca839b151a 0x18404c40b1836e 0xb24191813d00f6 0x18609380b10962) (w 0x206466789010225 0x198410c872b0c5e 0xad44ca8a8d16aa 0x1ee0db839b0566)))) (q (q (q (w 0x134c0c084af0a85 0x11c4191808d09de 0x1634637826a811b 0x1ec1f484b1011a) (w 0x1401380610b9a 0x8a4068406180da 0x49c01087cd082e 0xbe411481488133)) (q (w 0x1403080988163 0x10c089409980da 0xd0c13a806a8087 0x211c15180430722) (w 0x10e43481090646 0x23403a88db0805 0x10c25885a708e2 0x6dc20b88690212))) (q (q (w 0x1401380610132 0x103c3da404380da 0x2c240d940618042 0x5fc2e18057015e) (w 0x1f643e88593112a 0xa4c54687d50fbe 0x8a40db839b1166 0xc8c20b818d081e)) (q (w 0x20fa030c12700c2 0x62c089849b035e 0x198421e8631031e 0xacc15a88b3151a) (w 0x17340db839b112a 0x163417a826a8133 0x2641f484b1011a 0x1b40218061082e))))) (q (q (q (q (w 0x10c09d8005004e 0x13ac1b240058082 0x1862c681128087 0x3d2036c0a30ef5) (w 0x1fa046c1d50966 0x181c4fd840b0892 0x11d422082248133 0x7541bd8607092e)) (q (w 0x34623480050982 0x153c2b183bb090d 0x14dc31485c3004e 0x119c00b806b0a6a) (w 0x44c03083090756 0x1424b802705a2 0x33e43c9401781a2 0x2f7c046802a80c3))) (q (q (w 0x50a046c7e710d2 0x1e4a068c4ad19e6 0x1f3404680d1058a 0x13041b883430fce) (w 0x18a20a1c005002e 0x125c21985330132 0xdec30384c103aa 0x111c03f40998666)) (q (w 0x75414085490816 0xac07a809908ea 0x7541a188691382 0x1f9c1b887ff05be) (w 0x125c260833306f6 0x1400b8143082e 0x125c0e9889c8133 0x14c429a83f08287)))) (q (q (q (w 0x12bc30383ab034e 0x125c44e4145892e 0x5b423388a682db 0x4240a2816d80d6) (w 0x8440b64145892e 0x50c3c9814510d2 0x5c24b87e70132 0x16020840f000a)) (q (w 0x205200bc94d0e85 0x13845144099850a 0x26640a80990452 0x9a0a1c2290fd5) (w 0x203a04cc0050132 0x2cdc1498145831e 0x269445288d11746 0x17142e584e1037e))) (q (q (w 0x20415b416d8986 0x2062c281990dd2 0x7c4040829f1031 0x138459b896105d6) (w 0x6fc1cd88a50526 0x2cdc61f880e8103 0x229414984e115ba 0x13fa0bfc1bf0736)) (q (w 0x1714040817f0822 0x2060b684c30b96 0x6643bd81ef0ef1 0x1cd43c285a702fe) (w 0x17142e580810f02 0x2952040c16d0986 0x204013416d8a3a 0x1f5a040c099000a))))))) (q (q (q (q (q (q (w 0x6442fe406380c6 0x4442c0857f092a 0x169c124821f13a6 0x211c39286cd00de) (w 0xd340f486a10d4a 0x7c40ff81f701c6 0xb5c4e288a9012a 0x153c3c988330ede)) (q (w 0x8a43e640958b1a 0x44c45887ff012a 0x9c040813b0592 0x12040c099000a) (w 0x25604c80811232 0x1f340e280b10729 0x20404a813b0042 0x2b52040c0050132))) (q (q (w 0x105c28d40958972 0x11dc04788a300d6 0x247c22d82570c52 0xc4c5e1866f09e2) (w 0x2a142d5890f05f2 0x2c620787d28133 0x2c400280990101 0x1420b80948133)) (q (w 0xe6c02483a2812b 0x19bc65c84d5072a 0x153c0df858d0626 0xce42d5837d0366) (w 0x1401380810132 0x17e02f80ac8103 0x2663bd80210f69 0x193426e81951651)))) (q (q (q (w 0x198433381fd0c9e 0x4ee2c685cd1122 0xcc20bfc24b0729 0x18dc089858d0092) (w 0xa40bc4181919a 0x9f40cd83c509b2 0x6fc4bb89070b9e 0x10242fe4029818e)) (q (w 0x158c10f83c50afe 0x7c40fe827b0492 0x160c378872d0052 0xac415a89ff0aaa) (w 0x1bc2d3834d069e 0x163405e83950736 0x2040df80c70a9e 0x1eec39e8005004e))) (q (q (w 0x2040c0811309fe 0x262014c005004e 0x60605180bd881e 0x2f4159899504bd) (w 0x1eec46c8113018e 0xa40c087790e7a 0x140138081037e 0x1b4450e81d88053)) (q (w 0x12d45778489128a 0x169c03780f905f6 0x3141fe40bd86fa 0x5e40248c6f030e) (w 0x7d40fe827902ea 0x153c0df839512ee 0x61c0b840c58b1a 0x1bbc24684d701ba))))) (q (q (q (q (w 0x1242b183c50776 0xad406284d509be 0xe540fe82790566 0x153c2c689770736) (w 0x13c408b40c5837e 0xac45e1866f0c4a 0x44c062839b0b86 0xfa40df837d017a)) (q (w 0x60c1f240bd8b4e 0x2442398bc90c42 0x1b440ec84f3049a 0x12d44a2885b087e) (w 0x169c07c82fb061e 0x20401480bd00de 0x5fa08bc027000a 0xfa40df813b07d2))) (q (q (w 0x20405e81170226 0x2f600280270052 0x31c62e89cd0071 0x173426141178226) (w 0x31c0bcc8470277 0x2040df81170226 0x2f400280270052 0x31606380c48053)) (q (w 0x8c26a86f11249 0xe542e1827b0cde 0x3143aa87850736 0x6fc1be8113018e) (w 0x2f400280270102 0x24643c240c58052 0x31c0894117908e 0x9c01480c5022e)))) (q (q (q (w 0xa605e80050102 0x7ec1f487490709 0x9c2c680810f72 0xdba05ec1130052) (w 0x12d4577894513f2 0x31603780f905f6 0xdf405e80050052 0x31e09d8814817b)) (q (w 0x2040028027017a 0x163416640bd8052 0xa0c2e78024822f 0x1494264831504e6) (w 0x6e43a4802702ea 0x137c1e28272804b 0x2a4377802509b2 0xf2c4f38073014e))) (q (q (w 0x4d414480e50442 0x32bc5da82050db2 0x6e440187490212 0x163455382df0a9e) (w 0x12643e98291004e 0x1dfc00281170f72 0x2043a483e9017a 0x31c2078029004e)) (q (w 0xa400280270102 0x271405840258226 0x20d2053c7b903f6 0x228c03540a981f2) (w 0x23c05d878d1416 0x904121862908ee 0x2eec17b83d70d8e 0x13c448f845b020a)))))) (q (q (q (q (q (w 0x1f2c05485c30cde 0xdf405380f9065e 0xa401280270102 0x4ec40a8113000a) (w 0x1401480270102 0x2a614e877e814f 0x1c3c36284f708b1 0x1d244bb856303ea)) (q (w 0x164c2a7880d0ed2 0x27e4337891f0b52 0x203425c831d01a6 0x1dfc24c802d082e) (w 0x1409d881506fa 0x201c05380a90f72 0xa40138081004a 0x424334881e8163))) (q (q (w 0x103c3d087d303b6 0x34c6258d2301f6 0x105c40684b907b6 0x126405885cf0b8e) (w 0x1d24016813b102a 0x1ee43bf80051006 0x9440380a70152 0x44c01480270102)) (q (w 0x119c6308624804b 0x169c3f0818303e2 0x1bc00d82d1083e 0x3d2014c027004a) (w 0xc82040c01b039e 0x29e41085c1002a 0xe63df80a30071 0x5410e80e10489)))) (q (q (q (w 0xe7c03488210016 0x2e1bd84c106f2 0x20200acbf1004d 0x263c0538481082e) (w 0x11dc05b808f039e 0x19bc533845b0c52 0xd8c00a85c31786 0x28c349801b05a2)) (q (w 0x9c00280250052 0x60c24089be802b 0xe7c03480f5017e 0x6c34984c106f2) (w 0x119c049408185a2 0x11dc04f8147090e 0x20446e898f0756 0x1407b807f07ae))) (q (q (w 0xd8c16886930052 0x6c0054081804a 0x87c085400b804a 0x1e341eb801d007e) (w 0x263c04f846700d6 0x1da4040800b11ba 0xd8c20b87c507b6 0x1cf400d82d10f6a)) (q (w 0x153c0028039002a 0x1a4c013858d0052 0x4ec3f3400b804a 0x1f3200ac01b0146) (w 0x2c00a801d8276 0x2e0128005004e 0x5600583350049 0x7c412284c500c5))))) (q (q (q (q (w 0x153c4448977043e 0x304201cc0270276 0x22244db819b0446 0x171c1ed854f00b2) (w 0x207420b88690072 0x1f9c3ff82df01f2 0xb440bc813b1066 0x2c0148005064e)) (q (w 0x9400d8027002a 0x1e1467c87d88017 0xa622d8a54802b 0xe614e840f00d9) (w 0xa63128bc30051 0x3742538bb50f89 0x19b41f0848d062e 0x54201fc5a70052))) (q (q (w 0x23140ad817500e6 0x295426a85a902e6 0x1eec39e8bc30cde 0x19b404a405985be) (w 0xfc3df807700b2 0xeec16881b90d26 0x7d40fe87b506c6 0x16342a7856312ee)) (q (w 0x1400580390ef2 0x1eda01fc025004e 0xe401f80638656 0xfe01380250016) (w 0xb402c81f501dd 0xd8c01485a70f7e 0x170c16881b90d26 0x1ed401f80630b9e)))) (q (q (q (w 0x9c01280390ef2 0xe620780050016 0x743fe829d0f25 0x2c00280270072) (w 0xe60128335003b 0xfe41fb8aff026d 0x18b4233818300a6 0x4d201fc5a70c4a)) (q (w 0x15f40ad83ed05fe 0xb7c2a782350afe 0xd643fc40598b1e 0x267c035406385be) (w 0x1ce350806280db 0x4da040c13b0f25 0x169c1278053113e 0x1194260806c811f))) (q (q (w 0x1a842fa80630142 0x1660dc817300b2 0xb444618a9b063d 0x40402b807280c7) (w 0x123406e8131026e 0x211c03b805909aa 0x7d40fe83bb011e 0x153c4bb856303e2)) (q (w 0x20cc3b781b9083e 0x1b62c682d10276 0xb448380ef00b1 0x171c2e781b91256) (w 0x76c3874059805a 0x3ec09887d70202 0xeec24680dd01e6 0x37c0b840738ede))))))))) (q (q (q (q (q (q (q (q (w 0x7d413f8237118a 0x135426c8073120e 0xfc423802d00b2 0x1b42e185cf0b8e) (w 0x20cc3b781b905f2 0x107c040813b05a2 0x4ec20787e70d5e 0x740058025000a)) (q (w 0x30a005c0270072 0x67c0ab89450c0e 0x2c089401d80de 0x2c18180248017) (w 0xca445587fe8073 0xe43e680250016 0x10e4515848e807f 0xabc143862908ee))) (q (q (w 0xeac376814b08ce 0xb2c12280690982 0x87c0b2811080b3 0x38c34f86c900b2) (w 0xa7c42388a901ba 0x1f9c16b88330ede 0x7dc0ff81f10036 0x107c08987cd0f26)) (q (w 0xe40138005007e 0x9435c80250016 0xe601c87cd0016 0xe401fc3330049) (w 0x276465c40398016 0x14012800b0652 0x1eda002c039004e 0xfc00240258652)))) (q (q (q (w 0x2ac12e40058016 0x12005c00500ba 0x2a01cc5cd12e6 0xe82005c0270b1a) (w 0xfe34f84f909b2 0x18cc16d80eb08aa 0xbac179841d033a 0x2c1c2807716e2)) (q (w 0x9c0fd88030e92 0x1f82005c00500ba 0xb4400e85bf0076 0x194423806f096a) (w 0x9c2c5858d0b26 0x9643f3401d800a 0x3ac01f83c08077 0x114612875e807f))) (q (q (w 0x173c01d8647007e 0xb5c16d82dd075e 0x67458f86330c72 0x233417988ab16da) (w 0x1401381fb003a 0x1e4286400b8016 0x1e4a00ec8030e92 0xee3b7883300f2)) (q (w 0x7ec005801d0116 0x2e002805d004e 0x2c01fca950009 0x1efc3878a128017) (w 0x87c2bd815d0c0a 0x115c18d82530b6e 0xa5c5ed8861157a 0x195c1ad82df0802))))) (q (q (q (q (w 0x16343dd873d04ca 0x1743dc87cd0272 0x1160058005004e 0x1ee4022801b0f69) (w 0x116005800500ba 0x67401185cf10b9 0x4e42c687bb12ee 0x1402e87b90f9a)) (q (w 0x40446b4023804e 0x32e432b896505be 0x1cf40fa81fd0656 0x6e4041854f0f76) (w 0x1f3409c80450ef2 0x9c005805d0f72 0x5ba02cc0050002 0xcac65c835b05be))) (q (q (w 0x67401185cf02d2 0x1eec39e805912ee 0x1de40dc80830a9e 0x1f3409c858d008a) (w 0x2c002805d0f72 0x37406d4059804e 0x192409b875d0756 0x1ccc02980670456)) (q (w 0x7c41278247174e 0x1a4c3df80230b4e 0x1743dc82d10f9a 0x33c0984023800a) (w 0x30431d86c30192 0x19e2a784550d4e 0x19c036c5f70469 0x195c0118077186e)))) (q (q (q (w 0x1eec39e832b1972 0x4e40dc80830a9e 0x1402e87b90f9a 0x1de402c87b5004e) (w 0x2992005c00b008a 0x11f406486bb02ba 0x1a9c060863b052e 0x1432b802708aa)) (q (w 0x8e61b807700da 0x1401389350015 0xdb4068808c8017 0x1f9c19f89db0686) (w 0x2cc00d82d10082 0x24d4005800500ba 0x9a022c027000a 0x114005802b053a))) (q (q (w 0x1160138005126a 0x1a5402082d10531 0x114020817a80b3 0x2e00280270016) (w 0x65c3e98c370ad5 0x1d24401854f02d2 0x116013800500ee 0x2af427c82971495)) (q (w 0x97443082df0802 0x3144038077008a 0x20542868499010a 0x17400580271006) (w 0x4641e94045800a 0x21a42548c8702a6 0x6c07c87e70002 0x11419a80050f26)))))) (q (q (q (q (q (w 0xf0c35240458016 0x11f4361827308aa 0x18ec129810104aa 0xb7c1ad89650802) (w 0x200c00284990cae 0x1b6013854f0e92 0x1b2039c6570a11 0x140dc80830002)) (q (w 0x2c000880d042e 0x1402e8815008a 0x170c06986bc80db 0x10ac2fa845f0c46) (w 0x203427e8acd0a52 0x6e41f485a70c8e 0x16342a786570e92 0x201a040c005004e))) (q (q (w 0x29dc04180810046 0x6e400280270a9e 0x2140e187491006 0x205403687d30932) (w 0x114005800500ba 0x78c03b806680db 0x316c0478247108e 0x87c12a81591222)) (q (w 0x2f6c200831b01fe 0x195c16f835b12ca 0xcd441983270ffe 0x9c0008a8d0106) (w 0x19e16881b9000a 0x21a44838b4311d1 0x3cc17b864703e2 0xb442d382e10fae)))) (q (q (q (w 0x1de0908005004e 0x29dc03b8023108d 0x20cc3f383270ffe 0x16340248083066a) (w 0x6e400280270a9e 0x1940a0402380ce 0x1403680670046 0x8e01f80450016)) (q (w 0x3e40ab80f9190d 0x2c01581d30966 0x8c002805d0166 0x73416784be808b) (w 0x16ec4b485430ea2 0xb9c0d184b10c42 0x2c0028471029a 0x19601186950082))) (q (q (w 0xc6c26581010e15 0x2704039896504a6 0x19e32b82df06b6 0x108c31080511211) (w 0x337c17b406d800a 0x13ac240810300fe 0x1b425f854902ee 0xdd41b98475052a)) (q (w 0x10400283ab0c92 0x484011869505a2 0x7445c4406d8016 0x91469181f10a76) (w 0x8bc49180710246 0x1b40e688a703aa 0x19c3f381210c8e 0x1dbc013854f005a))))) (q (q (q (q (w 0xb443ff81271066 0x1944238045064e 0x1402e80b30016 0x1cda016c0230082) (w 0xb4c4e08869094a 0x1ffc02282df06b6 0xb44178041064e 0x8c002805d0166)) (q (w 0x10401681410016 0x2e01380390046 0x8e3b081a91019 0x19da016c05f0f71) (w 0x17d42c6821f047e 0x13f412b804d049a 0x16ac02d806f0b4e 0x205440387d30ad6))) (q (q (w 0xe600280270016 0xe400d83030fcd 0xce43dc40398016 0xc0a026c815008b) (w 0xccc3e640658016 0x1b616b81de80cf 0x2c19986b90f99 0x11b43c340738082)) (q (w 0x1e4a03bc69509d6 0xa2a039c04100e6 0x1f5c10182470c36 0x1f41eb848f01e2) (w 0x27c15482a7024a 0x153415d81a508ea 0x2402185470756 0x1cc25981d30036)))) (q (q (q (w 0x17405982cb0d2a 0x26020800b000a 0x24019800b0d71 0x1edc2f0816c8067) (w 0x1425281a900ee 0x92021c1e30016 0x1402187c50ec2 0x6a401240438016)) (q (w 0x2cfa012c0050016 0x98c039c49f0cea 0x943e2810907b6 0x1ed400287bf0086) (w 0x287a012c00b0666 0x30d42fa829b0026 0x1f141ed8b9f04c6 0x198449d85c30c8e))) (q (q (w 0x192c01281c301da 0xccc3df87bb0e7a 0x1de400280270016 0x2400580330666) (w 0x534503813c8027 0x2432580130962 0x1a5400582c9000a 0x5740af86be8027)) (q (w 0x18ec0c4831b0cf6 0x13545518546804b 0xd0c259864b0cc6 0x1416481d30756) (w 0x2400986950016 0xce06587a08027 0x1432021c1a10f71 0x32c203bc005058a))))))) (q (q (q (q (q (q (w 0x1d1c1cd87f3015e 0x153c024839501da 0x1f600280270b1a 0x1fe01088030331) (w 0x2e1453c893b0265 0x10c3dc87bb0382 0x1432580d70f6e 0x10e013858d0a9e)) (q (w 0x484002800d0f41 0x2c10582f701e6 0x4dc02b87f0801b 0x29c44598355027e) (w 0x138c0068b85036e 0x37433187471276 0x1dc021820b05ee 0x1434024864b0016))) (q (q (w 0x9c2c680050a9e 0x17dc0db807c801b 0x1eec3df83db1202 0x142a780d70f72) (w 0x8a403f8043804e 0x16340248647001a 0x143400580270a9e 0x4c00481c3000a)) (q (w 0x1f4c01187ea801b 0x8c4a888b28047 0x240408480728047 0x201c40687d307b6) (w 0x1ce67c87d280af 0x1de002850d0f72 0x1dc04c83510b35 0xf8c002850d01ae)))) (q (q (q (w 0x8cc013407783c6 0x1f4477809880fb 0x14286854f0092 0x8a03ec0270b1a) (w 0x2c03e80238452 0x1f610b80050a1a 0x15c01080230085 0x1434013800b0a9e)) (q (w 0x8c03b4043800a 0x2c006807d0086 0x14009850d0012 0x140c0de8230801b) (w 0xffc2bf867703ba 0x17142e586270bea 0xeec48385630b86 0x153c2c6807507f6))) (q (q (w 0x8e002864b004e 0x8c31a80190f71 0xb244018749101a 0x169c25884710016) (w 0x4c006864705f2 0x4b445940438012 0x1eec0118021000a 0x10c01081ef0f8a)) (q (w 0xb2400482f90c8e 0x14009850d0016 0x342d384b108e2 0x153c024806c8047) (w 0x200c013858d000a 0xb7c01240438fa6 0x1ee40a1864b06b6 0x124400587d30086))))) (q (q (q (q (w 0x1401382170a9e 0x12f42188194804b 0x170c32f856306c2 0xffc2fa85f70c4e) (w 0x192c04c8acf06a2 0x14013858d0a9e 0x22cc114895080af 0x9402bc05700eb)) (q (w 0x143400582c9042e 0x169c23883e9000a 0x1de11487b8804b 0x1dc3a488030031) (w 0x20343e987610fd6 0x15a03bc00b000a 0x167202bc0050016 0x143406b809906a2))) (q (q (w 0x9403b805700ea 0xfa423885a70046 0x2c164850d001a 0x3600480050026) (w 0x17dc099833b12d9 0x192c1ed8c350afa 0x164c3a488030966 0x25a011c005004e)) (q (w 0x8bc01181e30732 0x201c08d826f051a 0x12441f1810f0966 0x9a011c027006a) (w 0x70c17c81270006 0x4c004802309fe 0x34005841105f2 0xb1c00b89468007)))) (q (q (q (w 0xc2d3806f053e 0x34259800b0592 0x9c03687b88007 0x298c3a48803000a) (w 0x1f4c00684b30012 0x1a2200bc0130006 0x1ed2011c4b306d2 0x27a41a887d50332)) (q (w 0x124507802309ea 0x14013854f0b1a 0x13fc3dd881a8047 0x1f540864025800a) (w 0x8c10b4057804e 0x1f141a8809c8047 0x208c4e3406d89fe 0x124036805704e2))) (q (q (w 0x192c013854f0b1a 0x149c1ff4049800a 0x9402b835117e6 0x8c1f1804903c6) (w 0x2400b8871000a 0x5e001800d0966 0x47c209826914a5 0xb243dc80430b32)) (q (w 0x169c00585ef000a 0x12cc03789470792 0x7c44cd82488047 0x962a7858d120e) (w 0x1edc28e826914a9 0xf2427f873d107a 0x942cc83b701e2 0xeec00180230bde)))))) (q (q (q (q (q (w 0x24009823d07b2 0x2c16485a7004e 0x12cc0378947079e 0x1142001c00d002e) (w 0x3c4001811f04d2 0xf3c0128599076e 0x251c1ec83bb0792 0x5c2d3806f047a)) (q (w 0xb24009800d0966 0xe0058005004e 0x2052004c0410f99 0xa006c00500ba) (w 0x19c40a4013807e 0xc0c009c00b0026 0x2c02240178016 0x1b8a009c0170026))) (q (q (w 0x14001800b0666 0x8e54a803a802f 0x7403280050006 0x4e0098003000a) (w 0x5e0058303002d 0x1400589f30099 0x4406875709aa 0x1400b87b90fa6)) (q (w 0x21a200bc0130006 0x1c10b800313b2 0x400580270652 0x26a003c0050006) (w 0x9c003858d152a 0x145b98003000a 0x2c0c940078006 0x1a012c00505ae)))) (q (q (q (w 0x1e00b800b0606 0xc4a00cc7490031 0x943f5403f8016 0x1f4c00c8815007e) (w 0x1e00b80070e92 0x5e003801b0025 0x1a00cc00b0821 0x66400640258386)) (q (w 0x243c01c400d804e 0x3432e856b186e 0x1d2400c87b9004a 0x2c00382f9002e) (w 0x1e0098003000a 0xc0028a9500b9 0x4e0058228801b 0x1eec16b83131695))) (q (q (w 0x1f540058c7d0026 0x4e0068007000a 0x20cc693832b0fd9 0xecc0018005104a) (w 0x200c19987bb076a 0xe00680070016 0x4c001801b0f01 0xe00680071006)) (q (w 0x165400140058ab2 0x84c12888fc800f 0x13d44538547094a 0x170c60784ab0172) (w 0x138c26d897316aa 0x2a5434a866309aa 0x1c02583b90c96 0xa005c1130006))))) (q (q (q (q (w 0x4e056800d80aa 0x2c00984830005 0x121439b400b8226 0x2d417b83a5045a) (w 0x261c109857107ce 0x1f3409380030096 0x12cc02c40138016 0x21c40e86ac802f)) (q (w 0x3e402589870426 0x1f343c980198006 0x2e0e180130016 0xa009c8ad0005) (w 0xf3400140258b4a 0xe61098002804f 0xa01fc5df0005 0x141400140438b46))) (q (q (w 0x1262ba8002808b 0xa025c5730005 0x15b4001404d8ade 0x15e1ea800280ab) (w 0xa02cc3d10005 0x81c001405d842a 0x19e2b8800280cb 0xa036c5d50005)) (q (w 0x261c001406f8bb2 0x1de0028a9c80eb 0xa03ec0050d51 0x144ac407f9542) (w 0x20e5fe80028103 0xa043cb2d0005 0x2cbc001408b977e 0x23e6468002811b)))) (q (q (q (w 0xa049cb7d0005 0x152c00140958be2 0x26e4578002812f 0xa04ec23b0005) (w 0x1442240a19646 0x29e45b80028147 0xa054c4ab0005 0x183400140ab870e)) (q (w 0x2ce58d80028163 0xa05ac97d0005 0x289400140b98b12 0x2fe00282be817b) (w 0xa060c2a10005 0x80400140c390de 0x31e0958002818b 0xa01bc0370005))) (q (q (w 0x4a400140c985aa 0x3462f48002819f 0xa069c5db0005 0xc400140db841e) (w 0x37e1ee80028063 0xa070c1850005 0x4400140e58d32 0x3b610480028023)) (q (w 0xa077c47f0005 0xee400140f5861a 0x1600281ac8203 0xa085c2270005) (w 0x3cc019400384b6 0xe742d7804a8067 0x3ec019404b810e 0x25cc2e180a88067)))))))) (q (q (q (q (q (w 0x27145ee877a8153 0x3ce00580a903e2 0x3cc030c0610fcd 0x1b5405440f38016) (w 0x5540da833e81f7 0x74c168808b13b6 0x1c54a84b30152 0x43600582e901f6)) (q (w 0xedc04f8829067d 0x93c37a822d00d2 0x78c03a8067048e 0x3ca003c2d1000e) (w 0xba40034067821a 0x1f9c00586d50016 0x2392003c0f300ce 0x7ac11c87bd0586))) (q (q (w 0x2d4237834100ae 0x78c08080f514ce 0x22a033c2b90966 0x3ec054806701e2) (w 0x19e079800b152a 0x1f9c3b789c71029 0x1e005800700ce 0x44a005cb370db9)) (q (w 0x208a033c65d000e 0x27143dd4069842e 0x1f5405481f10072 0x1f4a033c11300ce) (w 0x2ac0794075818e 0xe410b87c48117 0x2a60f88001138a 0x7c40548bdd0f69)))) (q (q (q (w 0x4e428640a98072 0x104079808b0152 0xa045c11301e6 0x1a2054c0ef06fa) (w 0x10404587d50002 0x2a404580671066 0x70c033808b1066 0x1eec16b8b4a8003)) (q (w 0x1c3ea80010032 0xa003c1130386 0x36400080b900b6 0x400c8007042e) (w 0x1c05480070082 0x2f40b540018386 0x1a5416880df13b6 0x1e54a84168007))) (q (q (w 0x24c3e6803b082d 0x236c1064007800e 0x1f143da845f0212 0x9c0dc88251726) (w 0x170c02440198002 0xb5c175866703e2 0x138400c877b0ef2 0x94003828f004e)) (q (w 0x1f9c03c840e800f 0x1f34419876f19f2 0x2e404980070f26 0x2b24315400781ea) (w 0x153427a81cd0c0e 0xbb200cc6950a86 0x14201dcb71065a 0xfc02a40678556))))) (q (q (q (w 0x1e0138007004a 0x18aa02ac0230dc5 0x285c22682ab0752 0x47412380b1013e) (w 0x3740f889671026 0xb5c45484a9138a 0x1c54a87e70396 0x1b8c021800105a2)) (q (w 0x10ec226405580aa 0xfc08582d10c5a 0x400380430d26 0x1f1202ac05500d3) (w 0x1c3df8c370c8e 0x15400d80230002 0x1e6101804c8047 0x2ec38a830b0fdd))) (w 0xb441b1862d08ee 0x10c349803f0216 0x8e0118055000e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,102),(1,76170886794265533635887149),(2,37782510860106522406854662),(3,201),(4,98964368785460),(5,37782510828574176847273990),(6,44),(7,1067474621144481888),(8,140753327751361),(9,140753327390865),(10,900819991233364021),(11,869293694397448237),(12,574470677118425546834217746528),(13,12953510041),(14,7084234341273326583861),(16,4362510361),(17,106114952716385),(18,1908937),(19,1646789),(20,5192923327529889596296209667964980),(21,83571205996568),(22,9298023803244383731757),(24,900826041098362976),(25,105565264298133),(26,12282175574),(27,12282257561),(28,1482917),(29,309512213456488763800548442118),(30,14765719685),(31,2072813),(32,2072672),(33,233),(34,1941548),(35,12214247431),(36,129757942939812),(37,8634058116778960289836),(38,15839592612),(39,13423403111),(40,1076488965479981159),(43,1613957),(44,1679557),(45,17249050677),(46,1351813),(47,76169410996177992403025965),(48,1135007171857055797),(49,42540001879379708220762187859281854561),(50,1351843),(51,1076488965010219111),(52,139101174415457),(53,1153052361390276734),(54,1941739),(55,1114156),(56,900803498022609028),(57,864791188308664345),(58,139101107306560),(59,139104127189044),(60,129757942669356),(61,495214101489642413703616110617),(62,4021867639112307589164),(63,17181941980),(64,139104127287360),(65,12953493670),(66,141304224284736),(67,15705260229),(68,869294795788353590),(70,139104194527408),(71,120960775823493),(73,1646773),(74,1646636),(75,1605676),(76,819754098429009974),(77,140753327530129),(78,17181573164),(80,12148146312),(81,309521885896230002490536902700),(82,55012766304930989133578292),(83,1482900),(86,9298023804345707298861),(89,16980025507),(92,1646745),(95,15637839924),(96,1925301),(97,15571042468),(98,14698487904),(100,16980344885),(101,99516675170369),(102,38388006895668355785924614),(103,129205771083820),(104,127557107482668),(105,16980467913),(107,963875885453852697),(109,1351724),(111,1153049061714428000),(112,15570862124),(114,1925284),(116,8818588599115484266632),(118,127556839186595),(122,1646688),(129,8707908144020149690464),(130,77380034168492422027870305),(131,17614360265098335764491118244803059728),(138,32947139699610772952334352),(141,864791744037953600),(151,17282053276050488806794379043757146116),(162,2150170653798176417372717399244816),(164,9297996782744185086015),(167,2535541388027346317029143402823684),(176,118210922348598),(177,941360630995689542),(179,70125077059526878655873173),(190,138546921832534),(216,109959485063240),(228,129204361658531),(233,106113677860960),(242,3837251568588969656337),(261,12148056108),(268,37781367125939106739388422),(269,76169004924598047996370988),(276,12550840364),(304,38388006756049619169517574),(305,33234614845373203191244281526606004249),(310,64684910866706863630016537),(311,7969817694242115584096),(315,633897541549340921010334974048),(342,3671485066457990861005299957104665),(348,120406792110176),(353,1071984269495500896),(356,1450028),(357,12953460780),(368,1044935731012042915),(369,2535605766651786799972926737137668),(376,122610244370528),(382,19949674348098083476578310),(392,1153025966668111967),(396,5192876284598032027648235804614752),(399,633897239760571841378322800737),(401,17248010336),(412,16980025388),(425,633863385114819247494014689302),(435,311980235037580650697946431494),(443,106115691372670),(446,17249050750),(447,120960708673632),(462,1053962173263904920),(467,15905824865),(480,262470491963644313353643532294),(515,309504959495724688157089972230),(519,1499262),(523,1761406),(525,69825498456119),(527,17248559230),(533,53332622811168),(554,1783483732595408962),(557,16040943742),(563,16040452222),(570,14026940512),(571,941364485729419361),(572,4538362960727824130103),(587,141300197212256),(594,14564384864),(601,14563876960),(608,106115691053182),(609,8389492833),(611,1157563655585259617),(626,14832853088),(630,16980353120),(639,810732049928732724),(645,77379960363427504127877152),(646,105563317854232),(650,4848075321335953630440586065682535),(726,490951190168395849),(842,17248559200),(847,14499438098204019703812),(861,262470491963644309505084358662),(874,11073413173),(876,47830903496723),(886,106114550341785),(891,262472306053458114634186244126),(931,1024091),(941,139098489774176),(942,810737003167514676),(976,864780198695960640),(1026,91817744228407),(1042,68725986730009),(1054,562985691509088262),(1056,2576138394884965890809283632824326),(1068,163421989087109479419942584324),(1098,8389492795),(1106,6510092350),(1108,3691421716),(1113,4362584089),(1124,35737819275309),(1128,68725987065888),(1132,4362469401),(1136,563003283963379743),(1138,120960775823507),(1143,69823350890521),(1150,1071986469257093216),(1152,495452590436966473),(1164,68725986828313),(1167,1139539363417817152),(1168,104465886896278),(1176,8389361723),(1209,8523849836),(1234,6510092336),(1248,391847256133091353),(1250,3691421732),(1259,8389607521),(1260,8389402683),(1263,109961968525449),(1271,68725651185684),(1273,8523849820),(1275,68725651185700),(1283,131406605836410),(1295,2576128491667288936085706539925510),(1307,9297888680411887976572),(1310,38387453524891685003911241),(1350,2147688455),(1351,100063745957947),(1354,8523849825),(1402,4058752127208035762198),(1413,69825498456095),(1418,14765162565),(1435,8389402715),(1439,391851654649405465),(1440,3800421132487614578713),(1445,138546988474418),(1450,8389484589),(1454,119988322805685195720671236),(1464,434195),(1474,572024229798092847),(1505,140754468831451),(1531,1053962173263577112),(1538,941309501624598596),(1540,1139539363417489432),(1541,79792941346134117385961476),(1563,6752080344761731047497),(1574,864791194013007925),(1575,815235099330445336),(1579,38387232159450402956763158),(1611,51133398310982),(1623,391847256401567769),(1646,1135007169977425940),(1660,3691421721),(1685,3556974611)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2470950 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x27400980d108ed 0x114003804301b6 0x2702009c023083e 0x275c3e2863308f2) (w 0x1efc3bc87b5082e 0x15600080070f9a 0x27bc3c080eb029d 0x20942708b3716e2)) (q (w 0x8c02a804700c2 0x4e011840f0026 0xeac18f845b0a29 0x107c003804305a2) (w 0x119c37640558002 0x10c1688055063e 0x8c000841f000e 0x4e009801b0026))) (q (q (w 0x4a02ac0870091 0x4e011840f00d2 0x128a011c0e50a29 0x170c06a88fd140e) (w 0xdfc4b9803d01fa 0xc33184d5094a 0x1043e6864b001a 0x4003804f0086)) (q (w 0x582001c0130f8a 0x1c3c280e71152 0xfd4029806e807b 0x25c04e83bb08be) (w 0xf4027c5910d2a 0x20fa01ec0010026 0x4c003803d009e 0xeaa01ec0010006)))) (q (q (q (w 0x36c00d86250046 0xf4011c1d30086 0x4c34a80450596 0x63c37b403d8002) (w 0x17d433b8679097a 0x2d5421a85c30c4a 0x13e325866312e6 0x418c806d0205)) (q (w 0x20643aa826080a7 0x301400c40698f0a 0x198c1d883af09aa 0x1c0348591009e) (w 0x66000864b0d2a 0x1a5400380530061 0x4c25280188063 0xc4009804100c2))) (q (q (w 0xc009804305a2 0xb440274003807a 0xc41188690086 0xf400986950082) (w 0xe009803d002e 0x39403880e900a1 0x11d400cc00100ae 0x25c04e80db0c4a)) (q (w 0x4c34a80070086 0xbb201ec2cb008a 0x1f6407389010c6e 0x98a027c0010ef6) (w 0xf6c59f80a50cea 0x1c3df87790f6a 0x7cc1e040538002 0xb5c4e288a91696))))) (q (q (q (q (w 0x13c4b985d116aa 0x18942fa86770a06 0x14c02389730b86 0x10434a80070c96) (w 0xb5c62b89c0809f 0x1f9c084859107b6 0x13c3e6802b0362 0x1c02182d10062)) (q (w 0xc600080130082 0xa027c0e70075 0x8a001c03d0062 0x416580450d2a) (w 0x4c0018017802e 0x2bd41a183108007 0xf6c0848b3f014a 0x103c3da84170f8a))) (q (q (w 0x1c3df87790b22 0x40098003092e 0x18ac00782768047 0x3e26084750022) (w 0x3a008c0070029 0x3e1688497000e 0x2fdc60584e51629 0xf6c34f80e50d62)) (q (w 0x1e043c580dd01c6 0x22a40f881f903e6 0x42c889c519f2 0xb6c0fc812e802b) (w 0xf6c17682f30c6e 0x1f543ef8d2b01ce 0x164402380150ef6 0x8c00884170002)))) (q (q (q (w 0x125c02180df001a 0x103c16880130006 0xe00980170006 0x29a008c04110d1) (w 0x56001801381f2 0x26c31280190091 0x192c00386610b86 0x10c16880030072)) (q (w 0x200bca950d2a 0x5400b401980ce 0x20c40287fe802f 0x8e0018335064e) (w 0xc0038335108d 0x8e00b80228063 0x5c01180890005 0x1c19387f0802f))) (q (q (w 0x275a011c9d90006 0xe402180630c5e 0x5c20f8003000e 0x401185910002) (w 0x3e1cf800e8047 0x3c1d589df05ed 0xe402182d10142 0x3e20f8003000e)) (q (w 0x794111818f06cd 0x4245a08b3f093e 0x32bc0848352807b 0x11e000859107b6) (w 0x8e00b8023001d 0x20c10f8b4102f9 0xc01883350f26 0x2240008023002e)))))) (q (q (q (q (q (w 0x5600a80030046 0x30dc43440178c8e 0x5419a8031002e 0x5e54a80010006) (w 0xbc31580b700e1 0x10c05080a70032 0xe4072808305a2 0xeaa00cc003000e)) (q (w 0xb4405080a713be 0xddc20f8003000e 0x1a54001c015002e 0xc00740078032) (w 0xe00a801b000e 0xc3df8021100d 0x2b40108072800f 0xc286865d001a))) (q (q (w 0x1f340108814801f 0xc03a40158006 0x5c20d8098802f 0xc286800f002a) (w 0x143400780150082 0x244028400f8006 0x164072862508ee 0x25c06d82c9012a)) (q (w 0x40218045013a 0x1d2400587b88033 0x332005c0031006 0x2c01087bb0e7a) (w 0x197428684c70032 0x325c027401b8006 0x174432380d707b6 0x1d243dc897313e6)))) (q (q (q (w 0x3d4003800d1006 0x41a011c0030002 0x35c46c82b5143e 0x2d5433085d10c8e) (w 0x845c287bb0e7a 0x192c007800d0046 0x143400d80f5000e 0x1ee2003c0030002)) (q (w 0x1c00a8041003a 0x23200dc0030a1a 0xac415a88410bea 0x10ac22f8b0b0736) (w 0x191c06b84fd0a52 0x1eec0e2800f001a 0x10400d80210e7a 0xc2868007002a))) (q (q (w 0x247c042807e800f 0x1c40a80030182 0x62007c003152a 0x660018339098e) (w 0xab41a189210fcd 0x269407f82b3114a 0xcc07688470262 0x71441980a701ba)) (q (w 0xcc053401b8006 0x10c00c801b0166 0x143454a800f0006 0x132007c003000e) (w 0xe44b980198b86 0x29c0b380328037 0x1c021801a803b 0x3c02088150037))))) (q (q (q (q (w 0x23bc3f340238006 0x6c00e80030a1a 0x10400380390086 0xc011800f01ea) (w 0x3e2078016800f 0x138401c80190ccd 0x2052005c0430016 0x1dfc001800b001e)) (q (w 0x2e0018007001a 0x16443a480470079 0x66001800107b6 0x1f4c00dc007081d) (w 0x201c20b880d0032 0x1c005832301ea 0x12a005c0030efe 0x82c01380c5019e))) (q (q (w 0x543c940198006 0x25c0b1809c802b 0x9c0128048803b 0x1e2c1ed801c8047) (w 0xc8c3c284170b22 0x45200ec00701ea 0x14ac261864d056a 0x144eb8b370736)) (q (w 0x24643c087350ef2 0x2c00681bf09c2 0x961be807e800b 0xdf401284f10051) (w 0xac403b8043004f 0x2c003802111b2 0x116c06981048053 0xfc06484f11812)))) (q (q (q (w 0x1de4003804306fa 0x1600280150052 0x2c01580210011 0x103c0564005800a) (w 0x3432e80070042 0x2600180050016 0x27bc33380eb05c5 0x2d7200acb710cc6)) (q (w 0x138c01d845501d6 0x2dc43a38b55002a 0x243c087350ef2 0xe52002c00d000a) (w 0x24640df80070436 0x2600580050672 0x12010c0930009 0xb843f34029814e))) (q (q (w 0xacc01480cb055a 0x20cc42389a50562 0x24640218021037e 0x260058009000a) (w 0xdf401f8bc300a9 0xe402180c10012 0x313a004c005000e 0x1419c879313b2)) (q (w 0xe9c01140218012 0x1aea011c0050072 0xacc15a846111c2 0xe6c29588a50c9a) (w 0x8c3c289d7166e 0x1cd43c081bf09c2 0x8600580210012 0x1c0608c090049))))))) (q (q (q (q (q (w 0x240108793000a 0x1f9c0a48cae8013 0x9b43f840218ffe 0xf6c23c80a28047) (w 0x1d1c3f687f70fa2 0x1f2012c0010b22 0x225427187df0b5a 0x19444988a8f107a)) (q (w 0x103c1148023004a 0x1d1c0db8a8d082e 0x1c00280191166 0x66000800b0012) (w 0x2c20782290041 0x64003841710d2 0x1f6200cc0050672 0x1c40c8219081e))) (q (q (w 0x24043ef40218016 0x170c330807b0c5e 0xbc4035804d0bea 0x10c06080df073a) (w 0xac40028039081e 0x8445983430736 0x2a340038323082e 0x2c0db801901ea)) (q (w 0x6600180010012 0xd3c36c801f10b1 0x4c40f282210446 0x4245a08b3f026a) (w 0xf6c3b788330fce 0x6c400880410b22 0x105c2078001036e 0x2400280070126)))) (q (q (q (w 0x74002c00b0032 0x198a008c0010012 0x101c35d847909c6 0x86446481ab0376) (w 0x66000874716aa 0x1e2c00c801b0ef5 0x4407a8785082e 0xac39a8781000e)) (q (w 0x1600580050012 0x1ee400684e10029 0x1e00188030e92 0x130c468842d0289) (w 0x14ac32680af0526 0x2cdc4eb88a50736 0x2600384e1037e 0x2e001805f0009))) (q (q (w 0x18cc175827b0985 0x2400589d7134a 0x201a003c65d000e 0x2600180050172) (w 0x46001802d0009 0x1e0028013000d 0x28f200ac4ff0009 0x13c408280350bea)) (q (w 0x16440078081002e 0x32402d80b90086 0x1c3dc8009102a 0x2600180050002) (w 0x1f9c01a8c37081d 0x2e442389a505fa 0x1c3e6876f1066 0x14000800d0012))))) (q (q (q (q (w 0x22941a880268003 0x5402189a50562 0x1e000803f0012 0x6fc021850b0735) (w 0x1c064805b09aa 0x4c0048001007e 0x3940434001800a 0x30a003c0e101b6)) (q (w 0x2600280010572 0x1b543e989f3081d 0x1743d088e509aa 0x4259881500ca) (w 0x22006c003000a 0x1ee400680098086 0x46c626400d8006 0x1400187b9001a))) (q (q (w 0x7241378074801b 0x19424382b9010e 0x13b43ad808f0f42 0x1400180010966) (w 0x3c08d8074801f 0xe0028003001a 0x9bc16086030585 0x21c4e289f70fce)) (q (w 0x44244848b09aa 0x10c004800703e2 0x1400082b90966 0x1e2003c0010082) (w 0x2c05f875d008a 0x170c0f8804c8013 0xbb4319866105e6 0x2e021800701ba)))) (q (w 0x2c51b803719b9 0x1400380f101ba 0xc07880f70012 0x40208005000e) (w 0x50026 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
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
  intro h14 h28 h44 h56 h58 h59 h60 h64 h84 h92 h94 h106 h120 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470950 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4064,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z887 u20 20),Z1868,(R u120 Z2834 120)⟩,⟨(R u7 Z303 7),(R (R Z1098 u30 30) u150 150),(R u106 Z2156 106),(R u123 Z3256 123)⟩,⟨Z496,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2392,Z3670⟩,⟨(R u7 Z713 7),Z1594,(R (R Z2618 u59 59) u179 179),Z3946⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,Z932,(R u101 Z1899 101),(R u120 Z2903 120)⟩,⟨Z334,(R u71 Z1163 71),(R u123 Z2202 123),Z3321⟩,⟨Z540,(R u94 Z1475 94),Z2435,Z3818⟩,⟨(R u71 Z748 71),(R u94 Z1636 94),(R u120 Z2685 120),Z4004⟩⟩,⟨⟨⟨Z88,Z4107,Z88,Z88⟩,(R u84 Z1009 84),(R u101 Z1937 101),(R u123 (R u121 Z3038 121) 123)⟩,⟨Z387,(R u120 (R u84 Z1215 84) 120),(R u37 Z2284 37),Z3386⟩,⟨Z579,(R u94 (R Z1552 u78 78) 94),Z2479,Z3905⟩,⟨Z775,Z1728,(R (R Z2748 u113 113) u125 125),Z4023⟩⟩,⟨⟨⟨Z180,Z4131,Z180,Z180⟩,Z1062,Z2022,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z443,(R u57 Z1250 57),(R u14 Z2345 14),Z3524⟩,⟨(R Z625 u5 5),Z1571,Z2551,Z3924⟩,⟨(R u1 Z821 1),Z1791,(R u120 Z2791 120),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4068,(R u65 Z19 65),(R u65 Z19 65)⟩,Z899,(R u37 Z1876 37),(R u120 Z2841 120)⟩,⟨(R u7 Z316 7),(R u94 Z1119 94),(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3293⟩,⟨Z503,Z1384,Z2404,Z3696⟩,⟨(R u7 Z720 7),Z1603,(R Z2643 u113 113),Z3950⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4090,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z944 84),(R u37 Z1906 37),(R u120 Z2909 120)⟩,⟨(R u7 Z341 7),(R u71 Z1172 71),(R u106 Z2253 106),Z3325⟩,⟨Z547,(R u94 Z1528 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u14 Z759 14),(R u94 Z1648 94),Z2700,Z4009⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4113,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1019 84),(R u101 Z1941 101),(R (R u123 Z3050 123) u124 124)⟩,⟨(R u1 Z396 1),(R u120 (R u84 Z1221 84) 120),(R u37 Z2291 37),Z3424⟩,⟨Z587,Z1556,Z2485,Z3909⟩,⟨Z790,(R u106 Z1749 106),Z2762,Z4028⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4145,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1073 u69 69),(R Z2035 u56 56),(R u94 Z3199 94)⟩,⟨Z454,Z1288,(R u106 Z2361 106),Z3551⟩,⟨(R (R Z647 u69 69) u78 78),Z1579,(R (R Z2566 u58 58) u178 178),Z3928⟩,⟨(R Z833 u145 145),Z1818,(R u120 Z2795 120),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4073,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z904 84),(R u37 (R Z1888 u5 5) 37),(R u120 Z2887 120)⟩,⟨(R u71 Z321 71),(R u7 Z1135 7),Z2170,(R u120 Z3304 120)⟩,⟨Z515,(R (R Z1388 u89 89) u92 92),Z2411,Z3706⟩,⟨(R Z728 u143 143),(R (R (R Z1627 u28 28) u30 30) u160 160),(R u60 Z2655 60),Z3955⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4094,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z950 84),(R u37 Z1910 37),(R u57 Z2924 57)⟩,⟨(R u71 Z362 71),Z1182,(R u106 Z2260 106),Z3352⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u94 Z1535 94),Z2465,Z3866⟩,⟨Z765,(R u37 (R u1 Z1672 1) 37),(R u37 Z2710 37),Z4015⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4119,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,(R u37 (R u7 Z1971 7) 37),(R u57 Z3112 57)⟩,⟨(R u1 Z405 1),(R u120 (R u84 Z1226 84) 120),(R u101 Z2317 101),Z3443⟩,⟨(R Z595 u92 92),Z1560,(R u57 Z2493 57),Z3913⟩,⟨Z802,(R u106 Z1755 106),Z2773,Z4034⟩⟩,⟨⟨⟨Z189,Z4151,Z189,Z189⟩,Z1079,(R u120 Z2054 120),Z3211⟩,⟨(R u106 Z470 106),(R (R (R Z1313 u30 30) u58 58) u154 154),(R u106 Z2372 106),Z3635⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1583,(R (R Z2591 u113 113) u122 122),Z3936⟩,⟨Z864,(R (R Z1842 u44 44) u164 164),Z2799,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4079,(R u65 Z33 65),(R u65 Z33 65)⟩,Z909,(R u101 Z1892 101),(R u120 Z2896 120)⟩,⟨(R u71 Z330 71),(R u7 Z1146 7),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3313 u124 124)⟩,⟨Z523,(R (R Z1469 u30 30) u157 157),Z2418,Z3756⟩,⟨(R u71 Z740 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u84 Z2677 84),Z4000⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4102,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z997 84),(R u101 Z1932 101),(R u57 Z2928 57)⟩,⟨(R u71 Z368 71),(R (R Z1207 u20 20) u56 56),(R Z2274 u124 124),Z3373⟩,⟨Z573,(R u94 Z1544 94),Z2472,Z3901⟩,⟨(R u14 Z771 14),(R u101 (R u65 Z1698 65) 101),(R Z2722 u181 181),Z4019⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4123,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1050,(R u101 (R u71 Z1997 71) 101),(R u57 Z3123 57)⟩,⟨(R u65 Z424 65),(R u57 Z1242 57),(R u14 Z2333 14),Z3500⟩,⟨Z599,Z1565,Z2541,Z3918⟩,⟨(R Z808 u78 78),Z1765,(R u120 Z2783 120),Z4038⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4157,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1088,(R u57 Z2076 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u106 Z482 106),Z1341,Z2385,Z3661⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z1588,Z2607,Z3942⟩,⟨Z881,Z1862,Z2824,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4065,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u84 Z891 84),Z1869,(R u120 Z2836 120)⟩,⟨(R u7 Z304 7),(R (R Z1100 u30 30) u150 150),(R u106 Z2158 106),Z3257⟩,⟨Z497,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2394,Z3689⟩,⟨(R u7 Z714 7),Z1595,(R (R Z2619 u59 59) u179 179),Z3947⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4087,(R u1 Z39 1),(R u1 Z39 1)⟩,Z935,(R u101 Z1901 101),(R u120 Z2906 120)⟩,⟨(R u7 Z337 7),(R u71 Z1165 71),(R Z2218 u105 105),Z3322⟩,⟨Z541,(R u94 Z1476 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3820⟩,⟨(R u71 Z749 71),Z1641,(R u120 (R u84 Z2686 84) 120),Z4005⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4108,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1012 84),(R u101 Z1938 101),(R u123 (R u121 Z3039 121) 123)⟩,⟨(R u1 Z389 1),(R u120 Z1217 120),(R u37 Z2285 37),Z3388⟩,⟨Z581,Z1553,Z2482,Z3906⟩,⟨Z776,Z1731,Z2753,Z4024⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4140,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1067,Z2026,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z446 14),(R u57 Z1251 57),(R u14 Z2349 14),Z3545⟩,⟨Z637,Z1572,(R (R Z2562 u58 58) u178 178),Z3925⟩,⟨(R u1 Z823 1),Z1813,(R u120 Z2792 120),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4069,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z901 84),(R u37 Z1879 37),Z2847⟩,⟨(R u7 (R Z317 u5 5) 7),Z1125,(R (R u106 (R Z2167 u105 105) 106) u122 122),(R u120 Z3298 120)⟩,⟨Z509,(R u123 Z1385 123),Z2406,Z3699⟩,⟨(R u7 Z722 7),Z1605,Z2647,Z3952⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4091,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z945 84),(R u37 Z1907 37),(R u120 Z2910 120)⟩,⟨(R u7 Z342 7),(R u71 Z1174 71),Z2254,Z3327⟩,⟨Z548,(R u94 Z1530 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3824⟩,⟨(R u14 Z761 14),(R Z1657 u92 92),(R u37 Z2703 37),Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4116,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R u84 Z1020 84) u92 92),Z1957,(R u57 Z3106 57)⟩,⟨(R u1 Z398 1),(R u120 Z1223 120),(R u37 Z2294 37),Z3425⟩,⟨Z590,Z1557,Z2486,Z3910⟩,⟨Z791,Z1750,Z2770,Z4029⟩⟩,⟨⟨⟨Z185,Z4146,Z185,Z185⟩,(R Z1075 u69 69),(R Z2036 u56 56),(R u94 Z3200 94)⟩,⟨(R u14 Z457 14),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u106 Z2366 106),Z3610⟩,⟨(R (R Z649 u69 69) u78 78),Z1580,Z2583,Z3929⟩,⟨(R u65 Z840 65),Z1819,Z2796,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4074,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z905 84),(R u101 Z1889 101),(R u120 Z2888 120)⟩,⟨(R u71 Z322 71),(R u7 Z1137 7),Z2183,(R u120 Z3305 120)⟩,⟨Z519,Z1447,Z2412,Z3752⟩,⟨(R u71 Z733 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u60 Z2661 60),Z3958⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4099,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z952 84),(R u37 Z1911 37),(R u57 Z2925 57)⟩,⟨(R u71 Z365 71),Z1184,(R u106 Z2262 106),Z3353⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u94 Z1537 94),Z2466,Z3868⟩,⟨Z768,(R u37 (R u1 Z1677 1) 37),(R u37 Z2712 37),Z4016⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,Z1028,(R u37 (R u7 Z1973 7) 37),(R u57 Z3116 57)⟩,⟨(R Z410 u137 137),(R u120 (R u84 Z1227 84) 120),(R (R Z2325 u105 105) u125 125),Z3445⟩,⟨(R Z596 u92 92),Z1562,(R u57 Z2497 57),Z3914⟩,⟨Z803,(R u106 Z1756 106),(R Z2776 u56 56),Z4035⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4152,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1080,(R u120 Z2056 120),Z3226⟩,⟨(R u106 Z476 106),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2379 u78 78),Z3644⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1584,(R (R Z2592 u113 113) u122 122),Z3937⟩,⟨Z869,(R (R Z1843 u44 44) u164 164),Z2804,Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4080,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z910,(R u101 Z1895 101),(R u120 Z2897 120)⟩,⟨(R u71 Z331 71),(R u7 Z1148 7),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3317⟩,⟨Z525,(R (R Z1470 u30 30) u157 157),Z2430,Z3757⟩,⟨(R u71 Z742 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 Z2679 120),Z4001⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4103,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z999 84),(R u101 Z1933 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u71 Z369 71),(R u84 Z1209 84),Z2276,Z3382⟩,⟨Z574,(R u94 (R Z1547 u78 78) 94),Z2474,Z3902⟩,⟨(R u14 Z772 14),Z1712,(R u101 Z2729 101),Z4020⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4128,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1054,(R u101 (R u71 Z1999 71) 101),(R u57 Z3124 57)⟩,⟨(R (R Z436 u89 89) u105 105),(R u57 Z1244 57),(R u14 Z2339 14),Z3501⟩,⟨(R u14 Z602 14),Z1566,Z2542,Z3919⟩,⟨Z811,Z1773,Z2784,Z4039⟩⟩,⟨⟨⟨Z285,Z4160,Z285,Z285⟩,Z1089,(R u57 Z2080 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u106 Z486 106),Z1353,Z2386,Z3663⟩,⟨Z705,Z1589,Z2613,Z3943⟩,⟨Z882,Z1865,(R Z2829 u56 56),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4066,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z892 84),Z1870,(R u120 Z2837 120)⟩,⟨(R u7 Z306 7),(R u94 Z1104 94),(R u106 Z2161 106),(R Z3261 u125 125)⟩,⟨Z499,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2395,Z3690⟩,⟨(R u7 Z716 7),Z1597,(R (R Z2620 u59 59) u179 179),Z3948⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4088,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z938 u20 20),(R u101 (R Z1904 u69 69) 101),(R u120 Z2907 120)⟩,⟨(R u7 Z339 7),(R u71 Z1167 71),(R u106 Z2250 106),Z3323⟩,⟨Z545,(R (R Z1499 u89 89) u125 125),(R (R Z2457 u44 44) u176 176),Z3821⟩,⟨(R u71 Z751 71),(R u94 Z1646 94),(R u84 Z2689 84),Z4006⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4109,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1939 101),(R u123 (R u121 Z3040 121) 123)⟩,⟨(R u1 Z392 1),(R u84 Z1219 84),(R u37 Z2287 37),Z3390⟩,⟨Z583,Z1554,Z2483,Z3907⟩,⟨Z777,(R Z1734 u42 42),Z2758,Z4026⟩⟩,⟨⟨⟨Z182,Z4141,Z182,Z182⟩,(R Z1070 u69 69),Z2029,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u14 Z451 14),(R u57 Z1253 57),(R u106 Z2356 106),Z3547⟩,⟨Z638,Z1574,(R (R Z2563 u58 58) u178 178),Z3926⟩,⟨(R u1 Z825 1),Z1814,(R u120 Z2793 120),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4071,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z902 84),(R u37 Z1880 37),Z2858⟩,⟨(R u71 Z319 71),Z1129,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u120 Z3299 120)⟩,⟨Z512,(R u123 Z1386 123),Z2408,Z3701⟩,⟨(R u7 Z723 7),Z1606,(R u60 Z2649 60),Z3953⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4092,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u84 Z947 84),(R u37 Z1908 37),(R u120 Z2911 120)⟩,⟨(R u7 Z343 7),(R u71 Z1175 71),Z2256,Z3328⟩,⟨Z557,(R u94 Z1531 94),Z2462,Z3825⟩,⟨(R u14 Z762 14),Z1659,(R u37 Z2706 37),Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4117,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R u84 Z1021 84) u92 92),Z1958,(R u57 Z3110 57)⟩,⟨(R u1 Z401 1),(R u120 Z1224 120),(R u101 Z2304 101),Z3427⟩,⟨(R Z593 u92 92),Z1558,Z2487,Z3911⟩,⟨Z794,(R u106 Z1752 106),Z2771,Z4032⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4147,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1076,(R u120 Z2051 120),(R u94 Z3204 94)⟩,⟨(R Z464 u42 42),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u106 Z2367 106),Z3613⟩,⟨(R u14 Z653 14),Z1581,(R (R Z2588 u113 113) u122 122),Z3930⟩,⟨(R u65 Z849 65),Z1822,Z2797,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4077,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z906 84),(R u101 Z1890 101),(R u120 Z2889 120)⟩,⟨(R u71 Z327 71),(R u7 Z1139 7),Z2185,Z3306⟩,⟨Z520,Z1461,Z2414,Z3753⟩,⟨(R u71 Z736 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u120 Z2674 120),Z3959⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4100,(R u65 Z66 65),(R u65 Z66 65)⟩,Z954,(R u37 Z1913 37),(R u57 Z2926 57)⟩,⟨(R u71 Z366 71),Z1196,(R u106 Z2264 106),Z3357⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u94 Z1539 94),Z2468,Z3895⟩,⟨(R u14 Z769 14),(R u37 (R u1 Z1678 1) 37),(R u37 Z2714 37),Z4017⟩⟩,⟨⟨⟨Z156,Z4121,Z156,Z156⟩,Z1032,(R u37 (R u7 Z1974 7) 37),(R u57 Z3117 57)⟩,⟨(R u65 Z415 65),(R u120 Z1228 120),Z2329,Z3446⟩,⟨(R Z597 u92 92),Z1563,(R u57 Z2499 57),Z3915⟩,⟨Z804,(R u106 Z1758 106),(R u120 Z2780 120),Z4036⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4153,(R u14 Z264 14),(R u14 Z264 14)⟩,Z1082,(R u120 Z2057 120),Z3231⟩,⟨Z480,(R u94 Z1331 94),Z2382,Z3645⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1585,(R Z2593 u122 122),Z3938⟩,⟨Z871,(R (R Z1844 u44 44) u164 164),Z2806,Z4055⟩⟩⟩,⟨⟨⟨⟨Z35,Z4082,Z35,Z35⟩,Z915,(R u101 Z1896 101),(R u120 Z2901 120)⟩,⟨(R u71 Z332 71),(R u7 Z1149 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3318⟩,⟨Z526,(R (R Z1471 u30 30) u157 157),Z2432,Z3810⟩,⟨(R u71 Z745 71),(R u94 Z1634 94),(R u120 (R u84 Z2680 84) 120),Z4002⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4104,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1000 84),(R u101 Z1934 101),(R u123 (R u121 Z3036 121) 123)⟩,⟨(R u71 Z370 71),(R u120 Z1212 120),(R u37 Z2278 37),Z3384⟩,⟨Z576,(R u94 (R Z1550 u78 78) 94),Z2475,Z3903⟩,⟨(R u14 Z773 14),Z1724,(R u101 Z2736 101),Z4021⟩⟩,⟨⟨⟨Z178,Z4129,Z178,Z178⟩,Z1058,(R u101 (R u71 Z2000 71) 101),Z3158⟩,⟨Z440,(R u57 Z1245 57),Z2343,Z3505⟩,⟨(R u14 Z605 14),Z1568,Z2547,Z3920⟩,⟨(R u1 Z814 1),Z1787,Z2786,Z4040⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4161,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1092,(R Z2086 u42 42),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z487 u78 78),Z1355,Z2388,Z3665⟩,⟨(R u7 Z707 7),Z1590,(R (R Z2615 u59 59) u179 179),Z3944⟩,⟨Z883,Z1866,(R Z2830 u56 56),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4067,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z894 84),(R u37 Z1873 37),(R u120 Z2839 120)⟩,⟨(R u7 Z315 7),(R u94 Z1111 94),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u120 Z3292 120)⟩,⟨Z500,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2401,Z3691⟩,⟨(R u7 Z719 7),Z1600,Z2639,Z3949⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4089,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z940 u20 20),Z1905,(R u120 Z2908 120)⟩,⟨(R u7 Z340 7),(R u71 Z1169 71),(R u106 Z2251 106),Z3324⟩,⟨Z546,(R u94 Z1527 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3822⟩,⟨Z758,(R u94 Z1647 94),(R u120 (R u84 Z2692 84) 120),Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4112,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1940 101),(R u123 (R u121 Z3041 121) 123)⟩,⟨(R u1 Z395 1),(R u84 Z1220 84),(R u37 Z2290 37),Z3420⟩,⟨Z585,Z1555,Z2484,Z3908⟩,⟨Z778,(R Z1737 u42 42),Z2760,Z4027⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4142,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1072 u69 69),(R Z2034 u56 56),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z452 14),(R u57 Z1254 57),Z2358,Z3550⟩,⟨(R (R Z646 u69 69) u78 78),Z1577,(R (R Z2565 u58 58) u178 178),Z3927⟩,⟨(R u1 Z827 1),Z1817,(R u120 Z2794 120),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4072,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z903 84),(R u37 Z1885 37),(R u120 Z2886 120)⟩,⟨(R u71 Z320 71),(R u7 Z1132 7),(R (R u106 Z2169 106) u122 122),Z3300⟩,⟨Z514,(R u123 Z1387 123),Z2409,Z3703⟩,⟨(R u7 Z725 7),Z1614,Z2650,Z3954⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4093,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z948 84),(R u37 Z1909 37),(R u57 Z2923 57)⟩,⟨(R u7 Z344 7),Z1177,Z2258,Z3351⟩,⟨(R (R Z567 u28 28) u140 140),(R u94 Z1533 94),Z2463,Z3854⟩,⟨Z764,(R u37 (R u1 Z1666 1) 37),(R u37 Z2708 37),Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4118,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R u84 Z1022 84) u92 92),(R u37 (R u7 Z1962 7) 37),(R u57 Z3111 57)⟩,⟨(R u1 Z402 1),(R u84 Z1225 84),(R u101 Z2311 101),Z3430⟩,⟨Z594,Z1559,(R u57 Z2490 57),Z3912⟩,⟨Z801,(R u106 Z1753 106),Z2772,Z4033⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4148,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1077,(R u120 Z2053 120),(R (R Z3205 u122 122) u125 125)⟩,⟨Z469,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2369,Z3632⟩,⟨(R u14 Z665 14),Z1582,(R (R Z2589 u113 113) u122 122),Z3935⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z1839 u44 44) u164 164),Z2798,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4078,(R u65 Z32 65),(R u65 Z32 65)⟩,Z908,(R u101 Z1891 101),(R u120 Z2895 120)⟩,⟨(R u71 Z328 71),(R u7 Z1145 7),Z2188,(R u120 Z3310 120)⟩,⟨Z522,(R (R Z1468 u30 30) u157 157),Z2415,Z3754⟩,⟨(R u71 Z739 71),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2676,Z3999⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4101,(R u65 Z67 65),(R u65 Z67 65)⟩,Z969,(R Z1931 u166 166),(R u57 Z2927 57)⟩,⟨(R u71 Z367 71),(R (R Z1205 u20 20) u56 56),Z2267,Z3372⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u94 Z1541 94),Z2470,Z3896⟩,⟨(R u14 Z770 14),(R u101 (R u65 Z1692 65) 101),(R u37 Z2716 37),Z4018⟩⟩,⟨⟨⟨Z159,Z4122,Z159,Z159⟩,(R Z1046 u5 5),(R u101 (R u71 Z1988 71) 101),(R u57 Z3118 57)⟩,⟨(R u65 Z418 65),(R u57 Z1239 57),Z2332,Z3488⟩,⟨(R Z598 u92 92),Z1564,(R u57 Z2503 57),Z3916⟩,⟨(R Z805 u78 78),Z1761,(R u120 Z2781 120),Z4037⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4156,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1083,Z2059,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u106 Z481 106),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2383,Z3651⟩,⟨(R (R (R u14 Z677 14) u30 30) u142 142),Z1586,Z2594,Z3941⟩,⟨Z873,Z1857,Z2817,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,Z917,(R u101 Z1898 101),(R u120 Z2902 120)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1158 71),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3319⟩,⟨Z529,(R (R Z1472 u30 30) u157 157),Z2434,Z3813⟩,⟨(R u71 Z746 71),(R u94 Z1635 94),(R u84 Z2683 84),Z4003⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4106,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1002 84),(R u101 Z1936 101),(R u123 (R u121 Z3037 121) 123)⟩,⟨Z386,(R u84 Z1213 84),(R u37 Z2281 37),Z3385⟩,⟨Z577,(R u94 (R Z1551 u78 78) 94),Z2477,Z3904⟩,⟨(R u14 Z774 14),Z1725,(R u101 Z2742 101),Z4022⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4130,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1060,Z2011,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z441 14),(R u57 Z1248 57),(R u14 Z2344 14),Z3506⟩,⟨(R u14 Z609 14),Z1569,Z2548,Z3923⟩,⟨(R u1 Z817 1),Z1788,(R u120 Z2790 120),Z4042⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4167,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1095,(R u106 Z2154 106),(R u123 Z3255 123)⟩,⟨Z493,Z1358,Z2389,Z3666⟩,⟨(R u7 Z710 7),Z1591,(R (R Z2616 u59 59) u179 179),Z3945⟩,⟨Z884,Z1867,(R u120 Z2833 120),Z4063⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
