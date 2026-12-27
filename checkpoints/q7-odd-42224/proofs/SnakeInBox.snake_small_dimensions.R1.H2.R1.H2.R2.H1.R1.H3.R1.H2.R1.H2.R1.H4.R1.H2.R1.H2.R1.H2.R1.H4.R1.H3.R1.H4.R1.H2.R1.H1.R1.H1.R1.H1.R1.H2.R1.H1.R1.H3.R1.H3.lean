import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s1724140 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 7822338331541218279556) (lf 3244303) (lf 9518817198302440767492)) (node (lf 46732801187861) (lf 6376087635) (lf 3211615) (lf 46732801187861)) (node (lf 15369281699) (lf 1876069) (lf 10469531676) (lf 15369281699)) (node (lf 12550824083) (lf 679987) (lf 15302418532) (lf 12550824083))) (node (node (lf 319495) (lf 1925327) (lf 3211559) (lf 319495)) (node (lf 10478164982626875768844) (lf 105180088500219139439820828) (lf 3211631) (lf 10478164982626875768844)) (node (lf 10994736874783114616866) (lf 7449976939) (lf 109962706092076) (lf 10994736874783114616866)) (node (lf 9224227824150620029098) (lf 17114833147) (lf 17046683727) (lf 9224227824150620029098))) (node (node (lf 9961593105864873607174) (lf 1695943) (lf 3359031) (lf 9961593105864873607174)) (node (lf 12819095707) (lf 69825498701915) (lf 3359103) (lf 12819095707)) (node (lf 8707709976289488437388) (lf 15906726061) (lf 15033172020) (lf 8707709976289488437388)) (node (lf 69823350956079) (lf 139105000063164) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 14026940557) (lf 1531274456545771588) (lf 3195211) (lf 14026940557)) (node (lf 123705863938193) (lf 12987084341976316379168) (lf 13422878792) (lf 123705863938193)) (node (lf 1369121227842879504) (lf 16040943847) (lf 548928) (lf 1369121227842879504)) (node (lf 11806492703664705503264) (lf 70926889394241) (lf 11806492703664705503264) (lf 11806492703664705503264)))) (node (node (node (lf 1597573) (lf 1646665) (lf 3375385) (lf 1597573)) (node (lf 18790744084) (lf 16846135515) (lf 3375457) (lf 18790744084)) (node (lf 15369281669) (lf 129757741858980) (lf 13892812828) (lf 15369281669)) (node (lf 1387137825643986964) (lf 2056371) (lf 17046683715) (lf 1387137825643986964))) (node (node (lf 1630343) (lf 1679437) (lf 3375405) (lf 1630343)) (node (lf 8117414155484147122316) (lf 139103053766869) (lf 3391859) (lf 8117414155484147122316)) (node (lf 129205167038635) (lf 15906726059) (lf 125355869110316) (lf 129205167038635)) (node (lf 9224227823600260169882) (lf 17114816747) (lf 126458065109076) (lf 9224227823600260169882))) (node (node (lf 1433759) (lf 53331750395977) (lf 3506487) (lf 1433759)) (node (lf 4362346527) (lf 8523603999) (lf 3539327) (lf 4362346527)) (node (lf 4228243495) (lf 15906676941) (lf 17046683700) (lf 4228243495)) (node (lf 8523341871) (lf 2089087) (lf 8523341871) (lf 8523341871))) (node (node (lf 1812111379) (lf 14832804037) (lf 3342667) (lf 1812111379)) (node (lf 2886000675) (lf 1013431976714698912) (lf 15033171975) (lf 2886000675)) (node (lf 1450157) (lf 140203773485287) (lf 1695808) (lf 1450157)) (node (lf 680003) (lf 3252619) (lf 680003) (lf 680003)))) (node (node (node (lf 1597603) (lf 44535120437257) (lf 3490073) (lf 1597603)) (node (lf 10404368998033204142098) (lf 68725718605909) (lf 3514795) (lf 10404368998033204142098)) (node (lf 10847144907794593103878) (lf 61029942616103) (lf 126454307012636) (lf 10847144907794593103878)) (node (lf 20804255782) (lf 2056315) (lf 138551887888456) (lf 20804255782))) (node (node (lf 9740205138888510980100) (lf 14027432133) (lf 3244337) (lf 9740205138888510980100)) (node (lf 6375612447) (lf 123709890863261) (lf 3187075) (lf 6375612447)) (node (lf 59926672416805) (lf 59930565189677) (lf 12482723892) (lf 59926672416805)) (node (lf 139100905906333) (lf 16846119099) (lf 126458870415456) (lf 139100905906333))) (node (node (lf 1187857) (lf 8265082710607389065360) (lf 3350935) (lf 1187857)) (node (lf 6509830173) (lf 140202699612319) (lf 11543830572) (lf 6509830173)) (node (lf 16040468655) (lf 15906480301) (lf 109963645616186) (lf 16040468655)) (node (lf 140200551866527) (lf 140203773386943) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 3556941843) (lf 22951903302) (lf 3539285) (lf 3556941843)) (node (lf 1351717) (lf 7181492323) (lf 16912449543) (lf 1351717)) (node (lf 434227) (lf 15973843152) (lf 15435874368) (lf 434227)) (node (lf 1728707) (lf 3416479) (lf 1728707) (lf 1728707)))) (node (node (node (lf 4630585349) (lf 12175328519692063703106) (lf 3490079) (lf 4630585349)) (node (lf 120409073885339) (lf 53332555702301) (lf 3359079) (lf 120409073885339)) (node (lf 1450149) (lf 130857387704518) (lf 102266124582956) (lf 1450149)) (node (lf 11585104751532957909018) (lf 8389615675) (lf 15033172047) (lf 11585104751532957909018))) (node (node (lf 95118293049477) (lf 663631) (lf 3424565) (lf 95118293049477)) (node (lf 10805829787) (lf 139103053717661) (lf 3416479) (lf 10805829787)) (node (lf 6936768500368374268044) (lf 68726792233005) (lf 13422362676) (lf 6936768500368374268044)) (node (lf 69823350956091) (lf 1711438235534573660) (lf 139653278580836) (lf 69823350956091))) (node (node (lf 5435957257) (lf 14698586323) (lf 3506497) (lf 5435957257)) (node (lf 6510092321) (lf 53332690051105) (lf 12483354682) (lf 6510092321)) (node (lf 16040583343) (lf 1957999) (lf 123157785346106) (lf 16040583343)) (node (lf 70922862583841) (lf 140203706269886) (lf 70922862583841) (lf 70922862583841))) (node (node (lf 5704491029) (lf 1843401) (lf 3473751) (lf 5704491029)) (node (lf 55528894341157) (lf 15369789603) (lf 94568469331996) (lf 55528894341157)) (node (lf 483379) (lf 1007699) (lf 14227767363) (lf 483379)) (node (lf 55531042086981) (lf 3383707) (lf 55531042086981) (lf 55531042086981))))) (node (node (node (node (lf 1106053) (lf 8412634141899923931268) (lf 3260687) (lf 1106053)) (node (lf 117108525670547) (lf 6376087579) (lf 3244383) (lf 117108525670547)) (node (lf 125905692565667) (lf 13134568226422340206660) (lf 13087506460) (lf 125905692565667)) (node (lf 102266595197074) (lf 1666398938913718322) (lf 15436636262) (lf 102266595197074))) (node (node (lf 581639) (lf 1794243) (lf 3227943) (lf 581639)) (node (lf 6936696433977169445004) (lf 105181121531399715726917660) (lf 3285391) (lf 6936696433977169445004)) (node (lf 10994736881380318601250) (lf 7449960491) (lf 13892943916) (lf 10994736881380318601250)) (node (lf 9224227824150620029082) (lf 16980599019) (lf 17047347326) (lf 9224227824150620029082))) (node (node (lf 1187975) (lf 1827023) (lf 3408183) (lf 1187975)) (node (lf 14966579355) (lf 8523620447) (lf 3383707) (lf 14966579355)) (node (lf 3288719403) (lf 139104127639781) (lf 15301640244) (lf 3288719403)) (node (lf 4228341807) (lf 139104999932092) (lf 4228341807) (lf 4228341807))) (node (node (lf 14026940553) (lf 1531274456545771540) (lf 3244363) (lf 14026940553)) (node (lf 123156108132496) (lf 15101321437) (lf 1695879) (lf 123156108132496)) (node (lf 11879702701) (lf 17114718443) (lf 1597504) (lf 11879702701)) (node (lf 1441222253865205792) (lf 3162371) (lf 1441222253865205792) (lf 1441222253865205792)))) (node (node (node (lf 1204359) (lf 40136939708425) (lf 3408153) (lf 1204359)) (node (lf 18790645768) (lf 9224371956933029675162) (lf 3408225) (lf 18790645768)) (node (lf 1368103) (lf 125909249589412) (lf 116558702215196) (lf 1368103)) (node (lf 169328347742228) (lf 1859795) (lf 17047249022) (lf 169328347742228))) (node (node (lf 1122313) (lf 6241787981) (lf 3457325) (lf 1122313)) (node (lf 8117414157133615890572) (lf 121510733455517) (lf 3539315) (lf 8117414157133615890572)) (node (lf 1053937981860438178) (lf 9224444023324234498218) (lf 126455380754476) (lf 1053937981860438178)) (node (lf 103916399599773) (lf 17114816731) (lf 138552693194836) (lf 103916399599773))) (node (node (lf 1695903) (lf 53331750363153) (lf 3522871) (lf 1695903)) (node (lf 6509830175) (lf 105785658228184424664121374) (lf 10469212167) (lf 6509830175)) (node (lf 7449468967) (lf 15906676909) (lf 12482773050) (lf 7449468967)) (node (lf 8523341855) (lf 14093889002893577404510) (lf 8523341855) (lf 8523341855))) (node (node (lf 7748434236364146507923) (lf 990909030104334484) (lf 3391829) (lf 7748434236364146507923)) (node (lf 6644129827) (lf 6913040483) (lf 15033491552) (lf 6644129827)) (node (lf 11879686289) (lf 9372022478413690945710) (lf 14227767360) (lf 11879686289)) (node (lf 811075) (lf 3285391) (lf 811075) (lf 811075)))) (node (node (node (lf 873787397950718084) (lf 12101532530700077023240) (lf 3522841) (lf 873787397950718084)) (node (lf 102815008792731) (lf 68725987057749) (lf 3375461) (lf 102815008792731)) (node (lf 15503581351) (lf 13208364209916567371846) (lf 138548935098396) (lf 15503581351)) (node (lf 1531963) (lf 8523849851) (lf 139651399532616) (lf 1531963))) (node (node (lf 9731907717) (lf 15906513101) (lf 3309873) (lf 9731907717)) (node (lf 6375596059) (lf 139103322218653) (lf 3219847) (lf 6375596059)) (node (lf 11068532859376786292772) (lf 68726792478765) (lf 524340) (lf 11068532859376786292772)) (node (lf 103916332482716) (lf 2072701) (lf 138553498501216) (lf 103916332482716))) (node (node (lf 3288473613) (lf 696403) (lf 3375425) (lf 3288473613)) (node (lf 53330676293661) (lf 1008928926708908190) (lf 425991) (lf 53330676293661)) (node (lf 12819226795) (lf 139104127590605) (lf 12482895930) (lf 12819226795)) (node (lf 105015844126878) (lf 140204511707358) (lf 105015844126878) (lf 105015844126878))) (node (node (lf 5704425491) (lf 22952001606) (lf 3359063) (lf 5704425491)) (node (lf 29140078338083) (lf 6913024035) (lf 16912539772) (lf 29140078338083)) (node (lf 3959857203) (lf 15973843120) (lf 16912449600) (lf 3959857203)) (node (lf 1859779) (lf 3449251) (lf 1859779) (lf 1859779)))) (node (node (node (lf 13221798021) (lf 1794253) (lf 3522847) (lf 13221798021)) (node (lf 1286173) (lf 68725987057693) (lf 3457383) (lf 1286173)) (node (lf 96768164659336) (lf 127008761233574) (lf 11543248940) (lf 96768164659336)) (node (lf 105015911211163) (lf 8523833451) (lf 15302516836) (lf 105015911211163))) (node (node (lf 112711552966797) (lf 778319) (lf 3473717) (lf 112711552966797)) (node (lf 10805829783) (lf 139103053652125) (lf 3441021) (lf 10805829783)) (node (lf 8707709976289488486564) (lf 13429720636300764741676) (lf 647220) (lf 8707709976289488486564)) (node (lf 4362592303) (lf 1711436586065690716) (lf 138553901154406) (lf 4362592303))) (node (node (lf 3288604689) (lf 14295916691) (lf 3522881) (lf 3288604689)) (node (lf 53330676293649) (lf 12986944728738600452128) (lf 524295) (lf 53330676293649)) (node (lf 1450033) (lf 69826438291503) (lf 125356808634426) (lf 1450033)) (node (lf 1441187619047604256) (lf 70927023841377) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 3556941829) (lf 15034122440) (lf 3490135) (lf 3556941829)) (node (lf 55528894275589) (lf 15772475619) (lf 10469408796) (lf 55528894275589)) (node (lf 417827) (lf 1007667) (lf 14228676692) (lf 417827)) (node (lf 125907840344261) (lf 3178761) (lf 125907840344261) (lf 125907840344261))))) (node (node (node (node (lf 1204357) (lf 6912811079) (lf 3293455) (lf 1204357)) (node (lf 117108525670533) (lf 6107586587) (lf 3318163) (lf 117108525670533)) (node (lf 11611185285) (lf 13134568226422340206628) (lf 109961632350236) (lf 11611185285)) (node (lf 169328347856932) (lf 2056419) (lf 16912449603) (lf 169328347856932))) (node (node (lf 1237127) (lf 1925315) (lf 3195179) (lf 1237127)) (node (lf 8117414157133615939732) (lf 139103322218715) (lf 3342703) (lf 8117414157133615939732)) (node (lf 102816082665643) (lf 7181459499) (lf 116559775957036) (lf 102816082665643)) (node (lf 9224227824150619963546) (lf 16980599003) (lf 123159530176596) (lf 9224227824150619963546))) (node (node (lf 1302673) (lf 1958095) (lf 3424567) (lf 1302673)) (node (lf 14966841503) (lf 6510338079) (lf 3441023) (lf 14966841503)) (node (lf 3288719399) (lf 139104127639725) (lf 15435874356) (lf 3288719399)) (node (lf 4228341791) (lf 1139548160517701820) (lf 4228341791) (lf 4228341791))) (node (node (lf 11879587985) (lf 1531270608053633044) (lf 3260747) (lf 11879587985)) (node (lf 2617548835) (lf 15101321425) (lf 14227767303) (lf 2617548835)) (node (lf 1450159) (lf 17114718439) (lf 13422362688) (lf 1450159)) (node (lf 565315) (lf 3195139) (lf 565315) (lf 565315)))) (node (node (node (lf 1335431) (lf 44535120453641) (lf 3424537) (lf 1335431)) (node (lf 18790744072) (lf 1810525) (lf 3440993) (lf 18790744072)) (node (lf 6912532515) (lf 129757741613220) (lf 123155772080156) (lf 6912532515)) (node (lf 20804255794) (lf 1859763) (lf 116561655005256) (lf 20804255794))) (node (node (lf 4899020805) (lf 6241755205) (lf 3178801) (lf 4899020805)) (node (lf 1302559) (lf 139103053766813) (lf 3252619) (lf 1302559)) (node (lf 1417261) (lf 1941613) (lf 138550008840236) (lf 1417261)) (node (lf 139100906021037) (lf 17114816699) (lf 139652204838996) (lf 139100906021037))) (node (node (lf 1695919) (lf 15101206733) (lf 3391803) (lf 1695919)) (node (lf 53330676293663) (lf 140202833862875) (lf 10470088732) (lf 53330676293663)) (node (lf 7449600047) (lf 16980484301) (lf 12482797626) (lf 7449600047)) (node (lf 96114251527134608856825886) (lf 14093889002893577404478) (lf 96114251527134608856825886) (lf 96114251527134608856825886))) (node (node (lf 1220629) (lf 188022797254726) (lf 3424597) (lf 1220629)) (node (lf 15235063971) (lf 7181475939) (lf 15301927012) (lf 15235063971)) (node (lf 1450129) (lf 16040960209) (lf 15033172032) (lf 1450129)) (node (lf 1614019) (lf 3326211) (lf 1614019) (lf 1614019)))) (node (node (node (lf 1409359877) (lf 14027399365) (lf 3244315) (lf 1409359877)) (node (lf 120407194837147) (lf 53332555767837) (lf 3391845) (lf 120407194837147)) (node (lf 1035923583015338118) (lf 13208337187768711561254) (lf 139648446742556) (lf 1035923583015338118)) (node (lf 11584834533905444192282) (lf 8389615723) (lf 14227767375) (lf 11584834533905444192282))) (node (node (lf 95118293082253) (lf 15906480325) (lf 3375413) (lf 95118293082253)) (node (lf 6375858207) (lf 139103053717709) (lf 3375485) (lf 6375858207)) (node (lf 11068532857727317475340) (lf 68726792429645) (lf 548916) (lf 11068532857727317475340)) (node (lf 1564735) (lf 70926889607261) (lf 139653010145376) (lf 1564735))) (node (node (lf 2214731785) (lf 6107603027) (lf 3408193) (lf 2214731785)) (node (lf 4362346513) (lf 1843297) (lf 1105972) (lf 4362346513)) (node (lf 12819226791) (lf 139104127393965) (lf 13893058618) (lf 12819226791)) (node (lf 139650795946142) (lf 140204511707326) (lf 139650795946142) (lf 139650795946142))) (node (node (lf 1946329093) (lf 1843413) (lf 3408215) (lf 1946329093)) (node (lf 55528894275619) (lf 15504023779) (lf 17046683655) (lf 55528894275619)) (node (lf 3557187619) (lf 15973613744) (lf 17046683712) (lf 3557187619)) (node (lf 1613893) (lf 3514795) (lf 1613893) (lf 1613893)))) (node (node (node (lf 7231862348606289805445) (lf 1925325) (lf 3277089) (lf 7231862348606289805445)) (node (lf 15944730714125) (lf 68725718556749) (lf 3506535) (lf 15944730714125)) (node (lf 1400875) (lf 130857387475110) (lf 11543273516) (lf 1400875)) (node (lf 102816351084699) (lf 8523833403) (lf 16912449615) (lf 102816351084699))) (node (node (lf 253969) (lf 909391) (lf 3506485) (lf 253969)) (node (lf 12819112095) (lf 1826911) (lf 3506557) (lf 12819112095)) (node (lf 8707709976289488486540) (lf 15906726117) (lf 1695796) (lf 8707709976289488486540)) (node (lf 4362592287) (lf 1711438235534458972) (lf 139654889193596) (lf 4362592287))) (node (node (lf 5436219409) (lf 14698569875) (lf 3547567) (lf 5436219409)) (node (lf 87046201075363972919820304) (lf 12987084341976450695200) (lf 1105984) (lf 87046201075363972919820304)) (node (lf 35737416622125) (lf 13503516619794991923246) (lf 138550948364346) (lf 35737416622125)) (node (lf 1441222253865320496) (lf 70927023841345) (lf 1441222253865320496) (lf 1441222253865320496))) (node (node (lf 5704425477) (lf 1794139) (lf 3539287) (lf 5704425477)) (node (lf 10773348923200854310916) (lf 15772442787) (lf 102265050841116) (lf 10773348923200854310916)) (node (lf 417811) (lf 811091) (lf 15033172035) (lf 417811)) (node (lf 125908377247941) (lf 3162383) (lf 125908377247941) (lf 125908377247941))))) (node (node (node (node (lf 1335429) (lf 927851487757353094) (lf 3326223) (lf 1335429)) (node (lf 10604437638) (lf 14967087323) (lf 3342687) (lf 10604437638)) (node (lf 15369347237) (lf 129757741859012) (lf 10469629980) (lf 15369347237)) (node (lf 169328347856916) (lf 2056403) (lf 16913031292) (lf 169328347856916))) (node (node (lf 1368199) (lf 1053962173398220994) (lf 3244331) (lf 1368199)) (node (lf 8117414157133615939724) (lf 123709890977949) (lf 3482023) (lf 8117414157133615939724)) (node (lf 102815948431523) (lf 16040960235) (lf 123156845821996) (lf 102815948431523)) (node (lf 9224218816401005428890) (lf 16980598971) (lf 125358553464916) (lf 9224218816401005428890))) (node (node (lf 1433745) (lf 1712209) (lf 3473719) (lf 1433745)) (node (lf 1318945) (lf 8523604059) (lf 3506559) (lf 1318945)) (node (lf 7449485359) (lf 16980484325) (lf 16912449588) (lf 7449485359)) (node (lf 8523341883) (lf 139104060407996) (lf 8523341883) (lf 8523341883))) (node (node (lf 7674638256168252833928) (lf 1531274456545656852) (lf 3293515) (lf 7674638256168252833928)) (node (lf 2885984291) (lf 15101321377) (lf 14228185172) (lf 2885984291)) (node (lf 11879686289) (lf 17114718383) (lf 647232) (lf 11879686289)) (node (lf 581699) (lf 3227907) (lf 581699) (lf 581699)))) (node (node (node (lf 1597587) (lf 57729259986953) (lf 3473689) (lf 1597587)) (node (lf 153933775536136) (lf 68725987057755) (lf 3490145) (lf 153933775536136)) (node (lf 6912598055) (lf 1892455) (lf 125354795368476) (lf 6912598055)) (node (lf 20804157478) (lf 137454121795762) (lf 123158724870216) (lf 20804157478))) (node (node (lf 4899086345) (lf 7315628109) (lf 3211569) (lf 4899086345)) (node (lf 4228128799) (lf 139103322218701) (lf 3449251) (lf 4228128799)) (node (lf 26941055131685) (lf 68726792478821) (lf 139649520484396) (lf 26941055131685)) (node (lf 139100906021021) (lf 16846250171) (lf 125359358771296) (lf 139100906021021))) (node (node (lf 927837191354318982) (lf 15101206673) (lf 3277119) (lf 927837191354318982)) (node (lf 4362346525) (lf 140202833862815) (lf 11543085063) (lf 4362346525)) (node (lf 12819243183) (lf 16980484269) (lf 13087752250) (lf 12819243183)) (node (lf 140200551866543) (lf 14093889002893577273406) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 1946329107) (lf 22952001618) (lf 3490133) (lf 1946329107)) (node (lf 8338730055520019054755) (lf 6778806307) (lf 15436144742) (lf 8338730055520019054755)) (node (lf 1466419) (lf 16040960177) (lf 15301640256) (lf 1466419)) (node (lf 1630403) (lf 3350935) (lf 1630403) (lf 1630403)))) (node (node (node (lf 2483101701) (lf 876635) (lf 3391773) (lf 2483101701)) (node (lf 102814874558611) (lf 68725987057741) (lf 3457381) (lf 102814874558611)) (node (lf 1368229) (lf 13208364209366475784230) (lf 11543150636) (lf 1368229)) (node (lf 11585104751532957909034) (lf 8389615707) (lf 14228774996) (lf 11585104751532957909034))) (node (node (lf 112710479126669) (lf 15906611405) (lf 3391797) (lf 112710479126669)) (node (lf 10551960982613844549658) (lf 121510330736797) (lf 3391869) (lf 10551960982613844549658)) (node (lf 130303739076749) (lf 68726792429613) (lf 1597492) (lf 130303739076749)) (node (lf 4362592315) (lf 1711438235534573676) (lf 138553766936676) (lf 4362592315))) (node (node (lf 3288473609) (lf 745555) (lf 3440961) (lf 3288473609)) (node (lf 6509830161) (lf 70925010329693) (lf 12482723847) (lf 6509830161)) (node (lf 16040452263) (lf 9298226494919463764140) (lf 116560715481146) (lf 16040452263)) (node (lf 35738356162593) (lf 140204511576254) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 3557007381) (lf 1745097) (lf 3424599) (lf 3557007381)) (node (lf 29140078338053) (lf 15772459235) (lf 17046757502) (lf 29140078338053)) (node (lf 3557187603) (lf 15839396016) (lf 13423370312) (lf 3557187603)) (node (lf 55531042054213) (lf 3547567) (lf 55531042054213) (lf 55531042054213)))) (node (node (node (lf 73735) (lf 1794255) (lf 3178789) (lf 73735)) (node (lf 51129237069845) (lf 68725718556701) (lf 3309933) (lf 51129237069845)) (node (lf 32438747504683) (lf 57731273498697) (lf 13087637548) (lf 32438747504683)) (node (lf 7010609527555859234970) (lf 8255266875) (lf 16913129596) (lf 7010609527555859234970))) (node (node (lf 385055) (lf 1712335) (lf 3522869) (lf 385055)) (node (lf 14966595743) (lf 6510338139) (lf 3539325) (lf 14966595743)) (node (lf 8707709974640019669132) (lf 16980484331) (lf 14227767348) (lf 8707709974640019669132)) (node (lf 8523358271) (lf 139105000063196) (lf 8523358271) (lf 8523358271))) (node (node (lf 10805715085) (lf 1744981) (lf 3457353) (lf 10805715085)) (node (lf 123705863954589) (lf 12987084341976450596896) (lf 1597575) (lf 123705863954589)) (node (lf 35737416605713) (lf 13503584176538449985582) (lf 139650460008506) (lf 35737416605713)) (node (lf 1441222253865320480) (lf 70927023611969) (lf 1441222253865320480) (lf 1441222253865320480))) (node (node (lf 5704687637) (lf 6376104027) (lf 3277149) (lf 5704687637)) (node (lf 11611185315) (lf 8634112179769926238370) (lf 10469507100) (lf 11611185315)) (node (lf 12550824099) (lf 811059) (lf 15033983072) (lf 12550824099)) (node (lf 125908377182341) (lf 3211535) (lf 125908377182341) (lf 125908377182341))))))
set_option maxRecDepth 524288 in
private def p1724140 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1362230c011001e118229bc079011112a600884a88a3f1784239818d0c8206d4281c2bd07ad13be22b840d01110da61b4831889db06ac01a813889cf16bc07a857d0b3213a42ee44e3849e0dda203c1ab080d121e1f7848689c3049c1f3801089bf05c4256818709a3170c22144cd85ee0e3a111c18102fe088a0bac17502ee0fa225cc03300cd12ce0c0854e896305fc0d344ad82e20632255c597024e04a400484a9801e11ea253c1ed04d5128633183e9083e10dc19a80fc802713ac009449b89e6126a248c4dd0921121626a848488f7139c2bd446789de11ea230c4cd08cd117e276846088bb13dc22f445189a21172120c4e108a1089e271822683df09040f7422789be089a008c011044d00260048226801f003c11340138afe004a24dc587002512462b18012890b14dc009447b8b06004a233c503002511862c0801288bf162c009445d8a3e004a228c5770025088e111801283e307c400941ed83da004a0f9c1f30025000622880008433121410c4041890a0102211c4ad084511362598636817b12cc05e43e589620f9205bc45d016d0ff625c83fc883712e422643ed89220fb220cc49108f51016253849a8803129c22f438389560e0a1fec4a9070508662338218816f106c05b43ed883202da020c40500810f961fe804086bf1004020400187da0002144c23d05110bc60f582f08063007c01842ff83e6172a088c1790c7500860108110859708f41af425184760b2a100c1ed0401021e11f8250804b00940434115804e0452101c1ed04050b4e0f982fe840f090c16941ef83de081a1b5c24506d50e261c48040817b0f94000406580ca02f21f1c00101fa0f8c258841e82d705ac31643e7875e06821aec09100020f9c20a428984320d7423084b309410a1e144828707ad11062208186864f0c9c1e944a3875e0c9c1ea444f85920b1c306440387260ee20e6c1cd089e01021c4c4a3080506961b2864508ed067e0d28389033d19be1c983ce8cdb091411f83748cd70ee41bc82608cd3094c138466785ea11da084c10906110afe07f81270271095e12b82bf04d919961c983db079d198e25883e3000111de1b2831887e70b741f984768cc305c430e465f830e196e1fd826288d311a410c4655831a178c0ef462987c2177e04685df03c5187604785d18bf2061a179c171031d0bc617882f30b9112be149826288df06dc0bc81db08c7178c0c643f583ee0fd2220c38104c5104e1028314881b12bc20643f787ee104a1ffc3ff00810fe61d081fb0b5a118c2d183a30b16174431483a70abe0e1c2ba8179036e063422083f90812114c044861d00da056c13582350ca9118e1d081fb0b5a15d406c82750b6910de231821887eb0bac18141fb8742162c2d18629069a07ea1f8c2d9011107ee1d0854900fe0e842ba83a70abe15240fd85b902e6061c21e83f508de10dc1f8840b0cb616d432ec0d90111196e13c85930cb307dc30c41fb8742152403f83a10b16168c2a483a70abe05cc32c818503f618a232ac23106ed07ee1c283070caa07ec2c94655887a0fd4237865484cf0c1c0fa82668cab195430c4659870a03c41844655870a07d40fb86548caf01fc1324655860e16e2232c47f07d708641f584648ca700ec0a04411892210422e5c38505ee172c1df45df8bbe1032328c021031d1936154864c898701fc0c54473898611ca227c4030946113a327c065009d193612c826a8c9704240ff830a86c30d8417d83188c9306fc0ee416582ca013a323c2f7060d19161c283d48c3f0e8430f464387260eda320c25304dd18fe1ce81968c7b0dec1e7446d895e11b231dc1c7031918e61bd83b88c6f118410c4635839e07440274633838e15d2318c127034d18be16183ce8c5b058c027462b835e0f0a314c3a3074a089a313c3fb04c9189617a8306882f12e420b4623868e0c22310c3a1077d187e1b283d48c3b06dc0ed461b87260cdc1db414f86f20ee205ec14f017a013a215c4a70855125625c8494891b0d3c1e043f387e6123230cc25304c9185e083811a8c2b05a428d46138b861152212c4b3084915ee2bd80128c23139c2cb804e8a9f096c03544d98a9e1364009460f8112110426184088c1b010410c83ff09661182305c3a705720f0a2fec5e903c5123e248848e896f0b7425b84b9091513062fe84c088970fdc225460989861302303c2c305b918162628445895e1112301c4c50c0312bc23b45ff84b20e3a2fec4c308a501861a5816b028201841bb443f87ee10fa2fdc36d05d1022e04585f9886e12e420543fb8b9e10f2018c04100620ff425883fa880f00d40a043ef80820fbc20345f781f206122fac3e10be117ce1a583088be303640ef45ef887212ea2e7c3f508dd11ae1f8846b0b9d17b60b981868bd703640ef83b90bd311542f3c4b9096d179612782e88933130c24c45e388a6178626184408bbf12bc22b45dd800201041f284b307fd0fa600083e787d20f9a24bc4a7092d176e0b981848bb305c40c245d781f205c42eac1850b8b10d41fc85c48ba705c40c3445b87ee116a2e8c2a9056a089a2e7c25304c5173625c846a8b970a941578226808b011402381d28b93000410c83e7095a118a21cc3f30871171e127816d06e91716220818c8b8712e421b40e181c2037c0274225844a004a2e0c2c5037a16fe13783810319) (ReplayFast.packedGroup 6 0xf5202cc05900aa0b7a04ac0950515005e2a582a10d02154c2a684d702ae157400b80b100ae03641f283b9031a053c25f843f030e14c21f2c3e1088617842f38453029e077a1dcc0b1002a055c2ae83e101b2005c02b84d70a9a154c1dc84bf08b610fc06681df03760f9421681610a620614079846c877302c40ab855d00ae135c2a68553031a053e1f081bb037a0fbc1f2842d029e0a3c14b846902c208461ca8333076d053e1f2842d07720ef41ca83970c1a0ce40b040178162055c2ae85530802114c22a84590bc217342f3848f002e156406c83e1081e155c149814f077218e4170807d06f2063402c8261037606f41088030881f055c2ae80170ab20f8406c840108aa170c22984730bc202c426b854d0aa609dc2a885c1005e00b42988171030a178c0c781bb01ca11b2200c1570aba082c150c559002f005c343420b81b20f840f140178162154c129853102e201fc33b8583002e06ec0de8435087a11cc20885cf0cd2022432b80d5041600c213fc3dd0c9102c605882750aae022c29840b182ae15742a580b10ab20364314414f8bce173414983e1029e12ba058c0b10a95022e0b8807f0116160a058c0b10a6219dc0eb807f0cc102c62ab80b10aae09d42ac40fd82e20e4c0c684df0886111403b85e7098a190c1dc866f079a09fc1178321054102c605884d70a9a154c2a5853101b205c413b861d0aa201ec038808d0812102c20785e10b8610040c6818f030a06ec07280bd0cc611b4210841f00ba057c01080fd063e1272058c0b10d0305c429840b18d02102434c808d019602c42ac85eb0d0d1a66057808c8d0317840c681bd0a950e061028272862b081434c827107020df40c7868106291a6623e8479089610140c7837f06291a5e1b2831c8d2b0e04138468f879a18140c84665840a19a232dc07300fa02f2307c3f7011914661cb82570a320ee22b1c28f072e0ee22adc3b9076e08bc147843681b707740f180cd0376036c30645198bce11d20c5c18b030a01ec0ba446d87fe0d7c05e817500e2061a220c07f0a3212fc25d843f08da110228cc07f0c720ee42c183790cb513f61ac810b062d12de25b83b889b31824332449d840a084a1f8c49d04e50dbe30784ac86d70fc42f842a58892111420c84c50ac506ce1be831282af152c15285590a6205c40ab83f9037e118c2f841578a6205c42a582a50ab203642aa832709fa155c28c815703660ae433983bf0ab60cfc1a680f909b2061412c8435087a178420884ad031e022404681b5037e042c036802b0abe09ac1ea827704060dbc00d811a82a30c1c118837706e205441b5468d87be17c422984730c12158e13783790c5d13f60b8854b054a156406c83270aae158c0d884fd00ee19d62e88088864f05c403f83268bc70784238c5e309590fc6309818682af1554346833f069a055c34784d8864f0fc42c142e3883210f2152c68704f2154412984710a961a542ad867503ee0a942af81bf0a6212b432b85cf08910a962aa83a107860abc15282e3064e136234ac34708e11a4e07c85d888e311c4343c2750aad11c6343854b0ab61a4c33a82790aa1098e067847104c519d60fb82530cea13f430cc079019e1864238c47107ee022233ac1b10a62146407c86748d2715541e083c7074a0e8c15784d889870fec26146878a96155434382ff04ea155c18481070a6206cc15983bf03f61a4603f86268ceb19d426145638d1a158c1a281568d1f0e941e1468d87820f1c1d181568d1709bc31d808882af15541548156871f0e841c7449d88321272343c5550d160e941d1868709b20abc1e3468b87860f0415286868d130e9433946878aaa0d0c1a984d88d0b0bd418d418987f219ca0abc2b509b103360de80cd03bd00660aa815707a9005e00b801903111a0e0c08097034517ae0c685eb0c810206040862682cb05b40b245f187be17c2313c1bf09bd062631381888d031014223417d82f605f405e43f387e619022fec5fd077919fe16183ca8bd710642244577838e05e42bb86050319127e14985ea88cb07140e1835e87531664232430385da0c0a19dc36307520f4a10cc33b0432127a232c4e90afa1832150c465054119f606a835e8cf703240ef45dd8292063a2cbc59f00220024007849a8953165c254459b868e166a126c24d05d1166e2cd834d002200242ee4679868e150a23fc3470a510a8e1d183a50b1509560e581c907fd034e06981de845b0954131822d0545007e00f808c87d707c40f9838e847308e411d82de84cb1134116c263045a0992151c3eb08fe0a8a0f2c1e903ca099212ac25504fe098a11ec23d04760f2a28fc51f086919de03f84de83f307e430644a9801212a22c3c5690b0d118600484608ceb10f42e786568ce70d1c1df4451869e1142338c39d037218ba2c5c53d0b15197606c80cf0a191916129865d04de18ee23984088c6f0bd418443f184a610d421e84730822173c32083f104c5136600484d88c5b034404444518a460d3400484508bbb003c22f45cb8a7a0f1c1e1833f069a0e942c5c011001e002424245878022003c00484908ac715542b1458380fe061a2c0c1b70b89104e17584128aff10042074577873a18ba2b1c5770ac515ee0d8834f078d15de1e183c707460e941aa800888a3003c00884508ac70f0c1e383a3074a0d5426cc011001e)) (q (ReplayFast.packedGroup 6 0x6fc09f85ea83cb17340f2413f82e201fc0c680810886173409f425d82e2160a10ec44b031907060fb861882f70acc09b4151843a054204cc0d5008100860df839307ba026430d814502be12d41af85e1084606340c8817b0041016e0df839307ba199423e84750c02116c2f384c503ba077c32184030cde0f340e0805b064209721a9c47d0c02112c262828986a606420a5c14b05110e1e19686428147066c051436b819219f2055c04b0156029401c809709090c9e04b80a5054e0ac40d3c1a7075e003a157c2af077d0b061a3821f060d097614e844e81ff094c07f412b868e087c3114049809204aa05dc2c104be023c2a0406b868207f201dc0970176104c035803b070e09740d342c1837e0b020a3c48f047105160a281470d1d0b061ef82c3085a1904151c6030c79078627781e085170514020423785460a2a047c08f043315b4193856a826f0e9c315408f826e023c2d285ab037e0e4c1ef85950af213942f883bd08a6115416086090b86179c1e6823708060c841178469086e062c10c80f301ee0dac0004219886e086407a80fb09420dae0ba807106d5023e09b808f0b6606fc03f85d307260f7421a84390c12115c25d83cd03be077411b8403028e0354064822f06420a441d443b182160e6e015811a826f1a442d280d907be04dc2d283710a1601dc0df817106d5023e0df80d900fe0f7c0ef836b08a60dec047435585760d541e2413f86f20e6c0f240db819a04fc06d435386a60f321a1c10904010c262fb85ef0c35058e17b83430611023e304808e824b058c092438d824e12b20d6c3a703590dc60d783a7078608541e082ad067e12a21b4c3690a2e1234151c2a30b950da60d8851685170a2c1e183c1055a0cfc2c5435b867e11420d3c181012e069c0074041808210cc0b042318462077a151c2bb0545017602d805c86a70d64085831c86a3190413982050b190b9e173820507e1017602e82de827706c409d434582ce013a0f8c1f1094d0cae0d8848d069e0e8c1d283c7057607f20d6c1ad091904de00b8499098204da186c2bb08b90c2e28882050a09008e011827285ff008c334414d829a183217ec4c10931030e15582b70b1502fe06180bf01450afe0da8359057a0f620ffc0d109fd038e1d581ed061502ee05280a90176017c07141fd801e0024008801283db07fc0fe8227001e00440f642a9856a0d4c31042a586ce013a136c3c3068a0ab4254424587420f4a121c10b0d2d03b6134830d060e03b41c682f7001e089c00483ea80cb041c17a85f28097012c03240b9809602e211fc04b07dd08ae025835a82cb012c0b2400980960022007c04b001d004602580108443012c31a421f80960bfa027c04b009d038602580e0837304140ab416b835e182a0a9c369069614b20a0c2dd04560b7a09ec2b905520ad40a941378372077a093c2c3054903fe102826c8097012c11f824506e1013608281408097012c0b4866c8097148c07f859f065a15a4026804b04860914336812702b6074c09b813c827f11340ae815f07fd04f61ec85a2826f0f7409e40ff843e08842cd80ff0ad215540db81790a7a03e42ea40ff8a7a0e9c07c856901fe05c42ec81bf0b89049e2b481370cda056c093813d84fe17a4321413787ba049e2d183ad0801030617c80c082030acc1e140ff848a090c1e985a28183040418440a784f207ba04cc1dd0bd2186a032c0990356003409380c102d604f403280ff026e04fc04980a68463184c2e9413d824e04f20b5c0990356003409380c1033e024c0b5813d86a204f204cc1ab001a001c04c8127018200441f380930462003400380990682004211bc3dd0c8507562fc8088814f08dc05340c1801a001c04c81ab0076030424e4137801a05ac15f40ef87ca0632060c127001a001c04c81ab02fe00ec01a80110c6a0bf41f383af018207540778159026e0caa118c16b0279088e1d08215878208dc1e14099835602641d882230c61021e186837704620854043423386ea08cc1b94141807205020a6c3cf029a0f2a1f3c3af09610cf619e8308824b049409c41a3876202640d1432986520f9a26cc1bf0b710ef62f884d908a50cd619a82970779135e1a4833d0b2d12ce0da81b707ae0eb400b4263813202a2116c3f905520efa0f2c1e50459084e03c826282a30d240a84029805e084a013c02700520c72116c23b045912be161868c893f0f8424f444f8476113a24ec17f09c1055e1a8815687eb0c7c1fa449987be19c223fc3470c490da61a7847e85f70bec1b4445d8b46002422e4267851a099a1c1c18d08960e0a131c29f04c5092e1f484648427092c06b82130afe02320d3c129034d11860db84de88bb168c008800f08b911161f0829308810c16175831f060910b616185ea836711cc24c81b304e107be01481ee8843021424244138356025c05442e7863e104a172c32f0ab5019e17382e500cd0c4e10283f1062503160628206883f17342f3866a881f025c259435b8c9607fc1ad82f7056e0aac004435b8c9602141c5826a838307041ad83cc8803091412183d2811f0f7c317402d80f600b40474155859a0eac1eb41538a12118205cc0b90c9d03be0a9815501dd0fbe008800f0012089c0c183ea865f0e5419783b687730dec1db42a181ea0fa2145c2bb069a0f120abc1690ca502c61b283d3018a) (q (ReplayFast.packedGroup 6 0xb34122836706da0384174400f801e151c0088676801f003c013801100e5009e053836508ee009c0d2831d0b8e03f61c28113044202c40e9400f8022003c13c8072801f0044007807380e602ce33b8540801f0044010867705aa13ec26a85390a8a1994059847d002e112c1d6818d01fe05bc0e7822101c2003c1e885c681670e641298179031a17ac1c18443089208ec0f5841b0b9a10640cb819905fe02ca075c3b9031901ce1f08072801f003c15385e481670a0c059832501d60944240865b04c901ce00880d9093e077c1bd8462801f0f4c1b1800f05620932008c021002201cc067807d0a9101ce00880210a2a03f412980730b7a06d42a4807f020206bc0108011051104060fd83c3042a0a34156865f08ba05bc0b983290abd03f6129802100e600442de81fb07820efc0d7828d0a92157c03f81730cbd00460398011036e02d2008c1bf0021016e1a682bb0c41004600881b5036e14c402d8541004207ec1eb82bd0c8a01e427d81af026e0ab407e405b804207ec1eb82bd0c8211f41fb805b020213ea007c227001d00460398546801f003c00840fd84460f04251858a816b0e841d6855c80e70084039854900fe094c05a84450b4213d40dd817104ba197c21a843d052211cc20886410112094406a8486816b02d407e40ff82aa0f5c1ea82bd06ca0d8c2a2858b04f214e407f8475092a0544196834907ea150a0a8c4d5058101ce0db8073002e0eb40da815106f60de40be83e1076a150403f865e82fb0dec1eb817d057a150406c829307e505460398017075a05441f081bf0a8105460398017075a06d40a881bf82e205f628f825c82a308742a040fd815e1a2a039c017075a01cc1bd8379072a0e5c0da83d707aa055415e836301fa08a40a8858b03b201fc34540fd836a0f5c15e81bb037a0b1c15180fc82a308a414e84410b1503f6320847d087e112c12e86510a76054203ec07f03aa0972039c1bb002e0eb415281d9036a0f541b283d7059e0af40de81bf049e01440be81bf02ca138c19683bb05220a741298641003e1a2c23a807f00e601f429d85350a8a0bc407e83fe854b06d400b83ad07ae0af415283b7065a0b04163c4d500fe190417185d2837f135403f81be85830f5c167824f02ca138a152c1b507ae0af40be42a380a2093a0bec17d09690a260db855e849f0f5c1ea82cf0549087606c82930a0612da0fec46b081506fe129868a82fb11cc32041518a6a183209dc24f0971049e1a3821f06860b0208ec3e902ea03cc0c240fd82fa0ff2010c021037e03f425782c6811f0b0c047402184ee0082084c52b00960424233411788a611542f085e70c72063207ec2790041023e093818d054616fa010c021037e03f40f78151011e045c00b826905120f2410e81fd0ce604ec15c850c822f07bc12f83a704d219cc0a2828d0512047432e811703be114c22c848f0c0e16c4100c205028d054601081bf01fa023c100801705de0f7c2a0817305ee0542177c2ef02e6054410e82f78b5e0cac0c68527088603e42e185d885df15dc2a0420184be0514144815182a204761ef811c82a30e3408ec13b0a19045e29c838d0b1d023e13a8021837e03f41e481ef0042023c08e82c1068e04ac00d821f022e080434281508277033c03b836e823b0084047853f0b4e0bbc285817b002e05cc0c684430b86106c2ed863f01e203e408e852502d20d3c09d42ef80ee189a134c47f06c209a434481ec85db09a432341fd870a0e8c1d2815103f9023e047853e85930da427d42c780421692080c1af020109fe19c833308d108f61d784cc814700d405184ec84630d24183421d85fa17c20f2c1070be5051e2f08473059103f616380fd028e09d40f241e9819e01dc11841478b660f7c0df838c81fb0b1c10e839307ba051c0df81e901f908761c983dd037e07a413f823d099205c410e41e983d207ac0b8838284ff0b54176414787260f7411e8599098e03640a340fd84fe03f2176c3dd01f9008e04180850025007e00f863b00450b2634a818c858f079413a82898a8206fc257427f85860ef20f2c1e5004216ac1ee80210af2165404782d5037e03f20fbc2f706790796010853e834f00ec15b817785560422008c00900220faa07ec67701f9054e1478518815706ac055414b83560c9a069c3e101a505160b58370827f06c41aa41098356069a05dc30102a502661a384d6810305dc0c3405b819e14da010c0bb0042016c040812b0d22151405381170d09020634880bb0042016c2a3854507ba0e4c0df80a70d0a051408b84b5070e18da02dc691061e008418080bb0792097c02d86790582087c084815104f2080202dc0bb027e151c269853500b50086010808080d3174c1fd865880431a4405d8021027e14d426981bf04a6070427d817b002e0e740bc8111013217ac22182ef058e0b2420d85cd03321964034807d06b904fe13c8538813305e41c14021804202062a183c909b219da010c0bb05aa0084129854700fe06fc0b8813f031a17ac1c1808108860bb40f240218d220c8405d8545037e14ec269853507260f7413c853903de07dc1a98641058e0b240108098828b17843048288813306fc1c983dd0132114c22a85e10c12179c20f8191079a0cbc14e814a813306fc1c983dd04fe077c0a28098864302ec269853504f2016c29c413f82e2) (ReplayFast.packedGroup 6 0x3d41f4843104ea149c06c846f06b6023402b816104fa00fc0a1835d0329001e1d980ba800b009c05882b902d6005c04c8007036e05e400c80d907420ae41df816b04ee016c19f823f04b20254256846f06de11240ad806d0822193404682030056001200cc3a100e60bda003c3a1057205ac04c8179036e0efc13a854101b20634237844902b61044044808d04ee016c19f806d005608fc326825904060254002c005000e006c0c1811b071e006416981d30c3d02c600780270a7e02c405a85d70b4d02d600783a10ce6016c1a382ad0952058c1b1811906e502c61d081b5036e005c0d78137042a0f0415684a3095102661d086728093061c038811c804f009c06c80490a5a145c1f080a5009214b4013851707c2036404bc00f0a4a00c423e81b7002e0eb40da827709660f5429082bd06ca09cc102852a8093009c00f85470092025c2eb85b6812f151c0b884f10b0a167400785ab01b206341b784430892178403d85c3082210642298277011a076c2c881ef005e057433385bb040a09cc162846d01e61762024c00f0b5606d40db8017016a01242db80f90bb210d42398058809308ac024817f01820be42ff80988093126c12d80830302025c2a7823d035201240124059836e02d40da827709660f542c882bd06ca09cc10285ba806305c422d843f07ee112c0f185d9011a063c0ad80f10761007e06c83e1003e077c22984550bc2179c0188059095a02c42a1405987c203640ef84530bc209dc0f78667095a00de29c82010a8900c61f080d903be114c2f0800f095a14fa00fc037002b06dc00b83ad037a06ec0da83e101b209dc25983d5057a0d9400f80150422036c018820b0bbe114c22a845908e6170c2478273047201640f380e0806305c40dd81bd002a0f8406c815b02be00c42e185d901e204c41db837904de11f41fb844b011a0ec40c7403188ea102c24582730112023411c82df00f600c206dc3e10a7614d429c8545040a054c139847d08e6116c244814101b500561f080d9096a12fc25e847308b60fdc247827304160224046823905be057c00a8031841a00c201bc00f0b2a13942bc853f006e019a058c33701d5019e1f080d9041611542e185e70bb2174c10880f301ee01c41f480010ab60e5c13f85c9052e17f201bc1bd0376057c0a785ef01c1009e01b80d50192019c00b81b702f2009c2d9857d0b3213a429383990a8212b422185c30836038408f8196804f003c0628275036e003c013853e80cf003c03385ab04ea16ca033c00f018a003c1d681930792032406f81d9014e05c403385a50afa13a413b858f03de12b426f8443089201c403d85c3083217dc08e85af0906199c2d882050161019e00780a704ea009e007857909ca0f2413c80270b1a16a4256820509be110c224807100f6170c20c811d06a209c4241806681bf03a42be859909d2150406f817109d216642be800f0b4a035406481b50376038421a843b0bc211cc24b83d501f609dc1b285af0b1e16c419b80f9060903ee00785a509660af413b81ef0b1e063c139810b040a1a142d840e18bb203cc07040e981d209d4007859509ca15e429f80df895a137c22185e100e201ec2e180de81d30354064800f036a06ec0eb84b307aa09d42ca84e50a7e0ffc0b8842501f6169c19b80f90bee10d421d84390bc210ac25d818f02660844074812281f70b3c0aa836706c61844254816d0692138a070c5d901ee11b206fc453023a07740ae836a816309c413980678502094201bc067002e003c06281b702f200dc2d983990a8211bc25684430b8602c201bc00f018a00dc13c8391001e029c13a8179036e003c2c680270b52081423784ad028e110c21a80b188361764097819680cf0eb400780c5006e15042d284eb0afa166427482770b1e07bc03385b106ca02c433382fb07a6081c0b2821b06ae0dca033c171040a19d4038807b01be12b40a384470892102421a8453080a106404685d903b6019c13940df837606f425982bd04e611f421f83f7023a0234017835e806f09d4007853f006e003c13c80270b1a16a410284ad028e111c2248409086a114c2028419011a17640ed835100cf09c401580f102b60af41be811b09fa0f4a01bc00f036a12cc1ea8155057a0b3c1b3836306ca184425485a902da00dc13c806706a200ac307847c818b149413a8526816707542e940a78a7e09d42a040a588e2077a051c0fb05410256168809480f3013c07081670145017e054805f014900ce02586830342068c24281290372162a00ec033020a0072008c07f025603c42618673068e087c133400f8042003c00886770a91003e053800f002202cc14a8079002202cc0fe862c814f008405381fb001e097c13c80c5024e004433b85390382150a053c00f0022029c33b8546818b0d3415740a784a6084a007c0110cee003a039c2b30c4205ec02d833f00e608fc06f82cd02aa09140ac81d280e70acc310817b00b60cfc11f82cd0bf60912007c00f09f6016c0398541004207ec11b82c9035e14c405382ad047e0d8c19d80c507a9029e0bc802101b207ec00886210cf20cfc2c580ff06ca063423785e102ba057c22980a703bd03fe1e982bd0bd5029e13e81790a6a134c29d854505d6094c0c685eb0706110c16b82c5073e17340fc826080e7003c27d82b30c42135402d833f0b16)))) (q (q (ReplayFast.packedGroup 6 0x15940f7803f0ae20bd418c831b06b2042c33f8605031d00fe04781c903960b0c0b88393040a09cc23e8601087e112c26280e1031e19fc1888028807b05cc2fb403b8096008c042849080730084007c00f0b5900d603f80770ad60ae427f4033887212ec21a860907260f6c3218403042208bc14782d9029900c6108855a8047020c01d401584a605c403f807d0cee022c32f80af00aa0a7c06e4013837a19ea003c00701ee062a002c013000a005400ec1ad07420f241a781690c4208b41b982b506c608fa00ac00f07420054024850a802b06c409f826d0781004e00a8005003a00c4012827703de05a40098171002e04b40db8023013600cc27985b30b6e164406c84ad0886170c0c280f100b616ec013c1a5008a009a019c1b7073200cc1f0857d09d216bc25684610886112403d80710b86106c20c803d030a066406480f5008500ce1cc81b700ea032406a80d9095a118422185e100f601c42e1841b08a606140cb81dd0286139a018c2750039004e009801d04ea09dc011c01503de1974007802300ee144c01f83e1014a00c40da84b308fa069402c402582d2041c0f2834b00ca0be41bb808700c6011c08a8616804719740594013803a0054002804b04ea008c0d58169002600260828039009a055c01283410011004e00a80050356007413a80330096008c01d801304ee00d424d403b835606040d3403587c20364002812d02e200d407885d9086a10f421c85e1091e115c328823903be082c06681bb0966010415e805c806b05a40f781ab0096055c101803504d60e2c12d847708be090402d8466806b06ac0ab816903de012c09682ab02ee117c120805b014a04240da81a4806705a408380610696021a009c2750356004c01c8025020a05a40ab806b009900961558262802706ac025802500260adc0c0803a8047008c06c806d016500960d5804b0046004c0c081770075005600e8015002e01bc2a34015809e01b400e8005001e0eb42a3802509f600540da80350a820f8414d8032806b0b54053401584ea00542a04033822e034a00ac29b07c2033c13b853903de0f5c0d282bd0a8a0b7410280150911009626a83ad009606ac01981d1044200940b3803500a204e4082840f090901460d581290336030c02f404f803a151c0298079036a0014096800f039e0744269853b09aa013c02880a701b20f840f080890812178423985c105160642029c01d00a601e600b806f84ea15040db817901b20f8432a4053803a001409683ad09a614ec01984fb019e09d42a083e10c5a0a6c204840b081a1784239841708ae170405080d303c6014c0dd80408067135402581ab0d0601bc03c803303e202ac0828039024a02a40ce80b9027101e626a804b03561a0c06182250252041401c819f02720494049834480df012c0d586830841007604b806d001e16ac2bc84e5000a04b404a807700f601c40b8850b003a005c1cc81b7095a110c22485c3083610642ec81970332039c01e80c9008701bc1ae403d836e12b422185c30bb205c41cc841b032e039c1f48427017a10bc0cc846f028604840b08217007a0d7200ec00f009606ac02180c701b2169400e814b039e074423d8003020a01e2021c00f0b5602540d5800f013212b4052844307c2170c2d285d901e200740e781d100f2010c308401d875a00741eb40998356012c1d681b509661a0c23d8039003a026405f820681330a1c131401d80960eb40d5868308f6041401c812502aa0b3c3088039020a059c203801d09da08d42554097812a025c06c80b2812f0014007809508c2005c2e984350bc212b40da85a509660b3c05983ad001e031c067850b0356012c341847b020a00e4092861102ce04ea04ac00f0a7d01d60db80a480df0a14141826e80b7081418f8015062a1024085839b011900de15e8272803f07b4118401588e6051c13982bd0965001600a8005001e007c01b851700e6031201bc04900b609dc0f78067019e0f241d0807309a614ec29a85390a8600dc204842908a61224249862d011a01b403a806f005600bc04a81db02b6057404b854506ca0d8418e837304660dd41e9810b065a162c12382bd032209f432682db089207d414c809f08320fb4139860d041e0c0a04bc06f00ea0bac18f8205062a042c086811b00020fa407884a506be0b14139831308fa0b2c05b83310646027409a40958a6a14ec26981b5037606f4259861f07fe0af42a280bd021a0b9a01bc53903de17842398095006e090c0c84095836a12cc30f82bd07021512039c07702e21744316406785520e841e48347013208b4076405b801e016a024c0cf001e012429f401f801e142c27c827709f6007c2878693086a178423984ad036a12cc30f8059857a0c2c139401f868e0264176813c802b0014007807301b200542d585130a8e01dc1b7862d0c76016200ac00500e603641f08015003e145c04b81e8803f001400f8072802b0364002800f0a161404265850709f213ec0b88067002a057c0774073801e00fc02dc0a700ee174c21e8411019e0222024c077016500fe28582750a19009e1b281a508ee03f418e401b870a038a00cc47d08f2112c202818f06fe0c5a003c1750091001604d800f004e0e840028525099e147428b82b902d605c41df8017036e001c29484ad08c2110c224807b00e2170c20d84110bb2) (q (ReplayFast.packedGroup 5 0x15b2005c56d000a16d2001c1f3001a000c00580150922008427b4015801a000c005800509210046051818a801301c404040018a6600040248564800314cc26d85670ac208240f780110ae600242b780150ada09ec012851b005215d43338571040a00042a58019036a070c0e2801b086a11cc13982bd07ae0cec1c283ab003e161a00dc5d901c203c401781f70812006c239803707ad00661cc8171095a137c0a38443089201dc038807b086a106c20c811d033209cc12b8415058a0242000c6670ae2081426d85670ac2064c011807100f600642568147089210d425a84190bb20474139827104ae03cc1bc8001006209fc16b83ba80330eb42b0856709b6064c011807b00e2199c2b88205036a00741ea83d706b20af4139847d003210fc1fb810d0bb2047401780bd01e2009a014c3db007d009e0da84dd09b6159c12a8575075a199c1ea83d70ae20d6415e820504e611f400c83f70216043c046835f005602b40b2811a803b06d40b884db0ace158406580d7003a176407080f1039205240fb8575031e006c333844907ae15c420c82bd0701008e0b880b30ba6137c06580d7003b10d401985e10bba073200ac17109b6159c16a82750ad601fc05985d309be022c00a8055015e10d420e85e10bba0e22004c533002208240f7801d004e002413a80690ad500262b9820903de15b413d804700460022013c54b004e18cc26f402382e2008c2ba83db0611009e26e854b004e17b42b88435040a0c7c01d401d8a6600442b9820903de05c426e84db0ace158403f807700e201ec2b584ff04ea15b400e8575004600242a583990052110c22485c30836104420c818501ea0fa401784650332009c2b8820504e6095c162835c805f00bc06b808c805305c426d85670ac212b40c781b5034a15c4102831f021a00a4125402382e203e42fb8337086a10ec2f08497095a0c140da81a50ae1007603f856b04ea15b403b84ff02e20f6c2bb854b06120022008c533003a15d4008856b04ea15b4011856f009601dc01a84ff028a15ec2a5851b007a1344088404b8166137c06881c709fe05142a540238a6600742ba80110ad609d42b682c3041207bc1348571040a09cc23e83f7089604442a583a702d6008c33940118412097c03f867700d209ec0e3856f0a960e9c008401d874205c40df856b009610d4033856f0bee007428d404b87421784239818d036a0f5c30f82bd070215c2024c27704f20862011c0350045002628d86150011011e0ff80b2807711cc0a381b3057e09ca011c62d09fd002602581ab004600ec0048490808b0be42f940438bde17da01fc27702e20e4c26d85670ac2) (ReplayFast.packedGroup 3 0x1400580388037007c19a8026801b115422b84590b86179c206848f0012158c108802d001a047400d402580560092002c00500010096022802480670794012403183560092017c5b9004215ba015c103004900a60148549004214ca014c0050a65009e1ca83970035009628d8021000a14ba00cc15f02ba0062011c0e505e5003e2ba80230572003a011c023067e0fe41df4023804615ec2978025004615240c485b901f215d42a4855f02e616042ec4025826e008e156830c802b0054020401f802a0b9200ec015029d006e00a843680330d7c00ac567004200142d0400b84ea002a006c249052e0b82005c00b0042))) (q (ReplayFast.packedGroup 2 0x17d40da80d907c2078c008802f0b1213d401c822b002606dc00b80070066009401883850d06000a003c15f003200742f780068023002c00080050042003c0008021005216f41f080d90b1213d405280b300e2004422a840b03c6023402b81bd037605c400a8043003900461f085c30bce004400d400b8002) (q (ReplayFast.packedGroup 1 0x4010800f0b7a0f8406c80390b1213d4014800308a611542f085c3001217642e9807b04ee164c006802307c5000e014800b00020084002800f0b7a) (ReplayFast.packedGroup 0 0x1400580010042000c28a80730051000e00280110016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724140 : (runProg 5 (evenMask 217) (s1724140,get4 s1724140 0) p1724140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h28 h30 h43 h44 h58 h76 h84 h120 h122 h123 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u116 := (R u124 (R u120 (R u84 Z2691 84) 120) 124)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u43 (R u27 Z3015 27) 43) 57)
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u124 (R u92 (R u84 Z1435 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1438 84) 92) 124)
  have good : Claims4 f s1724140 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1760,Z3385,(R (R u1 Z18 1) u5 5)⟩,⟨Z459,(R u37 Z2287 37),Z3752,Z459⟩,⟨(R u84 Z894 84),Z2541,Z3966,(R u84 Z894 84)⟩,⟨(R u121 Z1280 121),(R u57 Z2928 57),Z4092,(R u121 Z1280 121)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u101 Z1896 101),Z3500,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z678 u30 30),Z2351,Z3820,(R Z678 u30 30)⟩,⟨(R Z1046 u5 5),(R u37 Z2703 37),Z4005,(R Z1046 u5 5)⟩,⟨Z1495,(R u121 Z3132 121),Z4130,Z1495⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 (R u71 Z1997 71) 101),Z3572,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z745 71),Z2385,Z3880,(R u71 Z745 71)⟩,⟨Z1128,(R u120 Z2783 120),(R Z4027 u90 90),Z1128⟩,⟨Z1562,(R (R Z3206 u122 122) u128 128),Z1562,Z1562⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z2138 u44 44) u58 58),Z3663,(R u71 Z364 71)⟩,⟨Z799,(R Z2461 u44 44),Z3916,Z799⟩,⟨(R (R Z1205 u20 20) u56 56),(R u120 Z2833 120),(R Z4065 u96 96),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z1631 u28 28),Z3280,(R Z1631 u28 28),(R Z1631 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1818,Z3432,(R u65 Z23 65)⟩,⟨(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44),(R u101 Z2310 101),Z3758,(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44)⟩,⟨(R u84 Z906 84),(R (R Z2589 u116 116) u122 122),Z3970,(R u84 Z906 84)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u121 Z2941 121),Z4101,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1905,Z3527,(R u71 (R u65 Z127 65) 71)⟩,⟨Z703,Z2361,Z3835,Z703⟩,⟨Z1058,(R u101 Z2736 101),Z4011,Z1058⟩,⟨Z1499,(R u121 Z3142 121),Z4135,Z1499⟩⟩,⟨⟨(R u71 Z330 71),Z2022,Z3578,(R u71 Z330 71)⟩,⟨(R u12 Z764 12),(R u43 Z2401 43),Z3886,(R u12 Z764 12)⟩,⟨(R u7 Z1146 7),(R u120 Z2791 120),(R Z4033 u90 90),(R u7 Z1146 7)⟩,⟨(R u27 Z1571 27),Z3211,(R u27 Z1571 27),(R u27 Z1571 27)⟩⟩,⟨⟨(R u1 Z392 1),(R u108 Z2154 108),Z3670,(R u1 Z392 1)⟩,⟨(R u1 Z823 1),(R Z2485 u128 128),Z3925,(R u1 Z823 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z2843,(R Z4069 u96 96),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3322,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1831,Z3437,(R u65 Z33 65)⟩,⟨(R Z621 u5 5),Z2335,Z3763,(R Z621 u5 5)⟩,⟨(R Z940 u20 20),Z2601,Z3975,(R Z940 u20 20)⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z3105,Z4112,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨(R Z164 u20 20),(R u101 Z1932 101),Z3547,(R Z164 u20 20)⟩,⟨(R u7 Z714 7),Z2370,Z3866,(R u7 Z714 7)⟩,⟨Z1089,Z2760,(R Z4018 u90 90),Z1089⟩,⟨Z1546,(R u121 Z3150 121),Z4148,Z1546⟩⟩,⟨⟨Z334,Z2059,Z3613,Z334⟩,⟨(R u12 Z771 12),Z2424,Z3902,(R u12 Z771 12)⟩,⟨(R u71 Z1165 71),(R u120 Z2795 120),Z4053,(R u71 Z1165 71)⟩,⟨Z1595,Z3257,Z1595,Z1595⟩⟩,⟨⟨(R u12 Z443 12),(R (R (R u43 (R Z2194 u11 11) 43) u44 44) u59 59),Z3715,(R u12 Z443 12)⟩,⟨Z864,(R u57 Z2499 57),Z3935,Z864⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R Z4074 u96 96),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3331,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 (R Z1888 u5 5) 37),Z3465,(R u1 Z39 1)⟩,⟨Z635,Z2344,Z3784,Z635⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z2641 u116 116) u123 123),Z4001,(R u92 (R u84 Z1007 84) 92)⟩,⟨(R Z1470 u30 30),(R u57 Z3112 57),Z4118,(R Z1470 u30 30)⟩⟩,⟨⟨Z290,(R u37 (R u7 Z1962 7) 37),Z3566,Z290⟩,⟨(R u71 Z733 71),Z2374,Z3875,(R u71 Z733 71)⟩,⟨Z1123,Z2773,(R Z4022 u90 90),Z1123⟩,⟨Z1557,(R (R Z3181 u30 30) u58 58),Z4157,Z1557⟩⟩,⟨⟨(R u7 Z341 7),(R u121 Z2096 121),Z3618,(R u7 Z341 7)⟩,⟨(R u12 Z777 12),Z2439,Z3908,(R u12 Z777 12)⟩,⟨(R u71 Z1175 71),Z2806,Z4058,(R u71 Z1175 71)⟩,⟨Z1616,(R (R Z3262 u123 123) u128 128),Z1616,Z1616⟩⟩,⟨⟨(R u12 Z453 12),(R u124 (R u108 Z2266 108) 124),Z3721,(R u12 Z453 12)⟩,⟨Z882,(R u121 Z2523 121),Z3961,Z882⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u57 Z2924 57),Z4085,(R u57 (R u27 Z1248 27) 57)⟩,⟨Z1729,Z3341,Z1729,Z1729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1761,Z3386,(R u65 Z19 65)⟩,⟨Z473,(R u37 Z2291 37),Z3753,Z473⟩,⟨Z897,(R Z2562 u58 58),Z3967,Z897⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4094,(R (R Z1282 u90 90) u91 91)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u101 Z1898 101),Z3501,(R u7 (R u1 Z101 1) 7)⟩,⟨Z699,Z2353,Z3823,Z699⟩,⟨(R Z1049 u5 5),(R u37 Z2716 37),Z4007,(R Z1049 u5 5)⟩,⟨Z1496,(R u121 Z3136 121),Z4131,Z1496⟩⟩,⟨⟨(R u71 Z319 71),(R u101 (R u71 Z1999 71) 101),Z3574,(R u71 Z319 71)⟩,⟨(R u71 Z746 71),(R u43 Z2388 43),Z3881,(R u71 Z746 71)⟩,⟨(R u7 Z1132 7),Z2784,(R Z4028 u90 90),(R u7 Z1132 7)⟩,⟨(R u27 Z1564 27),(R (R Z3207 u122 122) u128 128),(R u27 Z1564 27),(R u27 Z1564 27)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z2140 u44 44) u58 58),Z3665,(R u71 Z367 71)⟩,⟨(R (R Z809 u76 76) u96 96),(R u108 Z2462 108),Z3920,(R (R Z809 u76 76) u96 96)⟩,⟨(R u84 Z1209 84),(R u120 Z2834 120),(R Z4066 u96 96),(R u84 Z1209 84)⟩,⟨(R (R Z1632 u28 28) u30 30),Z3317,(R (R Z1632 u28 28) u30 30),(R (R Z1632 u28 28) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1822,Z3433,(R u65 Z25 65)⟩,⟨(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44),Z2325,Z3759,(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44)⟩,⟨Z917,(R (R Z2591 u116 116) u122 122),Z3971,Z917⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 Z2942 121),Z4102,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z141,(R u37 Z1907 37),Z3531,Z141⟩,⟨Z704,Z2362,Z3841,Z704⟩,⟨(R Z1072 u69 69),Z2748,Z4012,(R Z1072 u69 69)⟩,⟨Z1534,(R u121 Z3143 121),Z4138,Z1534⟩⟩,⟨⟨(R u71 Z331 71),Z2029,Z3579,(R u71 Z331 71)⟩,⟨(R u12 Z765 12),Z2406,Z3897,(R u12 Z765 12)⟩,⟨(R u7 Z1148 7),(R u120 Z2792 120),(R Z4050 u96 96),(R u7 Z1148 7)⟩,⟨(R u27 Z1572 27),(R Z3232 u59 59),(R u27 Z1572 27),(R u27 Z1572 27)⟩⟩,⟨⟨Z436,(R Z2168 u122 122),Z3708,Z436⟩,⟨(R u1 Z830 1),(R u57 Z2490 57),Z3926,(R u1 Z830 1)⟩,⟨(R u120 Z1224 120),Z2858,(R Z4070 u96 96),(R u120 Z1224 120)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3324,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1843 u44 44),Z3439,(R (R u65 Z34 65) u69 69)⟩,⟨Z628,Z2341,Z3775,Z628⟩,⟨(R u84 Z950 84),(R Z2615 u59 59),Z3978,(R u84 Z950 84)⟩,⟨Z1447,(R u57 Z3106 57),Z4113,Z1447⟩⟩,⟨⟨(R u84 Z179 84),(R u101 Z1934 101),Z3550,(R u84 Z179 84)⟩,⟨(R u7 Z720 7),Z2371,Z3868,(R u7 Z720 7)⟩,⟨(R Z1098 u30 30),Z2762,(R (R Z4019 u90 90) u96 96),(R Z1098 u30 30)⟩,⟨(R (R Z1547 u90 90) u96 96),Z3158,Z4151,(R (R Z1547 u90 90) u96 96)⟩⟩,⟨⟨(R u7 Z337 7),(R u57 (R u43 Z2067 43) 57),Z3614,(R u7 Z337 7)⟩,⟨Z774,(R Z2430 u107 107),(R Z3903 u90 90),Z774⟩,⟨(R u71 Z1169 71),Z2796,Z4054,(R u71 Z1169 71)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z3258 u123 123) u128 128),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩⟩,⟨⟨(R u12 Z444 12),(R (R (R u43 (R Z2195 u11 11) 43) u44 44) u59 59),Z3716,(R u12 Z444 12)⟩,⟨Z869,(R u57 Z2503 57),Z3936,Z869⟩,⟨(R u57 Z1242 57),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R Z4077 u96 96),(R u57 Z1242 57)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3333,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1891 101),Z3467,(R u65 Z71 65)⟩,⟨Z652,Z2345,Z3789,Z652⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z2644 u116 116) u123 123),(R Z4002 u96 96),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1487,(R u57 Z3116 57),Z4121,Z1487⟩⟩,⟨⟨Z293,(R u37 (R u7 Z1973 7) 37),Z3568,Z293⟩,⟨(R u71 Z736 71),Z2375,Z3876,(R u71 Z736 71)⟩,⟨Z1124,(R Z2776 u56 56),(R Z4023 u90 90),Z1124⟩,⟨(R u27 Z1558 27),(R (R Z3183 u30 30) u58 58),Z4160,(R u27 Z1558 27)⟩⟩,⟨⟨(R u7 Z342 7),(R u121 Z2100 121),Z3619,(R u7 Z342 7)⟩,⟨Z778,(R Z2457 u44 44),(R Z3909 u96 96),Z778⟩,⟨Z1182,Z2824,Z4059,Z1182⟩,⟨(R (R Z1627 u28 28) u30 30),Z3267,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩⟩,⟨⟨(R u12 Z454 12),(R u108 (R (R Z2271 u76 76) u107 107) 108),Z3722,(R u12 Z454 12)⟩,⟨Z884,(R u121 Z2525 121),(R Z3962 u90 90),Z884⟩,⟨(R u57 (R u27 Z1250 27) 57),(R u57 Z2925 57),Z4086,(R u57 (R u27 Z1250 27) 57)⟩,⟨Z1750,Z3351,Z1750,Z1750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u43 Z1773 43),Z3388,(R u65 Z21 65)⟩,⟨Z484,(R u37 Z2294 37),Z3756,Z484⟩,⟨(R u84 Z902 84),(R Z2563 u58 58),Z3968,(R u84 Z902 84)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 Z2939 121),Z4099,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 Z1899 101),Z3519,(R u71 (R u65 Z125 65) 71)⟩,⟨Z701,Z2358,Z3825,Z701⟩,⟨Z1051,(R u37 Z2719 37),Z4008,Z1051⟩,⟨Z1497,(R u121 Z3137 121),Z4133,Z1497⟩⟩,⟨⟨(R u71 Z320 71),(R u101 (R u71 Z2000 71) 101),Z3575,(R u71 Z320 71)⟩,⟨(R u71 Z751 71),(R u43 Z2389 43),Z3883,(R u71 Z751 71)⟩,⟨(R u7 Z1135 7),Z2788,(R Z4029 u90 90),(R u7 Z1135 7)⟩,⟨(R u27 Z1565 27),(R Z3209 u122 122),(R u27 Z1565 27),(R u27 Z1565 27)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z2141 u44 44) u58 58),Z3666,(R u71 Z368 71)⟩,⟨(R u1 Z814 1),(R u108 Z2466 108),Z3921,(R u1 Z814 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R u120 Z2837 120),(R Z4067 u96 96),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3319,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1825,Z3434,(R u65 Z26 65)⟩,⟨(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44),Z2329,Z3760,(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44)⟩,⟨(R u27 Z932 27),(R (R Z2593 u116 116) u122 122),Z3973,(R u27 Z932 27)⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R u121 Z2943 121),Z4105,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u12 Z156 12),(R u37 Z1910 37),Z3545,(R u12 Z156 12)⟩,⟨Z705,Z2365,Z3854,Z705⟩,⟨Z1076,Z2753,Z4015,Z1076⟩,⟨Z1535,(R u121 Z3144 121),Z4139,Z1535⟩⟩,⟨⟨(R u71 Z332 71),(R u120 Z2051 120),Z3591,(R u71 Z332 71)⟩,⟨Z768,Z2411,Z3898,Z768⟩,⟨(R u7 Z1149 7),(R u120 Z2793 120),Z4051,(R u7 Z1149 7)⟩,⟨Z1577,(R Z3233 u59 59),Z1577,Z1577⟩⟩,⟨⟨Z440,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3710,Z440⟩,⟨(R u65 Z847 65),(R u57 Z2493 57),Z3928,(R u65 Z847 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u120 Z2888 120),(R Z4072 u96 96),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3327,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u108 Z1855 108),Z3445,(R u1 Z37 1)⟩,⟨Z629,Z2342,Z3776,Z629⟩,⟨(R Z969 u91 91),(R Z2618 u59 59),Z3979,(R Z969 u91 91)⟩,⟨(R Z1468 u30 30),(R u57 Z3110 57),Z4114,(R Z1468 u30 30)⟩⟩,⟨⟨Z287,(R u101 Z1937 101),Z3563,Z287⟩,⟨(R u7 Z725 7),Z2372,Z3873,(R u7 Z725 7)⟩,⟨(R Z1101 u30 30),Z2770,(R Z4020 u90 90),(R Z1101 u30 30)⟩,⟨Z1553,Z3161,Z4152,Z1553⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z2070 57),Z3615,(R u7 Z339 7)⟩,⟨(R u12 Z775 12),Z2435,(R Z3904 u90 90),(R u12 Z775 12)⟩,⟨(R u71 Z1172 71),Z2799,Z4055,(R u71 Z1172 71)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z3259 u123 123) u128 128),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩⟩,⟨⟨(R u12 Z451 12),(R u124 (R u108 Z2261 108) 124),Z3718,(R u12 Z451 12)⟩,⟨Z873,(R u121 Z2516 121),Z3937,Z873⟩,⟨(R u57 Z1244 57),(R (R u120 (R Z2910 u116 116) 120) u128 128),(R Z4078 u96 96),(R u57 Z1244 57)⟩,⟨Z1712,Z3337,Z1712,Z1712⟩⟩⟩,⟨⟨⟨Z87,(R u101 Z1892 101),Z3472,Z87⟩,⟨Z657,Z2346,Z3791,Z657⟩,⟨Z1023,(R (R Z2645 u116 116) u123 123),Z4003,Z1023⟩,⟨Z1490,(R u57 Z3118 57),Z4128,Z1490⟩⟩,⟨⟨(R u7 Z304 7),(R u37 (R u7 Z1974 7) 37),Z3569,(R u7 Z304 7)⟩,⟨(R u71 Z739 71),Z2382,Z3878,(R u71 Z739 71)⟩,⟨Z1126,(R u120 Z2780 120),(R Z4024 u90 90),Z1126⟩,⟨(R u27 Z1559 27),(R (R Z3184 u30 30) u58 58),Z4167,(R u27 Z1559 27)⟩⟩,⟨⟨(R u7 Z344 7),(R u121 Z2109 121),Z3620,(R u7 Z344 7)⟩,⟨Z782,(R Z2458 u44 44),(R Z3910 u96 96),Z782⟩,⟨Z1184,(R Z2829 u56 56),Z4063,Z1184⟩,⟨(R (R Z1628 u28 28) u30 30),Z3268,(R (R Z1628 u28 28) u30 30),(R (R Z1628 u28 28) u30 30)⟩⟩,⟨⟨(R u12 Z455 12),Z2276,Z3724,(R u12 Z455 12)⟩,⟨(R Z887 u20 20),(R u121 Z2532 121),Z3964,(R Z887 u20 20)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u57 Z2926 57),Z4089,(R u57 (R u27 Z1251 27) 57)⟩,⟨Z1755,Z3382,Z1755,Z1755⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1813 u107 107),Z3390,(R u65 Z22 65)⟩,⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R u101 Z2304 101),Z3757,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u84 Z903 84),(R (R Z2588 u116 116) u122 122),Z3969,(R u84 Z903 84)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 Z2940 121),Z4100,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 (R Z1904 u69 69) 101),Z3521,(R u71 (R u65 Z126 65) 71)⟩,⟨Z702,Z2359,Z3830,Z702⟩,⟨Z1054,(R u101 Z2729 101),Z4010,Z1054⟩,⟨Z1498,(R u121 Z3138 121),Z4134,Z1498⟩⟩,⟨⟨(R u71 Z321 71),Z2011,Z3577,(R u71 Z321 71)⟩,⟨Z758,(R u43 Z2394 43),Z3885,Z758⟩,⟨(R u7 Z1139 7),(R u120 Z2790 120),(R Z4032 u90 90),(R u7 Z1139 7)⟩,⟨(R u27 Z1566 27),(R (R Z3210 u122 122) u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩⟩,⟨⟨Z386,(R (R Z2143 u44 44) u58 58),Z3668,Z386⟩,⟨(R u1 Z817 1),(R u108 Z2468 108),Z3922,(R u1 Z817 1)⟩,⟨(R u84 Z1220 84),(R u120 Z2841 120),(R Z4068 u96 96),(R u84 Z1220 84)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3321,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1828,Z3436,(R u65 Z32 65)⟩,⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z2332,Z3762,(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R u27 Z935 27),Z2594,Z3974,(R u27 Z935 27)⟩,⟨(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4107,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u12 Z159 12),(R u37 Z1913 37),Z3546,(R u12 Z159 12)⟩,⟨(R u7 Z713 7),Z2369,Z3861,(R u7 Z713 7)⟩,⟨Z1077,Z2758,Z4016,Z1077⟩,⟨Z1536,(R u121 Z3149 121),Z4147,Z1536⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u120 Z2057 120),Z3610,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u12 Z770 12),Z2418,Z3901,(R u12 Z770 12)⟩,⟨(R u71 Z1163 71),(R u120 Z2794 120),Z4052,(R u71 Z1163 71)⟩,⟨Z1594,(R Z3234 u59 59),Z1594,Z1594⟩⟩,⟨⟨(R u12 Z441 12),(R (R (R u43 (R Z2193 u11 11) 43) u44 44) u59 59),Z3713,(R u12 Z441 12)⟩,⟨Z859,(R u57 Z2497 57),Z3930,Z859⟩,⟨Z1235,(R u120 Z2889 120),(R Z4073 u96 96),Z1235⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3328,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 Z1885 37),Z3452,(R u1 Z38 1)⟩,⟨Z631,Z2343,Z3780,Z631⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z2620 u59 59),(R Z3999 u90 90),(R u92 (R u84 Z998 84) 92)⟩,⟨(R Z1469 u30 30),(R u57 Z3111 57),Z4115,(R Z1469 u30 30)⟩⟩,⟨⟨Z288,(R u101 Z1939 101),Z3564,Z288⟩,⟨(R Z728 u11 11),Z2373,Z3874,(R Z728 u11 11)⟩,⟨Z1121,Z2771,(R Z4021 u90 90),Z1121⟩,⟨(R u27 Z1554 27),(R (R Z3180 u30 30) u58 58),Z4156,(R u27 Z1554 27)⟩⟩,⟨⟨(R u7 Z340 7),(R u57 (R u43 Z2076 43) 57),Z3616,(R u7 Z340 7)⟩,⟨(R u12 Z776 12),Z2438,Z3907,(R u12 Z776 12)⟩,⟨(R u71 Z1174 71),Z2804,Z4056,(R u71 Z1174 71)⟩,⟨Z1614,(R (R Z3260 u123 123) u128 128),Z1614,Z1614⟩⟩,⟨⟨(R u12 Z452 12),(R u124 (R u108 Z2263 108) 124),Z3719,(R u12 Z452 12)⟩,⟨Z881,(R u121 Z2519 121),Z3938,Z881⟩,⟨(R u57 Z1245 57),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4080,(R u57 Z1245 57)⟩,⟨Z1726,Z3339,Z1726,Z1726⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u101 Z1895 101),Z3488,(R u7 (R u1 Z89 1) 7)⟩,⟨Z659,Z2348,Z3816,Z659⟩,⟨Z1025,Z2650,Z4004,Z1025⟩,⟨Z1494,(R u57 Z3123 57),Z4129,Z1494⟩⟩,⟨⟨(R u7 Z314 7),(R u101 (R u71 Z1988 71) 101),Z3570,(R u7 Z314 7)⟩,⟨(R u71 Z740 71),(R u43 Z2383 43),Z3879,(R u71 Z740 71)⟩,⟨Z1127,(R u120 Z2781 120),(R Z4025 u90 90),Z1127⟩,⟨(R u27 Z1560 27),(R (R Z3205 u122 122) u128 128),(R u27 Z1560 27),(R u27 Z1560 27)⟩⟩,⟨⟨(R u71 Z362 71),Z2117,Z3656,(R u71 Z362 71)⟩,⟨Z788,(R Z2460 u44 44),Z3914,Z788⟩,⟨Z1196,(R Z2830 u56 56),Z4064,Z1196⟩,⟨(R (R Z1629 u28 28) u30 30),Z3274,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩⟩,⟨⟨(R u12 Z456 12),(R u37 Z2278 37),Z3746,(R u12 Z456 12)⟩,⟨(R u84 Z891 84),Z2537,(R Z3965 u96 96),(R u84 Z891 84)⟩,⟨(R u121 Z1279 121),(R u57 Z2927 57),Z4090,(R u121 Z1279 121)⟩,⟨Z1758,Z3384,Z1758,Z1758⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1724140 ok1724140)
