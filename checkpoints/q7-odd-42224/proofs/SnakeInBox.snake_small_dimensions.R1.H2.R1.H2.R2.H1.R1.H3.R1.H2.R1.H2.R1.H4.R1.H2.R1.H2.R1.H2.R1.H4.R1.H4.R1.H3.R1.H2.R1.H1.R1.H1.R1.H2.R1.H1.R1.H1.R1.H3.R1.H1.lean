import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2475756 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211529) (lf 155653) (lf 155653)) (lf 53328528777233) (lf 68723570860077) (lf 12913153249393756520478)) (node (node (lf 112710479126669) (lf 3342667) (lf 112710479126669) (lf 112710479126669)) (lf 30239321546787) (lf 125907840311429) (lf 61029808136231)) (node (node (lf 86321931657363) (lf 1572928) (lf 86321931657363) (lf 86321931657363)) (lf 26941055131685) (lf 14832738445) (lf 130307900350637)) (node (lf 87421711769747) (lf 106114751766673) (lf 8191327264458147414166) (lf 16443547861))) (node (node (node (lf 2483200005) (lf 3326229) (lf 2483200005) (lf 2483200005)) (lf 106113677893785) (lf 69823350956087) (lf 53332689952801)) (node (node (lf 1187857) (lf 3244399) (lf 1187857) (lf 1187857)) (lf 127005875314855) (lf 1646665) (lf 7047274597)) (node (node (lf 30238650327059) (lf 109963645616186) (lf 30238650327059) (lf 30238650327059)) (lf 97318390292645) (lf 123709085524113) (lf 69826438291503)) (node (lf 2213753419977885646860) (lf 12550824099) (lf 1008925627905638552) (lf 16577781943))) (node (node (node (lf 22541666164741) (lf 3326245) (lf 22541666164741) (lf 22541666164741)) (lf 11476967587) (lf 35738221944865) (lf 1013431976714764448)) (node (node (lf 11879456905) (lf 94568469331996) (lf 11879456905) (lf 11879456905)) (lf 468396903785332744) (lf 128106595147913) (lf 15638241481)) (node (node (lf 819742003801809042) (lf 125358553464916) (lf 819742003801809042) (lf 819742003801809042)) (lf 7449485359) (lf 14430134419) (lf 15906513073)) (node (lf 990879889489084556) (lf 100617327796375) (lf 123709890978005) (lf 8389492796))) (node (node (node (lf 92919001391241) (lf 3211583) (lf 92919001391241) (lf 92919001391241)) (lf 88255274378863047984037892) (lf 55531042054213) (lf 15772442787)) (node (node (lf 10134659219) (lf 117659019165736) (lf 10134659219) (lf 10134659219)) (lf 58827831877675) (lf 1925339) (lf 1071986469458690218)) (node (lf 119309428007061) (lf 35737416622121) (lf 9003002018649834406084) (lf 811059)) (node (lf 10805829783) (lf 1531963) (lf 9298167940976811344076) (lf 140204243271902)))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 1204357) (lf 1204357)) (lf 53330676293657) (lf 68723839311901) (lf 140202833862875)) (node (node (lf 918820095555379332) (lf 3227987) (lf 918820095555379332) (lf 918820095555379332)) (lf 56628540153895) (lf 1026932878649892996) (lf 4353927054535982366758)) (node (node (lf 117108525703317) (lf 1835104) (lf 117108525703317) (lf 117108525703317)) (lf 26941055082509) (lf 53331750395977) (lf 15906676909)) (node (lf 120407060603027) (lf 12953460905) (lf 9076798001593970114710) (lf 974935))) (node (node (node (lf 9463472261) (lf 3326231) (lf 9463472261) (lf 9463472261)) (lf 123708011454621) (lf 34638576148511) (lf 53332622835744)) (node (node (lf 2214731785) (lf 3252619) (lf 2214731785) (lf 2214731785)) (lf 819750800968704162) (lf 44535120437257) (lf 7047274537)) (node (node (lf 10256777031044749778962) (lf 126456320278586) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 130303739125925) (lf 1728595) (lf 17114718443)) (node (lf 270231922305826828) (lf 34638307680295) (lf 1794139) (lf 8389615707))) (node (node (node (lf 40133852274697) (lf 3195179) (lf 40133852274697) (lf 40133852274697)) (lf 15235080355) (lf 35738289045536) (lf 1859683)) (node (node (lf 14027202705) (lf 109961632350236) (lf 14027202705) (lf 14027202705)) (lf 101716705222823) (lf 8560262142083443769540) (lf 1049465172316979368)) (node (node (lf 1253401) (lf 125358687682646) (lf 1253401) (lf 1253401)) (lf 7449468967) (lf 46734814781461) (lf 1071986469257216176)) (node (lf 2214846491) (lf 1107986675685277846) (lf 121510733455517) (lf 16980541660))) (node (node (node (lf 756688309946753156) (lf 3178821) (lf 756688309946753156) (lf 756688309946753156)) (lf 125905692565667) (lf 55531042021381) (lf 486445941139456068)) (node (node (lf 7748434236364146507923) (lf 1409068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816082665643) (lf 7315529805) (lf 68726792478765)) (node (lf 7969714099905612644488) (lf 35737416572945) (lf 9003002017000365523092) (lf 2007267)) (node (lf 14966579351) (lf 4501284810151336165402) (lf 9298154428528259072156) (lf 140204243271902)))) (node (node (node (node (lf 1089541) (lf 3244303) (lf 1089541) (lf 1089541)) (lf 87046201075363972919820304) (lf 11658900736126696767516) (lf 140202833862815)) (node (node (lf 253969) (lf 3244383) (lf 253969) (lf 253969)) (lf 10846928735012546469922) (lf 56630687899719) (lf 135805189808295)) (node (node (lf 954846693886673028) (lf 2080894) (lf 954846693886673028) (lf 954846693886673028)) (lf 33538124849165) (lf 1513262256791060496) (lf 139104127590605)) (node (lf 120409073868947) (lf 3959873587) (lf 123709622509769) (lf 8523800631))) (node (node (node (lf 10000375941) (lf 3326235) (lf 10000375941) (lf 10000375941)) (lf 123708011454609) (lf 69823216672815) (lf 123710025212065)) (node (node (lf 5436088337) (lf 92369177608216) (lf 5436088337) (lf 5436088337)) (lf 1035927981531652258) (lf 468418346611163144) (lf 57731139051561)) (node (node (lf 118207768879251) (lf 125357211287616) (lf 118207768879251) (lf 118207768879251)) (lf 8707655931444491223180) (lf 6107619411) (lf 17114718383)) (node (lf 121506840682651) (lf 279253416822489110) (lf 549490837693284378) (lf 8523833403))) (node (node (node (lf 9740205143287027277828) (lf 3260721) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 24741763391523) (lf 12953518256) (lf 7181492323)) (node (node (lf 1812111379) (lf 138548935098396) (lf 1812111379) (lf 1812111379)) (lf 6789194545579406164104) (lf 8560262142083443769480) (lf 7449960547)) (node (node (lf 17593863946260) (lf 138553766936676) (lf 17593863946260) (lf 17593863946260)) (lf 16040468655) (lf 5704810516) (lf 1007735)) (node (lf 2080595991) (lf 106115288719529) (lf 123709890928797) (lf 69827243663455))) (node (node (node (lf 24740957921293) (lf 3227975) (lf 24740957921293) (lf 24740957921293)) (lf 125905692565637) (lf 117111747322053) (lf 9003074085041039229124)) (node (node (lf 46731190509587) (lf 109962706092076) (lf 46731190509587) (lf 46731190509587)) (lf 129205167038635) (lf 486432745389064204) (lf 68726792233005)) (node (lf 7969822190145161560200) (lf 106114751783085) (lf 52232641372183) (lf 2023635)) (node (lf 35736342749213) (lf 12550815898) (lf 69825498701915) (lf 3227907)))) (node (node (node (node (lf 4630585349) (lf 3178773) (lf 4630585349) (lf 4630585349)) (lf 106113677910169) (lf 35738356244511) (lf 1008928926708973726)) (node (node (lf 1302673) (lf 3195235) (lf 1302673) (lf 1302673)) (lf 100616656707747) (lf 127008023060679) (lf 9076843046387410583718)) (node (node (lf 47830433718291) (lf 116560447045686) (lf 47830433718291) (lf 47830433718291)) (lf 3984766962290204688420) (lf 15101206733) (lf 9298226494919463764140)) (node (lf 981886983952621714) (lf 3959840787) (lf 123709622493337) (lf 17114783975))) (node (node (node (lf 13221666949) (lf 3178789) (lf 13221666949) (lf 13221666949)) (lf 2886000675) (lf 1581121) (lf 123709890896033)) (node (node (lf 10805715085) (lf 116558433779736) (lf 10805715085) (lf 10805715085)) (lf 57727112241161) (lf 110514274869385) (lf 128108608659625)) (node (node (lf 100615985488019) (lf 125357748158536) (lf 100615985488019) (lf 100615985488019)) (lf 1433647) (lf 14430150867) (lf 16040960209)) (node (lf 121506572181645) (lf 531458844581478422) (lf 14967070931) (lf 8389607532))) (node (node (node (lf 110510650499205) (lf 3244349) (lf 110510650499205) (lf 110510650499205)) (lf 55528357437477) (lf 106115221553312) (lf 15772459235)) (node (node (lf 3422740499) (lf 102265856147496) (lf 3422740499) (lf 3422740499)) (lf 8560118009301034123400) (lf 876635) (lf 16040960235)) (node (lf 88520954929301) (lf 1071953480082866342) (lf 121510599237829) (lf 1007715)) (node (lf 6375596055) (lf 105565532897448) (lf 139103053717709) (lf 572024230805094462))) (node (node (node (lf 9887797121270329483268) (lf 3195211) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1026915284114751620) (lf 117111478853765) (lf 9003074083391570215076)) (node (node (lf 46731190509573) (lf 125355869110316) (lf 46731190509573) (lf 46731190509573)) (lf 837765199746654370) (lf 14832738501) (lf 15906726117)) (node (lf 50031738724379) (lf 12953460911) (lf 531476438915268630) (lf 1728691)) (node (lf 18143888220177) (lf 35738222026797) (lf 69825498701855) (lf 3293443))))) (node (node (node (node (node (lf 286725) (lf 3227913) (lf 286725) (lf 286725)) (lf 53330676293661) (lf 68723570860061) (lf 12913288357932669026334)) (node (node (lf 95118293049477) (lf 3178833) (lf 95118293049477) (lf 95118293049477)) (lf 56627600613411) (lf 125908377182341) (lf 4353927054535982596166)) (node (node (lf 117108257235091) (lf 1638472) (lf 117108257235091) (lf 117108257235091)) (lf 59926672416811) (lf 15906480269) (lf 139104127639725)) (node (lf 102815008792731) (lf 12953460909) (lf 9076798002144061571222) (lf 138554908639444))) (node (node (node (lf 4630683653) (lf 3211543) (lf 4630683653) (lf 4630683653)) (lf 123705863938201) (lf 69823350956079) (lf 6510329936)) (node (node (lf 2214731789) (lf 3285391) (lf 2214731789) (lf 2214731789)) (lf 100617059360931) (lf 44535120453701) (lf 57731273498697)) (node (node (lf 47832446984211) (lf 116560715481146) (lf 47832446984211) (lf 47832446984211)) (lf 97318390292621) (lf 14027399313) (lf 1648378493627318318)) (node (lf 144131132739452940) (lf 12550824083) (lf 977398781112287384) (lf 16577650871))) (node (node (node (lf 40133852209157) (lf 3211559) (lf 40133852209157) (lf 40133852209157)) (lf 12013838499) (lf 35738289143856) (lf 1013431976714698912)) (node (node (lf 14026940553) (lf 1277980) (lf 14026940553) (lf 14026940553)) (lf 468400752277372936) (lf 114912455598217) (lf 15638241449)) (node (node (lf 963857191877664914) (lf 126458065109076) (lf 963857191877664914) (lf 963857191877664914)) (lf 4228243499) (lf 14698569875) (lf 15638077617)) (node (lf 990878240020267148) (lf 135801968320663) (lf 139103322218715) (lf 139104664527069))) (node (node (node (lf 110511187435657) (lf 3277119) (lf 110511187435657) (lf 110511187435657)) (lf 10773348923200854310916) (lf 46734143692805) (lf 1876069)) (node (node (lf 12013707411) (lf 125355600674856) (lf 12013707411) (lf 12013707411)) (lf 10994736874783114616866) (lf 15705260236) (lf 1941613)) (node (lf 119309428072601) (lf 35737416605737) (lf 8117540287063797563540) (lf 679987)) (node (lf 14966595743) (lf 34638576115755) (lf 8265136760400524181660) (lf 17114775790)))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 1335429) (lf 1335429)) (lf 53330676293649) (lf 68723570745373) (lf 123710025195679)) (node (node (lf 918828891648401540) (lf 3277139) (lf 918828891648401540) (lf 918828891648401540)) (lf 30239724199971) (lf 1026937276696404100) (lf 128108608413863)) (node (node (lf 117108257235077) (lf 1867876) (lf 117108257235077) (lf 117108257235077)) (lf 59926672416805) (lf 53331750395921) (lf 16980484301)) (node (lf 120409073885339) (lf 11879653521) (lf 123709622509781) (lf 974903))) (node (node (node (lf 10000343173) (lf 3195163) (lf 10000343173) (lf 10000343173)) (lf 106113677861009) (lf 69823216705591) (lf 6510215200)) (node (node (lf 3288473609) (lf 3187075) (lf 3288473609) (lf 3288473609)) (lf 1035923583082487970) (lf 468418346611163204) (lf 57731273269289)) (node (node (lf 10256777044239291965458) (lf 138550948364346) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 130303739125901) (lf 5839167571) (lf 16040943791)) (node (lf 270233571774595084) (lf 34638307680279) (lf 6376087635) (lf 8389615675))) (node (node (node (lf 40134926016521) (lf 3309867) (lf 40134926016521) (lf 40134926016521)) (lf 15235113123) (lf 35738154827808) (lf 6913040483)) (node (node (lf 7674638256168252833928) (lf 116558702215196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101716168335497) (lf 7969930299079227113608) (lf 1925227)) (node (node (lf 18143619768341) (lf 126458199326806) (lf 18143619768341) (lf 18143619768341)) (lf 7449600047) (lf 5704925252) (lf 130857723101360)) (node (lf 2214846487) (lf 9076626847213796245654) (lf 139103053766813) (lf 16980476124))) (node (node (node (lf 900803498022609028) (lf 3227973) (lf 900803498022609028) (lf 900803498022609028)) (lf 95119098552453) (lf 11953868503918762827780) (lf 486445941139456036)) (node (node (lf 1220629) (lf 100067101294636) (lf 1220629) (lf 1220629)) (lf 129204361732267) (lf 7315497029) (lf 68726792429645)) (node (lf 7969822190145161576596) (lf 11215841098488869093392) (lf 9003002018649834291348) (lf 2007251)) (node (lf 999887088878043286) (lf 4501284809600976371738) (lf 9298167940976408625308) (lf 3162371)))) (node (node (node (node (lf 872488965) (lf 3260687) (lf 872488965) (lf 872488965)) (lf 88521357631641) (lf 11658900734477227884572) (lf 140202699612375)) (node (node (lf 385041) (lf 3277151) (lf 385041) (lf 385041)) (lf 10847144907794660253730) (lf 179226167279687) (lf 9076870068535266394310)) (node (node (lf 954848893111279748) (lf 102266795671606) (lf 954848893111279748) (lf 954848893111279748)) (lf 59927477723173) (lf 123709085556937) (lf 139104127590573)) (node (lf 837756402579759250) (lf 3691405347) (lf 123709622509721) (lf 7986798679))) (node (node (node (lf 11074117765) (lf 3178785) (lf 11074117765) (lf 11074117765)) (lf 7084274890716363292816) (lf 69823216672799) (lf 123710025179345)) (node (node (lf 5436219409) (lf 1245208) (lf 5436219409) (lf 5436219409)) (lf 1384489) (lf 468418346611146760) (lf 7047028777)) (node (node (lf 100615985504407) (lf 138551351017536) (lf 100615985504407) (lf 100615985504407)) (lf 1062946280693907596) (lf 5839151123) (lf 140203773485287)) (node (lf 121506572230805) (lf 531458844581576742) (lf 14967087323) (lf 8255266875))) (node (node (node (lf 9740205152083120300036) (lf 3309873) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 55528088969251) (lf 12953518240) (lf 6913024035)) (node (node (lf 3422724115) (lf 139648446742556) (lf 3422724115) (lf 3422724115)) (lf 8560118009301034123428) (lf 8560262142083443753096) (lf 8255299691)) (node (node (lf 13745371906056) (lf 138553901154406) (lf 13745371906056) (lf 13745371906056)) (lf 11745452199) (lf 121510599237843) (lf 974947)) (node (lf 4228112411) (lf 106115288719513) (lf 139103322218701) (lf 69827243663423))) (node (node (node (lf 24740957888517) (lf 3260743) (lf 24740957888517) (lf 24740957888517)) (lf 774711505958748292) (lf 125907840344261) (lf 9003074085041039229092)) (node (node (lf 15944596496389) (lf 116559775957036) (lf 15944596496389) (lf 15944596496389)) (lf 102816082649251) (lf 14027432133) (lf 13429788191944845590604)) (node (lf 1269787) (lf 11879702701) (lf 531476438915366982) (lf 2023603)) (node (lf 35736342749209) (lf 12550750362) (lf 53332690034719) (lf 3252619)))) (node (node (node (node (lf 1409392645) (lf 3195157) (lf 1409392645) (lf 1409392645)) (lf 123705863954585) (lf 69823350956091) (lf 1144037465621479582)) (node (node (lf 1433745) (lf 3195245) (lf 1433745) (lf 1433745)) (lf 127004935774371) (lf 14362935495) (lf 9076870068535266164902)) (node (node (lf 30238650343447) (lf 117659958689846) (lf 30238650343447) (lf 30238650343447)) (lf 3984766962290204688396) (lf 123709085556881) (lf 1957999)) (node (lf 1286173) (lf 12550856883) (lf 119311307448473) (lf 17114783959))) (node (node (node (lf 13221798021) (lf 3195173) (lf 13221798021) (lf 13221798021)) (lf 3422871587) (lf 35738356260913) (lf 123709622460577)) (node (node (lf 11879456909) (lf 125354526933016) (lf 11879456909) (lf 11879456909)) (lf 26940786647049) (lf 128107132035271) (lf 15638257865)) (node (node (lf 118208171532435) (lf 126457259802696) (lf 118208171532435) (lf 118208171532435)) (lf 3288719403) (lf 14698586323) (lf 16040960177)) (node (lf 720662262378037388) (lf 4353710854812276670486) (lf 14967070875) (lf 68727664902204))) (node (node (node (lf 92919001325701) (lf 3277117) (lf 92919001325701) (lf 92919001325701)) (lf 55528088969221) (lf 1613893) (lf 15369789603)) (node (node (lf 5570224147) (lf 105564391079976) (lf 5570224147) (lf 5570224147)) (lf 8560118009301034107016) (lf 181426532859980) (lf 15906726059)) (node (lf 84122774184073) (lf 1450033) (lf 119311307415701) (lf 1007699)) (node (lf 6375858207) (lf 105565532897432) (lf 121510330736797) (lf 572024230804963390))) (node (node (node (lf 86321394720901) (lf 3244363) (lf 86321394720901) (lf 86321394720901)) (lf 1026915284316102788) (lf 125907571875973) (lf 9003074085041038983332)) (node (node (lf 10182728842672787832836) (lf 126455380754476) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1053937981860438178) (lf 15906480325) (lf 16980484331)) (node (lf 10404368998033204142098) (lf 106114751766697) (lf 122610110881943) (lf 1108019663920054450)) (node (lf 35736342732825) (lf 35738222026781) (lf 69825364451415) (lf 3326211))))) (node (node (node (node (node (lf 286739) (lf 3326217) (lf 286739) (lf 286739)) (lf 35736342700049) (lf 35738221912093) (lf 12913288357382577635358)) (node (node (lf 112710479093893) (lf 3211601) (lf 112710479093893) (lf 112710479093893)) (lf 30239724216359) (lf 1026937276964864197) (lf 4353927054535982596134)) (node (node (lf 117108525670547) (lf 1736788) (lf 117108525670547) (lf 117108525670547)) (lf 33538124898341) (lf 8707854109071898083468) (lf 16980484325)) (node (lf 120407194837147) (lf 11879686289) (lf 9076770979996205891734) (lf 1040503))) (node (node (node (lf 4630814725) (lf 3227927) (lf 4630814725) (lf 4630814725)) (lf 106113677893777) (lf 69823350956063) (lf 53332622835744)) (node (node (lf 3288473613) (lf 3309935) (lf 3288473613) (lf 3288473613)) (lf 127005875298467) (lf 40136939708425) (lf 57731273498665)) (node (node (lf 47832447049751) (lf 117660227125306) (lf 47832447049751) (lf 47832447049751)) (lf 130304007577771) (lf 15101206673) (lf 1648386740300103726)) (node (lf 270233571774644244) (lf 837769598262853778) (lf 1008925627905540248) (lf 8523849851))) (node (node (node (lf 40134925950981) (lf 3227943) (lf 40134925950981) (lf 40134925950981)) (lf 11476983971) (lf 35738289143840) (lf 1013431976446263456)) (node (node (lf 11879587985) (lf 100066027552796) (lf 11879587985) (lf 11879587985)) (lf 468400752277356552) (lf 119310502109321) (lf 128108474212521)) (node (node (lf 963870386419859607) (lf 138552693194836) (lf 963870386419859607) (lf 963870386419859607)) (lf 7449468971) (lf 981902380739747986) (lf 130857723298000)) (node (lf 990879889489035404) (lf 828762948696850582) (lf 123709890977949) (lf 139104597410012))) (node (node (node (lf 110512261177481) (lf 3326271) (lf 110512261177481) (lf 110512261177481)) (lf 95119098552483) (lf 55530236715013) (lf 59930162520101)) (node (node (lf 10403111059) (lf 126455112319016) (lf 10403111059) (lf 10403111059)) (lf 10994736881380318601250) (lf 1679437) (lf 68726792478821)) (node (lf 119309428007049) (lf 26941055115281) (lf 9003002018649834406036) (lf 549504032302579762)) (node (lf 10671579287) (lf 4501284810151336230954) (lf 9298167940976811344028) (lf 17114775774)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (lf 87045020344130017658339344) (lf 11658630518499585654812) (lf 140202833862871)) (node (node (lf 918828892453732493) (lf 3162463) (lf 918828892453732493) (lf 918828892453732493)) (lf 56628540137507) (lf 1026937276964839556) (lf 127008828350631)) (node (node (lf 117108525670533) (lf 1884262) (lf 117108525670533) (lf 117108525670533)) (lf 33538393350157) (lf 53331750363153) (lf 16980484269)) (node (lf 102815008776339) (lf 12953460881) (lf 119311441764553) (lf 8523800679))) (node (node (node (lf 11074084997) (lf 3244315) (lf 11074084997) (lf 11074084997)) (lf 123705863905425) (lf 69823216705583) (lf 123710025212121)) (node (node (lf 5435957257) (lf 3219847) (lf 5435957257) (lf 5435957257)) (lf 1035927981128999074) (lf 360328107062231048) (lf 7047258185)) (node (node (lf 87421443301523) (lf 116561118134336) (lf 87421443301523) (lf 87421443301523)) (lf 792728653582860428) (lf 6107603027) (lf 17114718439)) (node (lf 88521223397525) (lf 30239992635415) (lf 8255168603) (lf 8523833451))) (node (node (node (lf 40134926082057) (lf 3326251) (lf 40134926082057) (lf 40134926082057)) (lf 8338730055520019054755) (lf 106115288670369) (lf 7181475939)) (node (node (lf 1204243) (lf 117658213859356) (lf 1204243) (lf 1204243)) (lf 128105521160359) (lf 8560226109437932765320) (lf 7449976939)) (node (node (lf 13745439023113) (lf 138552827412566) (lf 13745439023113) (lf 13745439023113)) (lf 11879702699) (lf 5704925204) (lf 130857454665904)) (node (lf 4228128799) (lf 1107986675685179542) (lf 123709890928845) (lf 139104597410012))) (node (node (node (lf 900812294115631236) (lf 3342661) (lf 900812294115631236) (lf 900812294115631236)) (lf 125905692598437) (lf 11953940561512800755716) (lf 468429893160960036)) (node (node (lf 15944596496403) (lf 102266124582956) (lf 15944596496403) (lf 15944596496403)) (lf 102815948431523) (lf 5167947789) (lf 68726792429613)) (node (lf 7969822186296669536392) (lf 11215908654132681342992) (lf 1761367) (lf 2007219)) (node (lf 1318945) (lf 102816351084699) (lf 1826911) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 3293455) (lf 1409359877) (lf 1409359877)) (lf 106113677910173) (lf 35738356244535) (lf 122610245099679)) (node (node (lf 385055) (lf 3318163) (lf 385055) (lf 385055)) (lf 10847144912193109418018) (lf 179227241021511) (lf 9076870068535266394278)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (lf 59927477723149) (lf 14027432137) (lf 130307497500845)) (node (lf 981871590655615122) (lf 3691405331) (lf 119311441666201) (lf 7986798647))) (node (node (node (lf 13221601413) (lf 3277089) (lf 13221601413) (lf 13221601413)) (lf 1335331) (lf 96114251527134608856825886) (lf 123710025179297)) (node (node (lf 2951695242168969035784) (lf 100065759117336) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 26940786663461) (lf 114912455614661) (lf 15638257893)) (node (node (lf 118208171548823) (lf 139650862661696) (lf 118208171548823) (lf 118208171548823)) (lf 1062944631225090188) (lf 6107586579) (lf 140203773485231)) (node (lf 121506572230797) (lf 531458844581576726) (lf 14832853203) (lf 8255135803))) (node (node (node (lf 84122371432581) (lf 3178813) (lf 84122371432581) (lf 84122371432581)) (lf 55528357404707) (lf 12953452704) (lf 13060772241828668530722)) (node (node (lf 5570207763) (lf 1376296) (lf 5570207763) (lf 5570207763)) (lf 8560081976655523119240) (lf 745549) (lf 7449960491)) (node (lf 17593863946248) (lf 16040452267) (lf 119311307530437) (lf 974931)) (node (lf 6375596059) (lf 101717107875993) (lf 123709890863261) (lf 69826438225983))) (node (node (node (lf 42334217805837) (lf 3342663) (lf 42334217805837) (lf 42334217805837)) (lf 1026915284316102818) (lf 112713432342661) (lf 8707908163813707907236)) (node (node (lf 46731190542357) (lf 117659287601196) (lf 46731190542357) (lf 46731190542357)) (lf 129205167055019) (lf 14832771277) (lf 13429720636300764741676)) (node (lf 32437673631771) (lf 106114751783081) (lf 531476438915366934) (lf 1859795)) (node (lf 53328528793625) (lf 102816283967642) (lf 69825498701911) (lf 3260675)))) (node (node (node (node (lf 2483134469) (lf 3227925) (lf 2483134469) (lf 2483134469)) (lf 123708011454623) (lf 35738356211759) (lf 1144037465621446814)) (node (node (lf 1433759) (lf 3309933) (lf 1433759) (lf 1433759)) (lf 100617059377319) (lf 15436677319) (lf 9076870067985174806694)) (node (node (lf 47830836387863) (lf 125356540198966) (lf 47830836387863) (lf 47830836387863)) (lf 3984766960640735870988) (lf 14027432081) (lf 69826438324327)) (node (lf 33537319477275) (lf 12282388643) (lf 123709622395033) (lf 17114783927))) (node (node (node (lf 7231862348606289805445) (lf 3260709) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3615787041520735256611) (lf 35738356260897) (lf 1013431976714764496)) (node (node (lf 14026940557) (lf 138548666662936) (lf 14026940557) (lf 14026940557)) (lf 216195324652584968) (lf 114912455614601) (lf 15638257833)) (node (node (lf 118209782145171) (lf 138551887888456) (lf 118209782145171) (lf 118209782145171)) (lf 3288719399) (lf 14295916691) (lf 16040730801)) (node (lf 8117288054694580748428) (lf 101717107957927) (lf 14698569883) (lf 8389607484))) (node (node (node (lf 110511187370117) (lf 3309885) (lf 110511187370117) (lf 110511187370117)) (lf 55528357404677) (lf 46734412161093) (lf 15772475619)) (node (node (lf 5570256915) (lf 109962437656616) (lf 5570256915) (lf 5570256915)) (lf 1400875) (lf 1794253) (lf 16040943787)) (node (lf 101715094462613) (lf 26941189365801) (lf 134705007206597) (lf 1007667)) (node (lf 3468267126628559306774) (lf 101717040758936) (lf 139103053717661) (lf 572024230268092478))) (node (node (node (lf 95117487743109) (lf 3260747) (lf 95117487743109) (lf 95117487743109)) (lf 1368103) (lf 125908377247941) (lf 1892455)) (node (node (lf 10182981044251920580612) (lf 1490998) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1053944579064422562) (lf 13758931085) (lf 15906726061)) (node (lf 10404369013426501156891) (lf 97318390276241) (lf 122609976533143) (lf 16980549861)) (node (lf 53328528777241) (lf 68723839311931) (lf 69825364451359) (lf 3350935))))) (node (node (node (node (node (lf 141839281831940) (lf 3178765) (lf 141839281831940) (lf 141839281831940)) (lf 53328528744465) (lf 68723839311917) (lf 123710025195735)) (node (node (lf 112711552966797) (lf 3342673) (lf 112711552966797) (lf 112711552966797)) (lf 56628003282983) (lf 954875284611965060) (lf 4353900032388126785574)) (node (node (lf 86321931657349) (lf 1753174) (lf 86321931657349) (lf 86321931657349)) (lf 33538393350181) (lf 1712209) (lf 15906676941)) (node (lf 102814874558611) (lf 106114751733905) (lf 9076798002144061472918) (lf 974951))) (node (node (node (lf 2508919334607006007301) (lf 3277079) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 123705863938193) (lf 34638576148527) (lf 6510329888)) (node (node (lf 5435957261) (lf 3342703) (lf 5435957261) (lf 5435957261)) (lf 127005875364007) (lf 44535120453641) (lf 7047274569)) (node (node (lf 10256632915856673923090) (lf 125356808634426) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 95119232770189) (lf 1008921229187940496) (lf 16040943847)) (node (lf 270233571774644236) (lf 1499191) (lf 1008925627771322520) (lf 8389615723))) (node (node (node (lf 22541666230281) (lf 3309863) (lf 22541666230281) (lf 22541666230281)) (lf 12013854883) (lf 292768064666468384) (lf 1013430876934635680)) (node (node (lf 14027071633) (lf 102265050841116) (lf 14027071633) (lf 14027071633)) (lf 92919941079177) (lf 128107668971721) (lf 15638012073)) (node (node (lf 963870386419851410) (lf 123159664394326) (lf 963870386419851410) (lf 963870386419851410)) (lf 4228243495) (lf 1744981) (lf 130857723297968)) (node (lf 1302559) (lf 1107986675685277862) (lf 139103053766869) (lf 16980541676))) (node (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (lf 125905424130211) (lf 55531042086981) (lf 59930162274341)) (node (node (lf 12013756563) (lf 138549740404776) (lf 12013756563) (lf 12013756563)) (lf 96218878664867) (lf 5436448837) (lf 59930565189677)) (node (lf 6789122479188201341064) (lf 35737416605713) (lf 9002984002601856041108) (lf 2023669)) (node (lf 14966579355) (lf 4501284810151336230938) (lf 9298167940976811278492) (lf 17114710238)))) (node (node (node (node (lf 10872832132) (lf 3211535) (lf 10872832132) (lf 10872832132)) (lf 87046200935750735069642768) (lf 11658900736126696767532) (lf 123710025162911)) (node (node (lf 918828892453707908) (lf 3211615) (lf 918828892453707908) (lf 918828892453707908)) (lf 56628540203047) (lf 1630279) (lf 131407143297191)) (node (node (lf 954848893111279762) (lf 2064508) (lf 954848893111279762) (lf 954848893111279762)) (lf 59927477755949) (lf 1513254010118275088) (lf 15906480301)) (node (lf 120409073901723) (lf 1466419) (lf 119311441764505) (lf 8523800663))) (node (node (node (lf 13221568645) (lf 3277083) (lf 13221568645) (lf 13221568645)) (lf 123708011454617) (lf 69823216705567) (lf 123710025212113)) (node (node (lf 3288604689) (lf 85772107743256) (lf 3288604689) (lf 3288604689)) (lf 1035927981531660455) (lf 468414498119122952) (lf 7047258153)) (node (node (lf 100615582834835) (lf 117660629778496) (lf 100615582834835) (lf 100615582834835)) (lf 1062946280693907620) (lf 5704933395) (lf 16040911023)) (node (lf 88521223397517) (lf 34638307581975) (lf 6376087579) (lf 8523833435))) (node (node (node (lf 9740061028098951421956) (lf 3178801) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 1351717) (lf 106115221553312) (lf 6778806307)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (lf 128105521160357) (lf 8560262138234951729288) (lf 7315742763)) (node (node (lf 144128933447761928) (lf 126459138850916) (lf 144128933447761928) (lf 144128933447761928)) (lf 11879702695) (lf 46734747664404) (lf 129757943038128)) (node (lf 6375612447) (lf 1107986125593821334) (lf 139103322218709) (lf 2089087))) (node (node (node (lf 900812294652559497) (lf 3211591) (lf 900812294652559497) (lf 900812294652559497)) (lf 125905424130181) (lf 11953940565911115702276) (lf 486445941139210276)) (node (node (lf 46730922074131) (lf 105564659515436) (lf 46730922074131) (lf 46730922074131)) (lf 129204227498147) (lf 7315496973) (lf 59930162339885)) (node (lf 7969822190145161576584) (lf 97318524526761) (lf 47834326425623) (lf 2023651)) (node (lf 18144022470681) (lf 12550815914) (lf 53332690034775) (lf 3195139)))) (node (node (node (node (lf 2483101701) (lf 3326223) (lf 2483101701) (lf 2483101701)) (lf 123705863954589) (lf 35738356244527) (lf 140202699579551)) (node (node (lf 148437157003280) (lf 3342687) (lf 148437157003280) (lf 148437157003280)) (lf 96218610196643) (lf 179227241136199) (lf 8781695141208057757862)) (node (node (lf 30238247673875) (lf 109963377180726) (lf 30238247673875) (lf 30238247673875)) (lf 2213825486369090469900) (lf 114912724066449) (lf 139104127393965)) (node (lf 981886983952629915) (lf 3959840803) (lf 123709622493385) (lf 7986667575))) (node (node (node (lf 11074183301) (lf 3293473) (lf 11074183301) (lf 11074183301)) (lf 2617548835) (lf 96114251522628260181950494) (lf 123710025113761)) (node (node (lf 9731940489) (lf 105563317338136) (lf 9731940489) (lf 9731940489)) (lf 22542605918217) (lf 119310502125765) (lf 128108608659657)) (node (node (lf 118209782161559) (lf 116561655005256) (lf 118209782161559) (lf 118209782161559)) (lf 1062946280693858444) (lf 12470404365078758055954) (lf 1144045712696983726)) (node (lf 121506840682637) (lf 531454995955236886) (lf 14832853147) (lf 2072701))) (node (node (node (lf 92918464454789) (lf 3195197) (lf 92918464454789) (lf 92918464454789)) (lf 24741763391493) (lf 106115221553312) (lf 15504023779)) (node (node (lf 1812127763) (lf 100066832859176) (lf 1812127763) (lf 1812127763)) (lf 8560118005452542083208) (lf 876621) (lf 4501501009324950700074)) (node (lf 17593863929864) (lf 16040452263) (lf 117112149942421) (lf 974899)) (node (lf 4228112407) (lf 106115288604825) (lf 139103322218653) (lf 572024230805094494))) (node (node (node (lf 9887797112474236461060) (lf 3162443) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1026913085091496068) (lf 125908377215173) (lf 9003056068993060733092)) (node (node (lf 46730922074117) (lf 123156845821996) (lf 46730922074117) (lf 46730922074117)) (lf 129205167022243) (lf 15906513101) (lf 13429788191944845393964)) (node (lf 32437539397651) (lf 11879702697) (lf 531472590289027094) (lf 1859763)) (node (lf 53330676293663) (lf 102816283967642) (lf 53332690001951) (lf 3285391)))) (node (node (node (node (lf 4630618117) (lf 3277077) (lf 4630618117) (lf 4630618117)) (lf 88521223381137) (lf 35738356211743) (lf 1843297)) (node (node (lf 11678236816) (lf 3211631) (lf 11678236816) (lf 11678236816)) (lf 127005338443943) (lf 15436792007) (lf 1908841)) (node (node (lf 47832447000599) (lf 138550679928886) (lf 47832447000599) (lf 47832447000599)) (lf 3984766962290204639244) (lf 15101206729) (lf 69826438324271)) (node (lf 33537319477269) (lf 12282388627) (lf 1008925627905638600) (lf 16577781975))) (node (node (node (lf 1122313) (lf 3309861) (lf 1122313) (lf 1122313)) (lf 11208532131) (lf 35738356162593) (lf 8302034753247350751392)) (node (node (lf 10805715081) (lf 92369446043676) (lf 10805715081) (lf 10805715081)) (lf 468400752277372964) (lf 128107668906183) (lf 128108608430249)) (node (node (lf 118209782210711) (lf 117661971955796) (lf 118209782210711) (lf 118209782210711)) (lf 4228259887) (lf 14698602707) (lf 15906709713)) (node (lf 990879889489084564) (lf 101717107859607) (lf 999920078253867162) (lf 68727664902204))) (node (node (node (lf 110512261111941) (lf 3326269) (lf 110512261111941) (lf 110512261111941)) (lf 10773096719422698307588) (lf 55530505183301) (lf 15504007331)) (node (node (lf 3025491222364862709779) (lf 116559507521576) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 32438613270563) (lf 1925325) (lf 15772442795)) (node (lf 119307280507029) (lf 35737416622125) (lf 121510330671253) (lf 811091)) (node (lf 10805829787) (lf 105565532782744) (lf 139103053652125) (lf 572022031244836926))) (node (node (node (lf 95118293082253) (lf 3293515) (lf 95118293082253) (lf 95118293082253)) (lf 25841275035683) (lf 117111747289221) (lf 61029808365639)) (node (node (lf 10182981046450943836164) (lf 1523770) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1417261) (lf 15906611405) (lf 139104127639781)) (node (lf 10404369013426501148690) (lf 11879686313) (lf 9076798002144061571270) (lf 16980549845)) (node (lf 35736342732817) (lf 33539064438813) (lf 69825364418591) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p2475756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d160f684548bd3066c2f44b43807e13425a0c52b0a9515263af85490cd919d613686570ce92cfe09b8582967b0f241e3813313f52cee14e83c696731d343a78b3789fe1b642714b358b6a16cc2bf4b33822a15d2598c4f909ea13224c9c71b134123964c986b30d4e23924c9c99311b927461c389d0965f14ac2488576965b01840654b2b8ece1f82594c7bd164f1d6c2a5467b8cf61da433a4b258a5615da591c4e10bc117ae36086708bcb17ac26e85e496431e943de4b1f822a160a58ec65715f92c6e08a85ed0b052c6636e82fa962f0bb41264b158ece1da414f872f0d292c4e1c5806505b129363b3876914992c4629885ef0ae52c3e3d287da961b01fc10f81c48fd722ac3f5800696171d7c2b9486b915221aa584c33d07652c1e0f6862a960b019c16c4b0388b6152a580c1150aed200e454880295ff123c2b94afd8f321cb43494afb837e06ec2da85010bc12be63b38af78e161f1257ac5850b0e14fc30d4af386f61142440c88109b52bc636c874c95df1b8c3e04aed84fa0f3a575c6e30f992ba63b8856095cf17742b24ae58a7216342b24ae38b8e16fa570c50d09612b7e36e87488ad71de42b345638ac61dac2b54add822a054256dc4610a9d2b6603384ce95af1944329896e95ab1d6c2a64ad38236045c4bb4ab188c22ac2568c11f0f2e0ed2567c4910d0d2b361c08371013d2b2e0fe862a901f203c04b4ac98c961a0a563c36308952b1609880e895870a841e34ac18406112a55fc52b0a992af635a8672957703d45524ab984fa123c34c4ab7891e1a4a55ac3fb156521ee43d84da956707ec2224ab18c9619a2557c1370b092ab61048150951303945444aab8cda1d7c2a74aa988c21542553c13707912a960fe8aa09547116c2a84aa1809a055a54fc13707aa0f2254ec6b90ce52a6e1c4874e95331b1c3a74a9785320f1a54ac47d0cf12a4e12b82c490fb0fe422147f789b61fdc43e4a9184fa1a1a547c087066d2a36142842707652a2e144868685fb0d4c12282fc951307940cc4a87809a054a542c47b0ced295e32b86b914ad265610d89949507195c3cf84990d6e1a624c1c79513052a0635c82d294ff19ac3ac87ba94fb1a9414482be94f70a2435582c094d7171c535427b87360fc213ac275001609ea53cc22b070e29de1eb845694eb025c21b8a739026228c4314a7183c629be062809e94db11f42b04a6b8a7615a2534c65708ee1adc33b4a678f0209bc241867694cb04d42c14a638e52298637d874494bf1c9c32e869294bb04cc04f4a5b83da111252cc53b0ac1295e133867294ab10843ed437786ee027a529c7a50f71294637c8a4f8cb219c2526c2a10d31292e08585669493017423c84ce90ef0e341bc809e86a303141a8809e8fdb1fb443b84da948f04dc24c8584948b192c3354a43915a1fba520c49f0d7e126a51fc7a50f7528f624c89e50eea1a6251dc0ab0152112215bc2b7046e0a4251cc6cd0da219a251bc1e70b76186a51ac52b0ae91f7e25780ad09551f763ef87510fb928ce3d883e494631d5c3ae87da945f0d5c1a882d8945b1e4421583b4945714a42c14a298eba1ef2513ca23144b283c04f4a2385d20fba510c4770ce1287e24c8588943b061c4dd4a1b90f2136a50cc18303d5285e306879b0fc928562158934942704242ee877f0a721592508c39b141f060c1f84a0d8bea1f6a505c36f013d28263d18906940f1d9c3e44a05853a0f12501c317063e1b3c17245138a26191a500c5d7044627fe28f859d0c8d27f616c823f05b527ee14e809e93f30dfc13682da93ef099c16b49f58cae19c24f9c7130ce527c6382867293df0dfc386874e93db1e741e449eb89f613e43e249e985420b5a4f3c72d0fc521ce451887293cb12643cf858493c71e944f0c6ed0f75277e202844a93bb1eac3de49db8f0211dc33b49d985320e741e549d78f3a1f8a4eac29d079b0f143b983cc93a70a641ce83c493a30dd404f49cf8aa224124e6c70d0f8d272e29d85649393134426784f3091926fe3c087750cb626fc2b3482b915a20aa477c37f071223ba4e3c26d0d8a0b52424c8ad109127161eb89009387147c26849c18c961a8433649bf8206003a4dec52b0a9d26ee29e80e893730e243a349b78d82242a4dac3890e9926ce0f38194936310ac3ed49af812e136c40789ad915a21e22aac7750aaa19da4d5c5390b0926a61018626934f07940728140934b17d431349a383f6112a4d0c5ed0fad267e29c8582933b0a24342499b8e120e1419b80bd0e9d266629c857e932f040c29e8564932b08b404f49938d5224ea4c8c3890432115a4c7c03f02a9263604b8053101a22ac3ff498b8f2a1a143b083b6931301fc19b481790ea1ff604b87fd102d261e03f80ca930b0914158498385120eca4aec79512b92606384867292ff0824222497d840611122a1c5430ef525ee325897984b219aa0bac1ab034a01cc0bb817512ef001c04b87ef115a203a3f9c0070fe31fcc3f849758b8e17642714973822a0ed24b8c46712df001c26d87f1115221ea4b6c35b08851fee00387fd0ff525ae3d583fd0f7525a604b836b101a22ac4274967844e085c04f49658d7a0a8416c49639242249c491896188c2152a4afc241001d257614486850ec20eca4adc797023e15da4acc1250bee107c4abc5750ec60ed24aac4770ac1) (ReplayFast.packedGroup 6 0x1ec43e586e318e21bec385870d09c623a42d482590cde1524335846708c219346284c7d86ca0b1263dc7cb0dc61c346388c7911d107e602381f902ad31e612c866b0ebe15325fbcbf701ea03ac48888c30f961f240df86e318e21bec385870d0ece138c47485bb04b21f845228c778e5a2432639c6af18e631d63be890a98e71abc3e28c718e0a242a610c78914692fde3e4877d17ee306e357890a97ef1f243be87cb1222306c4808c2117ed306e3718c6312161bec385870d09c623a42d483f906c6096422582c5063e2aac0fd804109da306a637cc5b11d131b608a83c898d708242254c698f1623f2633c4330862203a632c2530cd5318e023820502ad3186100862a98bf0fec4be4c5d857e005c1614c5b883621f262cc04d0581315e329868698ab139c2a84c53800e2172628c8810fda1fec4348397115a11b2627c4eb0aa1313602080250589312e60f881311262afc3004be593062f92624c1f3188f1064222441786c2105c2214c458e26310e3be87cc9883223c3004c3f86d208142244c3d83e607640a84c3b8a5a17c42d84c398bea241a521ca43025510be3d881d9085d30de4078be90fdd30d60e681cf0fb50846419821098672a0c4864c2f872e30ba618c7b10bf210ba617c2530c9e15243b24c2d8e261f32615c45b007930a638d869496c709f45b14c2788361f6a612c2b50cd90a564228294984709f45d54c218f3a115439d87e2983f14b42a6442f885e1f6a2f5c4730bd5307623986b70ce12ad620d8ab498370c7c18c807705c230663f68806982f09f408a83ce982b123c38d86929827108c21287f89823143c3f68882981f1c4437f84e2981b1ec420d8a0c981723a437189789813242450b8910919f08240fd88ce980f03d42a64c058f622832601c4610cd93006286850917e528363c78a0c97ff1fe4438849497fb1e545fdc2890d4a2fe6325868697ef0f742294bf58e1a1f2a5f9c5f10bf226ba5f8c047040e055a5f7c2df0ca608f25f6c0410581037e297811701bd2fae38584e297d314bc2a64be78e2e1c0c2714be58f621f641f583450daa2f8e04b88a50e452f86247858097bf12643498bdd8eea15fa43ec36310f92f6e2158791072228b45eb83b2945717b45154bd7850a2f5a5ecc5ed0fc92f5e1408ad297ab118c2a84bd3850209441604bd1902e125a5e7c25905892f363c883b29797080c0d24bc983ca03940a34bc780fe0cb25e2c5250c8d2f0e292874e97831ff444b4a0b86fa282a5dfc061013d0dc61e98bbf089e0dc4566813307892efe1bd8a76878b0e6c1e283c90f420fbc17682aa977b0e8c5ddcb7709c52ee62c085830f3e12725dbc7810cb21dea446c3a3111925563c08954958b040c5624bb589fe13ec2b44bb383220fc25d8c39b07dd2e9602b80ca94371dcc1f848ad8c9e1d92455c7810cf122a604f88a383060fca44dc3a107e922660b881670b1e051a34dc76d0ef215a234bc6970ede1a6a0c8c191001d225617884e2911b0e8400742618fd61fcc41c887b0dd60982445c6fd09c5219e3cb8ba490cb219c432485f90ce217a426c8671099210643388409063219c418482990ce20a2410c8671041202e433880a900b219c40244db912a136a04bc895012d001e44a8006906f225441b47f591461fd241ec8a3107914de4548536908b22a442248259152209240ec8a9103921c645488708cab22b432a4889915a286a3f7c8ad0fdd21fe456889a90af22b442b481b915a206a404c8ad10112036455880c902b22ac44646559132195229bc8890a6d2046445853689b721fc26d4097902a025a406c80d012d1fe64088096800f1fe400347f58fea001a0bac3ff02e92da65d78b68967b0f5459e4a278736289a4acc79712b125ee352897a947b1e7c51e499187ae26425d7c38308a92c4e3638b128ceb1ae433a4ae38a762b8a524c59b149129163508a44975b0e6c5114a0587362812516c391145927e636189f8962b1af458a4a698f0229a2535c77f14d526161a9898496330d5458c4bab8c961a125d4cad50f792e9e3cf84990d252e96295811f0ae92b6624c8ad89747209c409c813012d290e0038a4310452e863ce87e8973f14bc3b24b9d853e0d624d6c4db135a223a3f7c7ef000d2e6e02b82d097330a241604b97815a0b125cac71b0d092e4e23084aa972311843374b8f8cb609325c6c7610cd52e2e09e83c89713183428f85910c792e1e1c28373013d2e1617683ee930f018c4c3482d85de09323f8c17b000e1fc44164b838bda1f6a43cc4db0e4621e4456889e965b167428f863e90a321444518834811f018459681710a0200c40474b818f4604fc1e44b7f89fe14041994b7d8e621d2a5bdc1370b012de61cd8b7785e20fba5bac7290fc52dce384867a96e31b6436d8b6d0fc52da65b4845496df091c3bd4b6d8ee60fba5b5c5490a952da61bc887703060fcc1f8877307422c643f148339066025a5b3c115150d2d96140823c96c71c6c34e4b61812e0834419c80d115620ca5afc70904da19ea5aec71b0e8d161e22d8b408b0316043b88586907722b441d4b5b8f3e12642c34b59822a05aa5abc7ed10d129ce21a8a73012d204e451881296ab0ebc2bb4b538ae21a1a5a8c3dd089d2d3e2db83f0969b1e243c5891a930f148c4c34b4b80fe06ea5a4c70f0e952d1e35d872d0e99)) (q (ReplayFast.packedGroup 6 0x38f622f846512dd38ee2fa8a0d0eb615ca71cc7a50fad38de17086d69c6b15143bd4143873e050a719c5db0b92138a718c5670aca13e42444e2f85a600b416c4e2d86fa015c715c26b05b52a5e1ce8a96999b33342bb4e2980be11ec2664e27921e389620088e89c1f03947074e238f1a108c39087d89c43017c70fc26f05b5387620389e29c3713ec24645af8b5e05fa70cc7310fc5385e3c88c67101e17e43ed4e15873e027c09c83c89c27019c16d4e1180ca0b6a707c1e50285383630487e49c171974393869c9c130e7415283ca9c0f05ac015816e9c0b002c1554e03805e1232700c39d001d37fe1378267001d29563c28a549bfb0aa43d082aa9bf7077c5374df987fe0f9a6fbcad50f7137d63d386e50f7537ce2a7875f0cd137c62f88626998f19346634def826e1e8c2c789aa9bdb17b43134deb833e18aa6f4c5f10c4529763d08a5c93d30f544f4414f807e053a6f3c10b001d37961ea813302dd378e0b881e102d937861a0833d0d09377e15087a107aa0f1a6eec6b51bb7195c3be86709bb3177c57b4dd1844a37426ebc7270cba2e9a6eac7270cba1a526e5c5cb1b95374e1bf8a8e82271dfc0894dd1842a027a6e7c58d13312a0e32b8a8319fe2e9a6e6c6570e1209b433a8673066e00d43c084fd090d353e3be8d4e9b97177c2714b1d8d6a2c7268dc4991a3528863c08a209b931cb43cc87e29b8f02b405486289b8b16742cb8ce29b8733342b94dc186fe1d1a6dec41d083e36f26dfc7a70dd21eea6dec80d109e1ef43e087a70f5226bc378836a9b7712442bc4db9840e05524bbc285050225da6d9c795023e12446d94db78412189a6dacd13101d36ce1db8db18ec615da6d7c6e504a625ba6d6c795023e2cba6d5c11f02a936a60a98da781de03dc3f74cc5998a05526d2c0ed0fe5368e68983b69b43139c4d74d9f8ee2159a6cec7a90f79366e221844b1a86107410589ae9b330da4105844a9b2f07a40a34d959b0e19a26c9c423084a26ba6c8c53d001d363e017803b05ad3636082810d001d362e0fe8626824f033c0934d89904a049a6c3c7590f7136163ba876f155d360e22d86689b03101c2214d7f873a1e8415283ce9afb16142bf81e901c205026bdc4f9091935e62f686289aef161457a87791701355e6ab86709aeb203440380769adb1eb46b64d738a5615ca6b8ca31076535be29c85609adb1ebc4d74d6b90ae104a6b4c1150b01359e3af86829acb19743bd4d638216159c017816c9ac3171c2b24d5f8f5e1f5a6aec4791495356e22d87050cf535663b1875517ad355e01d84869aab12443414d538b8e1f226a8c2090891044e3e386fb12ea1f22087c10f0012044a545c4911515353e38287c69a9b13e433d4d4b8cae1a626a4c1150bda2ee26a3c7790ac927c636189f09a8b166c2b34d43883e35060fb84449a7f0edc1d987f503ae209c0944d3d87fa23fa69dc7ef1a7321bc2494d3586a634d25c2c3a1170934de1d1818707e134d612282fa86ef0e2c1bb4d338f6224aa698c39b079134be2498d2d90e221ea695c6850d060a1c40b4b1b82a22c6c3134817902e124a694c1e10281349e28f84d29a4b1584691c56500721222690c04101e6055a68fc75d0fb129761e983c707920a9c52e4ce78dce339a68ec5310a6625ba68dc7a3026e26aa68cc2f70499345e1ce839f001d345608e811912ed344e1c983950fdd344608f83b895171aac545876113052a2e3ca8a8a96930e1428e8b489a1f1e0423b8d0b0ced343630689989a171da43ba85669a1317d431147358e6a1f8a683c289058534163c785f50fad30563c78573182a1f5a681c36515a53406376897899ff0d5c1544cfd8cd21d7c2a546cf87ce035c1f283e70d9e05ec418888099f703d40fd8aa099f304f42a089e48da31b443b24cf78a561e3c2fa854d0aea052c3134cf5872210ac4c14cf38852109c3fc4cf18e0e33be37c84e2896b12d43a24ced88022c824dec0eb137933ae38d87d699c7338c47f4ce987022622673c64d12f13396395874a99c72fdc4ee8bf719be1004670cbaf11d1337e65c89dc8833072c0ec8626839310640e48444915b0e5c4564cdd87322e7a66dc34906820afa66cc7ab19af100c3de4cd584c60b020e4c1c907cd334e1a0887899a319343344ccf8ca21d92546c391151931fe1c8811b18fd33363af868690731fac41c4ccb8e521f82664c2bf04fa0f1a663c87b0c9e1fca662c3af0585330e1b084230885330635d8cbf8f42197c1528694997b11a412d8aaa99670e446594853901e025c3f7885306da321a65dc12b02a932e61fe8900996f0e444c14cb588561f62659c42b07d532c6429836c995f1bd4656c4db113932ae0578156995314b42a54ca78e3e1f62652c369040a112a651c1f502360552650c1d107cd327e02684b0993b2a840ab8551008211b2632c64f18c92a8e3718aa30cf1326e32b86b70ce52fde5fb88d4943f1e7c50f4c99992e1fcc549c0411525325e1288281057d2f5e1d98bd7076920e641c8262992b124c3434c938cb619e2648c6c1090d323e30687e6991b010412d82c49917020c01e4c8983e61112643c2c5046e0b0a642c1fd02a1320e1a482c297ef2fdc4874c81810e141263fc429076931ee38d86e097ef24144598bf711fd31ce3be8c518e0a1f125fbcbf718e61e1463d80f701de) (ReplayFast.packedGroup 6 0x3ede02a807b038a00f42ef84849f6b1e8415383ce9f67372c0df4fb182c60f22650c541027a03a451b8e428d9f32843674f41873e150409e8f4101d13e3e32f8f8e9daf3b5c4884faf830e03a2027c4af0fbe013a6b1c1370b1e358c0074fad97a212aa7d5c497095d3ea629c8ded0b053e9e0838055043e05a27d2c5070955292e3c08a4a9f47261c5134a4b8906292a7d0c38d0e9d3e7e241827111553e761158219013d3e6e09b8d309b831af46e04c8b820e322a4f9c77d04da27ca7ccc58f14252efe0b58171026a2efa7cbc21f013d3e562e48f6892cb0ddc4b24987870a087c4c34f9381921d1a7c8c107001d3e3e152869893ef0a644fb4f8d976e3da27c5c71b0bda1f9a7c4c05502e13e160318f849f0f018c04f4f85843e05c27c1c3d505420f327c0c6cd19a53dfe5868a2694831a7452086949efb1af439686969ef70df438b89888cf31bfc33c4f798f0e1e244a54f77854238bc68b44b78aca12dc2b44f758d72195c5338d170ef53dce0c584e291a3151c4ba88d09ee33da433b4f6f8d661abc49c4f6d89d61ee27b5c50f0c453da623e84e29ecf07f40ab4f658cb61dea7b1c47d0e2a19ea7b0c72d191d3d7e01f84ca9ebb0a941e34f5b8d761d127acc11502a92bf635d8afc9eaf0e6c3bd4f5588f204342b14f538e1614543a24f518e62027a7a7c1d702a93d3613e83cc9e9708fc1544f498e5a1a52742c5391d0a16127a3c8970c092606136865713013d163a887bc9e6f14e479b4f438cae1c245104199837607142db81989e8328dc2c14ec58a723b1279fcb4f09c53cf613582d5005e00ac2b14a4d8d7e12645264f3b8ac200e42b24f398186032416c4f378b1a255279ac53f1d013cce05f80689e6311ec0074f2f8cba3a0a719c4770ac523464a28e3311a13cb61cd83ca9e5710542214a9f8f460e6c54f4f298ff621d2793c007107e097a792c4910ae53c8e04181c29e43116c3374f1f82461fba78ec7f51e37207c07f4f19833e189a72cc3c71cb20f3278bcda718953c560cf854c9e2717d44d44f11848a0aa2787c1ed17ed3c3608a85789e17102c5904f099b4e203a783c12f07953c163ac86849e070a1c1614aa78f462a9a780c5d70f953bfe20a8c5e9dfb014440187f897bb2f7434e4efb84161ff277cc46116513bde14483b09deb09ac7524ef38dda29122b7c56f0d0d3bc62c789989ddf1d9c3e34eed822a1622775c11507613ba63d584010f753b9e06783b69dcb0d9c4d74ee391120d7c1b3880e9dc30e5408b83b6979b0e445e64edf92163b7635788d49db72e1c38783328eaf0d3c15743b98eba0eca1d8c3b90eae0ec276cc7a1054a35fc0ae83c69daf1e3c48347538ec21d4c1d94295852a304a76ac64312113b4e2ed81c4962f0a6c58b4ed186660cb4371824f0cd53b3e5c38eb0952b09a438a8a949d9b1e945064ecb9d961122763c7011d8d3b2e10488b29d932f9c3e64ec78e2a138a762c5610366159a761c479021a159a760c7c709fe1f2275fc7510f752b860258ae09d7b1aac14484910f2e260c34386890ebe1f542b94bcd88562f32591c4df16453aee07b8cbc97d303bc5f44eb98bae1f2275bcd2f0d053ad6241869a972f02cc5cb4eb38e9a13dc3a34eb191160cca44dc2f711353abe394874a9d5b11846f94eab83160702754c6fb0f953a9e0c181ba9d4b020c19b4ea38fb60d2c3eb4ea1812e229274fc2f507dd324633c867309f2324274ec6f90ce53a6e174832c9d33062c1f84e978db60fba74ac7c71bb2172c749c6fb09c53a46067812a9d1f204c413812a9a031a946804e8d8dd61f02745c051100a21d2744c3d3079120ce419820e9d0f28c44c14b178742197c1328b16979f38cc2b246b18d622f3a742c539133235f40f48e3100120502614c27d1851222e387888a9d070bc437e87270dc13a060c585be9cff1e0468586709cfb288423b859b1a1539ee3bf85c70f8939e60238db89cef01245704e4b8ed2392a6e6c37f1b99291e3d18a4681bf03bc06f4d198cc234626dec43b1b7938ee3c78e3a92af1e5c4ab4d118f2e34426b3c7931acd392e3ba8e4a9b9b1ad46e64a478b2a291a73ac40111fd374e3878dd295071adc5414bef872e2fba06fc39501bd2f2e2048bca97370df45cd4e558f0239521e0c77307812ac63518ab09c531b147144e218d8a3882739c79d16752abe3d18aae957b195c55e49f18efa27c268cc3a11a3130ee3d78c3a983b195c60e45eb8e0e17aa562c5411589390e3d18e429baf1aec6eb4ddd8e0a3772738c20b0ff1349e2ce8d269cdf09141554db5808e01046da4c038c961a8c6014e6d817e01b2735c2f107e939a623b85669ccf1c0c3e34c85823e3212732c415088936ce1448db2828f051c0b743298b821734271419580fa002401d802d06420ca41f880cb0a0a06c40ca4e638afa15ec2654e61874600340048bb29acf359c2bb4e5f8ede1d9c3394d4b85421e846a54e5d870e384272dc39b078d2e6e1358b9a9cb31e8c7074d2f8bea17c46974e578d8a19c272ac477149f1b145274e53820a003a6a5c6b91a95394637f87c687831de41e085889c9f2e0404f4e4d87362cea725c5610aca00e4070800e9c930e1c02b82da9c8f03d45544e458cbe0a6c34a4bf98d462fe2721c541027a1622720c50d041618aa71fc50d0c512b3e351864b159d))) (q (q (ReplayFast.packedGroup 6 0x3ecc7ff416182c224420ccd0011ffd05862a983a702c206643b6839b1aca3eb47f1501f920e403e60688fe9f5b052480785dd161a3eb20ccc19902c24076483901b8bea40664d488c2a02f17d461083a7202b0924093c52b0bea1f743908126a00723a47f088c2833305840cc900311aa404c7d650038bba1dfc5864fada0063eb2809c5dd0efe1f346ec86fb1ee73dcc1f8419982c206648094d659aca2362809c553074e0524807d00f083624941248922a0231d9c586500f920e17d46068a0d0fba24a4491875b0e423084093c62703ee082c093500398b623fa0ccc1991f670fc480083ef03161d9c17b8efd9bb2138a093c8130a9a209c0934199833223525a5c36708951fae1e6835307dd06660b0859f0332283c5d687ea930f061c5a5809e8fd7261c04f419982c2154c2cf83a7029234dc0cc8905120e092621285f5157e3084313812704162094609419989420524486890511d2241c00786a91fe20d8c2fa801108921f740fb820b0e421a0477e82c282c71c14360867282c3154c3d18595093a05840b1876d0ef20e741cd85890fd63f8c1e682ab013a186c2e58b0c82c705843d183c882c3154c2ca849d0f4605840b181990ef20e7c1ce839b0b121fac7f18a37200606ea0ccc1990492403c7f14963958e23a2124c19902c605842a98595093a163c3d1900f0fd609243b4876b0efa16242f68a37037e3ecc3e182ef0dc21c6c3ee87d708361d6c4b142498f460f3c124877b0a7e2f9c3e3500f8f4640061e7824507dd06662a9819920023f8a806cfe52017317c47f5009970e0cda7fdcffb200f23a4650c405118506660b085530b2a12746509001033140162e581be8333058c0b087a303321fac801c083001d06660cc83cf013a0aaa800c7a31fff0f3c1f7835305553ff62fa8c209ff7110c222836304062302495c92b1f5a38744a48c0d124d3fe61fe89dc8aa724042a989089fef0f5415087a107f62cce72d88fe8aa7154c1ea82a10f4224445998f2d826e3e0a599c9070bea303452088ff0eb62ccc7964ff58bea308460681151e5a23fa520c5f505421e843eb871b078e1ddc52045538aa6240271fc2011c7d154e2a989089fe71a2c225844506d2304a345c1f103fe1fe22a9c67d074e05242a984a10b2a166c4888907120a17d47f88c21092a21d4414868b0c4d35062128d409fe317d46b94fef8bea283471d8b410c461eb43d7849509ce34b2345c52b03ee049c2a645538d16154c7f6c9111fd7243c7f4c8c31fcf10245904fe5883623fa2a9c68b0aa624447f1c8ff1186106c62f45538d161e841cd88d51186154c4748fe1880a0d8c56045539fbe24143bf855316193f7e48186b3040624442a38e410c4e17e47df8fdf12161df46418c449fbf2aa47ea80f101f2094c3f94fbf8ff2304c1b084489907377427c8fc48aa71dfc2e385d90aa63efa61dc5f51c82188c3138509088207dc21e8a0d1c761f746b684a7190524ae4a68c0d12551a2e61d868b1222243c482858f120e3f762fa8fc39d9a3ede5908fb1887a189a7d6c8f5181a23b261dc9110d1630ec47f89050b1e30344834d65981a238261dc68b0736283c61d890498df237c61dc58f0efe177430e87cd0df61c2c271818b15c52c3638687cc91e7027c4798b0d0b96177c57dcf2f09c51fae46a8c6f11fd1a2e48885470b3e04dc3458d651f9a1a2c3d085470b3e04dc3f5876d1f623f0c0b28afa8d17151c2cf81371aca1fac2a3859f026e35fc7db877d0f42151c2cf81370eda3ec43b5867d0d163284074848f02e630ec48188ff1dbe242c3d8841b08c21f6c3ec84ab147214243108cd308911a2e007877d0ada19f434588d519863eb2345c76b0eda1e846158083038a06640dd85df0f86026451b85270b120f3c347868b0e893ede3d085470b3e04dc3b68fb11aca04dc6bf81371c113a0e0c3800e9c1334dc007877d0eda1da42a38fb900f63edc0e282750b96177c74184e28fd7151c2cf81370fd635960b08101020e003c40cc7a11c111fae40c816302ca1fac7e68afb8a8e167c09b8d7f15f52c8e487840711d12bee7e487a10a8e2bec2cf813711aa0e6c2a38903001e243c35984071f7223a403d8b0d03762c8c2db84e309f200f412782711faa242a3f5c5470b3e04dc6bf881902c6151c2cf81370f421fac1cf85411aca03a40c484e30bbe071428187cc985723fc1fc88e88fd730ac0a487ea9f5b3dbc485890311fe11843d8841b18621f6c2218445015e18847d64fdb8cae1dec29f8c0f0f9a177c7e24fd98bbe3f5e04281c4985720640b185470b3e04dc69b8d7f1856003a7eac46116d62aa2615c39b1f7201ec0e285cb0bbe138c32e8c2b0076377474182749fa7118c2a54fd197e626bc7e7c1f70c4d206640c8fc307363f367e48fcb9a7a243a7e4cb21121d3f0e2a3859f026e3f0a7e3c055001d20662a3859f026e05247e1839f073a0e6c3f5c8d51206151c0cd86b31bb23f1447f87b1001e242c00884610a962aa429780fb185e1fac40c4fc59bba1c14243803b15793f0e3d083c89f833a8c43c87d68a8b0e6c3d08b85144e3ef403f821f161a06ec2e585df030e15147dfcd6509c53ef60808f9095f70e6c097818701d23ec457d4fbb8a763a0250ec39b025e2872615c7a10ef63ee4294805500f630ac2a54fb7843e3eda7dccfb51449) (ReplayFast.packedGroup 6 0x3f3473e8e050cfa05843bf824b203d400e1b188ec9fcb003c7e1cb8511d134063258d009f6f11dc36084c89cfb057473e839b154e241c2fa8fc3121d39f60ae839b154e3814809901c9c0b39f4702815d203e04dc3d18fe3020e3b3668b83c89cfb3edc0ae83a71d9a39f44824fb7920a0574766839b1c0a241c2fa8a35135204544618fad820e04047d9800e9d9b1e8c7cd4e7d8292241c48782491d9938160ae81611cfa19f40b088ff181a3f8c70289069cfb24141cd8aa7120e17d451a89a9022a230c0b582131b09381609b8e05154e05b4737c05d1a2d36161cd816d02d61fac05f809e82bb0574480424b826e092a1fbc6c11cf905761fb815d1b0a241447f8109083639a680588c29b0b05741fb867d02c2241447f841b181a241c3d181370a72092c2c1877f0b0317b47f2424b8f4626ac29c849d0b0615942b385b30972186c0f1816882bb0fdc0b089050b020574084810b0206230c0078ffd0406092c81b4af5880a2bb63e68a2b8e1a23a2125c77f07361e8c29c877b0b06092c51b83f48b030fdc2c08115026e241c2fa85750eb628345158fb7121d28ae48385f5097a40622c0c8d50d520fdc482839b02c216044878a2b2062241a515c67d0f4626ac29c848f093a0f3c13e86870c96205c485458191aa0fdc482839b0cfa058451590130b02400a557c405158d28ae3bf87a31e8226ac29c877b093a160c2b285670b66176423c800f0cc2138a4bac77f0ef5232e0598628902f1e0473444bd897a24122c0c3f70cfa241c2fa819916f240444d48975119513063d18fac897b0e6c80943f792020fdc0ae80eb02c212f447f87b1083630343ed84c1120d12f61fb815d01d605840a484bd202e230c48389a909831e8c515854c897b0e6c0ae81070202003c5c28fb30977243c5918b2087ef0fdc4804199873606621fbc3f70bea0e9c0a4901518410fde48381610f4604dc46a86a907ee230c10189a91be218ac2f685830b0214a4247854d0a9603c407c84e715ae1a1c34182830e3a25ba1fbc161026e419446a86a90f4619f470284bb013a071c1098169007e0fdc260848f097a0f3c13e82c30d0e1a241ad83630c961c6c3a488e90e12242a260c7a31e8204dc0b4805d007e12845578d8520ba1dac2949057079e242c13e864b05861a1c1b48361102d0fde01f84a1026e1e8c33e84c10b0217b451b83cf04fa39bc16183f706d20d8440b90548977058433e8e05026e419446a86a90f463d0457a848f09762bb410f809f079e09f41518687001e19243ac864b136e242c23d867b16e6417c371890f16461eea576c1691f0e017483144bb82c204dc46a86a90f462bd433e8e0520ca3d041278aed02d207b410f84bb013e1e8c82d9063879e0a8c00744bb891e235435484bb136e1b0432586830e36418a576c03f15da0b02832c7a30ef20e6c2c188ff0bda309a831c24f04ea29145c386e30e95418632586a10d0d417e3be8676a0bb04dc3d18aaf0ef2003c11f83cea0b700ec26990598a0e18aa82bcb030ced415634f86870eb2192c3ed841b0d82249a702c1370f4612745578af50ef2027404c821302d20f3c702806c82c305844885053913e1c92828c533019e15da826c26514160b42818c5f5206141261fd88c282c305844845047888a110c057835f10653d361bb8e209b771fbc421829082c305844804b138ae61d7c7a686868aa7016c083904502ce084c04f41619626154c8268161022a04dc61ccc39121a240c6dd890682c32c4c0b090470b3e412481ad01f203228760848a1d07aa41144e989d5042640d2827cc391252413c3ed841b124236ec492504f8eb61ec42ba8924a09b166c482504b8b1e241a824c5f5120e411e2c78904a08b018410f8166a0870454610503d84263e5a7fecfe7121d3f96587890e96272c4c08a8fe50b2a3ff4483503b9ffa252a589cfe50b2a2c4c80e5037934a241a589c1611fca019c589841b11fe0f541e68a111a6e275410f8167020e40ea589c1611fca019c1ea903702ce04040838b130d8e003c4fe829906b60b5c1328c2b08852c4e0b083d51fca019c81b8167020e04045028a1120762c4c04f5039940a027a81bc16107aa40e27f2c5470b3e04dc3d18553206e03ac81e839b1fca12742a685290eb62e0c2c450378aa605842a3859f026e1e8c24e83d5207a1de41cf839d0b1217b481b50418fb2388c38e8bf2a07f1d643e88684a07b05841ea8547154e167a81dc299001d40e610f821313ab275404f49299252309e3d88c26a06f189c0f6903582ce016c00750338e3a3002818d029164140263849008a05f1424311502d87360fbc1e3902b86a639ba7d6c39b1f5905860b089009fdb188c61a8d8981622d820b0c1611211333e221844506d220ca0b0c1611fda05842a983a70292244448688d5121e1aa466789070bea3b342128249120a166c48184910ae62b842bc85331b12304a667c90d121e1e94711819b02921e8c09b858f0b2a241424e8903164234f45918e41170a40a42f685f10bf21624721880f0a52003c40d854d0a96004407d845d01a6333c4d750299f622c3a813c34b0d1140966e382c482c3058448050239a0a408633f8764a003084c0dd4161921224440b08137022a154c48689070bea15e46108491120a166c481416182c224227f9ccc31fe53ffe05488329f5b)) (q (ReplayFast.packedGroup 6 0x17c438d86cd195e142422e86b5156e12aa68cc19b0efa3b0c48147eb824e1fac0cd81490976240c48782ff0f4a1ee458787d91afe1b8c2f886cd121632bc35a8abd09ca34644fa4ec987460f0a3f5c903033605243f58ec3921635fe2308fd51552152c129825b0a5e250e3fa881f01f51fae0938dd91f89049e03181491afe12842ca87eb1b0a049c4a14e7d89ce152a6c2c1271fdd1fae3f5894a9aff239403188fd0b3e15b40a484c09a3309c424344c1898224324a7ce410832203c3fc894f104a00040944c8b86c63602636c7dd0fb217ec3ae87590f5a0ed4336812308d225c2623c18b200930e634c8693047e33fa5a9c2890d523a1c77b875316a50f2e210828913063a1c77b895d07260e540ec87210252208c41383cb0fdd232e05788ca9627152c43d80210a5e207407d4a4187660ed40918976943b1c6c13e8696941329543ee87ad17c526f6234866c929f1fbc689852f076a033c2a6492b850a21e23e9c7650fa61a12093c5f5141a28c43ad89830aea049c48c47eb82921fac2ca891b11c224a6354842109811fae48b88dd08422394260c28913063bdc4ae839514621c842fc81291046209c68983cb90260da462e43c38a823eba125ce310076159a031c063122106c60fb8c4682c309c464540639212240403181611e5a0f544838f83022a24a20b0c3cb1fd60f2c125806302c213043b387710fd604242b285670b9206c402d80671c623da44958115025e0f0c827800f04ce3462495ca1d206a3f2c2fa8b21129906c63b887670212159424f83d51afe05b46f18171022a0f0c0d88a1b209e39f4761800f209a24aa3f5c3cb0496018c1ea81610fd60184033901f18720454502809f042605ac4e98fbc8fd70f2c12589070bea1fac08a8c2112091fae1e5824b0982018c1ea81610fd6407a260c3cb0496018c0b083d5120e17d4486890f1c122c844818d3d1646019c7268b8509823ef40998f85013d13061ea89d91f7a05b2125c06302c21e8c1258fea8797240426083ca925317d42ba875b1481248e35c8dff13d113060318f2d120e17d46ef839b184e23fa1e5c94f0efa1d9c3b6806307aa0584491890b203a04dc26083cb091e09f47a64923929e1d9c03181610496241c2fa849f0efe1d9c1ea8c0d1252019c4de8115026630844918e4d1f22027a4dec7670eda0f22494cc750bea1dfc3b683d51412250c494893b2076118408a8a0f137a3612504c76707aa1db43bf8c6d1d91092e1ea824b02023b624a7cb13203628244a74f4180ce39f623b86c5099d2c4e4a78e7d16261e8c80f806300ce1dcc1ea8f41141e0f0c3638f3186ee0b62589c7a300c60f545894e7d929e1e8c24f806307aa058473e80671afe242c36284cf13ee3cc273ec94f0f46018c1ea890d120639f44834ae782122b9a7a0c06307aa05843f54ec9984215e424889368fd71dcc507816f0fd63e5a4a7c06302c23b240338f41129e127c48388c30bea080c31485070d8e13427c8c6c71aed253e03183d5026e05841e6827d129e13042478f4da0c224327a0c0631d92019c1ea81611afe3b647a081090bba3e142b2877916793d061ea80671afe241c48285f51fea308414c829d022a3c362a9800e9d93253c03183d502c212742608b13921a240c48386a1092217d4589494f80c605844a78ec91e1a127c485806707aa1b144fb84cf08f6003c68b812f07913c360b0890b07aa019c09b816f07920f343bc8d17053a160c5388e209d93018c1ea8161093a130480e494f80c605844a78ec912153b661ea8137049627647c84ec987aa019c6bf86c513ee003c0838de31e9935fe097810102d9253e03183d502c212742608d7f1292253c49c8e7d8bea38263538491162535fe0b0806307aa1274260901f0d860f541cd8e4d141e027c1bb8061043e27f416d816f04de04bc0074b139e1a2c4a6bbc52309a1130609b8d7680c72424031890082bb075c2ba406380c605742608fcc9877042446144c19ffa230c0838101001e2e1425d415d82ba130480f415d8982018c0ae901d020e0404486839b1db2003a260c06302ba1e8c260810b020614e468b800f12ea258632f890c898304dc031815d09823f8c0838101001e15166bf890c8983241409b87a302ba05842a2890d0982230a2a2c39b026e3eb4031c8d500c6403403188c3203e018c7e68161142624140b0813720ca018c7f181370f4605740b0890d11fe1ec420d87db0bda160c5ad876b0a52240c7ed89611215018e0ae8063040605847fe89a50a8923ce76488e88a8b080c48689070f4204dc2608fa9120913064d485ed0b062d6c29489030a96116c2308ddd121512f629c8a4a80c7230c26080632062243a124c0a1144d018e2fa839b02ba05841d381492026243425e8905146a23a408a83631f72018c124844280c7087c0b4806312061acc61d44bd82ba0e6c809890d0bea05842a28115184212f22a2cbad05fe0e6c50788f3170a15b42a28a27043e05a40318e088983230c0ae8161121a241c3d081371e8213044878b2107363ed45918b85001e020c7d3809f1cdf060c80044c18736283c3d181371e8213047da809f043e05a402a8d7f001d05760ae89089c0b0d94812424b8f4604dc6bb8aa702da39bc24e415d920239f4702815d0496042c766901e87f70fec47f4ecd8f4604dc766424b9cfa) (q (ReplayFast.packedGroup 6 0x24a460681ed11fe1f346ec86fb0b03311c27143b99a4635ba0b0c9050772049c03189011ffa23f40b08a09120d058647e84bb0566052448788c31642160469e8763072a23145c2854b001e1fd422d805b02c2242a1dcc9050772240255bc71d0dad250e3508ac88b0310845048fcf1fa6250c5a98ab687732c3409381491412241c2c082ff08420acc7e783b912162adc3ae83950fb21fd41018b8c956f10847e98fcf0766250c1018449174618aa1dccfcf05fe108415987131186080c2248b8d0c561f645d183b8941310842fa8a091ae116062b6842111d22d6c5a981491f9e250c1ca87f50b02242a4a1c3b31e520ed23fac763072615342a58469128516062c0856d08421fd4474812702921df43628d5b156e0fe47e68c7313e237642e5865909c5356e51683b51f9a1d8c6ad854a9f9f17e47e74b8d889218ac1a08b8c97470cf45c64ab78886350c1b3835f174604a2504c4210bea24a455b89591fe21f741058491069228227e9c20b08923f16059862a988734dc00747138e2609b462185cb0bbe3f142714ab7884217d47f78ff10fba28c434083b291e3240c48586ad156d160621085810feb23a45a988c28b0315b40a4819b0b02108420c88f11e520ecc3b18393072a152c2a680230fe923c61058e4108920d9c4784f299e5215343ad8f850fb2209c1a488129e53033c0948823104e206c40980fb0692008c7944581884215b41d883b50eba0e4c51887d90bf20d240a4858112053f36137826711fe231400747f58fea209c20c81289f8b19644f84fb984d60b5274dc6ad1fa939a61368e5e86df0dbc74d4b53840610142224127824e24221e5c4210d522d4c1e54de78206379a6e1c6ab0922370a2d8c5310b6135266a487da824f049c480465f8cbe0e844ba4c0b8406284e20484448fd723f448787eb120d049e09388d4925317d42108a550eba1d6c3d687af076625642b987dd0c520d24340850b8e4621e4453850b0ff913061da83b31e9a04941428be2824f2c3409381491252108448385f51815049e46a8a130982049c0318e689f5b0ed46a48b0e9cd323f47fe8e689e470ad455b4e69829224a421085391186243c486879f1cd23b7c5908b231a7a2c3c4628b850bda17e4007892b0afe160c0088903091e045457083b1076a0e544bb4e69921e1e9429c8a4b1e462c8469e88c5170a003a509c8d500c61304093814911fa10844948fad1426080c222877f121a39a47fd8af50b8e176457d4faf8b8e3da27d6ca1311853ea627486f6925310845a989289f4f11ec33d4f979ada1f627c2c52b0a5e04a2791cb230f793b0e1d185429d6f1bec5f54d858746061c73584e29ad30a2435486891316123c6b448c985122eaa260c90100c6130410188c911ae10842248445135218ac20285f9171a35fe19e834117bb347c1d94b8d816625a2464c4c11ffa049c2608b0d02922414210819b1ff626a42f685f5120e24a4486892b1fbd130626088c28fa3192c35085f11382118423387d10fb2410438e88c916b7082c1b384488fa31eb43e88eb695171dcc5454b1f891e1a1a4e4c9c90076133a4dec25b13792ade3ae876107260e545c687d90cda1b3471e4a8b871e1de458f83b4929f0b0c62e8050925712645ad811517b91606720894f101e0ed468987631fa5130646a8905161a1304495858092970d241d9492b8842018c0a484a11afe3614494894a8b03108448389030bea24aa260c8d515162c3403184c1120a05242b689290842049c761890d09322f7408a858116b513060a4856d1252241426084bb121e24345908a83170a3f2a260c56d08420524260879f0cae240c3598ab68983108447284c095172a2c46a4b63904604a20b1c77d02c52a2e586856d0842049c0a48929151624343cf849917ba04545ad89e50bda1dd451887dd16c60eca5eec79f07620ed413e875d14621f642f6871b17b92a2e5868a8b120a0524761c9031ede3b0a6b2c1071e452a2e0a4856d12521df40318a8b02c62432545c903151632b62ef8c7295171df42b684210d663f14260416389321e7c35b86571872058a464ca451382119c37bccad0ded231608083c2824f242448080631aca163c2cd8127118a3c4c48348c5918a22fc46688c9084217d45458c0b92b228c460583b29acb35944844f4d86d207fc2244e8786c610142214d659aca2402495c7db1d0e28c43ee86230f5a1ebc1d98509125535966b288d49df707dc77d4d65824e3fac0938d649e532c9c3ec4d65961a108403181491aca15b42cf84a11b0a24126b2cb0d08423fec0a489070b2a241448188c31fbe1acc2604b0d80c623f2093c9091202049c0318b0d18dd1fae2fa87ea98df23f482585f50fd6243a605c2851412082c3134b0d824e04242c785470bba2c346b28c6f0426060c0df4b0d80c6049c2c7859b02123ca42ee877f120e17d46398edf121629543ac8b0d18161f32796c03509113ca62ee877f122e1acc3e68c73161a1b8c38586fb123a23ac27182591e4229aa093c90911aa049c4804d898c4e362431143c387460f0a093c063024e108447e43c382620f0a3f5c7a514a9049e48081270fd624142ca8d7e9db33ca424a4d7f894219f47f789068fd724143f58d198d66240a3f5c1270b3e1e7c0a487eb0ed234643c18ab78cc612ec481890f05fe1e943dc8b0f0fb2) (ReplayFast.packedGroup 6 0x32a614c4091a7a230c5c282231f7a32742e285d51852138c00782f101063ac40dd8183170d374e0e78832993b2e140e281bf01063a0a61bc04d058530a62e285d51b09304e21e815497f727ac2464be580e60974021802697bf1b1c1bb8b81053a0b4a0c0c139030203a25c0c6c706ee384404f4b038f3e2f7a564c49f12f9265636380670b3a0b5c16d834f06ee265409a816e8127024c1074ac38dc62912526c4670a95270e20281ff138528de3b786e093870d9c223497d8d8e270a3e8c52b1e4912ee3d08ac2803f007c48442a7840a203a077cbcd18521f6200fc7cf0872018c15384bb11662b2400f8209088a293461b80f512f9007e3e784391592018c4598209054e007c0ab80171701007e3e78439054e12ec4878ac9083623fc21088fd00c622cc1cd83f102e6007c4618a3701ee03bc12788d5083623fc21088fd17ca23a41cd83f103160fbc21182090f9e189c31585f50fa2241c4818e411802304c36587f31606095463a4be587360fc45bc8be4803f082407a81a30aa2007c5c04be58316289c7bd84e2959310e43e780631166082425d890f054e2fec56484490576055c0778be495931f3c21c84bb121e018c459820917f6230c15983df18de0a9c20d8423084a2b2464e80ef022a39e40aa8c13101e0aec3f98857089609442094c37986e2936104897f060e11224bec97d149a18aa61bc20915aa25f25c0c2091ac12b261048c6f084a108c2108aad17e2304c4128c3689771f3c21c80630f4a22cc10484bb15923a9225dcb8108721f3c03187b7054e093c20d842111fe23f41ef8fe70976374c4614b8188721f3c03188b304121e943db82a7049e2c845298fe7097634f420388c319ee241c5c08ea59dfa25f25c0cb850dc6108447e839b0f460f245c0813d170e3a940074f13806a121a6e9c39b16f2374c7b94efd8f4a08243ed8a530fb235447e9862b0d9a0d842748bf296272c4c2a842a78f9e10e41534c6f81ee31ba771c2e91d6139f613890089bfb1c243a749298a8204f42c142a7854e018c4944cfb809a1acc1624ac9880e25fa494c8b3121e08243d28ff916421ee425d88ff0dc633dc31589070a0e24a41bf874f0d8e1b0c4818e9b121525f67e78ac8925322cc104890f0c56141c4be90290dc61e9446a83df19f6108447e839b0f462e04494869f170e1d3a67dc62b09d23f4c3ec8ecb20823e0256fc75b0a9d293e6898bd6949b1d6c73e87b10f5a1ebc209885f11010fe61418da6854f242477182a704120fe446180f50e2715440ab80191ac10fe64848ee3054e2354104871312060fe4210841b11fa23fc1cd83ef07e228dc0c587d18736283c1bb86c70c4e18ac2fa8507120e1f4458184e3149a1c2c3a483550e6d1f4637d8ade87f3240c484844906b6111446a86c70f6e3f3c313862b0bda17d42838907149e242c3e8890d1bae33ec58188ff0f620fe45644b0396063bf267dc4990f3e1da43b58a4d0d32287c47e827d1dd52c0e2e58f34949f1b1c3be870518e61d242ef85cb0e36138c3ec8a4f0eb62c0a389c90904121c4c210841b084623f447f839b1212189c3158e9b1802242c365877d18e6376479f471392120824224835b12123f3c3158e9b1c82141c284890b18e21b0c389874911d21c6c1af8f96854f3b8c4848bfb054d3276210841b11fa23fc1cd83cd1f660fbc1e483531bf92fee10480f5180e33ec0fc8f13135205442a88be91f9e18ac29489031f7e241c2f6811509ce21ac4388825143e3274249812b17f62432153c06305660f7c77189091e521db43b3877d12163b7c5f48e9b1206082431385f5120e18ac28388c305662f94210841b11fa23fc5c08929205a0f1c1f783f11a6e2b1c6eb8245054e062c474800f013e138c5f5819519913ca64848ee300c60acc1ef8be90412189c2fa890711860acc5f28421083623f447f87a307360fc41e48dd9205a062c08a84e302aa375c026890297cb082431385f50c56141c7e78df10f6e11146a88fd306b60d8c1b08fbf11d2204c40788250e1a20bc42d817b08261ec43ec871b0e923ca4095839117c93ca634f8209155a05546d3804d185e3b964db89029dc7018c45948878ffa2fcc4438f6a9d570d1c3424d718e361d226b0c5510c56055c0568c550952143c0298805110d356e6df8ee49a47371c0aa4cc9944e0e144c44c37986e00144d2812a990709f401f82d498df01040ab4ba3990631ca5c6c70305e20cba586c5cb1d552bd632c867295cf1c5c3e64ac9971a1f62504c7af0be21f6a4bec7af0be23ec43ed492988763322478cd431dc6366a031c06312211fd66a18dbf1dca366a3f5c10b137d19e6025897680c7018c48443c384ca0a6c16a42618c961d920b0c6590cf1018e0318900824f1dfc29d8d6080c71fd403187eb00c605843fa8c6f024e243c47e8b21121e10847f388c302121e9429c82b3080e34f459183c3170a003c008805b04d6020c525803d1216116c23c89030d5a29542f88fad0fb21d841c9839511e228e413086688feb018c09381610fea282447e8421125225f4461492982c21fd44944a098efe24a446183fb080a23a457a85c70bb2138c38182f106fe0cbc132826b177a003a494c77f15ce177429d87cd1bb23a4a3fac7f502c2163c03188fd120e080c49447f591860584084858f00c623f448385dd0efe))))) (q (q (q (ReplayFast.packedGroup 6 0x170c224835b1ba5024e15a88fd121e187c3c286af09820f2c645870d12061e943ec8b0f1e7e30a42ce85ed0c3e230447d822312562cb447a85c50baa024c36584e28e1b1e143d287d91e7e2c3c2308a3919521e143ec870d012717ec2ff87f719a621e441a809308910f2e3c283ca89831e1466184452022333a15ac7851fce247c1e587a10bfa24f42ce851f0f0a1abc7f389530bfa24f435d88510eba1d6c3d683b507663c5408a827d0502112451e82b5129a130463648518f0a1abc7f389530bfa24f435d8f4d0fb21f6c38d85ed1606253429585ff1e2a3efc224887106b60d8424a8749012e2c9437188a50246319439187f308d228e22fec7850d5e3d34230819f06c217f43ae8759184a0eca2fec7850d5e1f643ed8a390e46229c3fe81d90bfa0ed479183b08f431e147f3891f0796254c7a6861f198611143d081f1127a025c407859d114a21442f687db0fba1eb439148519256253455f80f91a2629023d0c78508863f9c48f83cb1fe51c36620809510f109e648588b320f60a5445c861f0e1a09e446a88c30446175c5008bf5120623a435684610f4230ac3e58ea90dc61c2c271900b1be51e861ea8785088611148238851186a24343d887a105422cca13cc70d11aa0f5456489030b3a147c3638067132a27bc6f28d27207e00ec13c4ac991aa11840cf835b159211141fd84051fee193c474890d0ba6170c601907509c52b2623088d507aa1e1430f81ed03fe07c483f89070d16164c09b896902d60d040758adf0fb11a2e0f881ff08c21ab4428835f0d162f4440184ab009e419407c8c548e1b1abc38688c30bae28045fa890311d2118412c866f0dc63c02386ce870e1a41f480e83fa8e1b3a1c474870d0c3e1e144818461033e2b244868ff307f63bf43e58f2f1d053fce1b084611e9a1abc2228ff303e221c483f8497095612bc83282bb09d2401283fc46116812b26159867d0d922b220cfc4430892067c2a8507d8a3e1674221844506b607b44ff86450b8617b43ee871b1ba73adc3a54ac986b6192c3578ab118061b8c15a8b950e8d24ee363874c90a32ac41858c0286d70d046e9420f86d621441074295920a108447e841b11fe242c1cd88b920f622cc49d903109420e6c56488d51dbe40742028ff310063f6c14a825906c611a402882c492770e6c45c893b2063230c2eb8f011d322a7e7548bea92770e6c45c893b080a0fbc47482f11dfa3a0c327493b91721e1449d890308c22a7c46a8295203b23a43278efd16f23a0a54fc39b07aa2a7c25d8907121a192c81842959fb63fcc40182948c9f2fd44744295884209641b1901d0cda0afc3278294a0f722cc45c890f164230a459148b98f0a1f3c21c8063003e22e283cc9e3121d3fbe59182ff1f96243c2048fee988322246208fc09fdf23a44618223170a3fba49dc39b1275377e70e890e92771a8435786ad1276377c46e507782e6069283ac24f171941ce23884e2a0e311dc26784c9018601a4016802b1a1d41be02484b0a0db171c271506b8e0e19ea834c6f10dd22202833c155089204741b0836920cb20344418510a0c709f41d850618e0e19c26d8c11f1b6103be3c880ee9ca7394c2b2505f8e1e1d3a6a4c7b11a9228b282ecf2d0ac536c66d88ad098270f2408a8c129ca73cec729505b8faa1a1282bc5310ae941563758d92a09f199c2574c818a321c3c6404d1f88ca12ba50ec11f1a3e28741d8504b8d8e27ba74ec6591d394106796848909f60cc23f5c4770d8a276c3f58d0ea07f1b1c1bb89fc9bcb086c6f2503b890640ea7edc3691fb540ee0858562a06b195c35a8abd0ce23e3c4f4c03b001d26562ce806712fa0f544f48995093d2b262ce83d500ce2a7c25d8ac8a06312443e887d50d050a562118294a0531c347804679808a19e27c4c10b1f1138c6033805b1c61407e35386a112714076354864b137a09641b18aaf18060b140ff8050a03703a43b883c8a02f1bac33450158f420a841e741d183a2035c7474d1f8f22347c5684ec9827a3b22809cf87099540460e58c350eba0ed20eac1d503a228c41da500b81d6311a6e9c445088602bc6e94d5b86be356a0cac4dd032935a63ca8d6897cb03cc5f250058d5a2e426b1c7811ac51a963ca86a49f371e7459e4f5d8f423d7256cc6bf15b13dd63d18f9a985b1df46164a958f022a526adc4071ab51fd620387f494831e5c520419581320652495c79112552f962328be49b871e4c6e14dc5856637126b1c7a11ee9338e29c8d6291930acc67147518ea240fa352c6a511913fc63c78ff09ebb0e747ae4ad98b2a2b620c0c39f03011f463c987d09abb166c6ae4f9180ca3e42800c793159d346e2c68d1a8aab1e042aa4ffb88123d127cdc3d31f35260635a89809e871ad47a14c2d8b9630b254ac65b152924a63d1892882c31df40b04fb587363ed27fac79d1a613e3e3d08f8e9e5b13f47964f1186a63c427f7cfbd19393f5e7eb84e29fd71df460787cc9fc705cc1f84fdf827e027a7edc1ff08953f3668983b49f6707ec07a81509f5b1e844864f97982e05527bdcf7b19393e0644488429ef717542714f3f8dd61ee22a1c00f111a150a79ac5c51d012ae63b387690a56047c1d88ab90aed0a9e0f982a69e53175c7874efd8ba61c5c3e54ea59d72328447487038f8e1f2476087031d07170c2714e1180aa) (ReplayFast.packedGroup 6 0xa5c48548c18a321f8c39887e50c22285c42a896701022f1413b85a28c8714642ea87e70c861cc44b348b9841231ac19f88b903b6189a45cc01f086e024443148558fca1f8c3088f5090a308243158c6b1b3a1ef459480b30f4e368213bc37704ed20d63c48d72906716ec4d9431b86360c6400e80768f431b7469a4581935a180a16fc6f10f810a5e6ce8df51d1a26ba14ac5ed10cd02466ce87bd0f822ca43d384eb0fed007e00f80911641007e00f890e841f230c049cc9d11d1007e0488785003e187c049829511fe106c3d88c49088611143ec820f015e0d0414b81d11e110a5604983c483a30e5c16f8a32812702443c2801f0126074414a8443088a02bc0f681f311d20d7c30f88c3052e175c78080eb1d521c2c2c0429583a21e1400f8421052a23f20e8c09103f603d47d984450896055c210842301561e8455f81d08f4303d40d2409381260acc3c2801f05fe083c04881fb01ea11142258157084a108c0558968852f1e1456a8c4b0fb5024e0488785003e151c049829705fe083c1e2cab511fd0a5e3db8149052e0f1445f88d90bae106c52d8bf6878b1edc1e2841b18b6111479488c0878b1edc46388ed0bae3c3c563429783f62ad4225900311b1024e3c2801f052e024c75c88c2852f0a5c46a81fb0122258a14bc785003e0bfc107809103f603d44e6876d20ee0fc213bc0650195092614b824c833f32a4663866d1b5e19a2048c785003e024420283fb056a23a44e6864f1dfa1db42e18bba81231e1400f824901221e140cf801e8123024446a8b23121e230c3d28601170a0dfc77a8c4281231e1400f809104933f2c61582ff041d02463d08785003e024415987851216230c76f820f0bae339c7808eb91d520964371870b0ed6138c4bd866f0cd616a474084670eb217b47e04091921e2c8c3d087850566007c48588c3170a02444818249049e09dc01b8083078a17142ea84e305e23cbc758890d06b60e1453e8a2711f90f1664e81c3042e259c0c58b871dc509265c2843902920acc1ef8785003e092421088fd07362de474c84e30baa32043878a8f08ea0dcc5c3800f02720f12124c7a50492180637187b88a233a043bc8e9884931e143d287d90e362e1400f8511121a09240758d37001e020c19b8373170e259c75345118a3e3d6a124c7850f4a2c3c711885481231e143d287a112163cfc1598edf003e187c230804d195212cc0488421084a108c47e824920c902463c287a5161e1f6451c8889110a223c2888091040a419c30047a18a8e353c7e58b23056a1e8434588d504da20cc46147a18f0a353c59187091f96007c38687a511862e143d08833120620d435a890d1c462144587885501d634dc00780831cfa060c10b81ba90ab1e1400f861f18c630f462548518842332447e4835809a1acc384878516e6397c22d84b3095e141c24788350fb21c6c3a4835b058609f434086978d2e243241ac43902920acc1ef842111fa0e6c6094833970a1b045b9847b08e6003c6c283a31d311e866a78b231f96230c5c2827118851c366a7890e8d17235459186c30e1209b41bf833716e6130627e8f12885f355c339436b800e353c7e44295873640c213ccb8511d507fe6b887d6824311cc8354007920a242c45c836b0242001c0ff820f918640a447441ff85fe30ac0cfcea501271db481840078242024c14a8279000e22e430f819f0f0a110c22280af041e40443ae8b091065067e0908093052a22e430f8785088a4044823412186d60a5413c80071172048420283fb11aa23a43278efd0b86138c0cf89030a3e412a0cfc6ad08c2067c1ad854b0aa241d42a4412181260a5413c800703fe0dac14a8279000e22cc45c861f024210bc48186c7098117f64868499120d130628f84c08243187c21788dd0b3a147c090869f0983110c222835b03da27fc2e18b3882431e14221844513860d7c0f681f10c8a04845c1442f88c2067c222907f0d150dae14a8279000e22cc45c8ffd06d6243a1e5c2ff16450dae1b583cb0d42101c21743cb86d6101c3d287850fb20f2c217cfcb118623a47f7890d0b8a175457d43cb8f4a1e1479f84070c961c741e588d512061674363806712fa349c247845b0d0e270413e824f05aa104e1bf88e8879711846018ca916250dae487861f06d5083e05787d9186a0d04107436b8f4a1e1458787d906d6110a15ac409121d07fe3c28443088a07fc0f88d7f12d104863ac8d6d08ce1bbc334409384f223f2003c8b30f0a22e430f86af01261edc00388fd0982048415a87d90fba1d743ac87af0f620ed41d989bd0502104c0ec885910aa1fcc40a81230c010ad63c288b91166024c003861f11fa04841e584c10f6e0ad43ae87ad0f620ecc14287231ad6227a15ac7850fb617b438d88b90c3e001c459809311fa1edc15a87850d5e130409085fd0796118483f8a39085d17f61428a8d06c2336c1d98c5d0826094c1ca8c52885f1c8c450889f114e21c442b849708261f7c516842f0ff90486357878504b20d8c15f8449058a0a148088ffe800f22e445980930f0a1abc30f8f4d11fa0f2c00387d90fba1d743ac87af076a0ecc4de81d9050a204c4498a410c01001e2fe87850d5e3d343ae87590f5a0ed41d989bd050a0a0439188a7114a1ff409080068bfb1c6c3c285fd0fb617b415ac9030b3a147c322863d03da)) (q (ReplayFast.packedGroup 6 0x394015805904ee08240f58908859b17cc444427780b200ac07281eb1856144c3b3851a83d740a461540e58056016413b879d07360fc407281eb119e0b3480341eb897e039613b8059087205240f580e5200d0b3677e8e0d0fca2ef441940e5975a0e6c1f8879d0fca16ec0f38833013e2ef407282cd070907ae13b802b0f3a21440f5427784ee1c0c0fd88c28e071c0c02c8277200e00ac4e6876710a22422381c059005609dc80387031dfa3284476864f191e170c46c427784ee12fe015820903d712fc3b581eb121109de01582770a261d9c814851b97ea177c2e5890909c6189c2f68cca8a2712fc015427784ee112401584bf11fa144c474836311a9144e3b4805904ee112401587b70f1623a44ff8307061e2914802890d12061af455c85fd15f907ae2eb8f0103d62a7a288ce930f8d12fe74a87c8805700ac48780590812230a015c05900563f2a1bec497209d07ae3048f34835b0c1c187866a805701645918b85005624240d688d503d60e6c5d68bb114222de404f8d371d322e1c007851309c507ae13b8209029223f43c58ecb187e31bc31583611ab2293c2a58885101e139c287804d194506b6015890900b22c8c5c282770a8e10e40a48d37035a003c1c787730ef20e6c1ed88fd0f162b441d983b51d9636dc483827d022a0d6c2f68a8b0b1238bc25f85a68057243c02c8b23170a09dc2888d37001e00440f588d5005623f43c58c3f17ae0e3c02c8511170a34dc007802b06fa0fbc17482f112ce3dea1bec01101d609dc47e8c631ab215320f5cb851a6e003c041826b06de259c1be8a27013e06b447e861103060e3c3c5897303d50df6135808306fa26245d28bc70db6146c27144f78a521dea0d6cb851a6e0fbc74c83f1001e0ba417884e30306020c04f837d1dea13dc27d8ba5035a0242475cd870cd5144630485c50a212306554890a8123015c135803c80b3007c48880590ece02444f3890c812302444d987890a56258c02c86a10c9627ba048c9b300b227fc47581f31182007c0488995184102466ce8090936726cc48349639366241c4b188fc91db23b448349ff98ea243a4f7c7670fca1f8c2f6871b0ece1db42ba8c170d0927ae70c809e9367285c4d949ad81ea2afa4c6c5231531016602c81fb11d525b64bf890880b326cc4618eb900b1254e3cb8db080b3016448748b995ae1a1436a823c852f019426640599366254c02c8277052e147c4b68b46852f240c7b0849b120e2c7483f890a80b3263428f8277121a1e1c222844303da07cc102835b117227ac02c87bb0dc61d3c34f86c11bc20a5a02cc8e911861eac47f8b85144e34dc007807f00b2032a4c6c277120624343c386a7088a110c4f58de1135a241c306898c93d71d643de498d84ee111410281f30d4e1e1c21c8149131a203c15983df13d62a1c6d3865305061a1438d8ba093d704547fa89c393ba23fa4a9c9531367230448449538c3e09dc00f8a17120e11142218d9d03e608144a988fc935b14ac3c984910aee26560a58abe931b09dc222844303e6081445c896892fb1c1c360874492c7047c13b8c2115a20ec4222844307260cf40f9820504123c5c1534953823e219c1d88603067a2f02475c2770889230613b897e91730b7c6ce8d5a84ef007c13b891090ab27ac3888dda859b0f241e782cd07bd0b261ef83c884ef09dc46180f5157e23aa13bc2c9087a09dc42a876d1d7224243b988508d331a644864855859210f44608909117223fc20a885491f7372448648b9859209dc4608909087a22e43b3885091733a646ec88b8918323ac13b814911823ae4476c8fd0ece23b2475c2c9120e285c484879b087a2142164c8fb05922424104885591fa1e74428472d8fa2240a164c72d04ee1e2447d88fd0f3a14ac21c81491c1a1f943f185ed0aea045442a872911d6138c3b6870b07920f3c1ef82cd05922f0a475c72911d6138a460c79d0fca17b421c8eb90eda23041ef9043079123063ce85470bae1f8c70687291182138a495c4e30b661f2247dc72d04ee107420f8797023e24ac3b38799121a254c4848209089636b4556815501ee02ac47d898c92a73ae47d988c2925723b439648fb851236d41db48ed852a1f92475c70b0ba61f1246cc72909c509de13b890e91731f1c5b884e28e5b241c396879b12120824428cded0fc91cb650b890684ef007c13b89108c87079c2dd8618870b14741c2905e84ef3fe413b89090c860e9c3db88ff11720e6c2048b2317620fc44618b79144e2e140c5818709c60e1400785138a3a1c3c0ca8988864b076c0ae42778c8609dc015c7b7081234f45918bb111860e6c5d68a2716f22e1403f8d371d32259c271800f0baa146c64e80390056141419280ca84ef190c3ce8439029221547068a170fca1f8c04c8525120e17b43968729106a308448684e3022a075c24884e51206214422589a303da230c2ea80810a2609dc46a83df1fea3712428cd9d01420d6c19f8d5b052e23a438486c11785190e428843d11fa190c48486270c5617b428387e50a8e05243cd8799120e168424f890d023e2d046d6815508b63d7c481464390a234f420488c311fa285c483811f184217b43f287e70c861dcc3948f7290a3236447e841d083e214448448d991fa187c00f841f1b3a285c483811f1842024630180911125231e352890a852f) (q (ReplayFast.packedGroup 6 0xe8417982489aef0b0418382c29ad73eb41e74d638a721e7c3bd4d57869e0aa262bc2592009244e2498c5684f309e44894d4b8bf230d43134d298b1a15fa693c58d20e10a5e3638523052d348e35e8fad05421a62589c7310fcd2436589890c953b2a744864af595ea24324b9c973121907ae0f5890c90ab215448640ef81de243252fca5f1219287650e890c9a3b40544864d1ba06a2432686ce45121912ee25d890c99f3352c48643c38786243232fc65f12192e8e5d1890c8cfb19f48164923924624320ccc67d033130e661c890c82c7058c4864ccf9a362432664cfb51219206640c890c99833d744864cbf8cfa3de265bcdc1121926064c0890c92cb259448649f593ea243265acd631219329e7c7890c95b32b644864ca39f0624323abc67d0ead327633e902a99373d0c4864c8f9e5e243250fca1f12192c5e58b890c948f291c4864c899c162432642cdcd12192e9e5d3890c95072a0c4864c819bae243263acdd512192af655e890c98df37744864b1d963a243260acc151219297652e890c98db33e44864c1d983a243262acc9b1219314e660890c989732fc4864b15962a24325cecb9d1219239633e88e48ceb19d44864a5794ae2432534ca6912192a06540890c93cb2794486429f853e2432347c68f12190a6e14d890c854b0a94486449989322432397c72f12191cce399890c8e4f1c9c48642a185422432348c69112191e663cc890c8f3f1e7c48646bd8d7a243235cc6b912191afe35f890c8d9319f436446b78d6e243235dc6bb1219261633e8984855f19f415742ab8cfa0aaa158c67d05611a7634e890c8d2b1a5448646938d262432346c68d1219197632e890c8caf195c486449f8cfa127a39bc67d0e6d0ab633e82ac893b19f424e46b58d6a2432621c6f90e8931061c486c30e9d30f622a845306f60f7261bc2bf01560b025ccc04d17312b560268cfb14f62b541604c29840e348a012ca45004a19a2612c681076d305e103862a98271d9c4e6436b803e0daa02bc0571f71161e2c384c8968f2d1c2254bf78b363d025fac06707ae0b6a5f3c77f0f992e862298ba11ba12f5e1eb845097ab016c70f40e5853203925e8c5390b1e15925a2c38316892f1e3608a20978b1ea43dc402d805a032a4d8c7b11361229e39188a70be217e4285862b040e1ff25a2c4551ba21cc43a3874b0fce17b42838743168a18a25e1c6e314a507be08d81ef02a12f063b787e48807100c5904ad5867a2f420a3c0990182051a40ac78b01ea055c0a88551183e2b543138acb095202b408d801909ce11b44348815101a1fb43028431194d2e963cd87e297430de42284b8b86420d3417d4b898dc63c8247cc8f918152e163578a7e969b10ac3c883910f4a2f3414083eb0fb21b541718849113e1c8a5a5cec719252d1e22182bf058a07341a38ffe94ff1bb412c8a7e966715d42b981191db128e63c386a7092228e2596c30f062633ea591c207008e18ac05982c496271aec393874695bf1acc3c482890922370c46c8b110d1217dc3b086530ca21d4c1db834b02462b7a54ec65715392c266df82df00b12c0e3628fa695fb00d427e848c95f709bc7244af58d7a3ddc25d4ae98a8204c42c24adf95c226bc40785090fde01142584ad78a6614c468e8e3d202d04a61db83b303ae04a24f9c6c313e52b263b38ae8957305640708d28955b243c20188c289db1e24483431f8dde0c7c276866e953f10ac6a44a8f8f6232d2545c7ab0ec9296e0248db8949f047c295857710ce0edc568828105120a140ed8bff092a011c6d4886e948303dc5ea4a3d8d5630da51cc11f1467359c7c585789447215c2064a1788161f02508c7a70dca1ee2500c3fd164127be2fa857893cf1e741e349df8eda288a4d9c20313bd265607a8c8493130bdc1f749738f323d224b6c5750ae604945ff4967853241324adc6c31bf9218e0698764886f082431381db1026218c44987f9103a200c438880f0c5623e400f86050f12259c1fe8437023e05440aa80151a2603fc1db853312b6129c24a828900a5259e3e087bd12c713a43d389ae91f308242048c6b067e36743e087bd1b1618ac27487a703b602cc4d743e58f4a10247ed8d9d20aa1eea19dc415196d0c0e6fa8dbf11f107263d587bb07ca0724221833b060625a247bc58f1d8923d621e8b6091db1b046bb4063845a3e7403148d98f1212443538686919f07347a746039d421c920f9c5fd120500ae48788fd00561f3c0f98b230c0623d447b811f041223b2301c78b128e0ca430188cf11b1251e20f8c8891b3258c4a34603840a2d2a0f9c02b0f362c8c30181f311ed180e4b6860304122422301c44b06ce36f20f9c97f18d636f45ec88ca8057243c46c802b164623a447e8b4d0c3e1f3c4b381f3040a241c08f83290c05259e5a6861f0f9e241c08f844b06ce0d7c222841f0c05258e08f860291db055422584450156107420f89688c07204c44987bd0eb61ea43018574865310741af8d80805718343cd802b19960ca45c48f610939236600f8904919f101c104844b06ce36f44bf48518f8e1f242e38be69067012405a47038a76138a28dc5671f2a1592289c70115e912fe1cf8b8a870b1b1c136847716e509de7b4906083d70a847be40e584ce0b4a02ccd9d10f500ae2c58d0c803f007c488805901ca00ac1fd88c28057) (ReplayFast.packedGroup 6 0x19ac35a86bd11c51f4e05385f50f161f4c08f83ab0aea15e41db875b0d0234123e9c0a70bea1e2c821856f85121aa43e9856f07571d8c1d585748adf15bc1db47d38bea1d7c5fb85728adf15bc3e95043814e10845184bf78eb219fc6824a31916623545eb89008a17241445988d512062fdc485412580ce166c0b840a78bea1e2c4ab8a0d0fba28c4092875b0f5e1eb41d9857306921a0428586228147028c0538628a07f08bc22b50358bea232a818ce410b9d341e1b48d06a05b0f441c484509bf70f441508dfaa05714642434913823e046c3fc8ad310e2244a814c0cf0256208c40d80fea03b344c7e683b3022e0a043f74cc787460fc40c6809e997b03e465e4b658fe6331c129839316c90e061c0807d066d2fb612d8beca02b1a3c3a44b9d8e5e2e72808c6c513b5393e3d18b3b1c9d402e363851f09a5400e3568fff88c233f27fec6bd054231d22a4c54b0aa214b429780f90a9209544b74ff79112414a7f9c77f0b9e1f12491cca3025e248a7f7c6a71aa93c7e113809e9b93101c1b186a90512112c64583290586317464b8dbf083e02a4301880f1e3e262a58ec6091b9112d663b8b1d0d6a12d44fa4fc988362d4a7dfcc110c553eee10e860f0c8928de1a68a370e693ee632084f50c893ed62fa8e089f67048c2bb4179974a18620bbc17702f225ba54cc37f15313e9e3cf849916693e562c8863c956710245594f8f8f0a2c3a7c5cb870e9508c610e8231013d3e0e37d8ea90f8e178c3b68a259d3e28927bec51f09a1340e144804d173228f45e9825706ba340a7bdc09b0a4d38be11484548c7718ec22b41c99c5e111405781c89dc71b1c7714f798f3618343f2406580ca0b527bbc5c30ba6138a7b8c77d17453d8632b87271d3a294437c86e1191e3c8412089e89ebf195c3c0847712aa17ac52884e29ebb147c75cc231043a3ae27adc7811d3a3dc24aac53b0b822552787c4771e6e29447a04d298a721e7c24c8d290d763c3a7a7c17701da0692621c72718853d36118838d08a937263cc8dc89e9332b42714efd8f3e14e477e4f4396ae11aa27bc45b091a152c3be84f696572cac3e34f418b9a3cd62e084e29e5f0dac4824f29920a23541b5826d18553c8e28c86469e43002400682729e2f17b472188fc9ba7374c6d74f158ec20eb43434f138e763c4a2dcc5b90ef516f62de877a9e2718443f34f0f8a3e165c3038499190241cc2644f09845e05aa59cc87716710ee629c83b89e0f14642e6863c9e031adc32b8a209dfb126469440c78c82031c31e4ccb8f3618346654ef58ba61f2a771c51f0e9d3b6609385650c36173a765c5cf0f913b1631e864703c608c475cc09f10ee1cbc3a64ea78b3a08bc32348b9800a22e20e4c3fd039120560fe88149a931e446a44e098f1a38224b6c79712d923d60e688f480570acc0154e83839a40425ccc6ab173109de26e827683ab1e440ea47eb8b361faa6e9c3d31ba927be3c98f248f1f1e3c4f74dd18d8e3a0a5b4c5951ba52a3e3c88a8e93631e444d84b5f87a2114a4bec51512f924262e48fba80c7026c031461f8d862d7a2cfc61f0b3d169e30f85a68b43187c2d045e78c3e179a2f1c61f0bc5178630f85e08b4b187c2d245278c3e149a30dc61f0c35186630f86188c3b187c30e45e58c3e1792322c645121118fe31f89088c831904484463d8c7a2422323c647121108b61168908846308c44844217842e242210dc21b1211087610e89088c0f181c48445c58b8a24222e1c5c3121117062e08908845f08bc48446358c6a24222c5c58b1211164e2c989088b231644484459d8b3a2422319c633121118e631c89088c7718ec48445258a4a242231bc6371211148629089088a3f147c48446318c622422317c62f1211183e30789088c231844484460b8c162422304c6091211183630689088a33146448445cd8b9a24222eac5d51211174e2e989088ba31744484422384462422113c2271211175e2eb89088c5b18b448445998b3224222e7c5cf121108a611489088b2f165c484464396d208a46e88b131c321dcc1f88731174a190a6a6c4ff1a9929863938a609d4b1bfc51047118efa1c4460e4bd787122f5a750c38908a93a563cf84990d313a4e3c0826d1539327e3598c9e9d0f047c2bc4e8387122c12728c5090c5520ce28688329c931f5431340ef885603ba53dc9c114f612945fe4d9f8ece367a722c48f0d3138be1fe8f2a9c3f0a0c4378c949c27077c13d4e0d8ee61f92705c6c71c2537f61cf8f06866b0bc438083349bf73eb472d4c9999320b0c02387f89bcb1c6c34e4a858d8a2a12545c3911515377635d849a869f0d3c7a546cf8f4a0e44200842b080628b451f8d9d05be1b3a115c22b14b907ae1ea81eb12ca019c24d4ddb85ee003a57ac3d107122bd2687c34b0e491fae23b87810fd62fdc133826f093e003c29c81030acd2c161eb8b048aab1e0423b8d0f0aaa15a26ebc6570ef53756228821910ed374e24c8ae89b9b1c1455e4dc998ee1f826e2c6bd0d2d370e2c689e49b830f44228827b08a60dd46fd4db98cba1c9c3704db78d7a0e2437d87270e8d36d64b08fad073a1dea0a0c1411b63078422a4daf87a6114a6d4c77d1ca1369e0288077101220026d0c133079912ee1ea84ba9b0f047c51641538232054a537c453069e07845374d8588a6114410c8acc8493)))) (q (q (ReplayFast.packedGroup 6 0x40c29e89bb02d615940c68223043617040cb468b920a0dac6a7868a8aa7019c2ce8f7c89771f3c331801d07aa05240308aa70b3224141b58d6d129e2a1466640c587aa24440628299001e0e7c09789ec818b0f54488879d1bfa003c1ce89e6803b00740978133018a1b0c1fd42d787aa0b5a1fdc3d506ee0b5e5428bd5001d031600e813307aa0b5c04f8061018a0fec4b240c58782031448883d509750b5e1e080c512220074099812f07aa0b5c25dcc0d11fe0e6c25d8fb50d8e240a16bc3c10ada0f5416b806700b6126c481800f1f6a329a16bc29d07aa3cc2062c0c5003a04cc09783c10ada0f543ce82d70aa6027c7cd829d152e1db43bc800f00b6042c6c78a2f0ad21f4c3f3455385ae0f0400e81330ada07ac1fdc06112160f04062801d025e15b41ea849f07f6240c800827d07160b621fdc06107aa166c52484d1001e0a6479c42d78d8e0f043c4869f003a04cc08a856d120607ac2488a3283030a5c01d8b80818b007448280c5026604bc08a83c10ada0f540c080670d8a248c4fb849f001e09bc5ff89fb05ad06063c4856d0936240c5978cf8818b0f043c48905003a04540a4800712221e745ec8a3480c709ac474401d87aa274c1e6829d003a230c0c0903d1f7a2b3a00ec3c119461e4c2b683d5079a09f44e98553003a01841fd8acf00c605b4062879d07920e7c007859f1c42242c350864b0d0a1c6c3f485ed1351007600e83fb81d6154c1e08abf120900761ea89d50aa60f046518793079a09f44e9856d159e0fec0f18e290f3a3e6c3bb876d073e1fa4007871b00b605b42cf801d12161a845d54acf87aa0f042b68eca8aa70f04651879307aa274c2a9800f073e040c1e4879d1222018c0c6900e80c7018403181668aa7080c1e08ca30f260f541e6827d00b6042c0b3816d0b36240c2a98e1313aa02e47868acf12153c36241826f0079384e3ce86a7078212443c981e30fd21c6c34445538782269448843fb8782328c3c983d507f63fd4709806313a906061ea88c3199a154c6c6809f001e14f40c04ecb82d6059c033859e9c571d843ac83e6940b0f546159007140a154a714c90506d62442553c061045a05ba1e0c9070f4604dc1ea8aa70ef20f042c98d170b06381c307822d13a90f06483813719460f541e6829d04fa2a9c3d184bf1c522764715864b0f0e1a84343848f078138ae715890707aa2a9c3b687771a2e00744854e2b9c52241c09b8ca307aa0f3414e8aa70f4612fc4ec849d07830f042f68f0d203138a681689009adb066c803891113f2001a666c8c31f7a4112614c4ff09c5309629280ca97ff38840648e2897ef0a641ce83d51c9a0bcc3b787670ee209341338e30831b0e7c80d818d20712e2602d8e2a950b0f5414c80e51b420dda4b6c4911205023e0478646929f1b0c485484f8922333240dc5ed1c851f4e2d986188aab1b142aa478f89d613a425545b1845a086c04f45738efe3b2a290c521013d15be5c487c48a17258414d8e9489af1dfc3be800688233b54320851f0b45103e2cb836d8a3e191a15dc7ad0da108f60c783f2833b195c34b86931e96397a053c3d70525005e00b890f047a240c3d28d05014e10cc218819d014e10c421984210bea1e2c529862701fa188c3668b610a12047c82b89ae833b1e942fa8627164238fc5298623033a1b3428485b1135d08f600b890f09420aec482823d1216029c21884330bea284452980fd0dd6221a15dc7a5014e10c421985f50f1614ac1d58ff1204620d407e8bfe85270e24227423d8cc612842a3823d002e243c3d280a70bea15b43c5849f0526142c08f83ab0af230946824293814e17d43c5856e847b005c48780738cae1adc5e18a20804f31c43e34017802e2354053842112020a4c5eb88b2803b09bc54240178fa6029c21884330bea005c359801d101a025c4b68883114a30a200ec5f5003a342200bc5f50fa6029c2188433002e01cc0138097114a06a4682875b1ada40bc4b641a98d9a1c8a00bc5f50f160a4c3e987b7014e005c07ec623003b02c431340178bea10c4219842b0842319c406884f0576005c2ba857302460ebc11e8bf70585005e04b88a5101a213c42b882b0bea1d6c29985311a0a08f40bf872309ae104400b82c312ee095c010801d081e06a200bc533105614c40bf852b10ae206c40480170fde03f464b840f00f206a215dc4330862203442787ff18ce10842fa8bff12da1e3c29983af129e08f615d836d04ae2f4c3f740278f1617d405383ab0fa610c4219807318ce203404b8883114a009c1db82c1024608f44b68c298eb6341439184d71ed508f62fa8097114a01143f78c290ae61d6c3af8d05047a1b543914c298bea2fde2538622804f029c21884330bea1e2c0398097114a0a4c3e983af0aea15e43ad85331a0a2ffc39186d5004d01ce2fa90352049009e0538431086610842fa8679058a40d44068977109e0db42088073063a3c6401384a30c4510465b0862685271f4c3db80a7086210cc21584210bea1e2c08f83ab0aea15e461483b70eb614cc2478c6717fe203404b827d1a0a215c42788a50e361a5c34f8293009a25dc54380f30042006c3918411058a1b54366831d06d90a4e2fa811f0f1615e424780a707560edc13e87d30aea1d6c682871b0d2e10c42198c29012e2294423875f052608dc34f87230d9a) (ReplayFast.packedGroup 6 0x344c7e680db0da1028e421888f1cda181440780a306ce082c05ac50d1b8e02d2736c78703ee350c4e984a30c5238ee0ed8444888f2224223889f06ce3f44392430385fe198c3768e1d080e2f141818ff696b71bb4588c4070f8125663c386ad2002192c248868306922c4429a845f1c76339c3c386ad0c9614d422f84910d062c4480083491c761b9c522825508ca25642fb8b5b0fde14cc72086d1072a39b25adc3491c82203a4acc4910f0e27bc2bc85330fde36ec4ac83af16b6203a71dc8891102227c77d87251c9238ea183c30f060e2912478c78709221a0c1a48b111cda2564478880f0fde344c29986d09cdb1e1c24886830692274c6dd88470a66025c2bb81d91e49111e4448881113e3bec392844711bf39046c945358c961ab43c3866d0cd2097412a830b06261bb437386ef1cda080c1048ed711121fbc29a854b117e124458848bf9166230c482890f1f32241a458c8e711c222c445f8f9911bd3b5e10581f70f0e203c75584429d97152c297852d12dd3aae1a58eaa9ce70d1c1484e6d8d5a396e325866d0cd20c4c185844a859b192c5fc868306922fcc3928603059a227a72cc6ef0dce1ab4230854882f305e43f34a9f8b162a7a709c2171e3d381e28f902a926b24d400b892e9c033e4c2934dfd82d639b40b64c5392c20a947d68c530189375e13389649b3f1b8c6c7c90b12f623526b6c01711f9351e47e8d0b802e241a646c569191a158a168c29f05a133363d189e681df1ec40774ca3983e25ba646c5390b4926261d0898898b332344bb4c479e220fba582c29f16092eae0fa843317550eae68883ab076d30560fe8d2117ff1abc3c582890d4a2ff4770849310de40743f78d130696094c1db8c37122518662dd81e70c311ade23b86b713e9148611886410c8e184429048ef91de1b1c3a34ad78ebe2b5a5fbc5cf1eba103a5eccf071e6a18f24aac5390b161592369c59712a91b4636986d0929710744a54bab823607542fc81dc973f11ac011801902ad2e0600f8fd308321fe440e88251f0a152c2a68023019e03ea59ec01f000d2cbe62381071119010e356878b002e2fcc21885f10fb221ec1a4872110e23b841d9849707261fcc71e8043095d2c4e50887b90dd62202580c65b07421dea56dc76d1a8d2b3e2f689ee954f2d5c2364a978f4e1ea443d4a898ebe14bc537d017033d005600a8021058129661ca8ee6949317b431f499d8f161aa44ce4a35872a2e7a43fc87f101d28ce28c84e2945f1ad44fa4a0590ee11524fdc6b318b127b622989ed08a127de537845093db087443b45378a72163429b49e7873a3d924eccb1304623b524eac27d17560a824e9c6830d0e0d2414849bb854a258435d8e9492cf147c31e47dd8e420a1c2118e230ea21f72285c6bf0a15259632d90109247106c222468b8be21ebc6f88ea31fd9154e3be8dd68a6f12644f2899903d2186a0f2c1e50fa113ee2e38a58897714ac2fa8c1487f70f4c459437f8b323c2216bc0db023e14da135c4d30b1a127a132c23108ad093609e822d8b1626aa10dc39b1cb607ae72c8a1a83cb17b432241b983ca16fa0c6c65d0dc1057e363855282b70dfc705415992e631dc35d80c589361a72047c1df203500c622d8fa4803b0f5400e815b006203140478aa6818b056c018801d045a0184062815907822414295890b07aa1674481808f02ce03ac56d408f80c20f5404c8967141608b4097800f00fa3092018c01d02b608b40308099018a05240ac800712221e741e089050a56242c2b683d503d60ddc292849f0f26032c57e82971206124404780311602059a018c3c107aa057c018900113b2003c13e8dfc811f08b403080cb02e2023c0dc864682b703140a48159000e24443ce801d0fc61f943088f5082b300741ea818d0216040c084800f02b6086c099815912ce093429285990716023a126c01d018a242c0ad83d5031a042c081800f043604cc4b388e90212401c1ce8f9b049a244210dc15b031a042c081800f073a042400e8599018a242c1ea8aa702de3e6c10d891112ce23a4803824d93c606f62b9890e82b706340858103001e0e7411a80c512160f042b683d5074e0acc01f806700c2056c4818f9b10323b5c488864b0d46124470485fb17f21a0c25787210e3a117c7c08290831b00742cc83d5031a01840de809f0266086c0b541bd831a016c033801d0b3203141ea829d037a09ac126800f0a7a37f43b38e30849b0274505829d073a0994173824d2082342a0dec05b00ce16641ea82230ba205ac2b1812f1e5a003c24481bd17ee1374544426b91d2063402d82d712220314485801d200e09ac83c42d7853a0f543ce8e731bfa3802135c05b00ce16643bf85cf0ac612240cbc4fb0f99063600e8599018a242c1ea816d1bc605c40978223045a065c007839d12ce3e6c47490071222278c487877f0b9e06342b2419787aa00742cc8de302e208b404f822302da04bc062890b0016065c4f4826b1b3e158c47490071c9a173c47f890f0f5627820cbc3d5003a16646f18171045a027c14e837705a106363bc877116790316062826f00b60024331801d07aa253c4fc82d707f604cc10d8e07140a059c2cc80391c523c4c33d40c58cc603140978133129e0fea062c0c509760f042b68ca3093e198c00e83d50566253c542800f073e154c34585990f02)) (q (ReplayFast.packedGroup 6 0x14e429e8d91093637fc4b248b78e1223a2391c99b11d1195666c890e892b39ec27144339b3a1ef43e08b2917521e9c2758023154d0ebe3c38942875b147c4e943a993fe009a1d2c01d11f90af63618e6884db3fe447f41dd8d8a09b45fa41d58bf210cc20c81d51d06077215dc5f915c21ff215cc5cd09c507ce357890b074a0a2432b81f30ada1a7c13e83a712e6346415c82bb120a2d5464d830711e223a215dc2b91a320a2432b827d0d3e25cc1d2891103e614ac35786b30f161a7c1448281050a09f400b87a50a3e0aec5928c21091e17b434b871b0e5e1f6421083a9149e22dc2ce89d285733464144865704fa1a7c4b981f3177623a46ad8b551aea24141d281f30d5e0a2414082850a560aec15c8abe85771e943c583af075a1f643b282bb0e46195444f42b983e60e9429582890cae1acc3c582b90d3e09f4592848f092a1a6443887671612294c2a58023057935d6144869f0cae09f44b9891097770e0c384874f1ab6147a1d2c28903e615b4359869f04fa2eec49e849b0d2e1c9c5d140e381c60e925ddc2890cae09f434f897303e6243c4888c6f08ee31cc382801717763dda6afc51f0b3a3ae461685b30c89356e00b8910974731bc3be8ba318e53506619890283e70a240f9879f120d07ce13e82890d661a7c60d865703e61a625d1cfaf174532561c6874898b70e0c2284c2d8a3e3a9a60cc7c70ece31d25fcceb90e9e3b5430588769777195c26f8c4318ea147c3b3842e96e731d4393879f09361a5a5aac5971ebd2bde61688e884d309a4474451b8a72042428d4a49902e38cc29d8c2889df25840074319862e0c6400984ef1b4d286613688e892af1d3475988978a4e3ce404d80c30feb27f415843299432027a0e7c6110c89072e3c38f0482bb17dc0ae402b9202101c3fa83290056111444b81cf0396255a44bcd8106ce101c3fe8d9d20d21f02015c9010fea00ac48184070842244447d87bd096b12443c587590eb62d5446c42a783da2922015c901080e36fc3fa88f10ada00ac3db832916421f0444b89110dc61bb437887a91216222457b82a7096a22cc24f8dc902be235257bc407088a112c20f8d5a955b16742cb86288feb24041948407155a36743fa4aad92022a7c05ac0b512212a7e2038b20940723ec48849d38b6219124acc90b0d5a240a015c90111e21d9c20389590f02242c4f1891100561f924acc8f1080e38a401584071c5224d63b387e491e3101c6ce83290feb0b7c3fa402b8ece1f3c2f6878b074e0bfc3db860d120e23ec3f1849f1b921c6c46a802b1166057c4818fef0ebe27ba46fc1370ece1db474448bf9d322eea458c56708b6365244bc7bd121d03ee55f8b41004603ea439c7850bfe1f6a428cea301fa203a095c12b1486209c329828310e63252424cb7311d10af637186e90de20c3c18989f5057a116c1408eca908738943de47918f2210cc63389771b451b5e2ea84e28d032ab447f4629920a17ce00f88b28b5b0e0c47445ab8bb22bda29acd8d118512a660c8078888f3ef4461431181fa3a8c4434307926a2452182cb1905f20d4c34a43018efe214211dc539153d06865ab846e8163012425880b102a9047624889ef0af214c408e89ae81bb1bb477440d38b16266205acf79120d028e37386ef1111025604a8b5306020d7c04a840504061e1c3568aaf0a6a119422f864b014603746a08d4303b6074c31484a317f21a0c05a8a450dce222444f8d0e816b095418482911b76068442180d301aa1b4444440a38f0e1ab4325862b016a028a06ec64b0d5a1e1c29a846506020d7c1b387f9108a203c04a8203155e0c1411d87fd112e101422f89af0dce291412a830905221fcc47884210c0a18a425186830da2035406e81a0860b192c356878706020d9c1af87fd112e0254101853517f2400434284a3060e18a43ea8604860326cc04a40d9803a22ca051c4a30d05025635680a306be025412c8287057d02563c386ad0a6a11844ac80a306be192c7558449041202542328301116222cc1e088fd051e0ec41d980d91a262d8a180c7870d5a028c1af864b1d563602051c5350c961ab43c380a30d06128c1808e3b0c550c063c386ad0a6a192c051868309460c04422862b03ee39c2180c7870d5a192c29a846108be2564051868309460c4425284a90d0a119411d8765088e222437386d7148a0c141808dbf18d622fa188c31111121eb4315862303ee3bec7a344a986c61ac2223c5ab0c4508ee11d8d1305210c462d68622860717c46af40a38a6a119422f86ad0f0e028c12c8ce706c60afc35886810506012c25482cd0c5207dc71d8603135e35d44248c5b0f5e1f6c21e8a02814714d422f830312b211840518307041222fa183c0b508920c1c22240b59c82136405a8e490c0502d62f98626814714d422f80a3060e02d4444889f1c761c9446f8448816b14d44ac87870d5a028c18384650c961b9c38e8a4504aa0c442238843111e38ec22489d3101e181405a49d383b6107c31484a313a538ee0fb820b101d111e38e87ef1c82111c21e81f71df61fe444b88450c0a39b431144478c4e11240ed87fd1e8d028e29a845f088e1b9c3c386ad0c9614d422f84470daa1c744ac8465148a095405188091c820c6c76b81f71c76189a76bce410fde1c743fe87f9112e211430286270c4610fc736c4a313a6) (q (ReplayFast.packedGroup 6 0xbc617888e885df0bbc47446d18e0223a2366c2ff0e31020e04188e885db0bb4474437b86f623a2139c2ff04e5023617f808c81170bfc04542fb85fe0bea17cc2ff05f10cc619888e886670ccc4744087810e23a2340c71511d119fe38b88e884eb0bfc13a432f865e23a219bc33711d1195637e88e889871c3c474427184e223a2214c9831dee04545f08f148707052c4c1894b083e180a1aecb6b0aa1014650889731df21f045948d991b3a0164608866708d22224401862b1c7601441b082c484af101c5c24047808e31f2128c78b05121aa4770814b06ba09441608c3719b601044898ef7076e344c1c1425185123b8412b82510fde21bc214875307621a1c08f8492885309441448ee104ae1fbc1a58383076e046c569836519310e0e1a5886110de007c3b083910d0e124c43387d503b610d21aec289009a2e646818a3d17a6095c77b836506ba1fcc46787f8861701344fd82c31aee0c2c3dd432d8f220ec218ec953091e2872174c66110590b9608680851da508661eb809d04322efa0b7c58f02dd098e17488e882df14e44cb8f3b001d048e19688e88187183c502406d929a34044a4401387221e2c19d8a8d130610a403680c304c6004c0a4814b0e361f9c2f68d8880271e2c5468289179a0e441db8983085201b40618149024605bc66c826302961c6c3f387e30bda1d9c78c82e5002623a2172c90f0fce399c760892a8247195409183011209048e47483ff0027098c3c586a9051201b41c8898308520edc5e68a8d02961c6c3f38ba50bda241c09182e5057e0b045f78e0509aa33cc36a86cd0fe6004c18e42e58852095c12887f305ca0d94679416f957e307c2a68f85104e209440988910c0a03f2084c3dd08a102be5b080a9015e0b0a061c26307221e2c14483b702961c6c5d288b3023e241a036c289179a2444036890f05121e2c1c883b700da052c38d87e70c12030c30685ed0d521f8c4838767024614ac36888350cfe1d943da87c70dc6303c4858a45004a094c4b88668818706f4482406d8f160a2419d816f070633641c883b7022a0acc4808905045e230c2cc85d10212191c2b181690986030c017806c870705bc3c58289179a052c354891105120e441db8115130610a45e68a8d06761c6c66c88b31dc2047c1c186f311d210046df8c9909ab0d943014383925a24bc29c858b0f3618342c1416f8f160e444c18289076e2f34546833b02960e0c66c87ab07221a0447484d502de234c1148bae89ab1c6c3c584d50de71f9c3068611159a38bc457811f11991a0620082df1b7e36747fb43838676052c38d838304c5146e2968f851052220226ac71b13361f9c49785ed0a5640846b94383920208bc3f3861107061eac4214383959a1152131c289179a24420b7c4151429052e13183831812052c13183830b261e2c4ce8d690eb22682070c16f01c205c21c1c907093e098c0a582890d521e2c4638663070626dc2ce851f09923edc22d8b41120912f628f86c10e9d129e2d88f22887f0fc43b687c68707241c4b6868886531e6c488431b969623a2186ceb70f99098e14486a90f16262c4ce868912ba075c329830d083a098c091857105ca10fc31342e598ba0b0c3f98dc70ff1098e354895d061a107420a8421133a194432987590ec20a244c581d70f161a24352814b0292098c17284070f79098e20e8289063610fc71d82bf18ba20ec131431b85120c6c40980970ffa209c41f88750c5604a42498001094e335218dc31b1a0d0b961b189b318ba0b0c172820b063702b431542e59026025c4068893109622743ff880705ca0144253862b087a0c6c26a86050c450c6e379831a861b267432887590d522574144898b03ae1e2c3448cab065235dc1c182bf186e0cfc187830d0ffa21d425e801706061f5c24988811802129427844bd8d5225741448383057e0cfc61b8cab0652262c0eb8a73080231121c1c6a9051232ac1948d77133a194c4c5878b0d12052c0a4825707062b7c09185710fde20046e3805087070ca412b899d0ca61d84144878b0296052469f86a90512262c0678383118e26743af814b120e1534482858f09790e0e14486a91316033c066832919560bfc463899d0ebe052c483800f1a9e3114713854d081623fc48288c313121e042c7851a8653231c354895d0512262c0eb8383049e353c1944383857e30dc19f8cb0865332ac6228901118e23a438486a90512262c08a814b0f160e0c1978681044233a45a2891119ea38e447f85ed06511a0634088c711d21c241c1832f02960ba47ce845486530ba41944cab933a1d643de8c458d4a27fc013890e97f711d45fd414b9166052c14486a9023e262a0a5c8b3118e198c14486a90f163b844c5899d0d12257432986a90512311419f811b0296124c43788750fde1ff402080151955052e19f811b05121aa45cc8d03198a052c658843f154133160578aa1002a20e2658c0971961311651e8c5d1a75052e0a6814b002a331419f8ad298430c4c18782be97bb12643cf8699174e09f438d8bdc8a931ab423085491cb233425ddcbcd0fb209f46f2421d8c0e19020c9c6070a7e24a42df8641043a064a5a4c77f09f52c2628f86bb1d712a9e361842e83930e4420a83fd0391293e24883ae93a72d24474499b8c1a1f9a4b9c467164e3cfa4b2cb810769250e62288e891e3) (ReplayFast.packedGroup 6 0x441b7c5c50dad0046488890f0f4a241447e80110eda005c3dc8b21120e1b8c376830f0dd21bc4189890b11461a7c3548a8306dd228e64b82bf1d960a2422d8a2e8fd31de47408fd68e872d141bc82fb11451cd6371864394a6243a064c1070426120427084df1202115406485e1037e060c43b40c9921e2414109802909023834488839b07420e3c480845508a60f5c6ab86430ee61ddc1bc80c90b26167424d869d11fa304c4838ebd12050326109845308aa137c01482f50eda1ddc32280c91152304c36d8743075a10bc4818c2f1215190e240890107420bd4387821311462812240c2f507361202288c69b006a0712014c2f5073600a4240c4390dfe059e10981070eda2cbc7ec85108053084c083890102ce00a40df8183168900a6109890102ce18b4502810703d239bc014816882cf0e6c63488fd0746041c109890102ce23542f6838f03360524321890f165e3f6427184811222186c0e38d89050a10c41d946438336189c07e87350c86244239ac7a516422c3c75188f482cf0f5c02d81668af717442cc8e5289031db45b887c682cf05c40b3857b1b2d0dbe3b687770ce21204217430787da2b3217ac083020e084c0e281bb0b6e0fb47378acc842740f439a836f04420e6c37f822112021db46ec82f51b961cd4083877709c6062c0e1803313e2087c10983068e6b1fa410f82130e6a0c1e183877313d51cd639a82f50eda233665684e30b9631423f4c22112011cd61108901042608841cd87350dfe020c4694735860e084c81e81ed07361dcc39887e90e6a06dc2d988d68e6b0e6c0f68bcf0e6a23325e7d03d04260bd40f6839b09c6021446bc61d0e6b0f2c46b461d84c62b32183c2f50446084c08387790eda05244888007179e163c30e890909c611fc2ed869a85eb40f411081ed191e0c1c17a898b0e6a24041e5839b1316235e225844506c60d9c46b8dbd11cd1cd63b98777053e1af434a436f81060dba17ad03d05ea1ddc64786fb0dc10c1e81e8773060e1cd4488436f80c60dba37fc8fd0056243a183d03d05ea1ddc64786e10dc613841108149060e1bfc678800714a624ca37fc6ff000e2402183c4e10426088c3e7861b207a0bd43bb8c8f0dc208841cd87790ee61db46ae849d1de21bec3e786e30caa0c1c1e588fd002e28fc4a64c8f8e5640f2021c50d0085321620089dc98fb04bc6fe48178a72163440b431b88ee1b4c18d4bfb899213445fd8e0298b739648014b1d963a2442622c297013d051e0708146987b088c4614c378816230a5e4cbc907e52ebe3cf8bae91e333e435c8657196a299c4784a898ba2230a151c2a305ce2e3a1c1c78b07050d761ae854b04b62a22617c6ed18ad30ae11488c2983b24444d888fe98270f5c46a4bff846233825f6c22f07b92f862e68ed497a71f745f9479b8f361dea45cc8b90aed2af645b8abc977b14e46e141dd86f607725d7c50b16d2003a028c6af003e014202bc18f032227cc02b809e8a8315042a94bad88263b8a5d2c3611e0522e60ec85808def192c4de88ad185e31941cb828304a614b455584eb17de22e437b4b9b87a627e253fc40714fd2e3628689fb19f60cf46584b898f4a26821b8c76d07e108ae1b8839b0455288e5118c66970f16b41d382b3029204225bfcf7b0e912de600988fe82a703b40a9431b84d20c6a5bbc6471daa181c2d14b6b8d5e2ffc1448bec9697101c5634b4590ee38ba58cc263065d2c5e2c585c10c0e0ee432087670462266424e8b1495e7165c28f87810d8211dc7db86d315e62944271849f0e0e3072579c7811e1d2b9e1788acc952f1ef47468a96937f22dc42486711cfe00dc4df498d8986138a4a2cdd508a5147628e85e0919b062c69b8fc3119a003a45ec8bd003e2512355c6ab1aa91fd63f98cf285b31fd416c41818132263414b81811c352b7e06a88108cc3343c739868485df198417786e092331b0c74e455f8abe00e46bd4915883204aa474c52f01e2153245ac9151232007c45a42bd857a23a20eec1dd11d12b4e62d88e8917f22fc4744acd9d9e23a2182cb8911d10bfe17f830482b7056c4744301860223a254cc2ff1c4d2a567c588e8947b2b9c4744a27953223a250acf9f11d10e061c088e89417289c4744335866a23a24fccd8511d127ce50588e893bf0bfc79049cd9d2623a233ac67511d1015e02b88e8938f2ddc47443c3878623a24cecb1711d1262e64788e8930f304c4744981993623a24b8ccb711d125b661e88e892bb3214474495b93be23a24a4c9f311d10ba617488e8925f256c4744091812223a21b7c36f11d124b64e688e88a27144c474461f8c3e23a21c2c38511d124ae73588e88f430bfc3d04913971a23a2469ce7d11d1233e17f8c2a919b359447448afa01223a244ec98711d122567d188e891273d8c47448919efe23a2445c98111d1219e76d88e890c33cf4474484b911623a2421cec711d120fe75888e890773b444744195832a23a2416cb9b11d1204e54a88e8900f38b4474480395e623a23ffc2ff1a691d4e44a88e88e332ef44744717959a23a238acb7f11d10dc61b888e88e1f0bfc58c4709970e23a2380cb7911d11bf65d688e88de727e447446d5938e23a203fc07f11d101f603e88e885d70bac474432b865623a2193c32711d10b9e17388e886430c844744323864623a21b9c37311d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x126432b8a8302c630e448f89db120a0dac1fe840704f108a63b887750f622eea017c10b07a63e240b88a5d005e1db42b541938ba23fa20c7c78b0475051e1e88e4e821f1e042e68a6c815310ac6a4408d84c608c44b6406f85d61b82019c3e7116602a42e1857318e608a446183e9052a01bc2d1849b00661f2c3e486e30ed21d9c1b885bb0c7a1cfc39c8693203e1042019c06f0ae600cc48882950152170c11488c30f0a193c63985a9072d01be14a83e70152170c2b98c730c0e14fc2df84ad0a0e1444371806f134e02343cf8589091e132a046c147121501be11480a909ba170c240864f095a1494046853f0c0e16fc6398573052a12141f3810f0326063c5d88dc1013e0bcc13a806f007a06420c9c4ad090214443a086e30152170c2b983e711660a5411488c318e6064c31d83d11dbe129a288c0a90b861f2a265c959120a242c5c98902895b02a42e184ad0dc61f2a256c4ad052a02a42e1857307ce08a446188b318e6129a256c2950152170c2b983e716ee1204639869f203e3ae2253c3e9082324141ccc90b1d5a240a14ac0a90b86147c14a86071f290a5605485c30f960e6414a902d09010a562b989050a3e02a42e1857307ce22cc11488c307d2241c47e811f02a207b414a8ed487d303d448243998dc60f9c2b980a90b8612043278c7307d20e6420843e9806624441f388b30152170c639864f0ae61b8c48284a10452230c3c285ed18e23b7c07a8df3120e23546c784690a56319459943999b1e2c22114c0a90b86120411483e90a3e0e6476a43e98152170c24082290f960f9c2b98b770e8211521f3c0a90b86120461681490ae6193c21c8c73121624144818a310f96096437190048733182c50243979216241447f890712061ec429584610a9e03e407888ad0ff6293480186e711010b861cc839717ca1fca0e8c7b10b5207443ed85ed15c605cc1f38e2b07d20e6433482e11c790b267d68d1d059112062b980a9006624442e18c73039d0e3e59e8904869b1e1467542e583c22ae44aa814483ab166425340a99a9e02a20e7c1cf120902a605481d509c61c2c1728ff312090b9605480331222151c0e741d58df63fcc482803312221bec7f981cf967a24020b4c931167a2502054c0a9039e05a435488d482d302a40e781d50d3e0b943be88551ee205a427142e5839e3b7c05441d58d3e173c63981d517ee3dbc46e86ad11c5075635086a911c5073e05481cf0b9e31cc0ea86a70d423adc0b3893883ab0e24054869f1b6e2fac0ea41cf9d6e073c6db838901521a7c0eaca330e9d073e1c480a90d3e1a9c3508eb702ce1d3c49c8519039e138a054c1d5015109fe12c8c0283ab1bec3e581d505ca11520eac34d0df61f1c3b38da903aa230c7f986cb06b621dc2d6827f1166374c48588fd04b212042c9838e89030afc13e82891912377463a438f8ed61d9c3078a6484ff21dc0e385ad06b6241407a890b1d76096463c81f9057e154460f88e909d626bc13f896e869b235437d8ff3120a0e2437d82131166059c6d481d511860bd607a85511216118448142e5846218e46724213845e29da0eac5d71d51073e37d84df0cb21df455341698a3e1aec530416787123b8a064c64d0dce19aa060c0f5183d02a675b8ef509c501b6609903e8067032401980c100663ddc0368169015231cc4ec8c2d0c2221dc04f874b0e9e31dc53c86c8815300cc05480c18a4a3ddc3e280c10ece18444f540a9815201b47f9803302d208c47bb89d90c8e18342d140a98a3e02a40b3862d0f95059e03680331eee2762054c06d0a3e05a4054816682d30de45be4167813e08c40e740a980da00cc04d8f770a4101b605480c91fe601b42e98af91e4638642d881599166241400f8900828f2414558890281931c2c036c03309c618242e1806c815300cc054860917d602a43068ff30192168c5568900819323ec054860d120e3fcc48280a90b3a17b439640c18fca1f9c3b387390f8902a60198f7700db281c3f2403380661ca403640338df61ca401986e10ed21f1a019cea90c5a1ca437d80a90e96184451b809f018229c41bb8877199605643ce83d9028e03240ac879d0c221ca437d80a90e9621dc7f98ea90f32332c2eb88c3116622d4019893f147224da064c1590f3a184439486fb01521d2c43b8377146e3fcc531809f01823aa431687991996127c1ec85d7118629c436084cb0abe03220acc6df0c221ca437d80a90e960ddc665815902ce1f1a0acc15913ae3c420b3c77d1d52175c461862d0e521bec054874b0c2228dc04f80c114e20ddc43b8a631fe6332c24f86c90996157c4eb83d9019305c44598905006726b401940a98df618bc3e287670fc501b637d8b2a8067266c4834029869a0bea008c3a10746003c0b3801100523832008c773020e084c014848100221db43bc83a10af60e6c634851112120b9427186cb071e066c0a48911006606ec1f6806d08b600bc2ac8169022a2f24778848f11fa03241da81d50862362460084ad0c5602a45b040c98eda1de46ae890280db23dc6a34033820e084c17a8029090200443b687791aba0e842bd8901014e24443b9839b0a22242417284e30eee00cc01a81b50ace0fcc2c786db0dba3c4424d88ab0d3a23f400b806d11c100463b980290fca041c109802901921fa424082f507420e6c48080a711aa) (ReplayFast.packedGroup 6 0x1ee482801f11660044028890f013e01fc05b807b01020fd40c581b51fd50206028890f0efa241400f88b3207a01540088081001e0bec74c88c5181e19644838b4108b6058433882731cae0b3c2cf80e081030144487877d05ee233203dc09f0102241400f88b300223dcc482801f000e244404f80bd0176014448784e11d6e3aba02ac905003e22cc0088e9900aa021403d8a2509c50156028890f120a007c45980111d3201544888b3d09ae303c3e3405580a2243c482801f1166041c737805500223a6400583ef0e1e05e203bcb410a96241c294879a80ab241400f88b30022041c74c80831cde156c81e809315ce372a028c905003e01443aa8c6909da22cc2a6854b1e8a3fec075845b1a7a101c4618ec917620e6c5058fc31122003c03f8055117e00f427a819480a31edc482801f00a234f42048407118622cc7e18fbd038a003c04180fb1cde072c03b85a91f863ef40418e6f0c3a40f406c809283972844469890a838b34dc46140fb80a224144b9890b0812230c00f88b31a7a101c7e18fbd010639bc469407780a210244618905003e22cc69e84071f863ef4440882100ee03ec00780831cde0c5c19c81cb207a071218bc08300223bec31584490a0e0d6c2ad903d1c22027a0e5c0511a7a101c20488c31f86241400f8881104203ec00788b31f7a1edc19c80d881f722cc46180cd118a03ec48340d9a07a020c73781bb013e1c240c5851d1c2101de482801f11663f0c7de8011087a3a644e3862b0c4e138c28381db010e39bc03b8339083a40f444e809f11fa024c0078bb109f201547088321007901de3fe80a1013e098c4334051920a1ef43d38d9d0f822ca4275888101b2014447e8d43083a366c77d8fc50ff90146482801f1166007446a890501b236743de87a70f822ca42758889067a112c71d834b06860d1c6cc888110162ea4011820300ee116c3718051121610cc65786b3062e072c12786b50cf50cf659484eb06c6014465740d98f7a36743e08b290eba1e9c27584450886222419e801f1c760d8446a80d911f90cf61d9833d1c75157e4c283308ab7098c1f744a99b3a37d474684a88ab3104c35e83048a8b018c01e418d85e206322a0caf7195a2464271453787360b22295c50716851486306891084270e2410945118de21ee227dce010e8913de29d85990b821592265ce99118512b60e288c2894f366c1b089ae890b1b9c71b436f8b22181c322434f8a463e82135c26b09990a563688a1484cb04f429c85bd0b7203a42ad892882731e044fa84830cae1cbc39382311ed214ec2e08bf90a4a1cf404f860b0c8216642c5855b093609947d68d171a3604e42de80e884cb0f7413241f3869e2dfc7a541638d3e1acc3548c1b02c60dbc14a893d03e631bc3828ba308fa1c9c7008c4286df1a7c3548c1b02c60dbc5aa8d1886df0dbc68c43e7826237f21b7c2b30d3e24443548c1b02c629a432b836f074e005c1fe89070f3e30e21b7c9810cae1e042f5847714a2138c29d8a210dc623f47d68ee906d73d5c47f416382c6240460d89110d521acc34f83e71206147c0198c43121e121425e85ad06d60dbc2d688770a3e2c241598ed5185a23240f48743174215141ee448592221206019873488232d1446143e798361c344828c1b0d521acc488869f12060f9c208848f1fe217f2208cfad0cae1e1465386930e36120448384111c7217b4721800f04e21c3c6768bb111fd12063d284ba88233eb432b86930e36329c3d287850f721b8c33d8e3908f6206c00743e78cae0acc47e83fd002e241c3cf8c3907cd0ff647e80170bf90f9e3d2865705661a4c34c872f04fa0aa412388fd002e2f343dc890711fe1b8c13a8c54872f148c64a436b986e2c8213ac769188e3a52111c9611c9505a62e588c282c71abc485891102c605a411182750d521acc48182958f021adc382890e84eb1abc35486b30d3e0acc482836b052a0e5c13a8f7112790e5e4ff8f60852b23fc7e58c0d006509d61b5801f1166195c7d6839b04ea22541e5871118de11ec27b42759186328415a89430e22154c2da84e284472444354865702d23eb40b1869f0f6e1e9413a8905003e0dac15a83cb1f9622cc461898b0976088c7e18fbd06de024a13ac9110d52195c0b48fad02c615b4359869f0f020a5424d8a5f04ee138c29d8f5704e90bae3d28d04852b1e0435b86e31302101c51f416991fa058c488801702d208ee019890e83e71acc019893c82d32444210816303e6306c68888b30f6e108400b81f30d521acc21c869f05660f640b4890506d6101c2048fcb12062ab446183b104463f0c7de8b5882d316647af890282c7244435786a90d6610e411d816303e61084483829502d224e429c8eeb1b850a56488823b02c6241c35484210d661a7c48186570f0a2f7213cc5c9118508ee48386a91f5a1abc3598439047609e43be8d4118de373411f803b13d2345c2a042799f5a24440b489390efe14e42b9858d1b863bf44dd853718da04fc76c84fb0072003a11dc9110d523eb435786b3087208ec0b4893912a214e4523858d137634a445d8c6d0a6e23e40078fa71eaa230a11dc6a90d3e0acc11d85391a3212645238d2684eb2804490423b8d521acc482801f1166240c7d6849916d2291c3b5853f19e2346a0b1c9110d5e1aa4359869f0566245c48d891d0f3e)) (q (ReplayFast.packedGroup 6 0x24147b8890b0066088c37d84df0e4e36dc74d824f11aa096432785ad066e066c3a5807f0a4d140635e8a9a84473dc411144e58ba61f2a111c90509c6240c4858eb709ca1f2c28085d31d36152412785ad066d065e2e3853b0efe16a426e89030dba242c0cb89591a4a23f41cd8033012a1b7c32481ad0b4a007446a8aeb12f106b621c858b0b1e22cc10481ad084a108c164811502a2296c075880f0ad2028c6c141ad841225fc0d68448832f242c2e3853b084200cc00b89070446240c04a879f16a6197c0c58e61032e003c0868a6a8447242c0198017120e171c3bf858d1692116c111864b0d422bac33442238b1a171c386822317791c362e3853b0efe1b7c47e803307fa005c483879f15ca358c2c68d7d0216223236fcfad1ead1b7601980070b8e31ca36dc7811432224c28984e30db6171c4a146db94321e0455e8a1911261e0428984e30a76187c45b82bd08260e1424186731602240c24e800f0c922d743c2890f0f4a10cc1d587d7120e108478b46d7933a002c00684ef1f5a0e7400f89050f0a1b5c70e85290a72243c48380331a4617d457f46d780160034277801f120a26744ba8dde891714e42c583290a42135c5dc448980fe07020cbcf2d038600e424584890efe065a361c5ed022a287a191c1c106460fca35bc59918762a242b246ab98762f42351c10d1b211a7e24884ae8d3b17044e5467184f2272a32ecc3b1512158a31dc5ed0b9118e62c2863383d21742316c187001d00f6041803c8c3b1c6c2d5461b830e24aa30bc65d0b22172434e85210935184e03f80ca8c23021c19b460d8202003a305c5d509c50dde1bb893a8c13195454a45e78aae16f22f2c71b149e14b22f1c51f081e1b1c31e81e301c20ddc57890728337066c2f145df8336179a119c19b046517760cd85e48113066c04441bb8376230a0e0c1c11185070e0e188c2837f06fc4614217842e230a113c227118517562ea88c28b8b17144614215842a230a03fc07f118506de0db88c28107020c46141b38366230a083c1071185043608688c2844b0894461421f843e230a110c2211185176e2ee88c2820304044614105820a230a043c0871185175e2ed88c28ba7177c461418b8316230a0dac1b5118506160c288c28307060c46141af835e230a0c4c1891185061e0c388c28ba31f3c30d45cb8f9e1cda2e4c7e11221170e3f289108b7b1f8c48845ab8fce24422cfc6111221164639989108af7184c488456b8c2e24422abc7311221150639489108a5b31dc488451d8f322442275c79d1221135e2c6899e859b1a8c16644d59a962142214c795085112fe7c1803287171acc56a418187160602012c64b004907163cb81c484cb0e7c13244a78f0a1f5a218c4311afd121620487c0832b00240ca445d8f26213a21dc781137d0d061a084d488671e4c7f744158d6a3d821f5c7b309090f8e3c986aa875b16741d6408f83c2023a1d5c7a50fb10ea63be885486371e0418d43438efe16aa151c26905450cf63618a8486771ad462143278cb23a92190c413125d024603e8090852b196414a41218d82048215ec8b705790c7e1e98da086333eb47fe43178f3e2da217bc77d1b9909de37d8db884e709bc58142618f4612fa105c2411715072e3b887670c5e18cc69241c5823e0eaa0cac10318f905e617886e08097012c68341639c26230a07dc01f120a210c50a40819bea350c04040e18c12244206cc7750aae22aa05dc7a3027e183c2c140938efe176451e40119a7a102400888c281033a346ce84a680f71ec43c28cdb085a1f6203bc78109be09da003c051120a007c459890f000e23fc03b807b0566007447e8eff1186024c2f6808112222cf426b8f290a81024e00388ff120a007c459807b003a23f420a8c6907220ecc1da8c1d1dfe105447d828f170101ee03b800711fe014448788d5012601ec05bc785184d01ee03d89108127014448788d501b2001c47f80b7209201dc48280bb06b611041b0843b0c5628ac03d850712222cf43c287b10cc6024c3ec86cb0e363004772874881b3058c35488fa8177001c47f80b72092235403b890500a2243c00f88b3145601ec4888b3d0f0a135c3d8841b18a2024c3ec8fd308921b2c32c871b03da1b8417782dd1f7a02ec2a5876307d605cc0dd8083064e324205dc663003e135c22d867118de26dc5e9845d120502de46a8077000e23fc028890f00f638a2049caf71e9101ee47d807b067623f43ce87e50bda26a446185df0c9d01ee47d833b11fa1e743f28b7509c616cc3274077920a001c4678e2900a2243c46788ff075206c400f88b30cc601dc101820b00f6007446a8edf06c6096443e84171faa339c162831f135e0c6447d852d0f6a0f8c3c3826080f731a447e8f2b072210541af896480ef007c4598e65158e015647e801d11a9001e482801f00aa230c10189a90c5617b403d80071216244404989b316a6316c1b3835f03b6203444189350fca2f04287877308ce01da049c905003e01ec003891100aa230c4d485ed00a202044874085813227cc03e8063066d020649a892c80f70144386405580aa241400f88b300220204028890f120a007c459801100f640f4586805507de34dc00782f71b96138c38580510f96243a03dc055120a007c4598011010a283c03d4085920a007c459801101030fbc69b82f3001d) (ReplayFast.packedGroup 6 0x15921dfcb5300650dde271837713821c644934377862e262c492436f9e5a12b2184c6ef173d08f62028a45088a112c12a825d084610941b383090ff2069c0d580d10fe503c65e180f083d3102479741b9890203c6019829101e2155c0f485b30b8217141d6823d037222f211ec0f10aae0a440f485b3075a17142e0851f120208f41b78353920a241c4d688b283d32cdc078c0f10b6616aa078c3530522147c61483bf0e9a03c422f887681e3195401986e306ee03c40f486e30f82101c480437785221b8c019851f08b20ddc22fc59f0b5511664738b1111b50efe14886bb0d8e30a432a8d9f06a713fc677429180660a4448742fb9e6a2412148c2910df222dc27f86e309c6285c2e2429192160a4480f8a028523240c14882fb08c2241217dc6e319fa2412148c03309fe1b8c2e082911ede0bec49e84e31096254436c825905fe25343c4897b0a3a185c2e4827d0bda0b044bc866f094a2c2a17fc5210652172217dc2fb1512102c57742fb8b8213fc32a84e2852317044258a8900661b8c1488a1712a10a4601984ff0d9a1b6414880f1093a0b2c4834291951200cc27f86cd0d961b6414880f1081600cc27f86cd203e192c36586e30cd21efc3ad87a912061e24248845f05f322e44f742918dc600cc49e80f1093a192c3c382cb129a40042488433148a08dc1a4872504ba228442287f3052214cc7d942cb8a420ca4069427789d616f211ec631029e08c20f4c97b12a106e6371848483031b1c28f89b482cb2c74271414f8aae16aa0a0c4eb0b8504fe7d68773188d04ee0058a0281e314742de40cb83d206e205fc8ff180a241a04cc1fd134901a6270809d05f608f2005c0f1001612642478113006624147f889068017002c7d6879f1a8e00ca005c14f09ba044c0788d4f0d7602643b482ff0d261cbc05f806901960f5c154800b091a04ec39e8244827704fc0b284cc819703c435d80990ed21a4c39780691f3a114a034c0bf01e21aec04c87690d260bfc3b5814f022601a41c480cb05961142065c113006603c435d8d4f029e137404c87690d2604ec39c813f0b420bfc3b580bf00d20e2439784cd1c362bf400481410b1217b430a809f019607b4313413b81e21aec04c82ff0226053c3b587690d2602fc03480330dbe0be428040698e5e13746a786bb00660aa41ee800d0016123409d834f0f9601a42d984cf099a168439e8141143d04ee39d873908b23ccc26640bf81e21aec04c87690d261cbc17f876b029e13746a781130066374c459813b0f961cec39c813f0b42060422a858903c6027c05f8225099a0fa422d89ce83030efc4fb413f8992380c268413b81321da46e988b301e21aec349872f0ed6053c089803302d21f0c2d981fd069e04ec2d0865f0a5618aa09dcfdf143d02660a7811301e21aec3e481690b6a16cc13b8099028a060409d8a1f027e0efc43b8450827700cc6e988b303fa353c2d0813a830303c435d80330552355c39784550e9a07b482c414592c22dba04cc277029e1f242d985b5022603c46a786bb00662bd414f80990b12051404f81811f220f5c2d042f98a0e18ac0fe88b2828b0e246a78033132211542d081ed027741645fd4099871204ec04c8db1013d026604c818107ae051209dc38909ba2cd42ca813a84ef053c3e485b30b6a1f1c26e811301e2353c35d80330d2e1cbc39d873917f609dc57a8dd10b42287c09dc141001204ec2468c4484ef053c0788d4f02261aec3e386970e722fec3e485b30b6a05a401982771ba622cc2d081fd143e04541f4815084ef03c435d87c70d2e1cbc39d824588a211547ce83dc829f03c435d824505f200240a7827709c614543858f53069e1f2c280872f09f213340348dd305521f1c17fc7690ece1a6213bc6fb1dde297a0a7c245022603c435d814f0d1e1a443468f5309c61bec13b834f121a12fc17f85ac829f03c435d835309c603c428a870b0f9613e4272849900663b043b6814e848b03c435d803308ea1264122835309c6145438584e51d821f2c3b684f9029d091635d82450d1e09dc7a984e288eb258407886bb08ea1a5c34982450ece09dc76084e288eb03c435d800b0e4e1cbc27185150e160d3c3e5850109f22cc426680691f3a059422942f9822603c435d800f0e1a0be41a984e301e2145435d870b08ea13940198ec10ed21db43b38699029f0ff407881130d7600cc6e988b31ad616840fe83e9022a053c26943538df6306217cc6bb0e52148c28a84e30e4e1bec13b84bf0e8e0d4c17c85ac8e531aec0198a6109c61c2c23a85010e9e1d146ab868f1ba61684264470d81e2044c35d80331902126427185150e16139423a84cd007e017432fc8b307d23d9a319cbbd0c663bf2278c77f1aa503c608980f080eb1bbc03a845f09e115be3c284a71d4638fc5f143a980662e8c38286b507521c9c27d42238efe171c2b78a6a81f30e2432f40f181e2240c4828f71118103c648280f11206088c7b8895901f21b7c3718fff18e103e621c80f511aa242c4598c5b138a2b4a078c90304463dc47b789050e521c3407c80f501e2241448580330f0a118474d8b410a96094c3b1875b1a9622cc3fd87ef1ba621d441188fd092e3e14570879107691ca60b486df0c9e1b8c638825917211c3646089048dbf05a43e546dd831609ea32fc3d70a93088422c42239206))) (q (q (ReplayFast.packedGroup 6 0x185c1d389031ff2118453d88ff0cda14747e185e70c920bfc15480c4819f242c067890311fa2ac41ccc52d04ed033e3db85470f06242c357878b0c2e3194344825b12060e642308ab105fe33443348973033e147458e89070c92033406784cf1c691a2680289028d073f0c31645238a56156c29184ac8a5f1d7c29789bd14dd18f6371816681e303c431e45e3975a019c07885e320151a061b987090cff167c1d646798a3e167427582770b86155c2a0859f01c241cc809466f826e122a22ec4eb073614dc1e3811504fa117232fc52116f5194e6158ea0805b01fc25681bb0316061c2f08715005a0bb4007444f86f60f44227432383060c8a1e0ca890b3230ec1e046518a72163c05445d380fe08942e98651006e12b2328c67f0c210cae0c581c106560fca31dc76d099518d61468bee865b19e416241b78b5a0cdc0db8454858703840a0414d8c6a0b0c4bb814d06590b0e4bb8431058518d65f8854d17b6288c6ac4431886232c2318c7a50c4317c4188461d88aa186631b874a8c2f1c6c0a5852c8823060c20840ff8b5616f41948618800b175c04384ac8007000c00280fe8c2b0a044b7460f844a113a13ac6bb04e9177e1f88183013d16e62f6861c8b43114c10a871708a11626112809e8b071b642de453789d60f22295c18307e1148e03f809e847f00cc48785ed0c1e181c291871b0f3e14e42c587a50f02043c35a865709c63d6c34a86930df2294411f857d007614ac4808a550326123447e816f059114ae43b87468a4717b4019890f0f4a129a17dc71b0066243c3d287851342241c2a3871b0a5614dc2918231045e1cac45982fb12ce0682291c5230c8914de397872704620bec320452b920e151c38d85970b3222cc0d0872f0e4e08c417d8ed50a471cf422a41a1920600cc48787a50f0a1a9c24884a70bfe17ec6b383af0d061a241d5811f0ca20d1c47e902d11aa013464f869f09ce06844d780b3189914063c0888b11a900c62d5859f10ee14043a6851f0062240a280c5ab0b3e21dc070803112062bcc363851f0d761d2c3718d8f109500c62d58521120e13b42f685bd04ee147424884ff045e16643238031159113fe47e8e87116513f648186a7140501f651f8c2b1d4211547a688d506b621dc2d6840111fe060c0df81c107e60dc40828c3b021a257c459808b001e01f427e85031926242a27cc58b1592034a27ac5ff0bf61ff458944ef845e191200ac6a90512296400a84ef09261a1c3b086531a7d13be43788751a2620a409443119a960c420ffcc9f0c46125c2f88d2c8353141c31081fe812f352c29c89ab0b0617b43eb8ea301fa025c44388a5094212740d4434186820afa26fc54104ed066e27084df0bbe1bec0cd838b8efe1f1a184ca450612270208dc04d022e046c08f82c10716347c4bb40758a1201d2269c96f02ee1ed46fc4175884e33cc6d2817489a315042de44cf8ee619a456b864b0aea14b431d44a58a82138a091c123003e0fb6089890486df10144d1430789260eba0efc18b09c5048e487848d06de0f2c15a8083003e24140868fcb024612b40e181df03160c1a091c01f120a243c246836f056a3f2c1e5806311aa0e6c47e877704f2175c07d84e3131619541788c7b118d018e041810d0ef21db40318413066e048c5da865507da138c13c81c2891b2234136436f921e10e400f89050ef21dcc3b6836f091a0e6c47e86ff08421294267810d01062a242568f3b0c6a170a267c48d121e0dbc1cd88fd0842129420e894708721bfc3b981fb089616f42e1871b0aae14b42cf814b097f027c0508968894b243c1b7848d073623f420e8421128e10e437f801f120a1ddc10488f91b3a31ac08684a5121603ec13c8eb4894b37d47468889135e223c46580ab1b561812246c9c3121d0dbe00f89050ef21db4559844512fe04340f68a891d6a3cec34d8aad06dd120634982ff093501f602686b0805b01f427f84f5005a0cda1c0c2710d020e021c6c38d08ad112629685bc8837020c08384ac83d7265440a41d1960a3e720d6c39b053a07ac72640bfa0ba12b204ac90f0f0a0e3c05f89591216240c04a86e314563adc0cb88ff119e106c0e8409580661dfc04a89070bea11d44d48032812b240c019845f040637c404a900d00661e140cc80930b8e40c4313862b09c61424365898b17e6364c3258de1089102564818033040637c429c877f08722abc04a8b531f92235421088ff11fa065c1cd801d06320b246b184e3027a192427785d9035a3cea23ac5db0f99117e2ed8be687830dbc32e430d8872108429b88fc847b1dfc2ed87c8817f02fc01941278efe30ec09388f2817f0e3c05f88b3121608242508547061a08f404981990b8e18ac31984e31be21a8432586cb1f5219a4012837789ce3d0a11ec2090efe0ddc2ec85c70bb618ac31984e31be226cc5a9823d0d9602cc3778d9286ef16345728d6f01d6116c0a88115177a1a8472d430d841240da0ccc77f15d902fe1c7859b017e0c341019037071e1dfc2b6845906ee0f043d181370331116629c8d5d0c663bf418b879f111a13bc2dc4377871e23f4210877f0a7235742b6859b061a080c1f08445080a024c2248a2b06b62f9c2e38fc309c6003c4898103049e351422d8376861b1dfc2ed8c3b0ce20c3205fc38f11fe106c2cd877f017e317c29c85db1876) (ReplayFast.packedGroup 6 0x240405088f90171028600d89010172242c1048257003e24140a483df0142046c7e588ff194a36746fa8e8d18920db208dc4eb02460524221867d0a6e1c0408a83f102aa062c707803f009a138c481851708e2398c77e40a18412095c09188fd04da14ac22180a100fe06c437186e50dd618ac31386170e12141c19b8749049e046c4818c110d7617bc5b5411b8d5e013408d815483631abc104801f18ca06c4475825b03a72f143158a1106ee36520d8c2090d5e007c0268aa102aa045c08d825b1e3902060fe862b142203d455d8973183e07e4608401b91aa243c48083fb0172242c04088b30172242c20e801b075a3f2c47f8d991bea3a346ce8417036226ba00dc2030812302c6ce8a11089636647468361135e074c5e581a7003612a220ec3cb17090eb661d839b043e1c041f8800503bd02061ec826d116602041d686af14fe087c2ba43ad881223f46058a111d1a36646ce83ad083a26ba040c0111b32020447e457598761abc53f8fc30a56110c03f81bb030e3f1c44c421f843e110a1fdc901000e02e21e3c0071201050e1e38143079902e601980b9121d085e1bd83248173085c05c902d042e02e41c48451121602e410b8a0307ae15d47508c2b0462155c1fd85aa8aeb02e41c485750462155c2d5861d01c2212a2bac0b907ae25b2276c5e5120d0fee45988fd0f0e102c2f68521120e047c2ba875b13c1085e48788d5042e242c376897b1405085e10b84ed02820fea276c0b9042e0fec48584ed046214162ab827689db167c38b83250a42038448389ad120a09dc2a085e509c6240c2cb848887f7052405c83fb0b56155c11880ce87f705242cf80e10e2e2d4411886370aae2a5418fc6091319085e45980b9045e085c47e83fb08a504ce099831f05560e7474443259856115210bc90f11aa0c94459890b0d5e02e410b86170b56167c43b8031037218bc3a54217817208bc48586ed0172241462b89030c2e027428f8877042e06e43a544cf9dd223fa244c5cd1e450c9605c8ce1045e22ca15ccc2b19c1089e1178dae820f08c422a40cf8b5a2d42062c3d30b4102e60838573121e02e448080cf1216041c062822705721bb4204814906de0d7c1b380c71566037475f87bb120e29d43ad83248573052447e80c7099e241c27589030bca16f2113c22712022d6c4854227920202e406781231216041c06288fd044e1b8c5d680cb1206127416589070bca09da113ca8912d6122205cc90f1202033c08380c500560524282859709da104c07882b9044e02e2282c4ed081207ec55989470896107427681fb02920acc4818969018e01246d5890689db048c5448ff90911033e4598901018a0e941d386ff121e240406784091216041c06282b3039213b447f890303aa3a34325849d0596241c46c8df51b3a10cc1478ff689db16642f140cf819e041a267c2b90caa2eb2083c033020d0216042800e820f2404482801f1166041c48080c50917007437f410792160314083890081e3147c0788ee2839717143054107920a007c4598905121e041c20484131df21f0448186e31dc5041e0e58c3d1ff223fc2218773111a179c0838083013e060c0dd44438a56156c04f41cb882630f403f8061184906f62758b3a819714b44b840c591aa031448589010196072c0de42b98b2e147c5ec80e1057202e20dec1bd0d5e0f7c22180c709da23f4275841f073609dc1e3871b184614b2221c409075a3a347ed8d9d1bea22cc4d7841d1565072e0e581bd01950db620b89ae8397240406580c5121616641b688fd09d619bc13b85e70a5a16c424f86790a823d040e5441f99b223fa1b6c4090d5e37d47ed8a7f0c2e3fe447f836d06c207540a58603075b07c420f8a1283ab147458e898b0bce138c2e681d486db3f6c225844303e210742de860302961472065c901120a007c4598901018a0db411d8521121624142048ef912061f0437186ed01950db6480890b018a08ec48283ad16b60db21d6c4090b3a3be4481436d920a102477c890716821f04481845b0dc6032c28f809d0bda2a5441a8557091e404a119c14f0759032e28f809d075a155c54a40b9881e147c0f1823301c202e41b6854109c641cc2618504818f148424585390b163c1c26784e30b82032c32080c70465133e2a082fe86db18244e984e2844f15042cf862f0c11027604e867e842f16741b640c591aa242c062890104ae08ea062c0c5120217cc482857307be243c4598123099e085c1138709013e155c2ad88ff12d61b8c30c85aa899f242c35785f3116624142b98a89081e240c02684cf0c2606fc25680830d063f2c47f8ca512d6105c62486eb0cce419425946139216094c12d857301d604140868c63150e003c08a8fc309163f2c47f8907082e3452267ca89081e240c48588b3024633ec1b484cf116627ec13e86af01d62a1c08d88fd09d60f1a267ca89037e12b4041868304d9122647f855b0a56027c03f8227091212b4086868283973c8c32386410a4a167c0e585e7013d0316062823a855303ac25640c58292242c48080c51dba2354203825906c62d1a062c0c5120a033e5448c3d081e0f02062c8d5120230f4062859d0a3e191c32281b90b3e1c2454a85571f0e184c04f40c59216033c37286eb018a0aa448188fd18060e62062c6eb0dca0314154c66704b6094c76540c58d5e)) (q (ReplayFast.packedGroup 6 0x130c32a85570bda0f4427185c30562015c50d40cb8172014c0e3890b00e2006c0a485ad15a6032c15983dd08aa08541128505013d032e56985ad11aa0f4463481b10dc61b9437580cb0432240c11189c1049e0cdc03f81e308aa155c0d2422388aa07b431586270a1a128c16642198b5a289c2838b0708a906c60a485ad15a623541e881b111fe1eac3dc41af835e0fca0f1c74b0e8e149c1678610838f01c400d8ad31166071c029807100360f4c0f188fd19b223fc0f7c2b30b5a185c12285bd0ee6156a0f1c01b044201c467041c7838e22cc03889f9003507462ab8746838f071c45941b1836225b43b982250885071e609801a81ff1dcc2de405380a603fc487417f8d7e2fd207fc0710601014e487817f038e02e40e8805301fe006a029c9050172014c0e8c8b3028217b46c540538172242c02988b307d207f44d68e47180e362c0a88907120614a4361405398d2192c35088e9116623f41f481fd135a055c72381ef0aa2307c483801900a60ca43f785bd051a2e520e3c07100362e6c0e380ff91fa03fc09d41c7803601c40d3c8d507ae200a0bfc17f121d069610a809e82ff06940bf82b3003601c451585ad09ca1b7c22883dd09be138a0d2c01b0276006c0388b9b02fe23f407fc0b90296004c38d88ff0b7a03fc50d417f803601c446a837b130e06c20bbc58f049638c410c817113a20b447ce40d180ce1afc068817080e301c45014175842a162206ec143099d03466f189d103a101c600d80b9121601c44878ef301a2037412c88ff028623520b9c4eb07a2393413d839b0306177c4e8860e82870e24060c1b108aa1dcc50d822507de03fc2ef82f30e1d01c63c3890b0d4205fc32580b900e20acc4598d8f0dc61bbc37380c103fa34840e388fd04ee1c6c2a086850506050c48283430929050e07a88e91945030627286df02d2138c3b384d080e3006c48580b902fe088c46a8389116607f43c386a100e213ac1e882770282115c38d854103c627540a183cd0af60454271815106860fa2038c0b902fe242c00d8223116607f447e81750dc601c447f843f022605cc1f481a3062a0692038c6ef0dc61e1c46a838903fa31fc0608905068609fc363890317ca01c412a8634818307f4723899501ea1544060815708d2028c0294175921602e400d817f044623f445981fd148a095412e8113120a0fa4723899511d2307c0ab81ef0fde014a038c39107fe39ec27186cb1e9e05dc26981a700e205d213fc7471cf61292111c8d5071205a43b381b0837716f42e1845308a2078c1a841b18bce11542e181e30b1105fe00d890b02fe06ec46a890f01a203e20bfc01b02fe02e4485822305661b2448181b111fa09fc4bd8617120a1b8c1a184fa8447006c485817f0356240c62d83ec835703e446a417f803605fc0d5822303620b22099c55702650b2648580b911fa071c068890e838f0a240a5861704b21a8452286e30dce16f42d5876706521f143e981c70681088e0bf88d483631414099c3d309d63e741c68133013d06ae00d817f044206c427583d3035506ee680890e8363006c48586a111fa235412c8289057e0d6c22a41ab88ae21dc1bc813282ff242c00d806707ae40b41c486c71c160b64127855715861d1a092cc3b024903463768a1680a7200444780530c0a02b4312401b80362402055c56b0b85006e00d890b015602e4089800681572d6c48740a58916240200dc0b900362404180800681230e8c30d406388ce33f200dc90f1202018c00f89050172082400d82b3121623e405288fd01a2192c350878701223f2c47f8c6b088a37d46ce8a971892378440e88451d1a22244d7889f0156198400181568123048c7e18443099614d438083f109c61a0c23f809081a313ac47c801f120a1af4296831905421a5468686970ed21dd429a80d112060db425b40d182460524250849b09d617242be82c8814b007c48281230292104c15983a703920f6c47f8fc3088614d42ad807f01a2192c35082b1107620b417880a481a301fc35e898b100e0296341836d0385018e4878901003602e44858007036222cc03183a50566121437286eb0812367444088310812367466c82031816350c2258dbd014a06ac0d380d102fd018e35082b3074a072403188ff0bae09e40dac98b09c506c600388b3036a0acc0d883a50812080c2258c0b067e350c7e28968836306ec4598485036106d645982b3036a080c2048ac11816189c720833f043f076c4b441b5836a06ee37184131ff223fc03185d704f2138c2a082f1044506d64598485187606d2031cc3b11fe046c031888c836b36543e0845b1a7a0044221821f00fe024434181ba836330ec4818ff90b36019c47f83771f86175c13c81b109c61db42ae861b1256003c0da854486ef30ec56d811a86db175c13c84e284470ccc370807f0eee110a0d8cfc31876166c45887791b22110c23c80908037235400d80b9044606c4480801f1fc208f448241f98d5e096407a8aab08ce2aec0fe81f9183e03247df42578efe095a111c90103620d8c05c89b3121606c412c8901003602e435780070efe176c3e288b31d6e30ec11141b1803606c4482877f0172095e11e8a2b1cf61f142ec819b09c506c62a383fa82d31f1c3e481691d6d06362c8818c8237087c291401b80362352050c04d1f2e27ea00dc90f0036) (q (ReplayFast.packedGroup 6 0x1bc150801911661e1401981ed12020234064849b1b8a1c6c39783ab02c6108c1868425056a268c0f084be811b162c0f6806f0542006435e801b11661e1420987a5121600cc48080c90dae064c430800f027a24a41868b8280df006c459801908261e9424e808d00de242c350801b0f0a192c3d289071202240c711849108661c6c38e8a530dc61bac3a585070962012427a811c817707ec06a406f803600642c585390f46122405d85850afe17b430384a709c61c6c32a86090a4a18bc0b48fdf0ed201ba046c01b093a006420987a50066023406588b3120e07b400d890b0c960064480890309224004219827d0e361c7406a816301e3098c1ac40d58036242c35082b514263a346ce844b1b2602cc83740cb83da006c064c90111fe3f2c491408d8032006c2c585390f4602ec2bf85ed0c6e181c253871b063e1d2a027c2130032104c00d823b0f4a1e1402785970302264c078404f916640b447e801b0f0a151c481804f093a0234483811f092206842bc87d512a5023600d80190b16063c47f8bff011a256c5b68e84809f0064209801b009e241c6c388ff17fe02345ce404f8d7a006400d858b031e013c47f8b170369013e2e685191d8900ee482802191aa00640db85ad0306006c3d2878512160e3c01d804f0942118474d8ef90b4e1ee412786e30dca1bac19b832f1a962aa42a58ca916820b7406a80210a522c4c44488311082217c459890704be135472382350bda05ec2068083177232cc007813d11f9013e00d838f030606dc01d804f120600642d686c71166032457a88fc8193006c3d2878512161ee437186e50dd60c4469783af0e361c843a48bf30a0e305a027c9030036242c4598b2114a6032c5d586e517d2013c485801b14a61b944b98b21002e0e9c3d287850032241c1fe8631019206c4589404f9216006c4b987a50f0a006432586a10c620c445898d2f1062213442f83af0d0e05ec2068721051a0b8c659403b836e060c00d87a50f0a242c00c8149205a00ec48186ad08c23a6c3dc86650dca1bac47e8d4b16822aa42a58ca9146a00843b1851b16262224793880510de135411b804f0776416c24b403ba05a0f5c00c85ad00361e1448586c700ce37440ad88fd060a27f413e8017001e241c18b85950076192c58f89c8836f073c00d41b190be10320c1c1831209068e59a81a2835b1dac3e341a38c7215fa0c1c01b071e23540d181831202243c0d2c90b08c21ab400c8a2b0c9e3f541278551116603d40db41838032060a0d1c01903062404487801b0f0a00644858a2b0016192c35088b3120623bc513871b0a0e0ebc3428d090c56124c0f6820703ea21c45af87f9051e23f20c1c9c5100624020bfc09f04c60fca0bec3550b95037e1eb80de82d335bc27983b881a337a44d74039938a2b642ca8baf00720342092c0951201037e110812481b730ac544840e819703d40fe8712819310ac4d88a2d04521b0a047c7f712de20bc0be80de80eb0e9c3b68274808f10ac5468a8f141221e200cc01b1216011c00c803300ea243a00cc0470036242c00c80758816278a00cc90b00360254480890f0276011c00c88b3019623f403a88d51b1e07e40bf40759216006c04a8901121e04ec3c281fd1be2192c1e88dc111fe1ec40478c5b00ea3ed4064871d07d50326325887b0fee0b843b2881115be036c0a8408f8036025448083d10712240c06486c7049e0b6c1698bdf007e017c14c8157001e115c075839f011d032e00c88b31216006c04a8901121e04ec02380170196235412c8b991829032e485801b012a2404487813b056605a452280cb02ff1b8c1c5890482d3242c4878047003222cc12e83ed03fa03d46b040c99216006c04a8901121e04ec3508a450192032c18486ef16ad006600d8095120200646e988fc81af37bc48340198292242c00d80951202243c09d86a1002e035c46a825905122ff453e89c114f60b04249836500323a2a06bc01b029202541598a3081730f4405c40a3840e20ca01dc90b0d4225645d7817f00762b62023c0470036242c3768a5280c72a7c480404780361e144858095121e2404019813b0226192c350890500c6035c46a825919ce26f460180a311662fa402381691a960c4444385f50e4234aa0b4c7af182225bc31182830ea1028e480803302262414485813b0d42192c00d878512f2096460181491ba61a2c47e80a3002e34e45fe40d780360254480890f01f222cc485813b0d42044c48280630196093c12a825d02d2240c06b88fd16be0f4410a8bde82d3097412a846115621b9c76540638dde018a06bc01b0f0a243c01980d709b21ebc31040d78036243c01980170f0a242c04a89010276044c482864b01ae28d43f7896f10de1c7418340d7822624143d687b102d225bc47f876d1fc6037a065c3890036242c09d86a10066291460180c90dc61bbc48186c70e9e1d1c283871b0c4634bc1d740b9835a05d4149407985ae21ea038c45507e2060c43b40578d5e2b2c0fe862719b234845528bf102a210640e986eb0a1e2214404882b00f2068c06b85ae80a711841ae401b80e2006c05c81c70196014c6c585ed170e050447e405391aa02e406581c71216014c4818d8b0bda170c2d5832909d9014e00d807106f602e40e380cb03fa014c3638a0319b218ac47f85071f86289c3a68d8b08a2) (ReplayFast.packedGroup 6 0x6c3c2890b00062eac357801908562a3c5e68a2d13622a345048281022e229c5a686e50c9a1fc412d866a808f23fc0108149056600642d68b51042a089401d809f0986195413181df07e500ee10a82250e2e027c13181af066500864598019018a22cc010800b008d0086459803b0042006c001808111fa005c61d82210006006c46a8c13120e037c2c78539093a05c471880bf0ece068a040c90f007623f4009808111fd011e0238904807700ec4598019018900ee01d80211166011e3bf85db0032088461d84ad008e3cb453588f2808f176c2cd8126807722cc02388fd0006006c00b803b1876088446a8c13120e037c2c78539177e2c540bb403b8076000a023c90f11fa10e4485800300361e145298a1100921bac023408188720f84024c01b0f4a000c3c2801912161ef45298a11081a1bac42d885702c61fda010c9050017006c2a3838f1202006c3c2890b0006151c01081830d5e04a41d3808111d232f4024800b1ba622cc0d281fd01ea026431381510bf204aa040c01902520e9c00d87851216000c2a3802103061abc024818102923aec040800b034a1ec4618864b0dee33743fd87ef09aa21d42fa8a43092639e43438287101d06066e988b28253012400c85470b5a006c48580030042060c159864f001628ac4c388fd02962ff40d680170e36123c483874b0e8e068c26386c880a7209402987f281ab3f0c046c00f111a0352040c8ff07361bf4380827b0a563f0c36e85df030e1c5c00785d309c500e646a89070072240a029c281072604a2024c90f0043023401080031216012404088b2809322cc01080031216006c3c286af14a61bac37287a50f7a151c1c7801900a60124318831116462c4c5f9885f00f610320b1c5f109a90236010801b0a8e0e3c04689008043151c0108002811b05240468dd30006006c3c2890b11d21abc65e87a51a96294c37586e50f7a23f4029804902b6058a046c149003203140464169920e3dd447f4163983e15343b1851b0c2a0eda0adc00300363c646f585f1172e3042046c00300361e1448587a51a961ef452986eb0dca151c1c7801911fa02342068cf5008d0236001801b0a8e0e3c42d885d0fee20dc2f88df101fa0832037c76d12b6177a027c3230e2d0126357825b0cca199c297819f10c6153a001c049036e000c482890b02c61abc11d801b011a01243c2815b00de294c25086e50dd632f445988e901ea2c24325804e82c70124046823b0036056c529863d11a9056e17a88b2811b0124117806f836a0122027cabf183e25bc4448e1e8093006c0e78003836200640e48a89000630ec61e859902b6006c0f087b700de083c28f808c800701240ad801b12161abc0f082b303921e943db81b10a8e006445981630b16165c1ef89070006240c02681e3009e23f4210811f15a230fc43983b102aa0e542208c58809f330402741638362072400c815b03c222cc54481e302d207c40c08563017e3cb40b181c306e6098c0c5883e830300640c041f182462a247e185350ac611e431683f083c704640ad41e1836224020e4c15b009206c400d890b0392240451f8e8d0dca330c7ed8d9d1216006c4d783e503e2284a0e9c785085a02de39083aa809f2a2465c853511fe013c05b81628393102448041b1803206c40e3c22f19c106c60d881b780320ae20d8c15b0362107c00c86fd17fd06d600c8ce083630124159801907ba2b4a0c0cfc30a6904be081812f06fd05ee04d808882d332e447f415b803202ee48785cf033102de1318cc91c1e0fca027c4ad037e020c316404991aa012405b859900ce402c23c801908261b1c485823b0036013c3c2815f091e116c48080bb078611c41d281c911fe262c4468bb309c502ee32586a11382093c54882d4816f012411d80bb016e0466590801a816f1024037cc3d0781012611d804f0032104c024851f0d8e01bc05b40cb9166241c47e8421063902de480801b0f0a1e9447e842107561c6c300874880df012436385970a3e006c02788b30032104c11d8033074e01bc05d8123120e02dc1508a0111fe064c4ce8861001e032c06ac18707e1032e00d82b5164102ee0278900816f006c3c287a51216192c350849f0992116c4e086690dc61b9437587490e360eac34287d7046e17ec7c08e7280df242c69486a10c961e8c36385970a3e006c45987850032104c01989010246064c037808d91fe032415380b680df1c04037848f0d0e09f41e78861027a3f92037c5971b9e132430390728093013c11d803300de012404688b30a8e000a024c01901761e7c35e85390b16006c3c287a50092267448088fd0326295421085ed07562ee438d81151c96418c34a40bb803622cc24e85390b161e9448088fd0326295421085ed1566266427c8bb90ece3cb44d382e50381023635e849b003622cc483890111fa108450e404999be23fa001c90712161a8400d864b0f4a24044818e23092210cc38e80bb14a61ef437580490faa17ec27a87f7040a28ec05887df103e055c08c80031c79012600d890b0c9610cc38e84910f4a1e143508e23161e27bc08e843d0a6614c402487df0fee055c2328f1a80df006c027823b0f0a1e9403783191f5a0a8404680cb0936348c6e287750eee1c6c3eb85ed079e383c48081931daa16fc51940cb8b16122427185c10439023611d804f0036))))) (q (q (q (ReplayFast.packedGroup 6 0x195c3c089010dfe048c7fc88ff003614743bd853d0a7603ec421800f031a204c271401b8002052448088fd1ff21bfc47f8057164210240218a89003600e435a80ca80af000432b87810d72299c36d89cd133a003c28e8ec31085008600087bb1b7e1b8c378805913ea21c422d8faa8017002c01088fd0566280c02b8f0b00f3000457986b5116e16b409c874680af000432b86b500ee1e0466c8f0b002e23fc45b898b120e28547e184e30f3e150a010c14905660f74010403980021e042c58539031e3cec47f888d0071008600088fd0cae1ad403b8a0300862a2406d8c2b1206008422b807d09360bec1bc86e30339010e00086570d6a01dc3c08017120e14e43cf80ef11fe105427182791ac62c0444685351d6900e600086570f02358a00dc0010da6210c780400b8016280c7858018801723f450180010cae1ad403b800b003630ac0108a8911aa240c17d807d0dc626e2010c0011512162c11f86408037000400c86570d6a005c67688d5120e23fc29c879f00021e04533888d0ef500662808000801700045798d0b000218cc13c8f368007198c000c003003600047f380948007002c4828901007200840018113121d000e48583d30006006c3c287a50032010c48385f51f6a294c37286eb0621010e000856d19b205a200cc00100361e9400c822b19ae23fa020d02d07a6163c6678137032a206467140399202044c00c8021121e0004001801b0f4a1e1448580390566294c5088d4b0dc61bac47e80410b5a2ff435287210086128402b86c9040206a406840438006006c3c28d2f0621010648580010006006c52986eb0f4a1e146a58a1119b21abc15988fd11fe005c48385390b1e1e7c04b81150082240c2b785ed0be215fc5898889091e2b8415d8c67050a0ec2020c003003601d422c4039804223f4487803912160004001801b14a61bac3d28c1319b223fc5088017120e2354020804300ae07b405340579216000c00d8a530dd61e145088df10c4e18ac444850d1802319c05b40439216192c001801b0f0a240c1888dd11a5e2a42020c58f0006006c3c280190ab226743cf800f0262025a01cc90b0d5a1a84001801b1ada00e2010c00b120a240408988b30042243c021890b0036000c0008acb14a6284427480408087006c001800103fa006448788d519b20f4452989a511fe086c371890707360a640a382610109008600589050226243c00589050036242c0108a530dca1bac02b88fd1166242c350801b0f0a000c00087a503fa18ac3138df100862c4c420887b10d6000c00081fd1216192c0058019003634bc6088b9f0d0e02b4336823702ae03cc12f4057808222ca024c045095d01064858003003600043c28b210d5e1e94005801903fa015c690862b1be2352c076896f04a62e340ad40218002000c00d87a5121622cc0fe80210c56294c28486e51b16010c47e40218002000c00d81fd1b16269402040018002006c08b80bf000201e406f80210092000c00d890b0d4204643ee86eb0dca1e940408e4117a63ec47c740818006006c7e7890b0f0a221c1888d2f1fa61f541d7404981be02041d38055000201e4485802101be1b94371801b0f4a000c00c88b30412388c313862b0a0e300446a8a271205008606f800100f2242c37586e500361e9404083a700061e1400589051f5a012401088b30232049421e8127120e163c09b8096824f000c4d2801a824b006c3d28003141a3e3c48385ed0a72163c59f40218036000c10489a50c4e17c4010842306c23542024c0df01020e9c02a800301be006c459890b0f0a000403c8a010dd61b94371801911aa23fc4b880490e360eac1818d93061a045452d40818002006c04081178f6e0492040c0bf0036000403c890b0dd61b9404087a50006037c47e84211f1e388c7e98bf281bf000448040818036000403c8a5300020204480807911fa242c37586e500361e1400186af08420eac5048cd310f221ec4a58285068a0e5462e8b648103020405fc01b0002294c03c40818dc6000403c801b0f0a006446a89710e36240447e8421075501e600d80951265012600d878500162414001801912e21c6c1758e39008317b40204001801624140008019008f176c327402595ba34c2000c001121d0086485801b0f0a000c3d287b90dd6352c5088b13135e20a473c8e9117e100060058905004a011c00c801b0f0a0084485800305661e9421c80790b5a1ee450880490dc61bac0e980010622189c31184a10d9206a2000c3a70006006c2fa85f117e6241c10387a30036000c2fc85f500161fdc3f684db104e21a4423800101020134550902902a9020600d80030bea241c2f6890b0c961e14357800b1a5e240c235868709ae270414382b71eb101e600d87851216000c3d287b91422352c3758079094e3a8c07e8be280f3006c48580030d5e00642f685f50be2010443d804d03fe21c41be8b8c8083241c77e8902800300040208cba808f009446a801907a21682012c90f11fa006c001890b0042011c3c2843900160204325802514a60124375842b145a2a2c5048078804b242c350864b00361e943c280190dca37d438e8ab7148a00943428a8f0472097c206883d10b5020621c80810041026638f83aa8103242c50880490036000c5478bcd13620d24453404791fa006c21c804719ea0122023c021008e) (ReplayFast.packedGroup 6 0x33e00080190bba351c01d8063019d006639a801881c7062c1958225042a05fa00cc0191a8e038c3b680e7121e3c2c26540e7921e23f436788fe81c71e1400084dd0436038c3cf821b0a7e1dec26e80010d7a087410c81ad01be003c5d3888d01ce1c6c2df85ed0fae38e469940199a8e000400c876b0ece018c11f80a9828a169c054425b824e090e2608336847f018c3b380010c760514114c9051166240c55d88d4828b086c35d849903f230e478885ad065d018e270800104361af414f837b05360cdc19784c1006a2e9c0fc850b06aa0bf4007829f00c6331a00ccd470032000426e821b01c7038c0fa81ac81c71e7c10d86bb093230e41064019853e0872005c21b01c5000600580190001038e34c814501c500660058019005e166c35d8229047e2d2427140a991fa02a447f422391fa23fc00b8651120d07fe14a898d050504e607085c10c81038e10d869919fe1a4a00cc00b0ae6002c02b801901c60af400e813b11aa2404086cfe108e9038e00e80e302d60e74152826905d21c0c6da40e3843628ac1418fad1b22003c1cf825c80730e7c29c80e3027a390c01c80e8820b0254086805881c700740078279020a099402c40198032002c28e8001005e096c0ff81e70a7629ac12e8037048622340714019801615cc00582db0446006447e8017003a086c09c8d63120d04e64ef824313d204e216dc22311fa005c076821b0d7a049400e800f120e1e7c6b183a301de23fa111c223001500665158ff311fa005c483879f00310b66359804d095d06266c8801d04f219c400785a5031215ec2df41a98352188a16bc18b038100061d4800083d70e040004003800607aa168c6db00010486090800080ef01dc000410f821e000214ac29500010b3e5798000859b333400040d981b20002164cc4100010b0648c8000857b23c400042b788760002153c81700010a8e18d800085430a8c000427184e2000214fca19000107760ee8000853719d40004299857a0002149c4bd00010a0e50a80008503224c000426984d2000213aca49000109ce001883884df279c000426796020002131c33d0001097e6eb800084bb154c000425b9e020002013c003004d06760ce800084b33d6c000425586760002129c5550001092e001894e848b0cd4000423f864e000211ccbd5000108de3f58000846b2944000422f978e0002115cd4d000108a6388800084470bdc000421d953a000210dc6570001086652b8000841b31540004201800620520ffca69000107ee541800083f330cc00040e581ca00020fac6b5000107ce5c7800083e3257400041e799e200020f1c8ed000107864a4800083bf09cc00041d5864200020e7cafb000107267c68000838725f400041b7992600020dac513000106c630f8000835f0e1400041ad885e00020d2ce9d0001067e81d8000832b22bc000418f87ee00020b0c16100010636525800083073da400041819e6e00020bbce55000105ae409800082d3397c000416393b600020adcdff0001055e7108000827331bc000413194420002097cc73000104b65518000825717ac0004129800632ba093c84900010496533800082331bcc00041178daa000207dc6f9000103ce33b800081db099c00040df84de000206dc6c10001034623d80008197000c23640bf80061bd205bc00308dd02b63838000812f11f4000409589060002042c6730001020633d800080fb196c00040798cb20002039c8b70001018e391800080af1c1400040438efa0002020c473000100be23b800080431b14000401d8f020002005c00b121e0084480802f003a01040008fad0cae1e0435a852d18961a4c34a8de70086126c29c81370b1e292c6fe83bd1ac5010e00086b50f0211dc780859b14a22922020c001120200747d686570f021ad403b8a0111fe015c20a84e28073079c2e8402f920222cc091802f007200047d686570f021ad429686931ac6010c24d403980c600be7d6801980720062010c90f00163eb4010844900021e0402083d300e61664117812f005e003c00086570d6a01dc17d8c5280e700043c080411f5a01cc00089070bea1e9432b849b094e1c6c35a869280b300043c08c8c80af00043c0853b1ead008657a8fad0892000435a865700ee22cc46a8fad0f021e9401c804312060134359830b04fa2dcc34c84e3093614ec7ab856d11fe1004010404380021ad432b80771f5a1e0423b8f0114a21b8c2718ee90a760daa01cc0010d6a22cc32b8781130222dc55e890313ea093c02686b308b627ec257827d1c89002e005890e8037163c1f3400b801622cc47e801b12021bfc01c80431ff2075447f40438dfe015c02180010a3a195c3c086b5116e14b455e807703e61a5201cc00112021e0401c85991ff2064c47f903b132e3f9200dca03003623f402c8f0b000216643c08c3b15121adc32e869d0d5638cc3b8847d09c6126c35a8a5e80b33c2c0008017120e163c29c8a4b0f3e1e0461d86ab0ce2175c2718ced11fe22345db401b8036280a02bc0011e0229a42cd86d104d2379c524404380021e04445401b91fa006c03c80398002195c3c08017120e14e42c78a4b007202a447f888d1ac500e64c080008037000432b87810d72299c50c89cd06f60f5c4218a8105b60a7c14d80611f3a027c6f3800f025a05ac27b858f1a15002e487800b0002)) (q (ReplayFast.packedGroup 6 0x144009c00111fa22cc46a890700260a240a5811f038a39e477b85f7069629ca043c07909c5012600e85690eea14ec0ff8d90805b097c01680870a6a0124468827903ce05da043c07b04be14d402485d704f2138c0bb86e3099e294c0b9407b87a2097c010837b053e055c16981631cba003c14e876f1c2900b6487802d00f61dbc010813104be018c37180dc80f7097c031825f0a6a01242eb827909c6160c0bb404984be00bc00e804880c7351c028c535054d0126129856901be3642016c25f0042007414f8281036a138c13c853504a5002e1cd86fd04f614ac2ef81870e2e00b40f58110800301240058001009f24040038032809304ec00540278086009a00cc12d1bed002e00c800b0002243c48080510185006600580010032011648781e912010066024800b0002243c480801901e604d461e898b03960112005c0491ba6002a01ec271007901260058399000218a448080490016013c4878af500022c8420588b3120623541f48aa103da3382027c0490016243c3d2878500022414459840314a623fc37189ad029901260008629120201240058063009e30ac48788ff19da3382027c0011bf60e6c31487851f5a243c45988d512061e94359804d009e0c2c13e8d6b022a05540fa8c3504fa086c34c8695091e1c6c05887d9068e0842027c6dd1856212c38084e30baa021c02784ad03820cdc01b81870221018e024800b00c61aec48788ff19da0512031c6dd0736018c74b80ad09c5018e07786dd0d7608340408371008203445d881871bb6138a024c001001600640af804915ea08a2024c01902be012400c815f001637ec031890f07c200043c287a51a961ee43de8629116623544818cf7165a1acc026840d10b202a4438824f092e2e342584049921e00043c287a51a9604fc02486291166235447f89030d6602a41278cfb00f62c8c658415f8f0a000400586bb1f5a086c0af8905121e1e943dc813f09761b8c0b286bb0436241c2fe8ba7194e1c6c007881b0fad059606882710101057e031890f0d761e147d6821b0f4a1ee425d86e3029b1aec10d89070bfa2e9c0fc8ca70e361f5c2f68e43001e034404082710f422ec209fcced11fd007e07085c50c81002e0058033003d04d62038f2e81df147c12a8411064a082c1f940c38a5a07d409a851f038609540b240a9800207d42d6806780e6096a00fca03003e000448781e91202019c590840b001627b45f68ce080cf007c4878f0b0d7a00040f4890100160514024ca530dc602a200fc01f140501167e1820f0836183200fc06702be030c000890518d2240437f88fd121e240c07788d5003e3cbc21080f30f4a1acc00881f500e629543ec871b008a01242b6849b0ab60672024c21b120e1e7c34a827d07660ec41ca8d1303b22d8a022c07303ea118c02280490966123c283819d06e61d22061c15f00ce002c0a682b901ce086c0fa80c3093604fc208832514360dc439d8c39010904fe0fa821b0d2604fc34b40c383ea30ac000821b0b26030c3208fb9082206e40bf404988c601220afc00b02be000448289010dfe23f44878aad01de03cc3d28c3d0a3e262c52a85ed039618fa0afc00b029a1aec616851f1abe0954305414d80ce002c1ee89ec828b147c2d680730e9d04d628e821b0a5a1202077c5f31201019e03380ef0dfe07c2079cfcb1e5d019e00580ef0002241435e89010dfe007c459829f00e6019c28f815f0826405416a40ef8016194a067c22b0bc10266079808508b61b8c59387b88017002c501408b80820202005c00100160f1a03ac08b013e06140e0400b8276002a031c0011209002e005801980020f1a005cd470e6a018c04c80190016243c3d281490ada10e43c288fd16421ee4785830f0dd21bc4189868b00ea41a47e0887b120621c424b80f911aa1acc15f82850575026603180190016243c1f0878500021e9478589050a222c843dc8d4b061e1ba418a88b311fa07d403a8903165a028c52088d50712023e04785f1035237c2047c889135e023c633839305160eca03ac1f5043612640fc8c8109c6010409585150242133416380748033002c4258d4700c6033c3cf856d0016006448783e102921e9405484390f0a000448288fd120623546a5809911d21acc05484390f0a000410d81f50b5a096c1278c39091e2b84218832d057d02663c2868b0131033e005884b00c615b40058019121e02a41f084390f0a000448288b311fa240c46a822916422fa45208bab0d6602640a685f101f902a6000829f06f6090c14d40199f8607ec14f837b05360cbc020875280171cd400580191a8e018c29f80cf09ba000410d890f1e16062c0fa817e8033351c00584dd0ada14fc06780a900c6006421c85a907c200042ee80998f0a243c47e890311aa2c843d286b30c86103442c885710be21c424b8ae10f1e319c70b8099110102a600086bd06f60f5c05440cf8436165435d8ba7093207e44f28357026a3e1c0f1809e80c7018c47f40a9853608e4243406391fa1e7c10d81f501dd00663c2890f0f3e018c0a2853f09ba000410d81f50b5a06b412d895b04d209c47a581910d2a16fc38d8b8880171cd405480e7003216dc2da84dd1cc2351c3cf88fd03ea077c24c80cf00ea002a0efc001043605fe1b881ac819f077c285800e8153351c00080cf003216d43cf80630151) (q (ReplayFast.packedGroup 6 0x92c0334025921e1e946a3824b071200941eb8239005e2c84529840b0dc60a7c140833702320184044402f8002163c1eb81490a72005448186a7003a1e3421c8c3b04421aac338856702e22efc2eb84e308b600fc19c8d4b0d9612cc6008d88804b00041c4824b003a22cc0128acb1e16141c039829f0e920cbc160817c804b00041c4824b002a00740108ced11fe0094082802f0a6a01f4076824900ee0b0412c81750b9601d416b80bd0e990096125801d0bae09e452984e30dc601e41608235004a13ea017c01500b20414446809700e208940ba852707de0d543a64025824a03b44f4870f111a061c1fa402180020e2400a807303620a7c19b8095065e01fc4c2806b05a900560138014803f00bc021853903020a9c3d185c70bb2021c271877b02c200dc68b4015921e00840008015059e009424f80150b3a007c616851f01b62cc427785b30bd1009600a859d185a147c01240418462113458c40259f7606e40124021802a0104010801f120a22cc4d680b48083005400f8f0b0159009643b829280430b3c00ac015121d00662cd802f003100560108dd3003e0054250802511fa000465f82b30872351c020840b00c50106000828902961aa466c8a290f7a01a44c183b70eb21d6c1a5815d0d0e29cc2b880fc804b23545eb8020802b0054487401981b60ada00ac021003e00942ca8149003e2f5c00a83d30f4604dc46f83c90eee345c02e816d01d600dc00c8904802b15b425088d5002a0102034c0010f0e1aa466c87bd14521d6447e80010512260c1db86871d56075c249843510ca21d2020c041081623f4031c1ef0151010606d83290f821b8c1a780ab00dd005600087870f4a2c843dc88fd120a102c0a5871d002a307c04c40258b2a14e40c6802507a63b32012c001054e14e411b802f004a0ca400e8de704ce02a2012c01d0f4a2c843dc8de708161b8c13481b68043243c012801f004210e403188b3007b362c48385ed0bea0502010c01f004a00841a94003920a22cc00188fc8043000412f802f0042007c012849f007a0f4403d8389052e055c007839f1e1613ac0de8e14807b22cc000802f03fa2b2c48388fd0a0e047c4c7826a804b243c2b6801f094201041d3803d004a0004459890511aa1e1c07a81fd0d5234840a88be91229009601e8041003e24141e887a3116607f407a8cd9004a23fa020c01f0ada00f44598905040223f201ec01f00530a9c075858d0a7200a415380eb0b1a14e445980db03fa01cc58d876f026100a64598f0b03fa0ca458d401f921e00a401e80411856167400f8c2d0a3e036c04e8b3880831e942ce8c2d0a3e036c27781b90e8a17b41a6403d921e00a401e80ad056630ac167890500d201041cd80708187000424f8587120d02b606d814480bf0074017859715120a8c2b186a30ac100f646a902d0052235401e8c2b02ce147c0dc80fb015a3b5427180e100be039a01ec8d500420512014c029007a243c1108daf000206ac15988fd01520a240a5871b013e01964a280ff00c9027e00086a916423084529403d805200f40628028807b07740548fc3088e0354068805d007902666278128811b036c00e802f0b3630ec0c7823504e901be43b81d1013d0196060802d889a01c2014c90f005a00a4020c8ff15322772016c041005200b448780010f0e019425084391166235447f86a90f561ee437180db0b5a01bc1278b230132074c618808d19621ff42a88c4f189a21b406540998e8e11542ab8174811b000435487871646074c6188cb1101e0fe415f406f800201942d680db024e0cbc19b816502d2116c68b8c9d00fe2d0448383cf027a3f7c173800e80cb00841bd829f07a20b4c14e8175089d01060148041121e014673a89c2808300a401680a9121e0dec0008787053e008447e88b311fe0e445f487ab0f721b8c197808102d2261422d8117168215442a584c50972241c07b85290b0a15fc08a85ed076e0ed407e828d0fe900a602880410dba036c037806509c602b428a8bb104821c3c014874880cb0e6c4c48e9f1d2e2ec403285de80df1b741cd812109c609ec4c48e97030e003c068808080830144016804100d3000447e88b304a22352020c04101be03b404640658e1e0e5a020c05f0042151c067890f00be0084032807d049205d4020898909c5019602f81210042138c032807906ea0e1c04c876d0bbd010602080810dc6140c1548df680cb000401084e300de1db474f82b100ca177a02fce6102b6062c73084e10042030c034800f13a2017c16a87ff07e5030e0c584e1004201f412483a10bbe0e1c03287ff07e90146016854700a21b74380884b0017138c01d800a80a3243c000802d00a20f7447e88d502961c6c045c453000200ec045884b01c60ab41238b4e811708540ba871701e1014614f808b00de3f0c028406f804202643bb84cb010d00b6016890480a3000414f837b0042256c028806e81170a7c01084c3011501461588064805b00b4487805100fa007406180dd099e1b744c4812b09c50376371822e818701f413480db02c502c6275826e80a300bc00e8535016215a42eb827909c601e402840b18eea14ec028c1e7045d012601785350092175c13c884b09c601e4117402d805a10e4028806303020a9c2eb82790366138c44d80a9800223f45bc88d480c7351c009405180c6) (ReplayFast.packedGroup 6 0x241c34f8c8311b1009600187b7000a22cc012800b07be009c10488f9019200a4021801d0f4614e41338038805301cc00e80db00ba0122012ca9f004d002e000824b003a01cc0ea81b1053e104c0d7809705821d1c293809b0b9500160018159000a243c0198005121e009c47e842100ae117c5a981990126066c8364005800222cc00282cf12061a9c0058025120e124401388fd0842254a012c0010f4a162c01388fd14aa235421085ed0851002e0008003000a0b3c48186a70f6e0f6c00589070dfe005600081b10232116c01f869e8017000c00287b70dfe000429c858b021e092c167849d003a01cc14c829f010a35f434e8086800b000c1ed800b000a009c01280151a8d009e0018900804b0004459890311ca1e9410488fd14aa2354728814b00961c745e94015801601cc00e802901b60a9c02e85348017000c3db86fe800b000412581af03aa06c420984f3112d000e001800b044e000c0058005000223f400a89030426235414486170026008600088d90ebe2b3c2d5400b8002001400180210586005400586a9120622cc0268027005a302448389ad0922054c34f8905193e141c273802506b62a4c64387fb10da02da012c015120600bc2f680250e361d2c1488030805f16ac2ab8106805b000445980151206000c00286a9185630244838491193e141c01689050b460792016cc09120e30ac00a8903151200c476a871b0bda0092013c001002a240c42585ad064a302448389ad0922241464f85070e961c6c2a08557004a138c11885ed17c1008600a8003000a002c00bc001120622cc47e8db30c2e004e17f89068017000400180050f0e005448188d511661a9c81688fd1812241c248811f09fe16e46b34005800608ec00580050006071c6e98001006e23f2005c00b000608ea005c001002a002c0028003120622cc2488c9f0a0e00ec000801500e616b4192874b135a1c6c0d0400b800a00544818907116600ec00188b3002a240c00282b30b5a04243d1832519b223fc228807319c20e6c0f68041049e0282002c003000a23546098389207d001600288d5000640b400080150f0e240c45988fd092236b44a984ff0faa0682002c003120e2354019890f0f4a0014329840b0f79001600088d5071200cc1258015093a01cc0d882991372116c38d821700da243c3d288b3094e17b4069890507d21542001c027000a000c0058001205a36bc09985ab03da37b2005c003000a0004005890f11fa336447f8013081636746df87c114521bc4444889f002e23540a58d0f1305005e000801507ae092c1c480a712ae155c7ce401391fa07bc0d3400b844223f400b80a711aa02a430b80648007001400584eb00a600140058003121e014427580c1073600b40dd400b800600140058001002a243c48188b311fa014c20583290f7a241c3ae84b515a1002e00180050872243c47e800b07ba004c19481ba801700043c388b3028623fc73a84cf072231fc6ce8dbf0dc61bc416485070c56081c4d78427051e0eca001c005005e002c2a380030041002e002800b005f13ac01780539166362c2f685c2805f001400bc0730b5a11540f681750aae1d2c2d585071af1002e00b88b311fa2b2c5c380730015008656983dd04960084017401791fa24144598b8711aa092c010400b8a0e0b2446a4005804e002c0028001121e2c8400b840b1ba623f407c88d5006f0a2404f4017921e00544818547029210e42d6802f002e0f4c0218f7511fe33642a44017800223543c687a50d4e352c52988fd002e052c14487210e3a00dc47480530a1a3182029c00102961c84144878d08621fe462e8052806f00043c687a51a961a2c0578e510251002e01b8015121e240c4598b2114a6002c2058c85165a23fc05c88d4801700040028015120622cc487878d0d4e01845208be90f4a352c52986e3006e151c21c802f04522354005804d11fe074c42940618a1a305a005c6dd0e02002a017c015071200ba01bc0010f1a00142a38015121e23f448188b30c861e94590800317562904371803704960e24017851115320c3c37483150146023a012c00113de1d7c1f14005804e24140128005000200541e9849d1bde010e00089031f6a241a002c043000a009201ec0eb16cd00160008015121e240c45988d511ca0134002803b94a62cb45904005916600ec03980048077000400a849d1b1607f401e85ed02aa14e43d18eec800b00043c680151206243c3d288b3000a23fc0e9803b120e124434f82eb0bea39dc7b6871d023900ee00e80150a720b3401cc0010f46127429a803b0bae09e42718087052a00e4007405d80fa09a4042403b8a6a00043d18539093a041402c800f012e345c01c813d1c86021c2dd80e8800b1c0436e8fc30076138c29a800480872414012800104960f441c480e5002a240c7da890704c2003c0e781250eee051a012c027004a010c02e890f120a351c0548b21003a14e42c7840b031a22347e18de7001e05bc2b38ac50336025c2db84e280bb010c0128001002a1274487890511aa23f46a380a9003a163c61d86ab0512052c29c86710346175c38d84e30ede027c07d81788087009401bc037002a000446a88fd120622cc0a58acb1b161c84819403787ba000400a88e5121e235447e8903116602a43d2814b05121c6c185808a804b0094482402f853e)))) (q (q (ReplayFast.packedGroup 5 0x30ec3db8011002b000c002803112010046001802d1201002e001800b002200547f08900802b001400180010f0e1aa43db808d120212742038b4b191600bc6cc8d9d1b7e07dc4818015135e12441439026802b000c00280d70dfd0046000878700161aa401380230022080c20487bd14263f6c24286271ca21d643d38eab03b621fc05f40118016005c00080050d52008c2488ae1004e3f7400a8d3d0022046c221852b0bae09e403f8ae709c5005600087bd002a1d6c2fb89ee802f002c15980010006001400c849d120e37bc29c858f002e088c1ec818d1f86006c007403780060014018c48b11a9002e00588d5000600143db80a4805f1bc4588400b804e002c016c4090406302c225862b01660cfc10f86268017002c00b801d120e008c46a800109221a9c039824b082606c414f845b010a12ac32485071ae210ca011c0050032240a00bc001000a006424e8073003a0ca429c858f031a2ba43388567001e060c2a082ee8017009c54f800b11a9005600087bd0eb21e9c21988d9050e180a002c00302b2001400b823a800b00040138015080e005c3c38005059e36fc24e89030596241c24887bd0f821d6c3d486f105f1005e00a8017121e008c4598027000a0dbc1ad836311aa015c1258029825e176413f4023802e007e11e890e802f22cc00a8027080e0014104897f1b3a112c1af8367086d005601180bb00060004013801f0812008c00282cf09fa240c0638907002a1ef446a83df0f56005c22e88fe8047008c012c257121d008e013801f11f222ca00fc8b300060004023890f003e017c4818005093a0b2c48384910d4e009c091801511aa0f7c011804d193e0b6422e8ba509ce34f447f8ca51892419200ac00100061a9c01683db0029007e4598003004e00140918209003e23541ef8029120601340aa81150a6e008e00088d511fa02a45cc84430a56093c03f8194803f01cc00e800504960a7c0d881af034a017404a81830a6a0622002c00302b20074011890f0066015c013800511aa043418040059166008c4878033004e082402b8005049640dc45980250246082400e83a70ada007c3d1853908be09bc3bd8ab506de0efc47f835f06ce10940cb81c9010e02042ec80df00b2003c07580cd1d1e0542012c04705a20f12011c00300020014459878d0f4a0094167849d12061a9c01783df004e064c71188d5009a00c448384911c121a7c64f85ff09ce41946318369040a414401182c5190e2d2c1394031803a1e8c116803d12a900be01287b7000a00b401383cb164100b6000824b059e240c353849d003a01cc0d88299053e104c02e845b012a02140078649049a) (ReplayFast.packedGroup 4 0x20c20d82450395006e00580730496104c0d880190036007670381d480370014000829f00b600d42af82d48033000c00583c6802f002c482401180020a2430b80208017001400b8c3b004e002c01982b50032040c08585990476003c00888fd00362abc0f68b2109d6122409c84d109c5006e00e807304d21ef406c87a50161004600280030002005c085802700321234081800f056630ec1d3802b015201cc13482ed02d607cc1578757002100660898005002e009c081810b003a235401b824b001e01cc02e4017801600cc005802700322a2415a80050002002c2e68a89002e007427b80270476138c0c986cb0a823f6c514838304ee23f200cc0010006001400e800b0b321594294856308b6265c0cf800f15b6255416780170d520acc01387870476240c48389ef092217b42bb84ab022a141c6fe863f07b207b42d88b4b0541005e08988d5000a002c00e84f704960054002800b0b32007415b829f0582060a005c019004e002c7f080168017002c01240198032015c00b801f004e101446a801b04962b041ad8b53084200a200fc01911aa06c40f0809709e2021a00dc05500090066005890e802f002c00f401182f60cc2005c0050006002c61d80111202080c2048ac11426121431586271b321ef46ce836103b6258a008c0050016)) (q (ReplayFast.packedGroup 3 0x147c2ce80db04661484061401180061bfc007c00b0006013c0138011001d006600280730d020a4a008c01904763f0c136400f804e004400d8019001e008c00f8025802e000424e802109d61e1c11d8903120e1f442488b250bda04540a782ab04da0e6c1e74021800a164c32f401f8006002c002827101e6011400f401b800a092c20983d504c60c1400740118016000c027801b0032008401288d511fa01cc30b80110a3e036c3a240258016009c7e180f280430084138800e8043006c00c8021001e008c009c8d511fa004630b89030022004a011c07301b60592010c0030016001400c802701e60114007801f987a) (q (ReplayFast.packedGroup 2 0x92009c0030dfe002c0078027000e001400c80090022002c00380128023002c00e81b0800b000c005800501e601140c38091187a04040e581be801f002c001804f001e004401380018016005c00083cb1e5e001c00a823b06c6112c64582df1b7e36740e685810036127448180210fa2241a00dc005002e) (ReplayFast.packedGroup 0 0x2c001804f004e004c000800b0026009c003800f001a002400280190022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475756 : (runProg 6 (evenMask 217) (s2475756,get4 s2475756 0) p2475756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h26 h28 h44 h46 h58 h60 h64 h90 h94 h95 h120 h125 h128 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475756 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R u1 Z5 1),(R u1 Z5 1)⟩,Z773,Z1509,(R Z2404 u39 39)⟩,⟨⟨Z288,Z3670,Z288,Z288⟩,Z919,Z1757,Z2613⟩,⟨⟨Z467,(R (R Z4019 u26 26) u90 90),Z467,Z467⟩,Z1077,(R u101 Z1940 101),Z2786⟩,⟨Z626,Z1222,Z2218,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3420,(R u1 Z43 1),(R u1 Z43 1)⟩,Z796,Z1560,Z2444⟩,⟨⟨Z334,Z3821,Z334,Z334⟩,Z952,Z1818,(R u60 Z2649 60)⟩,⟨⟨Z505,Z4053,Z505,Z505⟩,Z1103,Z2055,Z2824⟩,⟨(R Z673 u142 142),(R u121 Z1279 121),(R Z2272 u124 124),(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z155,Z3496,Z155,Z155⟩,(R u65 Z843 65),Z1620,(R Z2484 u128 128)⟩,⟨⟨(R u71 Z366 71),Z3961,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z994 u28 28) u148 148),Z1854,(R u120 Z2685 120)⟩,⟨⟨(R Z540 u67 67),Z4134,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u7 Z1139 7),(R u121 Z2106 121),(R u120 Z2901 120)⟩,⟨(R Z702 u94 94),Z1381,Z2356,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z184,Z3608,Z184,Z184⟩,Z887,Z1726,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z415 65),Z3991,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1032,(R u101 Z1901 101),(R Z2748 u125 125)⟩,⟨Z588,Z1187,Z2164,(R u57 Z2927 57)⟩,⟨(R u71 Z736 71),Z1447,Z2376,(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R u65 Z21 65),(R u65 Z21 65)⟩,Z777,Z1516,Z2411⟩,⟨⟨(R Z295 u69 69),Z3701,(R Z295 u69 69),(R Z295 u69 69)⟩,Z926,(R Z1761 u97 97),(R Z2619 u179 179)⟩,⟨⟨Z479,(R (R Z4027 u26 26) u90 90),Z479,Z479⟩,Z1088,Z2022,(R u120 Z2792 120)⟩,⟨Z632,(R u120 Z1226 120),Z2222,(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3430,(R u65 Z62 65),(R u65 Z62 65)⟩,Z800,Z1565,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z339 7),Z3854,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z964 u67 67),Z1831,(R u60 Z2656 60)⟩,⟨⟨(R Z515 u3 3),Z4060,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1109,Z2064,(R u120 Z2834 120)⟩,⟨(R (R Z677 u46 46) u142 142),Z1352,Z2276,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z159,Z3519,Z159,Z159⟩,(R u65 Z853 65),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2488⟩,⟨⟨(R u71 Z370 71),Z3968,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1001,Z1865,(R Z2697 u124 124)⟩,⟨⟨Z546,Z4141,Z546,Z546⟩,(R u7 Z1148 7),Z2126,(R u120 Z2908 120)⟩,⟨(R u7 Z707 7),(R Z1390 u95 95),Z2362,(R (R (R Z3207 u94 94) u125 125) u128 128)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3632,(R Z188 u67 67),(R Z188 u67 67)⟩,Z897,Z1732,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z436,(R (R Z3999 u26 26) u90 90),Z436,Z436⟩,Z1051,(R u37 Z1908 37),Z2762⟩,⟨Z594,Z1199,Z2168,(R u121 Z2932 121)⟩,⟨(R u71 Z749 71),(R Z1471 u157 157),Z2380,(R (R Z3263 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3385,Z35,Z35⟩,Z782,(R Z1523 u26 26),Z2418⟩,⟨⟨(R u7 Z304 7),Z3753,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z938 u3 3),Z1773,Z2640⟩,⟨⟨(R Z490 u90 90),(R (R Z4033 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,Z1093,(R (R Z2035 u39 39) u56 56),Z2796⟩,⟨Z644,(R u57 Z1248 57),Z2254,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3449,(R u65 Z66 65),(R u65 Z66 65)⟩,Z804,Z1571,Z2465⟩,⟨⟨(R u7 Z343 7),Z3940,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z969 u67 67),(R (R Z1843 u44 44) u164 164),Z2663⟩,⟨⟨Z523,Z4073,Z523,Z523⟩,Z1125,(R u57 Z2076 57),(R u120 Z2841 120)⟩,⟨Z682,(R (R Z1362 u28 28) u155 155),(R (R Z2299 u46 46) u173 173),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3548,(R Z163 u3 3),(R Z163 u3 3)⟩,Z865,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u57 Z2499 57)⟩,⟨⟨(R u1 Z392 1),Z3978,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1017,Z1869,(R u37 Z2712 37)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4156,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u71 Z1165 71),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u57 Z2919 57)⟩,⟨(R u7 Z716 7),Z1425,Z2368,Z3225⟩⟩,⟨⟨⟨Z261,Z3645,Z261,Z261⟩,Z909,Z1749,Z2588⟩,⟨⟨Z447,Z4005,Z447,Z447⟩,Z1058,(R (R Z1931 u46 46) u166 166),Z2773⟩,⟨Z598,Z1210,Z2188,(R u121 Z2937 121)⟩,⟨Z761,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2385,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3412,(R u1 Z39 1),(R u1 Z39 1)⟩,Z790,Z1556,(R Z2430 u103 103)⟩,⟨⟨(R u71 Z320 71),Z3767,(R u71 Z320 71),(R u71 Z320 71)⟩,Z945,Z1799,Z2644⟩,⟨⟨Z497,Z4041,Z497,Z497⟩,(R Z1098 u150 150),(R u120 Z2051 120),Z2804⟩,⟨(R Z651 u69 69),(R u57 Z1254 57),Z2262,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z823 1),Z1606,Z2476⟩,⟨⟨(R u71 Z362 71),Z3951,(R u71 Z362 71),(R u71 Z362 71)⟩,Z980,Z1848,Z2677⟩,⟨⟨Z531,Z4108,Z531,Z531⟩,Z1129,(R u121 Z2093 121),(R u120 Z2888 120)⟩,⟨Z696,(R (R Z1366 u28 28) u155 155),(R u101 Z2313 101),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z180,Z3601,Z180,Z180⟩,Z877,(R (R Z1658 u94 94) u128 128),(R u121 Z2519 121)⟩,⟨⟨(R u1 Z401 1),Z3983,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1021,(R u37 Z1885 37),(R u101 Z2729 101)⟩,⟨Z573,(R Z1177 u95 95),Z2154,(R u57 Z2923 57)⟩,⟨(R u7 Z723 7),(R (R Z1442 u90 90) u124 124),Z2372,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3663,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z915 u90 90),Z1753,Z2592⟩,⟨⟨Z458,Z4011,Z458,Z458⟩,(R Z1070 u69 69),(R u101 Z1936 101),(R u120 Z2780 120)⟩,⟨Z609,(R u120 Z1217 120),(R (R Z2195 u44 44) u171 171),(R u121 Z2944 121)⟩,⟨Z769,Z1502,Z2392,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3353,(R u1 Z6 1),(R u1 Z6 1)⟩,Z774,Z1510,(R Z2406 u39 39)⟩,⟨⟨Z290,Z3689,Z290,Z290⟩,Z921,Z1758,(R Z2615 u179 179)⟩,⟨⟨Z470,(R (R Z4022 u26 26) u90 90),Z470,Z470⟩,Z1080,(R u101 Z1941 101),Z2788⟩,⟨Z628,(R u120 Z1223 120),Z2219,(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3424,(R u1 Z44 1),(R u1 Z44 1)⟩,Z797,Z1562,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 Z336 7),Z3823,(R u7 Z336 7),(R u7 Z336 7)⟩,Z954,Z1819,Z2650⟩,⟨⟨Z509,Z4056,Z509,Z509⟩,Z1105,(R u120 Z2056 120),(R (R Z2829 u39 39) u56 56)⟩,⟨(R (R Z674 u46 46) u142 142),(R u121 Z1280 121),(R Z2273 u124 124),(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z156,Z3500,Z156,Z156⟩,(R u65 Z845 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2485 u128 128)⟩,⟨⟨(R u71 Z367 71),(R (R Z3962 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z995 u28 28) u148 148),Z1857,(R u120 Z2686 120)⟩,⟨⟨(R Z541 u67 67),Z4135,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u7 Z1143 7),(R u121 Z2109 121),(R u120 Z2904 120)⟩,⟨(R Z703 u94 94),Z1387,Z2358,Z3201⟩⟩,⟨⟨⟨Z185,Z3610,Z185,Z185⟩,(R Z889 u26 26),Z1727,Z2541⟩,⟨⟨(R u65 Z421 65),Z3993,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1046 u5 5),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2753⟩,⟨Z591,Z1193,Z2165,(R u57 Z2928 57)⟩,⟨(R u71 Z740 71),Z1458,Z2377,(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R u65 Z22 65),(R u65 Z22 65)⟩,Z778,Z1520,Z2412⟩,⟨⟨(R Z296 u69 69),Z3703,(R Z296 u69 69),(R Z296 u69 69)⟩,Z928,(R Z1762 u97 97),Z2630⟩,⟨⟨Z481,(R (R Z4028 u26 26) u90 90),Z481,Z481⟩,Z1089,Z2026,(R u120 Z2793 120)⟩,⟨Z635,(R u120 Z1227 120),Z2250,(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3443,(R u65 Z63 65),(R u65 Z63 65)⟩,Z801,Z1566,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 Z340 7),Z3866,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z966 u67 67),(R (R Z1839 u44 44) u164 164),Z2657⟩,⟨⟨(R Z519 u3 3),Z4063,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1112,(R u57 Z2067 57),(R u120 Z2836 120)⟩,⟨(R (R Z678 u46 46) u142 142),Z1353,(R u37 Z2287 37),(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z160,Z3524,Z160,Z160⟩,(R u65 Z856 65),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2490 57)⟩,⟨⟨Z386,Z3971,Z386,Z386⟩,Z1004,Z1866,Z2700⟩,⟨⟨Z547,Z4142,Z547,Z547⟩,(R u7 Z1149 7),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R (R u120 Z2909 120) u128 128)⟩,⟨(R u7 Z710 7),Z1391,Z2365,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3635,(R Z189 u67 67),(R Z189 u67 67)⟩,Z902,(R Z1734 u33 33),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z440,Z4000,Z440,Z440⟩,Z1053,(R u37 Z1911 37),Z2770⟩,⟨Z595,(R Z1205 u56 56),Z2169,(R u121 Z2933 121)⟩,⟨(R Z754 u95 95),(R Z1473 u157 157),Z2381,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3386,(R u1 Z36 1),(R u1 Z36 1)⟩,Z785,(R Z1525 u26 26),Z2420⟩,⟨⟨(R u7 Z305 7),Z3754,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z940 u3 3),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2641⟩,⟨⟨(R Z492 u90 90),Z4034,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1094,Z2048,Z2797⟩,⟨(R Z646 u69 69),(R u57 Z1250 57),Z2256,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3469,(R u65 Z67 65),(R u65 Z67 65)⟩,Z805,Z1572,Z2466⟩,⟨⟨(R u7 Z344 7),(R (R Z3942 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,Z970,(R (R Z1844 u44 44) u164 164),(R u60 Z2667 60)⟩,⟨⟨Z525,Z4077,Z525,Z525⟩,(R Z1126 u94 94),(R u57 Z2080 57),Z2843⟩,⟨Z685,(R (R Z1363 u28 28) u155 155),(R u101 Z2304 101),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3550,(R Z164 u3 3),(R Z164 u3 3)⟩,Z868,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u57 Z2503 57)⟩,⟨⟨(R u1 Z395 1),Z3979,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1018,Z1870,(R u37 Z2714 37)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4160,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u71 Z1167 71),Z2144,(R u57 Z2920 57)⟩,⟨(R u7 Z719 7),Z1426,Z2369,Z3226⟩⟩,⟨⟨⟨Z264,Z3647,Z264,Z264⟩,(R Z911 u90 90),Z1750,Z2589⟩,⟨⟨Z451,Z4008,Z451,Z451⟩,Z1060,(R u101 Z1932 101),(R Z2774 u56 56)⟩,⟨Z599,(R u120 Z1212 120),(R (R Z2191 u44 44) u171 171),(R u121 Z2938 121)⟩,⟨Z764,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2386,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3413,(R u1 Z40 1),(R u1 Z40 1)⟩,Z791,Z1557,(R Z2432 u103 103)⟩,⟨⟨(R u71 Z321 71),Z3811,(R u71 Z321 71),(R u71 Z321 71)⟩,Z947,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2645⟩,⟨⟨Z499,Z4042,Z499,Z499⟩,(R Z1100 u150 150),Z2052,Z2806⟩,⟨Z652,(R u121 Z1274 121),Z2264,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z825 1),Z1608,Z2479⟩,⟨⟨(R u71 Z363 71),Z3954,(R u71 Z363 71),(R u71 Z363 71)⟩,Z982,Z1850,(R u120 Z2679 120)⟩,⟨⟨Z532,Z4109,Z532,Z532⟩,(R u7 Z1132 7),(R u121 Z2096 121),(R u120 Z2889 120)⟩,⟨(R Z699 u94 94),(R Z1367 u155 155),(R u101 Z2317 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z181,Z3602,Z181,Z181⟩,Z880,Z1712,(R u121 Z2523 121)⟩,⟨⟨(R u1 Z402 1),Z3984,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1022,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2736 101)⟩,⟨Z574,Z1182,Z2158,(R u57 Z2924 57)⟩,⟨(R u7 Z725 7),(R (R Z1443 u90 90) u124 124),Z2373,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨Z284,Z3665,Z284,Z284⟩,(R Z916 u90 90),Z1754,Z2593⟩,⟨⟨(R Z461 u26 26),Z4012,(R Z461 u26 26),(R Z461 u26 26)⟩,(R Z1072 u69 69),(R u101 Z1937 101),(R u120 Z2781 120)⟩,⟨(R Z621 u5 5),Z1219,Z2203,(R (R u121 Z2945 121) u125 125)⟩,⟨Z770,Z1503,Z2394,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3359,(R u1 Z15 1),(R u1 Z15 1)⟩,Z775,Z1514,(R Z2408 u39 39)⟩,⟨⟨Z291,Z3690,Z291,Z291⟩,Z922,(R Z1759 u97 97),(R Z2616 u179 179)⟩,⟨⟨Z473,(R (R Z4025 u26 26) u90 90),Z473,Z473⟩,Z1081,Z1957,(R u120 Z2790 120)⟩,⟨Z629,(R u120 Z1224 120),Z2220,(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3425,(R u1 Z45 1),(R u1 Z45 1)⟩,Z798,Z1563,(R (R (R Z2457 u44 44) u46 46) u176 176)⟩,⟨⟨(R u7 Z337 7),Z3824,(R u7 Z337 7),(R u7 Z337 7)⟩,Z958,Z1822,Z2651⟩,⟨⟨Z512,Z4057,Z512,Z512⟩,Z1106,(R u120 Z2057 120),(R (R Z2830 u39 39) u56 56)⟩,⟨(R (R Z675 u46 46) u142 142),(R Z1282 u90 90),(R Z2274 u124 124),(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z157,Z3501,Z157,Z157⟩,(R u65 Z849 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2486 u128 128)⟩,⟨⟨(R u71 Z368 71),Z3963,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z996 u28 28) u148 148),Z1859,Z2689⟩,⟨⟨(R Z544 u67 67),Z4138,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u7 Z1145 7),(R Z2112 u97 97),(R (R u120 Z2906 120) u128 128)⟩,⟨(R Z704 u94 94),(R Z1388 u95 95),Z2359,(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨⟨Z186,Z3612,Z186,Z186⟩,Z891,Z1728,Z2548⟩,⟨⟨(R u65 Z424 65),Z3994,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1049 u5 5),Z1905,Z2758⟩,⟨Z592,Z1194,Z2166,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z742 71),(R Z1469 u157 157),Z2378,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,Z779,(R Z1521 u26 26),Z2414⟩,⟨⟨(R Z297 u69 69),Z3750,(R Z297 u69 69),(R Z297 u69 69)⟩,Z932,(R Z1763 u97 97),Z2636⟩,⟨⟨Z484,(R (R Z4029 u26 26) u90 90),Z484,Z484⟩,Z1090,Z2029,(R u120 Z2794 120)⟩,⟨Z637,(R u120 Z1228 120),Z2251,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3445,(R u65 Z64 65),(R u65 Z64 65)⟩,Z802,Z1568,Z2462⟩,⟨⟨(R u7 Z341 7),Z3868,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z967 u67 67),(R (R Z1840 u44 44) u164 164),(R u60 Z2661 60)⟩,⟨⟨Z520,Z4070,Z520,Z520⟩,(R Z1123 u94 94),(R u57 Z2070 57),(R u120 Z2837 120)⟩,⟨Z679,Z1355,(R u37 Z2290 37),(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z161,Z3525,Z161,Z161⟩,Z859,Z1649,(R u57 Z2493 57)⟩,⟨⟨Z387,Z3972,Z387,Z387⟩,Z1005,Z1867,(R u37 Z2703 37)⟩,⟨⟨Z548,Z4145,Z548,Z548⟩,(R u71 Z1158 71),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R (R u120 Z2910 120) u128 128)⟩,⟨(R u7 Z713 7),(R Z1392 u95 95),Z2366,(R (R Z3209 u94 94) u125 125)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3641,(R Z190 u67 67),(R Z190 u67 67)⟩,Z903,(R Z1735 u33 33),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z441,Z4001,Z441,Z441⟩,Z1054,(R u37 Z1912 37),Z2771⟩,⟨Z596,(R Z1206 u56 56),Z2170,(R u121 Z2934 121)⟩,⟨Z758,Z1490,Z2382,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3388,(R u1 Z37 1),(R u1 Z37 1)⟩,Z787,Z1554,Z2421⟩,⟨⟨(R u7 Z314 7),Z3756,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z943 u3 3),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2642⟩,⟨⟨Z493,Z4035,Z493,Z493⟩,Z1096,(R u120 Z2049 120),Z2798⟩,⟨(R Z647 u69 69),(R u57 Z1251 57),Z2258,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3472,(R u65 Z68 65),(R u65 Z68 65)⟩,Z811,Z1577,Z2468⟩,⟨⟨(R Z360 u136 136),Z3943,(R Z360 u136 136),(R Z360 u136 136)⟩,Z971,Z1845,(R u120 Z2674 120)⟩,⟨⟨Z526,Z4078,Z526,Z526⟩,(R Z1127 u94 94),(R u57 Z2083 57),Z2847⟩,⟨Z687,(R (R Z1364 u28 28) u155 155),(R u101 Z2307 101),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z178,Z3598,Z178,Z178⟩,Z871,(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2511 u33 33)⟩,⟨⟨(R u1 Z396 1),(R (R Z3981 u26 26) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1019,(R u37 Z1875 37),(R u37 Z2716 37)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u71 Z1171 71),Z2145,(R u57 Z2921 57)⟩,⟨(R u7 Z720 7),Z1428,Z2370,Z3231⟩⟩,⟨⟨⟨Z267,Z3651,Z267,Z267⟩,(R Z912 u90 90),Z1751,Z2590⟩,⟨⟨Z453,Z4009,Z453,Z453⟩,Z1064,(R u101 Z1933 101),(R Z2776 u56 56)⟩,⟨Z602,Z1213,(R (R Z2193 u44 44) u171 171),(R u121 Z2942 121)⟩,⟨Z765,(R (R Z1498 u94 94) u125 125),Z2388,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3415,(R u1 Z41 1),(R u1 Z41 1)⟩,Z794,Z1558,(R Z2433 u103 103)⟩,⟨⟨(R u71 Z330 71),Z3816,(R u71 Z330 71),(R u71 Z330 71)⟩,Z948,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2646⟩,⟨⟨Z500,Z4044,Z500,Z500⟩,(R Z1101 u150 150),(R u120 Z2053 120),Z2817⟩,⟨Z655,(R u121 Z1276 121),Z2267,(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z87,Z3493,Z87,Z87⟩,(R Z833 u145 145),Z1609,(R Z2482 u128 128)⟩,⟨⟨(R u71 Z364 71),Z3958,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z991 u28 28) u148 148),Z1851,(R u120 Z2680 120)⟩,⟨⟨Z535,Z4112,Z535,Z535⟩,(R u7 Z1135 7),(R u121 Z2100 121),(R u120 Z2895 120)⟩,⟨Z700,Z1369,(R u101 Z2320 101),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z182,Z3603,Z182,Z182⟩,Z883,Z1723,(R u121 Z2525 121)⟩,⟨⟨(R u1 Z405 1),Z3987,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1023,(R u101 Z1891 101),(R u101 Z2742 101)⟩,⟨Z575,Z1183,Z2160,(R u57 Z2925 57)⟩,⟨(R Z728 u143 143),(R (R Z1444 u90 90) u124 124),Z2374,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨Z285,Z3666,Z285,Z285⟩,Z917,Z1755,Z2594⟩,⟨⟨(R Z464 u26 26),(R (R Z4017 u26 26) u90 90),(R Z464 u26 26),(R Z464 u26 26)⟩,(R Z1075 u69 69),(R u101 Z1938 101),(R u120 Z2783 120)⟩,⟨(R Z623 u5 5),Z1220,Z2214,(R u121 Z2977 121)⟩,⟨Z771,Z1504,Z2398,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3372,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z776,Z1515,Z2409⟩,⟨⟨Z293,Z3696,Z293,Z293⟩,Z924,(R Z1760 u97 97),(R Z2618 u179 179)⟩,⟨⟨Z477,(R (R Z4026 u26 26) u90 90),Z477,Z477⟩,Z1087,Z2011,(R u120 Z2791 120)⟩,⟨Z631,Z1225,Z2221,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3427,(R Z61 u130 130),(R Z61 u130 130)⟩,Z799,Z1564,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 Z338 7),Z3825,(R u7 Z338 7),(R u7 Z338 7)⟩,Z961,Z1825,(R u60 Z2655 60)⟩,⟨⟨(R Z514 u3 3),Z4059,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1108,(R Z2059 u103 103),(R u120 Z2833 120)⟩,⟨(R (R Z676 u46 46) u142 142),Z1341,(R Z2275 u124 124),(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z158,Z3505,Z158,Z158⟩,(R u65 Z851 65),(R (R Z1630 u64 64) u160 160),(R Z2487 u128 128)⟩,⟨⟨(R u71 Z369 71),Z3964,(R u71 Z369 71),(R u71 Z369 71)⟩,Z999,Z1861,(R u120 Z2692 120)⟩,⟨⟨(R Z545 u67 67),Z4140,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u7 Z1146 7),Z2117,(R (R u120 Z2907 120) u128 128)⟩,⟨Z705,(R Z1389 u95 95),Z2361,(R (R (R Z3206 u94 94) u125 125) u128 128)⟩⟩,⟨⟨⟨Z187,Z3613,Z187,Z187⟩,Z894,Z1729,Z2560⟩,⟨⟨(R u65 Z430 65),Z3997,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1050,(R u37 Z1906 37),Z2760⟩,⟨Z593,Z1196,Z2167,(R u121 Z2930 121)⟩,⟨(R u71 Z746 71),(R Z1470 u157 157),Z2379,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3384,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z780,(R Z1522 u26 26),Z2415⟩,⟨⟨(R Z298 u69 69),Z3752,(R Z298 u69 69),(R Z298 u69 69)⟩,Z935,Z1765,Z2639⟩,⟨⟨(R Z489 u90 90),(R (R Z4032 u26 26) u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,Z1091,(R (R Z2034 u39 39) u56 56),(R u120 Z2795 120)⟩,⟨Z641,Z1235,Z2253,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3446,(R u65 Z65 65),(R u65 Z65 65)⟩,Z803,Z1569,Z2463⟩,⟨⟨(R u7 Z342 7),Z3939,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z968 u67 67),(R (R Z1842 u44 44) u164 164),(R u60 Z2662 60)⟩,⟨⟨Z522,Z4071,Z522,Z522⟩,(R Z1124 u94 94),(R u57 Z2074 57),(R u120 Z2839 120)⟩,⟨Z680,Z1358,(R u37 Z2291 37),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3545,(R Z162 u3 3),(R Z162 u3 3)⟩,Z864,(R (R Z1653 u94 94) u95 95),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z389 1),Z3973,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1011,Z1868,(R u37 Z2710 37)⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4153,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,(R u71 Z1161 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R u120 Z2911 120) u128 128)⟩,⟨(R u7 Z714 7),(R Z1393 u95 95),Z2367,Z3211⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3644,(R Z192 u67 67),(R Z192 u67 67)⟩,Z906,(R Z1737 u33 33),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z444,Z4002,Z444,Z444⟩,Z1056,(R u37 Z1915 37),Z2772⟩,⟨Z597,Z1209,Z2185,(R u121 Z2936 121)⟩,⟨Z759,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2383,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3390,(R u1 Z38 1),(R u1 Z38 1)⟩,Z788,Z1555,Z2427⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3757,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z944,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2643⟩,⟨⟨Z496,Z4038,Z496,Z496⟩,(R Z1097 u150 150),Z2050,Z2799⟩,⟨(R Z649 u69 69),(R u57 Z1253 57),Z2260,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3473,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z814 1),Z1579,Z2470⟩,⟨⟨(R u71 Z361 71),Z3945,(R u71 Z361 71),(R u71 Z361 71)⟩,Z973,Z1846,Z2676⟩,⟨⟨Z529,Z4105,Z529,Z529⟩,(R Z1128 u94 94),(R Z2086 u33 33),(R Z2858 u103 103)⟩,⟨Z693,(R (R Z1365 u28 28) u155 155),(R u101 Z2311 101),Z3158⟩⟩,⟨⟨⟨Z179,Z3599,Z179,Z179⟩,Z876,(R (R Z1657 u95 95) u128 128),(R u121 Z2516 121)⟩,⟨⟨(R u1 Z398 1),Z3982,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1020,(R u37 Z1876 37),(R Z2722 u181 181)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u71 Z1174 71),Z2152,(R u57 Z2922 57)⟩,⟨(R u7 Z722 7),Z1437,Z2371,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3661,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z914 u90 90),Z1752,Z2591⟩,⟨⟨Z455,Z4010,Z455,Z455⟩,Z1067,(R u101 Z1934 101),(R Z2777 u56 56)⟩,⟨Z605,(R u120 Z1215 120),(R (R Z2194 u44 44) u171 171),(R u121 Z2943 121)⟩,⟨Z768,(R (R Z1499 u95 95) u125 125),Z2389,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3417,(R u1 Z42 1),(R u1 Z42 1)⟩,Z795,Z1559,Z2435⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3820,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z950,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2647⟩,⟨⟨Z503,Z4048,Z503,Z503⟩,(R Z1102 u150 150),(R u120 Z2054 120),Z2821⟩,⟨Z664,(R u121 Z1277 121),(R Z2270 u124 124),(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z141,Z3495,Z141,Z141⟩,(R u65 Z840 65),Z1614,Z2483⟩,⟨⟨(R u71 Z365 71),Z3960,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z992 u28 28) u148 148),Z1852,Z2683⟩,⟨⟨Z538,Z4132,Z538,Z538⟩,(R u7 Z1137 7),(R u121 Z2102 121),(R u120 Z2897 120)⟩,⟨(R Z701 u94 94),Z1375,(R Z2325 u125 125),(R (R (R Z3183 u46 46) u58 58) u190 190)⟩⟩,⟨⟨⟨Z183,Z3604,Z183,Z183⟩,(R Z885 u26 26),Z1724,(R u121 Z2529 121)⟩,⟨⟨(R Z410 u137 137),Z3990,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1028,(R u101 Z1892 101),(R u101 Z2745 101)⟩,⟨Z576,Z1184,Z2161,(R u57 Z2926 57)⟩,⟨(R u71 Z733 71),(R (R Z1446 u90 90) u124 124),Z2375,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z287,Z3668,Z287,Z287⟩,Z918,Z1756,Z2606⟩,⟨⟨(R Z465 u26 26),(R (R Z4018 u26 26) u90 90),(R Z465 u26 26),(R Z465 u26 26)⟩,Z1076,(R u101 Z1939 101),Z2784⟩,⟨(R Z625 u5 5),(R u120 Z1221 120),Z2217,(R u121 Z2978 121)⟩,⟨Z772,Z1508,Z2401,Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475756 ok2475756)
