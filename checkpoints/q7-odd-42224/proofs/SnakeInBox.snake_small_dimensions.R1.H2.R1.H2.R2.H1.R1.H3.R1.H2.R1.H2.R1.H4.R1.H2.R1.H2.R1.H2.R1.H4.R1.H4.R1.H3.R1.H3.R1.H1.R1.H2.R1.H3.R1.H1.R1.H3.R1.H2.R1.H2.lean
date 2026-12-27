import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2478773 : Store4 := (node (node (node (node (node (lf 286739) (lf 7449485359) (lf 6510288969) (lf 140204578824383)) (node (lf 1187857) (lf 531458844581576726) (lf 15504007331) (lf 3227973)) (node (lf 6789122479188201341064) (lf 17248559295) (lf 7449960547) (lf 125354526933016)) (node (lf 1351717) (lf 14027432133) (lf 811091) (lf 125356808634426))) (node (node (lf 4630814725) (lf 8781505959783715651750) (lf 6510321755) (lf 3195139)) (node (lf 1812111379) (lf 105565532897448) (lf 1892455) (lf 3277149)) (node (lf 2214846491) (lf 125907571875973) (lf 132507057873069) (lf 15436316774)) (node (lf 56628540153895) (lf 1712209) (lf 1859795) (lf 1695939))) (node (node (lf 9740061028098951421956) (lf 106114751766697) (lf 17114603743) (lf 3326223)) (node (lf 86321931657349) (lf 35738356211759) (lf 62129454243941) (lf 3252619)) (node (lf 1318945) (lf 3837319128084159954952) (lf 140203907735783) (lf 12215222326)) (node (lf 26940786663461) (lf 132506252353681) (lf 16577781943) (lf 1695828))) (node (node (lf 112711552966797) (lf 3959873587) (lf 9445746397716005191888) (lf 3309861)) (node (lf 6715326495144419672198) (lf 140200686117023) (lf 128108608659657) (lf 15301927012)) (node (lf 123705863938193) (lf 1486246157188972620) (lf 4169459615997977296944) (lf 109963377180726)) (node (lf 8560081976655523119240) (lf 396363501956268052) (lf 8255283293) (lf 125359358771296)))) (node (node (node (lf 1597573) (lf 4228243495) (lf 15101272217) (lf 9445881521099733975230)) (node (lf 3288604689) (lf 105015642742935) (lf 59930430971941) (lf 3342663)) (node (lf 7969822190145161576584) (lf 1728707) (lf 16040960235) (lf 11275567144)) (node (lf 6778331173) (lf 13758931085) (lf 2023669) (lf 13087801408))) (node (node (lf 13221601413) (lf 35737416572945) (lf 6510321741) (lf 3285391)) (node (lf 5570224147) (lf 549473243359494170) (lf 4353900032388126785574) (lf 3277151)) (node (lf 2080595991) (lf 1026932878448541828) (lf 132507057627309) (lf 100066832859176)) (node (lf 100616656707747) (lf 62127843385361) (lf 2007268) (lf 15436636262))) (node (node (lf 92918464454789) (lf 132504104607917) (lf 17114587295) (lf 3227927)) (node (lf 30238650343447) (lf 69823350956063) (lf 7047274569) (lf 1278087)) (node (lf 53328528744465) (lf 128107668906183) (lf 140203773485231) (lf 13423181896)) (node (lf 468400752277372964) (lf 1522266157712302098) (lf 1007723) (lf 15302516836))) (node (node (lf 647199) (lf 12282388627) (lf 9445746397715736690848) (lf 3162411)) (node (lf 48929945346069) (lf 140200551866543) (lf 128108608430249) (lf 10470227992)) (node (lf 123708011454617) (lf 1794255) (lf 9445818464107210014896) (lf 123157516910646)) (node (lf 1342130966160039970) (lf 999917878626533526) (lf 8188166236) (lf 126459138850916)))) (node (node (node (lf 1597587) (lf 11879702695) (lf 1794139) (lf 141304358904033)) (node (lf 10805715081) (lf 9076653869361651925142) (lf 468429893160960036) (lf 3260747)) (node (lf 87421711769747) (lf 55531042054213) (lf 1941613) (lf 12886179904)) (node (lf 125905424130211) (lf 663631) (lf 2007219) (lf 12885590080))) (node (node (lf 1237127) (lf 11216124826914795094032) (lf 123709890863261) (lf 3178761)) (node (lf 1677893651) (lf 12550774941) (lf 131407143297191) (lf 3342691)) (node (lf 12819112095) (lf 15503794375) (lf 62129856929895) (lf 109962437656616)) (node (lf 127005875314855) (lf 101553901350691461298487312) (lf 974903) (lf 13893173320))) (node (node (lf 110512261111941) (lf 132503030800529) (lf 53332690051105) (lf 3277083)) (node (lf 100615582834835) (lf 69823216705583) (lf 7047258185) (lf 12483354682)) (node (lf 88521357631641) (lf 8560262138234951729288) (lf 1974385) (lf 15033794656)) (node (lf 97318121824421) (lf 51132995624981) (lf 8255266875) (lf 16107823216))) (node (node (lf 1302673) (lf 409636) (lf 6778806307) (lf 3326251)) (node (lf 48930482233365) (lf 7084410014100092207262) (lf 132506789159081) (lf 102264782405656)) (node (lf 2885984291) (lf 1925339) (lf 9445818463007429755056) (lf 139650191573046)) (node (lf 129205167022243) (lf 1108007568218308758) (lf 572024230805094494) (lf 139653412798566)))) (node (node (node (lf 1409359877) (lf 16040452267) (lf 14967070875) (lf 141304291786944)) (node (lf 14027202705) (lf 106115288719529) (lf 8707908163813707907236) (lf 3211601)) (node (lf 120407194820755) (lf 11953940561512800755716) (lf 7584194637) (lf 1695900)) (node (lf 125905424130181) (lf 1712335) (lf 2023603) (lf 131954281152576))) (node (node (lf 22541666164741) (lf 132503030849709) (lf 12913153249393756454942) (lf 3211535)) (node (lf 5704458261) (lf 35738356244535) (lf 9076843046387410583718) (lf 3211631)) (node (lf 14966579355) (lf 57729259986953) (lf 110621361578709332567638062) (lf 123156577386536)) (node (lf 6715398561535624495238) (lf 132506252353741) (lf 17114783975) (lf 126457259802696))) (node (node (lf 110512261243017) (lf 450611) (lf 436899747296051232) (lf 3244321)) (node (lf 12282175639) (lf 106115691372719) (lf 7584161833) (lf 1105999)) (node (lf 123708011454623) (lf 745549) (lf 62129722695729) (lf 17047060606)) (node (lf 128104984289447) (lf 48933972254741) (lf 17114816699) (lf 15301640276))) (node (node (lf 1433735) (lf 294932) (lf 15504023779) (lf 3211583)) (node (lf 396334361072549896) (lf 4362584112) (lf 1925227) (lf 10201194520)) (node (lf 3615787041520735256611) (lf 7315529805) (lf 974899) (lf 12482895930)) (node (lf 1433647) (lf 53332287332377) (lf 572022031244836926) (lf 1433647))))) (node (node (node (node (lf 141839281831940) (lf 3154468903) (lf 6510288921) (lf 140204578693311)) (node (lf 2214731785) (lf 531454995955236886) (lf 15772442787) (lf 3342661)) (node (lf 7969714099905612644488) (lf 9445602264933327044768) (lf 8255299691) (lf 126454038577176)) (node (lf 2751766563) (lf 15906513101) (lf 811059) (lf 126456320278586))) (node (node (lf 10000343173) (lf 1450033) (lf 6241869909) (lf 3227907)) (node (lf 3422724115) (lf 105565532782744) (lf 61029808365607) (lf 3293533)) (node (lf 2214846487) (lf 125907840311429) (lf 130307900350637) (lf 16107405424)) (node (lf 10846928735012546469922) (lf 62128917192781) (lf 1859763) (lf 1597524))) (node (node (lf 9740205143287027277828) (lf 97318390276241) (lf 15101321375) (lf 3178773)) (node (lf 85771907383428) (lf 35738356211743) (lf 7047274597) (lf 3187075)) (node (lf 35736342749209) (lf 119310502125765) (lf 132507192058031) (lf 12483657786)) (node (lf 22542605918217) (lf 1728595) (lf 2023607) (lf 15033172047))) (node (node (lf 253969) (lf 3691405331) (lf 8302034753247350751392) (lf 3211559)) (node (lf 1253401) (lf 105015911309487) (lf 128108608659625) (lf 15436144742)) (node (lf 123708011454621) (lf 1695949) (lf 508967238012370992) (lf 12214460470)) (node (lf 8560118005452542083208) (lf 414379549934518292) (lf 8188166236) (lf 126458870415456)))) (node (node (node (lf 1204359) (lf 7449468967) (lf 14564270233) (lf 9445881521099197104318)) (node (lf 5436088337) (lf 135802505322663) (lf 59930162274341) (lf 3162443)) (node (lf 7969822190145161560200) (lf 1859779) (lf 16846282987) (lf 1409180)) (node (lf 6778298373) (lf 15906611405) (lf 2056437) (lf 109964048269376))) (node (node (lf 11074183301) (lf 62126769446953) (lf 6241820749) (lf 3293443)) (node (lf 10403111059) (lf 549471593488007194) (lf 4353927054535982366758) (lf 3318163)) (node (lf 4228112411) (lf 1630279) (lf 130307497500845) (lf 102265856147496)) (node (lf 127004935774371) (lf 62128917192721) (lf 2023543) (lf 16107724912))) (node (node (lf 110510650499205) (lf 132503030833297) (lf 9371954918371161129118) (lf 3277079)) (node (lf 1252017190694215698) (lf 34638576148527) (lf 7047274537) (lf 11275395112)) (node (lf 53330676293657) (lf 128107132035269) (lf 140203773452463) (lf 1409103)) (node (lf 468396903785332744) (lf 1794259) (lf 1007707) (lf 15435874383))) (node (node (lf 647215) (lf 12550824099) (lf 9445746396616225063072) (lf 3244331)) (node (lf 18143619768329) (lf 140200551866527) (lf 132506789388489) (lf 92369177608216)) (node (lf 123708011454609) (lf 1925327) (lf 8892402629997261095088) (lf 125356540198966)) (node (lf 96218878664867) (lf 1108007568621060246) (lf 884828) (lf 131956697071716)))) (node (node (node (lf 1597603) (lf 12819243183) (lf 6376104027) (lf 141304358904001)) (node (lf 11879456905) (lf 9076626847213796245654) (lf 130307497435301) (lf 3293515)) (node (lf 102815008792731) (lf 55530236715013) (lf 7584194667) (lf 1597596)) (node (lf 125905692565667) (lf 647239) (lf 2056439) (lf 123158187999296))) (node (node (lf 1368199) (lf 11216124835161333678096) (lf 123160135155916) (lf 3211529)) (node (lf 5704425491) (lf 12953428125) (lf 9076870068535266394310) (lf 3178861)) (node (lf 14966595743) (lf 8486430125394151096454) (lf 69826572574823) (lf 11274936360)) (node (lf 100617059360931) (lf 123709085556937) (lf 8523800679) (lf 13422461000))) (node (node (lf 92919001391241) (lf 132504104607889) (lf 436900847076180048) (lf 3326235)) (node (lf 10268893331) (lf 96114251522628260181950494) (lf 7047258153) (lf 12886007872)) (node (lf 123705863954589) (lf 8560262142083443769480) (lf 62129856946281) (lf 15302230116)) (node (lf 92919941079177) (lf 46734814781461) (lf 8255135803) (lf 17046683727))) (node (node (lf 1433745) (lf 409620) (lf 7181492323) (lf 3178801)) (node (lf 48930482233353) (lf 9371810785588751483038) (lf 1080992019110461640) (lf 105563317338136)) (node (lf 3422855203) (lf 1053962173398220994) (lf 1007735) (lf 105565599039546)) (node (lf 1053944579064430763) (lf 1777753) (lf 572024230805094462) (lf 139654083887216)))) (node (node (node (lf 2483101701) (lf 12819226791) (lf 9224371956933029675162) (lf 141303352131776)) (node (lf 7674638256168252833928) (lf 106115288719513) (lf 9003056068993060733092) (lf 3244369)) (node (lf 981886983952629915) (lf 11953940565911115702276) (lf 7315693645) (lf 1278036)) (node (lf 125905692565637) (lf 1695943) (lf 2056419) (lf 139650862661696))) (node (node (lf 22541666230281) (lf 106114751783081) (lf 12913288357382577569822) (lf 3244303)) (node (lf 5704425477) (lf 35738356244527) (lf 9076870068535266164902) (lf 3244399)) (node (lf 12819095703) (lf 3837319128084159971396) (lf 110621361574202983892762670) (lf 125355600674856)) (node (lf 8486285992611741450374) (lf 132505178579089) (lf 2089207) (lf 131954818023496))) (node (node (lf 7379382255801213173892) (lf 483379) (lf 123710025212065) (lf 3178789)) (node (lf 100615985488019) (lf 106115691372703) (lf 62129453998121) (lf 1695879)) (node (lf 88521223381137) (lf 745551) (lf 62129722499121) (lf 102266795671606)) (node (lf 128104447385737) (lf 51132995510293) (lf 16846250171) (lf 15435874388))) (node (node (lf 1433759) (lf 1499191) (lf 15772459235) (lf 3277119)) (node (lf 396334361072533512) (lf 4362584096) (lf 7449976939) (lf 13892780056)) (node (lf 11208532131) (lf 6241755205) (lf 1007715) (lf 13893058618)) (node (lf 3288719403) (lf 5973385289) (lf 141304358985967) (lf 3288719403))))) (node (node (node (node (lf 1106053) (lf 4228243499) (lf 5973286937) (lf 9445881521099734106334)) (node (lf 3288473609) (lf 105015642841255) (lf 1876069) (lf 3211591)) (node (lf 7969822190145161576596) (lf 1614019) (lf 7449960491) (lf 131951596797976)) (node (lf 6778298403) (lf 14832738501) (lf 679987) (lf 131953878499386))) (node (node (lf 11074084997) (lf 35737416622121) (lf 53332555767885) (lf 3252619)) (node (lf 5570207763) (lf 1531963) (lf 4353927054535982596166) (lf 3211615)) (node (lf 4228128799) (lf 1026932878649893058) (lf 132507057823949) (lf 17046929534)) (node (lf 10847144912193109418018) (lf 62128917192777) (lf 1728691) (lf 15033983072))) (node (node (lf 9740205152083120300036) (lf 132503030833321) (lf 140202833862815) (lf 3227925)) (node (lf 1237015) (lf 69823350956087) (lf 57731273498665) (lf 3219847)) (node (lf 53330676293663) (lf 128106595147973) (lf 140203907735727) (lf 12886310976)) (node (lf 26940786663433) (lf 6107603027) (lf 2056315) (lf 15034081376))) (node (node (lf 647185) (lf 12550856883) (lf 9445746397716005191840) (lf 3227943)) (node (lf 18143619768341) (lf 105015911309471) (lf 132506789404873) (lf 16107233392)) (node (lf 106113677861009) (lf 1679555) (lf 508966138500743216) (lf 13893025846)) (node (lf 8560118009301034123400) (lf 14966907031) (lf 999532) (lf 131956428636256)))) (node (node (node (lf 1335431) (lf 7449600047) (lf 123709622395033) (lf 9445881518900173848766)) (node (lf 5436219409) (lf 7010591510958326464662) (lf 486445941139456068) (lf 3195211)) (node (lf 1269787) (lf 1613893) (lf 16040943787) (lf 12215091254)) (node (lf 10773348921001831055364) (lf 8707854109071898083468) (lf 2007267) (lf 12885549120))) (node (node (lf 13221666949) (lf 62125695639569) (lf 12839366271999406669900) (lf 3326211)) (node (lf 7748434236364146507923) (lf 12953542829) (lf 4353927053985891008550) (lf 3342687)) (node (lf 4228112407) (lf 179225630408775) (lf 1080994218401956012) (lf 105564391079976)) (node (lf 100617059377319) (lf 101553310987325458780586000) (lf 1040503) (lf 17047249022))) (node (node (lf 92919001325701) (lf 106114751733905) (lf 1843297) (lf 3195163)) (node (lf 1252030385236402194) (lf 34638576148511) (lf 7584161893) (lf 1409159)) (node (lf 53330676293649) (lf 8560262142083443769540) (lf 8855513644349823500462) (lf 1695916)) (node (lf 468400752277372936) (lf 1728659) (lf 1007675) (lf 15436734566))) (node (node (lf 1216014783430770704) (lf 12550824083) (lf 6913040483) (lf 3260715)) (node (lf 48930482233367) (lf 140200551833775) (lf 132506789388457) (lf 11543969816)) (node (lf 1335331) (lf 1794243) (lf 9445818464107209818288) (lf 126456051843126)) (node (lf 102816082665643) (lf 1108004269683425430) (lf 2089087) (lf 139653278580836)))) (node (node (node (lf 873787397950718084) (lf 16040468655) (lf 6241869907) (lf 141304358772929)) (node (lf 14026940553) (lf 9076653869361651826838) (lf 9003074085041039229124) (lf 3342667)) (node (lf 102814874558611) (lf 55531042086981) (lf 7315742821) (lf 13423050824)) (node (lf 95119098552453) (lf 778319) (lf 2023651) (lf 125357211287616))) (node (node (lf 1630343) (lf 97318524526761) (lf 121510666272924) (lf 3227913)) (node (lf 1677893637) (lf 12483657884) (lf 9076870068535266394278) (lf 3244397)) (node (lf 10671579287) (lf 1646665) (lf 69826438291503) (lf 13892911144)) (node (lf 127005875298467) (lf 132505178579145) (lf 8523800631) (lf 123158724870216))) (node (node (lf 110511187435657) (lf 8855301943827497287824) (lf 436900847076180000) (lf 3178785)) (node (lf 100615985504407) (lf 106115691405495) (lf 57731139051561) (lf 1597575)) (node (lf 106113677910169) (lf 8560262142083443753096) (lf 62129856946225) (lf 15436447846)) (node (lf 128104447402149) (lf 51133264076869) (lf 17114816747) (lf 17047347326))) (node (node (lf 1695889) (lf 3355738132) (lf 6913024035) (lf 3244337)) (node (lf 396334361072549908) (lf 1581121) (lf 1049465172316979368) (lf 13087473688)) (node (lf 6644080675) (lf 1679437) (lf 974947) (lf 13087752250)) (node (lf 1053944579064422562) (lf 53332287332425) (lf 572024230804963390) (lf 1053944579064422562)))) (node (node (node (lf 2483200005) (lf 16040452263) (lf 1810525) (lf 3162371)) (node (lf 1204243) (lf 101717107875993) (lf 9003074083391570215076) (lf 3227987)) (node (lf 981886983952621714) (lf 125907840344261) (lf 13429734148749317144652) (lf 15033663584)) (node (lf 1368103) (lf 1827023) (lf 2056403) (lf 13423370312))) (node (node (lf 40134926016521) (lf 132503030849705) (lf 15101321435) (lf 3260687)) (node (lf 10182981044251920580612) (lf 35738356244511) (lf 9076870067985174806694) (lf 3285391)) (node (lf 14966841503) (lf 3837319124235667931144) (lf 132507192090855) (lf 131952670539816)) (node (lf 8486322024707295297670) (lf 132506252353737) (lf 17114783927) (lf 139651399532616))) (node (node (lf 95118293082253) (lf 417827) (lf 141302345490641) (lf 3195173)) (node (lf 12282159251) (lf 140200686117047) (lf 7047028777) (lf 1106004)) (node (lf 106113677893785) (lf 876623) (lf 508967238281003088) (lf 105565330604086)) (node (lf 6789194545579406164104) (lf 414379549934633028) (lf 16846119099) (lf 16107044948))) (node (node (lf 1695919) (lf 34638307581975) (lf 15369789603) (lf 3350935)) (node (lf 88520954929289) (lf 4362469408) (lf 7315742819) (lf 10201235480)) (node (lf 11476983971) (lf 7315497029) (lf 1007699) (lf 12482936890)) (node (lf 3288719399) (lf 48933972287513) (lf 141304358985919) (lf 3288719399))))) (node (node (node (node (lf 1335429) (lf 7449468971) (lf 15101272265) (lf 9445881521099734106302)) (node (lf 5435957257) (lf 100617327796375) (lf 59930162520101) (lf 3227975)) (node (lf 7969822186296669536392) (lf 1630403) (lf 7181459499) (lf 139648178307096)) (node (lf 2751766533) (lf 15906480325) (lf 549504032302579762) (lf 139650460008506))) (node (node (lf 13221568645) (lf 62126769446959) (lf 6510321749) (lf 3260675)) (node (lf 1812127763) (lf 549473243359494186) (lf 4353927054535982596134) (lf 3244383)) (node (lf 6375612447) (lf 918844288368394372) (lf 132507057823917) (lf 11544100904)) (node (lf 96218610196643) (lf 53331750363153) (lf 9224480056518695862450) (lf 15302418532))) (node (node (lf 84122371432581) (lf 106114751766673) (lf 17114587355) (lf 3211543)) (node (lf 30238247673875) (lf 69823350956079) (lf 7584161895) (lf 10201653272)) (node (lf 35736342700049) (lf 128107132035271) (lf 140203773485287) (lf 1597612)) (node (lf 26940786647049) (lf 5704933395) (lf 1040507) (lf 15301640271))) (node (node (lf 385055) (lf 12282388643) (lf 9445746397716005126304) (lf 3326247)) (node (lf 13745439023113) (lf 140200551866551) (lf 132506789404841) (lf 17046757502)) (node (lf 123705863905425) (lf 1925325) (lf 9445818464107210014928) (lf 12214501430)) (node (lf 8560118009301034107016) (lf 1108007568621060294) (lf 999516) (lf 139653010145376)))) (node (node (node (lf 1335443) (lf 11879702699) (lf 123159866572952) (lf 9408965512754617893054)) (node (lf 14026940557) (lf 9076653869361651925158) (lf 486445941139456036) (lf 3244363)) (node (lf 1270064574955216914) (lf 46734412161093) (lf 9224444023324234498218) (lf 12483526714)) (node (lf 95119098552483) (lf 1695823) (lf 2007251) (lf 13893107776))) (node (node (lf 1122439) (lf 62126769446929) (lf 123709890977949) (lf 3350935)) (node (lf 1220629) (lf 12953542813) (lf 128108608413863) (lf 3309923)) (node (lf 6375858207) (lf 179227241070663) (lf 1957999) (lf 13087604776)) (node (lf 127005338443943) (lf 101553901283135817486237712) (lf 974951) (lf 13422420040))) (node (node (lf 110511187370117) (lf 132504104607913) (lf 53332690051153) (lf 3244315)) (node (lf 87421443301523) (lf 69823216705591) (lf 62129454227497) (lf 12214919222)) (node (lf 10625756950164884619280) (lf 8560226109437932765320) (lf 9372022478413690945710) (lf 1409108)) (node (lf 468400752277356552) (lf 14698569875) (lf 8523833403) (lf 16107044943))) (node (node (lf 1187975) (lf 3422855189) (lf 7181475939) (lf 3309867)) (node (lf 18143619751945) (lf 140200551833759) (lf 128108474212521) (lf 100065759117336)) (node (lf 2617548835) (lf 1925315) (lf 9445818464106941382832) (lf 131953610063926)) (node (lf 129205167038635) (lf 1108007568620961942) (lf 69827243663423) (lf 131956831289446)))) (node (node (node (lf 1089541) (lf 11745452199) (lf 6241869851) (lf 141303419248833)) (node (lf 11879587985) (lf 9076653868811560468630) (lf 9003074085041039229092) (lf 3178833)) (node (lf 120409073885339) (lf 11953868503918762827780) (lf 7584194661) (lf 1278031)) (node (lf 125905692598437) (lf 909391) (lf 2023635) (lf 126456722931776))) (node (node (lf 1122313) (lf 106114751783085) (lf 1826911) (lf 3162383)) (node (lf 46730922074117) (lf 1564735) (lf 8781695141208057757862) (lf 3309933)) (node (lf 12819095707) (lf 40136939708425) (lf 110620845065368920025317422) (lf 11274977320)) (node (lf 127005875364007) (lf 114912724066449) (lf 7986798647) (lf 125357748158536))) (node (node (lf 110512261177481) (lf 1466419) (lf 436900846807679008) (lf 3211553)) (node (lf 10671562903) (lf 140200686117051) (lf 7584161865) (lf 13422878792)) (node (lf 123705863954585) (lf 647245) (lf 62129856716849) (lf 16107536496)) (node (lf 97318121824393) (lf 51133264076821) (lf 17114816731) (lf 15033172052))) (node (node (lf 1302663) (lf 3355738132) (lf 13060772241828668530722) (lf 3309873)) (node (lf 396330512580509704) (lf 35738356162593) (lf 1080992019110232232) (lf 109961363914776)) (node (lf 2886000675) (lf 6241787981) (lf 974931) (lf 109963645616186)) (node (lf 8707655931444491223180) (lf 6510288981) (lf 572024230268092478) (lf 8707655931444491223180)))) (node (node (node (lf 4630683653) (lf 16040583343) (lf 53332555817045) (lf 3187075)) (node (lf 1543675923) (lf 106115288604825) (lf 9003074085041038983332) (lf 3342675)) (node (lf 8117288054694580748428) (lf 112713432342661) (lf 132507057873125) (lf 15302099044)) (node (lf 30239724216359) (lf 1958095) (lf 2056371) (lf 1597519))) (node (node (lf 40134926082057) (lf 132504104607919) (lf 140202833862875) (lf 3293455)) (node (lf 86321931657363) (lf 69823350956091) (lf 1908841) (lf 3309935)) (node (lf 8191210140627843104918) (lf 3837319128084159971336) (lf 140203907735787) (lf 139649252048936)) (node (lf 1384489) (lf 123709085524113) (lf 2023655) (lf 688207))) (node (node (lf 95118293049477) (lf 417811) (lf 141302345474257) (lf 3227941)) (node (lf 12282224791) (lf 140200686117039) (lf 132506789404901) (lf 15033491552)) (node (lf 123705863938201) (lf 876635) (lf 508967238281003056) (lf 13087719478)) (node (lf 8560118009301034123428) (lf 414379549934632980) (lf 1144052309766652090) (lf 17046683732))) (node (node (lf 927837191354318982) (lf 531458844581576742) (lf 15772475619) (lf 3178821)) (node (lf 119307817394327) (lf 12953575601) (lf 7315742763) (lf 123155503644696)) (node (lf 8338730055520019054755) (lf 7315628109) (lf 1007667) (lf 123157785346106)) (node (lf 4228259887) (lf 5973385241) (lf 141304358887647) (lf 4228259887))))))
set_option maxRecDepth 524288 in
private def p2478773 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x173412c85b104e621341e886230b0d193e125823900fd188e40680b30176096413881750006188c360864f0c5a19f434a85cd084610ac4ae8361059a141c08782aa879f20341eb884c819f033c1e780ac92bf109c426495d8b9a096414082a7055220341388171014e04a405d8625821e000c312864e92b710dc2fa468d86c214dc34686c50d71256620683bd08c5255e2e180df0521255605c824692a700c401986e70b7a0a5a285c50b0c1206b44a8c59f051d253e06c83e88da31dec368485580b2036442a494d8a7e181a4a5c6eb03121c024a4c25b1241233e46b857d0bc6146428988ce928f06243f549458a4e127a4a1c0b91001250605c88f8919f233c1ef818703060f1c1e2843487a70f4c1ee493f8c2615042b44939927201b249ec3fb07ee1ed249cc6370d86195248bc527032e127a1f7c91707de24e4385493b8a8e181a49cc41d125524de47f87d48b2f035c22183e887df107415982ad109a1c3a1f4c3e90b2e0fba32ec6c50cb924d62df833107dd24ce0628104926306740d0889f0ea918f635e863c917716b445d492f87ee0ffc37f492d83121d4a495c84d055e1d0a494c2591021249e12c827e903f14a42b64329860a0ca23bac775103e1c3a492c4e50a8215ba22dc45b02d6204c17085450c15248e12c880e924302e413948678b76110420388670c11247e12c8270923b0ac43b9491b831209d248cc5170bd5245e20e8915909a244e3b989118e8a0ac4388490f8afa178a1e9c58107a61242486c0d307d512660cb84790931242e20e88fe90b30a4414780d510b11fc62d687f085b30b6c16c807e9073093441c450b8b7a182c304839f0b3e142c14781b10a99242617682ef00fd183606c81088c1718342c9860a86e30d9c1b849078bce16362be83dc893f127c2c684988acb0e942b24905835e152c25a490389d6125244bc051112d24062bc827291ff171c2f348fd88f223b2368c6d100fd23ee2ca85890b7a125c3b548f990e609ca47bc5c70be923d6361861d00051a06360868091e7145c47748f180b2079231ac6c10c6923be21385ea91db16e42a084b290870a6442148eb87da0fbc1e5844a848f091c13948e98d2a0d82473c189099e073a472c2590505238e1d3833e82630a4c148821b026123863cd88df85661d6246ec31107c1236e02c835091b311cc23a843491af109c1ef48d58afa0f7a469c0c9018e201a468c5110939233e13a82478b0a0f7a11bc247046e01fa31cc63900d9233623684a4919702bc13948c98312200a09cc1390239231e0d08261057216c413f48c5857209fa461c1b1051d230626f8496917f0e9422c48bd81ba0a4a45dc5b10ee11a3e3478360826b03641f640ab815604d21f1c3f506220f8a45cc0d905210ff61fe803f01f51fc62d787f0916f166c2c584ef092d22d606c829d052122ce2718496916302e41f048af817209d207ec0fd03b91a860d4828e8d231a84314c3610c521a42456c19d0951067e0cf82cb04fd05f610b817d03e904d609a811c915700fc20280f691530c8424d48a7818a03d2452c19903c6125c24d8387004e0c9a40dc1571035228e26d83a5067d228606c8292913f11e42df833109c212e2408c5b71021123e247857b0bc9227605c827891370594126829f060519ee03682d30c7a1af433d48998a2e179244bc19903c504ce099809700fd190e00180bd0c3a1b0c321489581ae0faa449c43d11230f2c1f3488f81aa01fa446c14105f5222e16282f88d1708f403f42538a8206c425a423f84a608fc03f4215812e085403f461f8c3e1a2c1b0488981b20cc41f6488788da123a442c6c50c41220e2e385e4910304e420c844a810f0cf4043833a90ff02e41fe887d84e617e62c283e08bef17e42b985f690f7173c15348798af215fc2fa48778af6124243ac545047a15ba0aec15d02be1e4a431c40d10c521ce2bf85e690e31a341b0486f84c20ae4154486d822604fa174c2e905d601fa435c4410b761822434c2cf0f35219e2ce83ea90cb109c1f1486382be040a430c25b04ed217e173829090bb06b4171828c85c30b7c170807e90b707940bd81e690b306b403f4857848a065c0f34855881a057c08448538322078a428c4790929213e19885bf07d921362e685e6896312c430741a7834e0782425c1a904ce0a4a424c2dd0b7a181a423c46d09861242422c015060a0c1c1a84843835a20f641e82d91083166414a483f842604c6098807e907b0b64146483b847606b40f24839847601fa41bc3bd0c2e15c241ac5bb07d520ce19884b88c9b1b14326483190620904122879890631d141278756905f065c27781e08f471e8c00a482d8eea1b4400a466d8ca21af4336482b859e17d2414c06d06c218e4413c6c50d19209608682a8904711e427184b490430684253481f886210bc1b9481d8a22179240dc16700fd20661e18586902f144420e85ea8c831a24317c06d0c5e190240ac17d0379204e0ac816b00fd20460d0827e901f0624138480d84b609ca405c14b05f520261e08466900f000c03686210d8a18e2402c0030c4b1894311480384b609c2400c25904e51ffe038807305e110d600183610c461b04347437186e210d23fec3c104a215ba3fdc5cd0bc919ce03682310c6e1b0c33947f982c2054c03f47f789ce06c40f247f586220f721b7c36f0029) (ReplayFast.packedGroup 6 0x8140f449d78f22096c4c9899513b620341388639016202d44f2463b84b617341af89d70f2227ac3ee86130fbe16b4441880d04e213f405880b50306161c316863a93af1efc2e689e90fae27b43ee86110fbe275c27d888293db17344f5c5130bc927a612d814b04e60bf405880b5045208944ca827113cf18e44f2c1830c41278e27d882893c30afc47b46b78a3a0d8435b49df846607324eec3c507b9276e11489d9828e0bf24ebc5ad057e17ca4eac1750b0d274e20287b28d231a4421649d1807e0cfa4e7c42b0a32178a4e6c391072a114a4e5c391072e15724e4c74b1051271e3e38828938b0adc17d49c3857e0bea4e0c22f05f926fe0a3862a933b110440489090c15174e2be85d10ba6267447449bd839e05bc0e649bb834a07321c6c061071926e616682808dc31f0437049b78772119a4dac14b05f926ce15b8606936308ac3a249af8e261a3a4d6c12d01e926ae15f89a984560be24d3c1c9003607324d2c4750951268e1c883970ac5268601c80fa8b4f0c2418585a6933f0e441ca8456933b0f7c1bd83e09337029c06686470c9a043a4c7c98f087126660a5899784560bf24cac143057a0bea4c9c22505760be24c8c6a50871263e1e2841307bd221644280cc8947128c0e6498d8c6e18e433f8621078e0f7c1f0837b0631262e09281270be926261cb83950be11abe39a800900260044357491d857e24724bfc5330b6617c2481c31d120525f618e84e109291b8600486e092f3047408f47ad8f1e1eb23d0c0090f4125de16382c90c551b363b2801300120044366491d8b9e21c62d9891c898b16dc0d084c508da12a23d1c0090f451e9e00487a68f5b004c00880090d8919b6087866d03d117fe1f483ed0bfe168425943a3874620a23d5c3e907d600d41e583cd00260c223d4c0030cde07a23d3c01100261aaa3d2c5a107cd1e8e009801110591e8600980110d811b8600986e08c830e4c320832e8f3f16d413f45478b72151c259479d8fc2134c39c47898e66201a3afc2270a2620a2356c5c711ee0bec17c85e7024e104c21c80890c5e1ab23a3c67d100d17762ee841a8e5f0fa41f585bf06651c4e12e825f10091bd639d85170e791b9638481890e3d1b8e12c8280896f12dc2ca84ba8dc3004436446dd91ea201432d868f0a36063236dc401117d005637280148daf1b7c39746d58d8e1bd2366c6cf0e251b1636986c48d931b743d146c38dc61b0a360c6c90d811af637086bc8d631b9c35846af8d961aba355c6cd0d551a8e36b86a286e71b6c1b9467d8db219f2183c035060d085e019821686670e6c199469f8db61a7a197c393065d0cb61c9832c86e71b541b9401380260dca004c00906e500460088372802b1eac00a472f8f4a005237ac6f500291c4e3af80148d8b1e2400a46c38f520052360c71300291af63d380148d631eb400a46af8e5e0052355c74700291a8e3ce80148d3f1e8400a467d8f3e00521b6c36d00290c1e183801486130c2400a436586ca0052182c30500290c2e18580148c5b19f431646718cfa19c2333c67d0ccd194e33e865286c31aac1b0406d8d5601b2001c6ab00051a7635586a28c4f1af431343c98d820f22332c6c10cc9197e360865e8c931b0432446458d821912343c6c10d0d1a4e36288708c431b1431046378d8618da334c6c30cd111de35784768c7f1ac423b43c98d3a0f2231dc69f07910d86349836080db18fc03646378c6e01b2315c63b00d9000e31580028c4f189c001462d8c5a000a42cc29d10b1229600488a488b7185c22d468d872e1a32482c5b91209126627184988eeb1dec3ba48878986221a42ec26510b9215e276885690770a6441d4539872e14e21d7c391075d14de1cb85368a770e5c29d443b872a10ea21cc39508710eb61c883ac87630e441d8481585ce25da10ac39f042904ce1ce8132864f0c14193405b805e016a070c03101c1085e10b8814837700cc0dd454d873e15320dcc033037106f601981bc88970e742254325860a0c922a7c39f0a9d0cce183833291030e74440415d82ba25e44be897e930f0b743098302930b14cc23684a6930715cc2f349818c2a1104232497f8e2e1c3c426862312de109c38687250e3a0b744068615060602e414d86e892fb0ab40ae497b8b7e0cc425948db8662236a31ec63d00d9221600188850c8d233e21388ce92f30acc0ae49778b7a1764307497584be09740c3880492e702e448049678b2a162424e4221835e0882413c43906c2209c35246218c42000a4b1c43711ed012602481dc923b14cc2f9483f884e178a34ac31106750576388815d12c5025e04b883e82bb1a540ae891c8d2b1a543884825884e179a34ac2b10ee6096c412869512be1e4c4b38972904b2094388497188fa05fa412c2b10ee6173434a83ef104a25c24b9c9210de525c63b9878d12de1e6a412c6d30f1e2094484496f8b5a259447f496d8b3612d24b5c0dd052105764af815d0e2125a6010861d8006063430e86c30cb5259e4b3884d0f1a2596215842304b609cc05d80b307a225924b3c5ab0b5a16bc3cd879701b21024220883507d216942ce84b189620a5a4b2c5cd04b6161c2f2827102ea13f421a4825856e1dcc02e825b04e602bc412811e8d2b1a5438849638de602e41588961901a1dca4aec441077a101c23046958eba0ac43b9878d0c47)) (q (ReplayFast.packedGroup 6 0x1f52555c5af0b622aaa556c09f05052aae3e681b10ec92aa615b82b9150a183a553c263018e0a0a3cfc2610f3d29ee09d8a7b00fd2a963ec80b90e012a8e3ee870514fa1f92550c73709a61f620e0c5b103812a7e15b82f8928f251c39e4a9d8a4614ac0094a9b8ae61792471c03d11c51e7e167879e9533021407d4a978cc6069254ac56f070615a2549c33307e111c6268831107f611c2548c5f5041a17c235fc06d0d7d25362ea894c8a3f147c24b4a8f888224361e6890c951b062436e4a8b8c7a192c0664a898f7e06244eb8189150f15fc1384a258a3610a42f549d784f209c45128a76896f061c0c18804837316e425b84b30b36120442482df037124e614d82908bbb24e40a745b784b216dc0d082828a1f15142b441ef83de148429e850e822f045c2ee48898b42275a1b8c07306e1120e2e1888882ff120c0bf4a858bb217542eb87a2950700cc01a84b695030e6c1cf84b6943f08bc50f4371806a0dc21d1c3910745015e14c80568bff16e42ff48a58e2e20a2098ca6f0261225e44b88a49113102c44447a189c61e8202dc29900b529062708a4094db172c4fd40498486012251fc5bd14d923062dd8a3e826b170c09a426b88f223020bfc26b02fd25f623c897c9207149448148418b86210253cc5c314f1151e23f85468f4f1d343d347a38ef61e8a52cc03314b10cce01a833294ff103444743138626062c2484a7d884e25021b8c54d06660efc234846102c20dc22cac5950b12125a41dc1b10b822822419c2d504ca0a3a024c1950091015e27485c103620cc402b84b9049a08ec41d434987e20d241f54057836213a402b8832912f13bc44b40578b4616540d884e900ad28262718a089077168c4ab405b907606b411d805b004a077a02dc07300b620ea4abc2d912ae01fa0f1c09300b6078a53dc265035a0b8c1474a79879a03741f84a7794ae28c21d3c3a7068104ee149813b051d29d609e83f094e71764173860694e310bc20d4a6f806200cc1494a6d835a0bb41474a6b83be00940f24a63832a079a350c2670d4122be12d88ae80af298c14781e500ae0b6229ac5b3058e14d42f94a698332079a533c26704d21b12532c33106a1298e017803303c9298602c81e694bf053417b82a702e207ec4034a5d887e175c3044a5b84ce06d41494023820a008c0844a59895e0cca194c027065122f613383068127077c04981e2908309a445e47a188f206640c8830709711c6638c87a0851b210414644bb8b7e13a419884ba91af235c2be882481c30dcc008801306120c1c22085bb07e20f9c20480e091ab23542f14a578b9214542f2447187c21604246446f88de11c214ac29f049a08ec16c807f01aa0a5216fc5b905bd207e2e0881e862f23d433f831694ab145c44142df8a960b7c3034a538cca18aa528c31107f621f2527c20103fa129a526c1b10b820a741474a4b8526169441a4a498b06203a523c2710b061242522c1851009290e0c48230948311e444f89fd12f523f626f88fc945328a42f24a3f888218443024a3d8a8216e4302813d0c0d243e206862287bb243c1ee4a3b862221fa51cc2450ad128de0b782708ebf08bc28c875e8bff0cc42ff4a35884620a213ec27d01f1070612c81c105f128ce21085cb0bcd28c62f385e506fe108434741c184fe0704138487789aa06241888877104928be0a68828945b08a40a682fc945705040804a298af61232513c27904e2289605a8712944718e431586210e2602c413944cf899e06240e44a21858e0b244144a1d8a26287250fc2270ebe20a450ec5c90bc9286e13c897504e52616011802b03c5130626089849433007c3214a178b42165409a4a158326066c4164a1384ce17040da829694230e9422b48eb87d20fb447585a5027a255a1d5c037067d0e8e1d583a2941f0c643168682941b0e9426d856294170e1424f4a0988f212e2503c5cd0eb528161618a03828a0bea500c21b043a181a4ffc58f07cd1a2e342832c84eb062c13a425184a21a2a4f3c18713cd223e1de8354903f0a6c16c828f052206dc44741f1874215aa0bfc1f102fd0eee13382690609092e12583bb103d27f610e81b88ca70a9c15484ff021e194c47449fb8846179a4fcc75105661c72427c0dd079a213a280c5010b0d0b2e16682cb0c55275e2c78494933b16ac2d687f111761b9c3ea87bd08f20ef4203889f066206d4259835311260d3429e8027060a0c74008496f856e182a4b2c7c31051191e19887b48c47188c323463b878e0f82311c63b0b9a275c36386fd0df21bec12d880d04e221342f280b30176060c21384230856259440286ff12de188c2d7868f0e0e1bbc3818513133a1c124ebc9d7129227de3a789f585661c6a4ebc9490f7e275a090c2bd05f6048415449f384021a320cfc261033d26e613080c9137127c629f85d50c0927be19d87ae88e31a3c2388804933b15044ce463b8c76191e3be86f101720ffc13c892111f2061c0c181890b0a097c12c842b0c4223d445886470cfe0c6445583fd0246033213ec27d039927b611282c705f127a610688288c7718ec4f486fc93d7109c47f49e98df217344068803109a179405980bb0306109c1bf84230c5a1bfc4b788e90e0e144c30887048c7725243df863b04b617344068271109a179405880b503060dfc00188050cde1a3c20b82ab0552) (q (ReplayFast.packedGroup 6 0x185443549d98796106a4ebc0af1201268e44f83bf036e01fa1c1c40708d107c64b989f703e10d3e3728270804b227c019833109c211e41e583cd06121b84190897d0706126c012834e9093184c2a0884891bf15e4138485f91be1c920dcc6130662150427281b8903f150446041f183e225cc39b41f183e222da3fac26510bd07c64b981f1121e15e43fa87dd103e229e40787d8903f110430885b10b5e1f6c3b388fd0a8200d4460860b0baa175c3b2874f04961b823fac5b10b5e15e411584d9134626a417e827313b609c409280ef030607341048a528f9b1504272856683e315e40f8847f92421f5a0f8c8b7080616c448780e3054616ac0a581f10e6e1ca405c847f04ca229c42f41f1903e052c20185af121e15e43e687f512421f6c47e854109be275c19587b309ba00fc17e874f0446149c0f8833e93af1f7419888fc9357275c5228a7692af203c3f0491b89ca23b2487c5ad0af224843ef490b94fa1f7a484c031006a0fb2475c7650c12181c224854500fd207e53e881e916f25cc3c848b5806200cc14648598af2203a41cc9730f65207e39b8a890fb1206e09680f8902709a4364480783fe288a3e4c1810f911fe62a084b486e300d4220886b0c0a0dc43b247f58aa211343e647d5925a1c9a3e8c459082610ea3e6c7cd14fa1cda3e6c0e313322a8a3e4c511092d01d603a8a7a80af01d402b47c580ea20e23e0c07515390a5603a829481c301d407047b180ea255a3d5c07511d51e3e03a881e84a301d4128400980ea0022008c075002108de03a82368ef701d43d5401380ea004a16cc07505b1025e03a80968ecb01d448442e980ea0ba2170c07505c1116e03a845a8e9b01d442c464f80ea193a098c075026108fe03a823e8e6b01d440d46fb80ea204a03fc07500fd1a7e03a87f8863f15dc21387f480a3014418f8a64876f012c18f83b706a9078e27184790f42225c0f14095812a02640f2447f901a1caa0f7c47f0bb607ba32ec5791235177e21781178796045a2dac32b067913de1908304873f221407c439d8ae622621bbc45506ee115a1cdc265052507d615c82f8800f001c0fa4399845e27621c7c5c304ca22d21b5c14d13810d8e120815c80eb01d455c42558bca146403ec2a905f204842f38417143d01d637d807d0ef6173455882550f9a01d439a839b073e138c23c8a81155612cc0ce81b10b721d943ea82c5124d09561b187c904aa01f43bd825b0b9a1bec17a80750e6a15441ce839f0b5e131c2f285110a32144c3a681970242203413885e7003a0dac15b82b905761d942de860f0b36162c45b849d0f620c3427b82fd071e186c305438f828210741c78399073a118c1f98a9f1052022c041834089ef1bec03a838f045e1d7c31c84150cba12f62c3847503190dae03e877b04b6173437d8121071e0aa417c84170ebd0d8e03e877b0b9a226437d425580fa1dec37d891d0fa901f603e87d506c60b1416482c70eca1f541b587cd11061f5437d85190a2609542e386fb071e25fc17e85e708261d7a12ac7d505ea0e3c0a082550f8a0534414842111fd0d8e03e87d50b8e1bec03a873510e21f341b587650b6a220c4938517033a0d8c3e4436b8df601d439a839b036217045048a550f910d8e2718a8084ab1f5437d855107320e7430c890b08cd01f637d839f073a20543b28255044e08bc1b1891f100201f400e838f05f61b8c493809f02460da60b7880686c70e7c1ce88150b621d9212ac07d05f1027628c85ea80eb1bec03a8765156e1e3c11589a911161f5403ec5bb155101d655c836913560dac1b182a50bbe01d40df86fb0aa201f417a82550456166c3e08aaf013a0e641ce839f0bca144428b87c90e9a0be417e85e70fa2125c24e82b702821074305861b08c6243c27b84bd036a1a7c0fa8a2f805207da1b1c6fb04560bd44d58aaf0aa20e3c1cc839d06c62a143ea86190bca146428982f905fa27b42f382c90282107423387c5084228ba4d5c36906d60d8c3a68ab3156e1e3c37d839d073e26a44d582b7158a1f523e0cab70df6162c2c48aaf0aa20e641ce839f0f1e08ac3e088250f8a0be417e85e7056e050420e860f0c32119a558c8990f9102761b4836b06c602743d18ab10e99027637d8a1d013a0e3c2e6825b159221342f28271082e14645604ac98b9a1bec12d880d05560aa450e8271003a05c410287a894a7294c0d24ac7816609ca562c5bd0c1d2b0e130827e958312dc3474abd887217c24bac97511392aa61ce8363073e2aa255ac0d105252aae2d78aab15021f324c1c57b094d22e62e188b88fa3066c0c9869e8df71d3455c87d10df6260a54fc4230f811bee1b4836b06c61bec4068ab28df710741b4836b07320e741b187c101721c6437d815f0812118a4c1cab90f8a1f4421387c0926f1c4c13847d1930624dc3e287d1073a0e7c47c85eb0bce23fc43985c50b96172455787d504e21d9454f82b70b76183a54fc01d071e249c3718abd02de027c36e4937926e2ad43e88399073a0e7c308856d0c16088c54f4abf829a18ba55eca0507360e3c17d82f91022053411287cd105223f428d87c895770c4448344bd87360e7c2cd859309792ae63c78ab786d20dac1b1871905661d3255ac74d0a220da41b583630bca1734559c7a315630ac438c4aaf86d20dac1ce8363073e17342e387a3102a) (ReplayFast.packedGroup 6 0x6fc2bc880f05460d3a3dbc579114d0a8e06c82a303c615cc2bc827304e217942f38189125a061c0c1842108521f1c32182b10d6e028453d8780854716bc2bc82a30f6d203e2da8331142e1f641ce891b0fb912d6407876a804b15cc01284b5104a1e4a25ac0250b6212d440ac8cb0ed112d60128479009616d42b985790b5603641db88cb127a1ed432b84dd0fca09cc2a084df11fa1f24541832b0b1e179c2f283eb0ea20f6c28884490c9e12d21dbc0d90662120c42784e1113e24d42a383cb006606dc0da8449061201fc1db80088caf16c42d78579045613644cb8273028202bc08180371352243c4de81cd04122a5a023c0c1008e056c08140258f22012c2da85b10b5e15cc2bc85ab0ece1f5c06c80250b1e2424241813507d61ecc195844909ba100415187dd0a82137c13885e503021d3c28889450c9e0c3425ac56b095f0e8419d40258b621d9c06c84790b6a16bc2bc80250f660a8c3e484df0fb90a8e200822b04e60bf40578141028a05344d48a0d0206083401b864111450096198848309c2227c2a381b50049012e0df81e30096252c46f404b83c616c437781bf05461bcc2da85ab08f22054220883d00961c142a084df0c22230425a860b0512180a025c815089a078c2d886ef0b5e1364257804b0dee0fec4cb89a9121e04943428657065e053c045803d067d012e06f80dd00620cc4270889f134606dc0da835300fe012c36a44af83c616d440a844108f216c437785ab106a0fa42d2858f052612bc3e4483d83c61bf240ac47903c616c437786f90b6a16ac37f86fd125e1fb4382854109be23f44bd832b0dee137447187a50de220543fa47a58ae615e409089930f491fb60f186f90dd21fb437882b10dd91fb62b985790242264c1b587a5921e18e232ec29b0bfe06dc41e45b58b5a078c38385b50cba057c392465d8b5a28e22dac5ad03c61c1c51f88bb0b5a078c38385b501b20a6c4eb81048b6b16b40f18707117616ac32e87f30f4a1cfc51f85b48f4b0364373829d0362139c3d28a528b6b16b42da88590fd9261e3c382b10eb116d62d6865d0fe6078c38388bb01b21b9c2d5847909be297c39f89870fce267426e87df0b5a078c38388bb01b215cc2bc83fb04e61f24057858f0206179c09a803707b616d252fc29d03621e9452f49878b5a232c3ef465d8b5a078c3838a3f0b5a1e6c0f18707117603642d589870cba1cfc14e81b10046294e420829304ce1ac232ec5ad0fda08ac32e4987930e0adc2d681e30e0e22ec06c85ab14a61cfc14e81b10046297e52f8a0894a716b45294a5f917a0a4a529c9a90f35261e2d681e30e0e22ec06c88e7130e1cfa51fc40914731f7c46587e691cf0a740d8828c8cbb16b40f187071176036432e80af020600dc47349878b5a1f4c2b9857911be1f7c13980b3096e261a4f9c641067d27962ce883493a706c414a493b8baa24ea4d5c44900fd266e2eb84470c1d17fe0b2815500fd07c60c481f089ef139c51c435189c6102c1988059113e17fc1a881ab01a613da4c3c5e7084625424c2c0110da925ce160822705f125b60ad807e8d7b002400880130d79038600480e0919715cc41246038b3e1674148860307d51fde12887f6868b12741a2849690c715e402a88cb10c50dc606c840908820fa419983eb0b3a0dc447583bd02ce11a204cc567013215a24a8c573143a273c347485394de1d943a643f58352214a18fc3f5063d243e2bc827304e2007405989e48aeb15d4248490b94de1d941478291036e035403f48b7828a297a44bc05500fd1ede1ce87b6907308ac50647b18ed60e743b747a5809a0a740d8828d052629ac4c2809702011356271889688ff01340118107012e00ac0ee445d8ad211742b543ab89f627ca0f8c57503e1093605f86c483e30c4426a849083c716ac0f883ab0f4a16bc2d8890f0c2a078c3b6844105ba0a64304860b0d42167c2ea847f0499078e3d283ab121e18542d881f10af216ac22088b71071016e14c81b11082015c27181e30f42016c04985910f61093651f87b10a9a1bec1268986916f06c416e829912a218223d2c5790f4a16bc49087da8f4b15e43d285b1107324843b346c38a821b0a3d2c579121e1e9449087908f4b07c40d883ab0af216ac22084bb116e15043d281f1036215e42d58a09065620e449087dc907307c427189010af220e426b827304e22a6c0c08511093e0c3419e833b01de156c17e48b78b5607c41d5857910461b0c3d2c8b70f4924061ff89d2916f15cc2bc8273113202e43ee46c389ce1b0a3d2c0e3154a09ca361c96d118112ee20384e906621e9425c43ab8b5e0eac45b447f8016001436143ab8b622a741d5890b03e2038c2d581b105ba0a6414785910b3e09a442489730ae616ac3ee84bb1132078c3ec43ab8af211fc2d783ab116f25cc3ed43ab953e100c48581f10ae616ac0d888b7029625cc3df84bb0f66240405a80b113561f642718479141212d419585410fba266c1d2874f05fa065c11183ab03c112ee44f84bb14a61f6254fc5b1153b25cc3b3499b8fba133426b87d9113e20e2094c12913351f262b9857904e21f242f24a6b8b4606c425c8a6b11792a2615b880a902b0f9440a4a81836222f45044a7b89fe0aaa532c1ad00fd242e2d687e70b5a242a45ec26911792956197833a94a7150444c87dc93ef)))) (q (q (ReplayFast.packedGroup 6 0x6a4184836d05c60fc4172844a896b03642e1833301fe1694134826704ca0fc421b84b513c220b225ac29d0437001402681010282056c0a8807f035a271414640ff81b2170c14e8a6f05220a4c07f80490352086c080804d00a60c2453a807e895f23fc47b845105f5120e4f58790881f0be417d82290bb90f8e04185dc87a7173c12d89c3132604842ee82bf01120be2151c02f112d07c61588726832b07c438881f102160a740d880d91082239c15186c5000a03040268101012e07740ca874483e307c438e81f102160a740d880d91082239c15182b70dae0bec060804d145507c608580d903e2239c0a289c483e30fcc14e81b10b82128406c840b1082239c14982a3056e095c17c82fb04e6088c0a0814d015e29ac08084e7006e013400a81f10d45042e085879102161e4c4f5879a8217042c38e87e70e7227b43e180e3073a1dfc12d85cf057e270c09082f9011217721cec2b10ea10dc6158877e8217102c0858725067b27ac38d410b82160cf41a2c2b10e9d0cf63ef830f8e6e1efc3be825b0b9e0afc4e18803101a0aa417c8187004d042e1f989eb0fa61cfc3de8877104a109c48385eb0b92172c187810b0d6d0c7e22583f085c7203441642a38b82296a147c31107a60f8a0f8c4d7074a089c4f9411595221a342f840ff81fe04520f1c0bf01821b220ddc5c1036e0b8c14b411582b604c2024c3cd01ba02b44408a78804b00942d780490fc61fc42d581e30e0610242d8876d01b211041f4803506660dc430887ef07d616742c785a50b421c8443187650e9a183c14b821d073a15340dd87e90a1205ec1a24049804a16bc2b988250fb501061588754804b16c40f185ab0b6a009402480410dde1ca4367811d022a1dba08ec409088215042738611103e1b0c3fe860b0b3a086c44a807e822b16c402085510f6216c402085ab0b6a078c37780250e520a8c3b084d70092102422086cf0ae615e423c84e3120a1cd43b383fb04e61f242c785e707ce10741ed832b095e118a020c0490b6a16ac08a81b10882010406c829d0812292a020c5ab0b6a012408a81b10d86078c38281e300820e74380404183c616ac08a81b1009216d422084bb0dee135c37c80250ae615e4504832b0dfa0fec13980bb0bce0f6c211833d010e254431a8040822b012401285b503c615cc2bc85ab0dd60364220840907d220d401a85a50b3a207c25887370e7a0adc16e82e70eca1cb4395808104e602ec05982f9044e0484153880302e21e2202dc115015901262d8811d0b6a078c2b985ab081e06c402482dd05320a3445a828f01b2016c2cf8701109222643824049881e06c42d581f101b20a7447388410526169413383b1090601243c987950f160c7c3c8440f804a103c39c4447867a021c020440f804a232c39b42ef913626ac30442a388160cc402c84e911b6151c1a983810d9a111c448404983620a742da82ed05ce0bbc15b8049081e12d426a8005009a1fdc3e782a30f09135633e82a3105912d614e86c90fba001402687f6809306c42da86d7000a1d940248750881f15cc2bc840f02420aa4401880d054e0be41b580a1030200740fd817104461d1c02681dc881f1d0c368804910590ede024874e876316442d181b109aa2a021a7c40b076d0cbe0c08802854715cc2bc8273017602cc17c82fb116e09c2013c0a1116d009615180250b6a009c17a85b103c61bbc204816907de2602151c0250b6a009c30a85ad0b560b74151829b01b221ac20486028547185416e82f5088221ac305859f0bb2152c4a986fb07de188a013c5b1023a07c401285b50ae616ac16e829b116a036449c8a130cba168c2c8859f04d2212415187dd004e22643ec42a38ae620944fc40278ae615e43648273015e1d3c080819b0bca009c46841f183c61bfc2b988250df9012e0048013130900962d781e30ae615e401283f30096113420484070df21bf415186f68097012c3c988cb0f21023e158874480970094047804b11961eda08ec76911961d9a047c02507e616bc2b98579011e102c08e81f10f861ed4151c4dd04e602cc138890f0bca179c25b86850d320dfc21183db12a20cbc19d8087076107c6012808f0816232c08ec48503c615cc2bc87d70f7e1ecc13982710bca179c0c381830e9e1c6c32184210852028408586b709fe0ac4155877c8217265c4d4836b107228740a289e8811f11e401285b503c61bfc37e840f0fda0cc448d87048097078c37f87e108161f5c0f887b4804b16d42d885790b56012c012810b0eba110454780d9106a0fa42d2859d079600d415184b10e6a0bbc1738765023a0fbc13984630e2202bc047811e8217009402585b10af2042c25a85b5088206fc06c88350b3a207c46f8189128e195c3ec410b8b5616c42da804b004a06fc2d785730af20d3c15088df0e82061c0c185750ec213743b383fb0e1a09cc0af80af0166042c31685e7006e1a241ed832f067915d61988a410aea224c3e0457588820cc4270889307ce151c444831d0d990d3e2d585b50882036441a83e90b4a167401a881f09620adc173876501020d3c4d487cf0f4a1e121a7c9a90fb90a8e2a582ed0c1d009601282a310b21e52151c5b1054620541518025009606fc2da857311961e743f0889903121f942ba83110f6a191c2728a1711d90a8e012804b0b6215e425a857912ae) (ReplayFast.packedGroup 6 0x6ee13281ba8f1316ec4cd47478b7a1fd2356c5b91275161602981dc8abf097c139440f89b207321d6c55f0ac60de41d640df8062037c03f43e181720ffc139889d0b0a1fc401083e0876311d42c341a5834a06fc44183b101720ffc139858504ba097c13c88b1091625a21d8c3b10f9e0f1c1d88705034a0adc15f82c50f0a0e3c3b743c78b8e17cc1fc844d05f2080435643b1881e171c1d880b907fe09cc4a085850856262444e83e1143a00841e343b1858a0afc0d283b10e071d6c2a9c7470e190ec616482bf056e220c28b88150aa61bc43c18781053a17041d887c88aa70b2447f8423110628742e389cf07f211344c486930e061a942a98abc8e07171c15b88830a2e0b2440a898911fe108c50e89cf143e288417e808b0ac614bc1c787030f121c0240ac8ff084628742e389cf07f211344c4882712fd1fc612e884e881f171c2f988150bc906960d2873d0f9e21dc3f88877034a1f3c39e85c707f211342074877834a0afc3c281a510c71c8c1588756834b06944d487330b8e23fc4e7842305f20bec4c58a1e834b069415f8602834b0b2416385c7034a220c4c485130a3225044ed8a34834b08ac16482c7058a171c1fc844d09b2220c4c485130a320bf447f83e308461a342b185330349103e20785f4834b07344de81a50d26198a42ec71f0ea60ac43c047ab88561eaa42cc5c311411f060a187c0909f1c4c511884913811fc617d89ed0fe22122093c1270bb921260a189be907b26f44dd48158aaa0be2407c05f023d1fde01f81cc8fe325d449047ef80421c4a207c9ed05f6049c20747ed943a0f1a3f4c3db04f1036e06d811101591f9e199894e8fc710244a747c98b82230a1fcc2f50bda0fe23e0c1470c711ef60148326816f02dc4d047b78a4e15c206ec3cd01ba0faa3d8c03f09ba073a3d5c51b0bc51e7610484a687f31e743c98791084e0124379879307f225521e3c8f904e6108c4d743c5878a0f1c08747a588f6125a3cec79d0fae1efc38d8027068b0d143be479d809227ac37f87c3017224bc13985c71282161412e825f084610ac13c88b111060084245871311ea1a3c32d84fb031a17cc4ed89768f1317040d888228907100c49786fc8093120c3cd80490ee21f9c39282590fa609cc502891f06d20ae44c3476d8eb20ac43924369803a1b8c04f83688eab13f42f2436985f20bec493808903fa0da2241c4830f2601243b485c7058a1f0c07185f311160bec0448201131617723a3c2b10e811bee26188cc851f0fdc268828e8c7702cc31d45f7872e0e542fb46c3815e200232ec321093d12be06b83e880b702fc02d426d828a2afa02dc26d00b5120e24184af00920b1432e405b81a6016a351c4b9096605ec4fe468d81161772171c08905c51a163a983110e9119764f587668caf0b1415f875a80b70f3402d43138312292413882790626097412f8642820b09c413c825d04be2862024c049020a1f7a179c99313cd041602487250eb21f9c213884d020907c612f8ac6820b0ac43c3404983e2012417981050dbe195a082c2f302090cf644c87e4820b07c4024871d0b860412179c1f1053a012417981f10092170c082833c85e7170417986578362170414e80d90cae2104473884b08fe0c1a1cdc32b1159041614e8105017e0a7406c81050cae212c060830685e700c4019807700f222d41cd82f28caf03643d54647868a1c6a301c10b0e550f4e524849083e307c41e98792873b0e7438e43d38e721f0c07187510e3a0f4c1b845b5815e06522bec1890d6d04162e180d90f5602440838333009e22f2048c5c301b2041c0828091026107c64f581f10f2115d61be8316861f203438741f183e227ac18742e3811a115a0f8c9eb0e3627ac1a2419592222582085c1f10e1103fe2d288bd0269012607f810b032a01243cd424d82de12a2024c40b0666036414e872505c60a742e180d910961b9c024815b0d6201340a8810100f605044e284d481ff03fc3c981950216036412644b58c42198c0d1424d853a170c205884b06660934057880d0efe099438e8575017e1b5a126c29d0b86212c02486d7009a04040a089c30efe27141c740ff82160a740ca80ff0da6093421b85c301b2102c425833307e229e42d283090aea1c42126c0d901fe042c14e85c31096093415b88b5051a0a440d682690d8a1c440a8c04d0182056c080815100fd09360ca840b0666042c2fa85cf0ee61c4414e85c304ca29bc42e838f05ca01fc425815b0aea093207fc0d9081612d438d857d086e065419984b501fe042a013c25b04e609c400e825b057e173c15489c3004e0be207fc29d0b860fc442585a503c603fa2bec4b50afa1c6a2d5c87904e515f60ca8333096a15f4085415b80a6056c080457d853a170c42581e301fe09944f0877c8af305444b64575818203fa024c269009112d620584b489ab22d4532828c896b03642e1819502160fcc25a84d5015e15e41328575057e1c3a2bcc19502160a7426a80af01b2170c1f98291056e15d6199857307be09cc17d845110f115ce1e1857d12b60fc226ac195021612d406c829d09aa09a413382650d821c3c02682bf09751356085829d01b2170c148829303520adc0ca8333009212d4360804d0977223408044b581b20ccc14e84b505c702bc05f80c10976099c13282e28977170c53782910526)) (q (ReplayFast.packedGroup 6 0x21dc49085d904b60e2206fc21105f6051c0a082f9088218442a883330b7a250420e880908ce0ee410181f901be0fc42d2859d0796230429f8372840718ac28f867283fb29b42bd846d08e6179c45a85e4812f0ff404b821105f6050c10882f912861d8c3b78177844e0f8204bc09701c3250c38640978c22110432b81410c7a025c22086110bb2177c43588c105d6038204bc611088207f410185c50bae175430081770d9e1b3440e809682ef08440bb8a85111a18f2101c1fd08820bd42fc88c102ee14fc2a286cf05e21a7c09b863d0eda1b320fec86b06460e240bbc5cd042209842d8828104fe26e415482a703fa29b4063820302ee0d7433641fd84c216c41ff8211050209fc4dc82fb05f2031c07281fd028e1f04317864d0ba60aa408783c5082e0f7a04bc63d0772025c2b6476d879629c232bc21105f517e610882f50ef2195c3bf82fb05f205040a185f90f0a1844460876d10d6087c09b87ff0da11db62dd84410c0a1c3c29f863d0eea27643d146578422202a31ec431136d038629f80e08bf302745368a1e8bef21ac3a84597898e129a2a6c77f05721da2286c50d043215321b9c3730022222a108c949016e08442c9c787016e1db21c6ca7d017209cc12d839d0efd084605c838d04f602dc1ff827311f215fc12d825d04be10ac44e855310fa1794010848b0c42000c47a86790cc219fc1698319041207fc108818c8aa704944d6449194da10d21c6c38d07fb250c1fe438d87fe0adc4a18763017209cc47c857f04ba097c20e842308561c3444e887d0bca0604010830d091614443f684350ed61dbc3a084f912ce18441c68a5d0d990ce625684a706720cb21feca7d0ed10fe60a08996864717542eb86cd06461c321c4ca850e1e0c8e30884410c160e242a0803106450e261dc84310c16119c2a2869e864711042c9859d10ce2a4a108c4dd0fed071654c82fc813b10ac04e40b78b5a02dc17d814305f202240da85c711fe220c2f98423085608044f140b78b5a0ffc44188ff0856108c2e382c7059206d41fc844d016e051c05c88290c7a13ec354898f0be106ee3f7889c816f16b40da80b9016d06d62e3898882f311bc24840b787fe23fc215888305fa03ec04282c7059221e42e3867312ee02dc1fe81c7038a1a044fd882914ae13f427f898d063217e40bc41a587121ef2085c597058a154c2d681a50452021c08588ff083a108c2158883042214442d685c713120afc15b8879090a06d43a186b7081203642e184fb0be210dc06e894f07d62854199858f04d506d62d685c7131221e4242826501b2170c14b81b514b217dc3f141b584ca03642e182970066102428884850cae03744a7872f03760ccc2c7859d0796222438581ef036a169c19187188caf26242fbc437116e17c20ddc15f04ca03642e1829700661024450894f08c60ccc1e081bb00fd117622e87768aa7042c2d68229034a154c2fb45978b8e165c47f842b0846171c2d68879010e12142f988b7110517de2d688ff083a23dc17d8437028225622a9c2290216021c2d681a5114613ac20685c710f2121447f84230856262444185530bee195a2a9c2c5081a171c43c85530b5a262424285f781b2170c35b851109f213ec2f8843707d61dec18e88888b2f16b44c442298df2230c11444f5863a22c2093c2b10ef9021e043810b089a171c2d685f711ee17cc09382f8878f108c4ee431390c61e12093c201024d08a62d683c6810f021c085c5ad07f1021e15f885d010e230c16282bf056e042c3be876704520e3c39b8105831204141e94229871e2a82085c2c5042216b40d282bf02161d0c11484bf0986134c3c1872b03620a7412288f084531c3c47f83130e560a7442a410b856e0e3c11484d3021508a615b838f0b8e11342d685e50a3614544c488ff084608a2189c1890fd20f4a114c2c705920c4c15888a50dca08a43844313858e0b244e487270faa08a61148892810f0afc42e82c5010e08462a98656810f0afc15b80870dfa1df43d987b906260e3c39b4087858e0b2415f82b7118608443bc877709a20fec18885c711fe29b42f2842b0a2a20a41e98081010e1cac19580d9053a165c26a411593121a4c4c8811487a706241e942118b5a06942d68879089a0b242e38a57110623fc4c487ab0a22108c34986a5042210e408a42118b5a171c4c486930d4a2884040821088bb0ac43a4421189420ccc2e38265089a0b2415b85ad0872170c1c7859701b21f8c2f884f5052e14bc019845d042201fa461c2bf11771bc437682b10dd11ee613284c309a613443dc8a4d0e6122de27d86b6916b10ac35b48b18a4a127a1d5c88311fe0dfc20983aa915b11cc252451f944e12dc0588a1a871b0ee4294838c88f711ec28f4893858e0b2444982fc914713ac027832114fd228606a886c912f12dc138489387c6073a448c5c103620a5a445c0090026169a440c5ad034921e62d685510349049e17d82f90112049a03ac26500e9214e2de88528feb13a43fa457787ee235a177c5bb05dd15ce2bb8572896316f4258468d87221a3223fc00508fd21de2de88ea823b16ec08e407594de01d20a8c00502a1214e14e8852909f17044e948278b82242a40ac59914d51fd620588da80a313a402840db84d2036a371c0250dc51fc601289268b2f10242cb40dd8b860372241c44d0905) (q (ReplayFast.packedGroup 6 0xd3c02046cf90460102366c815008113de27b80408d97239c02044b189620102356c6ad00811b1e42880408d871f34020411d823a01020dcc1b90081173e40f80408b831fd4020405180a201022dfc9350081015e02b804083df07bc02045b98f42010216fc2df0081153e4bd80408a9729040204547947a01022a1c78f008115064be80408a7b24fc02044f38a8e0102110c2210081126624c804089d3249402044e7913e01020dbc1b7008106be0d78040835706ac020433186620102272c5430081138e2a5804089c314f40204481890201020d8c1b10081137e2dc8040897316fc02044b389ce010223cc4e300810ea6274804086671704020427589c2010210bc4e5008106f6250821682c712840de412389720102085c4b30081030e2a0804080f311e402040358942153a019c4a109e500be2508332801b137c020400590c60012005c3a90ac500160068005001600cc369802f0d8100ce0068005001620b401985b10db20ae4401880d06d21b8c018c12305f500be061807902c6003400580050d9220b40198035005e1b6401889430fd21b1c080829f0f061b2a061c6c3006501e6019825900660034002800b0dae1b6413982710d821aac15982b10d8a1b344164077816a09d2037c4270d9100d61f980330b6201e403b806f006a00bc00680050062002c36483f707fe1b7c36383e9086e110437388f70eea0b1436886d302d2040c42a80c280671b3c01985bd0dce219c006800b000a042c2e786c482170034002800b10561b02019c8670b9a1b3c01a800d000a002c36480330d8a000c363810b0d62209436f829388821f8a019c0250d9e00d4019803110d61b1c14d8293051a169415b82dd0fb60fc2435c00d00160014364894910cf01dc03780790da2218e006800500161b0442ac2b10d5520ae15986aa8fb7258c37347cb8f06061c13847838b9a200c2f281830c01010602087830b9a096c01287cb04e61f6c2f285e704e202ec1e889d50c0120762e6825b14a2179405d8271030a18021f1c3e305f9143e11c850e8b9f0afc103c5cf04b6009440682071005197612d865d04e1202612d880d1006201e15f88068c1b016406c860d108617fa403c5cf040d1ffe0cd849c8f2f109c3cb47f9804a096c42685cd100610a42108a1d0b0e0d840ba84768fdf089c17b88bf1422108409788288fdb0fdc46747e9817621f401082788f7b016414f81e68f73033434747b7841a158a306c40b0c191e960268a6884a306a412842f384b60aaa096ca2d05e503d6139825d04f2052c07a80fb05f60bf409680850036201a3cbc51711a91dee2e584210bc51dd62e7882a88b70b5c2ec89f6864705dc22d83228edb16ec3034585853a099c0d4858510a51c8614e80d104d2056c42946cd804a0ae450283688d47173415c82610b621a8a35fc2610d47048448f836904e51a7e001810a8c03203412d85e706fe009424883d10c010106020872087c70be40e481cf024a08241f1425584b6173412a464d819a289a320c64103422a2a047c745011e1e4c3c882b10c99180627e85868abf060c12e827084d702c42af408f8c021e340478181030e060c3a282b10ee6173413585e50a32144c3c8849183e21242135c74505621dcc13587970e8a0ac43b985cd04b600943c6880d0f22179c0fe868387a2161a135c7450f2a1e6429385cd04b61e34135858b0f22207c3cd88ff084610ac2f282730d6e0f4427e827e8c030624047c08f0c0119b612d89210cbb173412d8025109a295c2f2837f0d22121c32bc4150b0d19364af87728a0b11e445943ed89de197209cc419027109fe012825b0b9e161a069c3cd01a60fb2065c28304fe04b40654207840e007443d82a90be614140b880a10f51192e0dd82708c7b09cc12c87408c5f160c139403d807a08b611681cc8c4f1504539460190061dca1d5c5c70b5a23dc2f982f9110615541d545f9824a0f8a2efc5311159174e012825b0b9a257c401880d0bca062c0c28643090e0e0a168c5170a45081e16882a7040e17ca2c9c5b90ff1148e54385e4884b13b43db42538b7a139c129441f8b721a8a20dc5d7083501f62e6807c87fb1734153812105f207ec33943e182ce17fc02443c58312073a1c6c12510350e261cb86bf0a7103b617d80ed0dc50e0e052858686e7148c3d2434984d225aa128c19103bd05e634785cb1461037e0b7861c819b062c52240b7884a107c1ed8178812f0944122800b000a00343554003800602dc490825b0b25000e06f83ff0b52025c242827b017224844a0865704ba097c2158143113a21f4010862d0c4e000c341864b0cc2033418c40958a82139c12880950add08462de807f0eca152c30341f987e20d2419941bb84b2096c3ad40df871a025c10880df01720ffc49082f90afe097412f82fb113a21f42f280210376122c47a865b031a08ac11287cf1091037e06f80b907fe24842bf825b113a21f42f2818109161444135885c81bf037c19a80b907fe248447c857f04ba097c215889d03f221f2191c61112b907e62f280210916283a0bbc611077a11041c140df84f6037c0fc821105f6050c17c87af02ee1eea0fcc21105f6050c05c892114a2097412f887f113a008431388f50c96196c066c0cd1156063206fc21105f6050c220861104220bec4a08141083a202406f86d90eca) (ReplayFast.packedGroup 6 0x12222dc465009111162308048888711ac024416782ce01220b5c16b0091054e0a9804882af055c024415982b2012221ec43d009110be217804882d305a4024440988120122203c4070091103620680488883117c02443c1878201221dfc3bf00910ef61de8048887f110c0244431888a0122200c43f00910ee6220804887670ee4024438b8862012219fc3b300910cee308804882bf057c024416182c2012218fc61700910a4e30a804884630e2c50541c380260044004867c824712e41988122823b047426b81c30e6605dc4e585110e961efc1c9839107f60cec186831109321f1a08ec2930092070c39981770f9e12cc21687d3018618443fe823105c21e3408e84aa8463184406184410c15071e268869483870cd41c9839109ba0c7c37c8401067e0cec18687bf06221f1c0e1836b0091070e0bb8025036a1f4c0e188030ef2116c2ec878d0b9e08c43e741c3888210240bb80250302071c0e184930e5e031406c88e50ec5124e03c83970722163c2ce849d0b9e14442b087ce885b00940da440187f61efa191c1b50fa50c7e26e831e852710042ca41778f7e05dc1bc804882ef11340bb846d0f8e11d42bd858306461e34149835b06ae09c4139801d031a196c33088f50d3a02cc21685e686471d2c159871682f32004138801d031905de01281770f8e130c0bc4177804a05dc3e784c702f105de2918733072e0e4c0128179095a13240ce87af036a1f4c24981770df21efc00183230f19124e02484930df2100c0248595939a109c3df4493892609143a541138226112406b813e89270164417874a82ef13b42068059111e05dc3e9854d0f1a093c41b84930f79153634f87be82ef0ef430888750e6a05da291c025099605e2149c4cb004a05e414984ab8df2000c3df431f880a2742149c31f0f9e1d2c2658393004a0e5c25581a10ec615ec1ca85f10fa610ec0248523005e0a4a291c6110a4e0ef420684eb0ae2143c3278735088a11a221dc7bf06f30fdc1b5c42713990c7e2658231872e0e44115856282f30e4c1cb84a480c7100c0a5899f05fa018c2f585e708b20c7c2e583790ab61ada031c14b0806267c17e880b03fe10a421080f50c520d8435486770462018c21d82e281eb100c1b584210852052c4cf82fd101603d40bc87ef143e02d431a80450719128621084290806052c4cf826b000613e43be88030ff60e763dc86b686e3022433a88490465019e07c888500ce018c1c682fb04650cf628b81890a450cbe0f8891f14da027450e8ac084ab286c25b80bb126d090e12d87ca80931c743eb875106e2096c02487390f861f2a11ac243046a01fa07ec5ff035a03f442140498e3a1d4402482b30f2505f628b80cd0a4500c612c8025123e09cc018828082c7247c0c2801d14ae190c2f5842b092101261ce8048810303443a340498efe173440f86ff0f860094024829d0ed2153435f404985ea05f430d877f0b9a1794288817d067a1f8401287e501021d44121823500fe088c197881f0dfe1dfc17a80490b2a07d417c8769056e035414681d902c5020640f86ff0efe17340be833d0fc21f942f385e506fe144419787c30f6a11e404081dd00a612843b4854d04c201f2040c5af0fca0bd440f86ff00921dfc2e6833d0fc228742f3841d0bca0dfc288832f0ea21f0c0ce881d035a1284040807104b6203412a8121015e0aec4b2871d082215e402e872112f1128617a85af009216142de87e50ea2165442987650b46167c1348607093a1b5c2508a2e903b1dfc3b4854d158516563bf87c30b2216523dac77f05ea1f0c0ef81e700a6058c2c880250092165612a88530a99058e2ca8505092e16bc2cd85a308fa01244298a0102c505f63bf85cd103e1bfc2f28511065e1d443e182450e3a209c3da865d0fc2215c276804d128a077c193836700c205f232ec81d0cb9209e2788a6082fb05f40fb432f865e1dfa411c269156919b63368802862f133428b800305a217940c581850af61234135831f06f60c5a40fc0030fad205619988328feb13bc45447e78af204023f1c20d0a7117a61e885e88b27003403c85928fb7137c06186068f9b0cc406947c9818618123e2c5ff02110bc630386050ad2026409e82e904261d9417847a185b20c0a34cc69907591b8e06a828c86d30a74371403180620da2306c63b017611ba14bc333052d0016002860c8647001419143e1800a0f822bcc0050af1025600280948423001410846d3800a1b4a1a8c00506a117fe00285fe85df0014177411d800a047202bc00500ad1e3e00287c4852b001414a43bb800a0eea2a1c0050a85169e00285a6846f001411b4305800a0c12185c00506150db6002836c8f070014422436f800a0dba184c00506110d9600283648e5f001439742d9800a0b623b2c0050ec90ba600282e885c30014170474d800a1d32327c0050c9d08560028214847f001411f4133800a04ca39ac0050e6901fe002807e8eeb03fc06c829b0045189e19689a48a1b000c364431f94ae09ac43985e70bd609c403b85cb030a2a3209ac5c3026a0364204831e8943128428640418c4e010220fc41f00811416282804084a7094c02045938b2601020fcc4a103f1025604a80408423084402046e791220102371c7c900811b7e41d80408db312843f346d3909e0102368c82700810d461a88040869f))))) (q (q (q (ReplayFast.packedGroup 6 0xdfc03e82b90ece0aec15b841d0b9a048450e82731006007448e87df05fa022c4da814706c20e4420a83b08117050438d874f003a02bc3ee877d04b6009437e81390e6e060c32180a50142161c17981e90cde01b404580830947128c2b141398b7a0a74390850b0d4204e440786c8892b058403f4449892a0e042b340998186143c04c844900fd174e15e8a02870f030c27b416b8b5a23da0acc64f0ad904b60ac816b00fd019e20882f500ce0afc2e9406788221f743ef85d70bbe019c09484010e9e1f743ec852704b62654135880d100606042e685e70ff60dfc09583870e6e0adc15c84ed11f61822094c74f04b6052c13980b1132a0bec40187fb025a0ae409445df8bae148c3ed8a890801019e12d802501c6130c23684e10906052c139827105fa02c405a8189030a293c066899505f610b433a82b9010a019a2eec2c501d9174e2e387911106179c1bf85c70b5a0bec17c80890be6262c27d820106f1173e1de83528b7f0f0402445958a521484370449383ea0bec04483fc8497182c2de87650c0a27c412585d70dc1107e278849287d316ec1dc860882531d9c2f68737048a06042a8841f07d21df412d85cd0a9a1bf4241814b1016179c13982fd05760af42108429016210b4028808501f213fc09482f28a9b16f42c2829d03ce013402986c90eca09a43a6441f8e6e13b43ec851500c6174c2a6412b803a060c20f84ff05e60a9c09580a10c4915f6327874e874728743bd83a28a9f0094066848704be161c052827287071d3c38d89f50f220ac408e4177866605da101c35d086a11dc1c14127804a049c043854f0405049e47f84850b8e00942be871b0bea0afc093457d8b8e104c2f2829b86fe0a6a101c5c705f20bec04482011316080a2a7c2bf0a9b1df41f4c2b10e350a6e27d836a836f191c3be406b881a0364273833107d206dc035405581b20a6c0b481090eea015416c88b88a971064225452389be1f22284c68106510e7619d82230c9e0be4218896e80a301441ce437180a20dc2197c051065d090e028824280630144018416380a2058a272c0510cb91386028866c862f014418b44db80a21832101c051040512b602887ec892301443fc446f80a21a8a235c0510c010f8e02883e2825b0144096446980a21242233c0510bf10ff602883fc80fb014403e41fd80a207f205bc051016d10d60288434887b01443e0443b80a22122216c0510ce5107e028857c880f014454543cb80a211ba136c05104d9009e0288026872f01442ee439580a229da1c9c051143d0e460288a22870f014432942cb80a20b2a1c2c05112ed0de6028882886d7014435b436180a21a421aec05106c10d6e028861e86af0144314435180a21a4a1a7c05111d10d36028863880db0144036432d80a218da194c0510d1d0c96028862a8647014436e42a380a21d7a10ec05111b1085602888d2838f014433d41c38766110a0dac27104b61c3a0bbc1b10d9d04ce38d89210dd104762d688090ef9019637680030e89015e02886a70d4a1a1c349832d0bbd01460bb80510f8e173c02880650f7e04741f983f707f61ebc1988217077a015c1a98329070a0e1c22284430ace15c421f8214823b01443e387bf07260e4408e81c70f5d047608e81b50f7d047609981c3023a1eba0e1c0510f8e119c3df413387260e441868595026612fc10b89ee8267014403287bf02660c94194821d038615bc151840d0df2000c3c682490e950a8e1988352838714240e1421d80ca159c27081c3838610f41e584b9066206e620383e6826701443e380650f7e0e141c385670ae2139423487af080e110c0998444836b0dac1de4057842e1efc1fb8056823b16541de821700d30cc4203834c80af0cc420383bd0699014626d811d0e661efc03486f900061e3413a84b90662139c02b81ab0ec610ec20381b50fa613cc1dc83e707960f341848051038506d62d881b4823b10b403486f9066212e40df87bf00061e341ff8275072e0e440dc84f30f9e13641b5855d080e0ee428883e711120f2c18e81c280d31efc13a833109ce01e42a7821d00d20de4035c40b087e01fc15183bf06a501a620583310f7e0e541c885bf01ae01fc1518353077e109c1fb845280cb1efc1ae835b06ae01ac0348065023a0fcc1fb83ff07f61be43d78323077216ec20f89c702ee0cc41a78350883f1efc08e83f706460cec2e7432386461e342a687d286471efc08e83f707f61ebc2358322823b148c2ca811d06470a4c191411d86ba0194035835706b601a429185950c221f3c25689c7023a1ebc3df878d0c32000c37c840d0c2a0ee42dd817706620d464ff85bb06620d4413a807909e60f9c20f854b092e126c1e58387002518563df80030df20d74032806b06ae0d6c03484ad138e05dc1a74523823a1ebc3df836b08d716bc19885b10ec616b43e987bf080e148c149894f08d5184619d83228b9f12b43e7456189a60f4a256c397072212b2291c5ad07721f4a26dc11d0f5d10b621687d2895b145c266855c895716ec1dc89f089270ef42b8446b8f1a000c37c446987f6119e1c98391038d0d8e1c98640853f0bd41b1409580e2025207ec29f01f900f626d803c88cb102c3e64005853600121f0c07307c111362768916886711342194463889a186a225c44d08950126234804888c3118c024445f88ce) (ReplayFast.packedGroup 6 0x520aac015053a05ec0aa885a826b0b6c371406f853a01ba07ec01503aa03f409a818f805603640194135802a1b240c7874e81fb0a74420406f90861f12019c29d108617fc080402d802a0a740e9805305b20a3200ac02d053a00cc0ce801500e216bc03780fd000a22e43dd82b7098e076207ec071099201bc01680fd026a0a740eb8101015e0424019819d002a102445c82b70aee16bc0ec87dc80df03f409a829d03ae0404057810900de076a016c0fd026a0a740eb8101015e0424037802d03b710242bb87de805b0a74038802d01fa00cc09a81d702120404127882706060b540f384ed05160adc05781e303b615dc3d941e3853a03f409a81d7081204220edc02f015e0fcc0ed85770fb1076e236857311ba09fc3be41d98a66260c43841d7806603f4016829d00a6075c3d041ab80b210340844135806606b4016813482ab1e3c17f86e2826b0354144889b00fd03f61b480fc80df00b400a885305ba226a019c015053a2162016c015053a0c0445c4015853a168c2c88265002a01bc0ee81e701fa0a1c1428109020200b4019849d0a2204d42f285cd0ef904d609a8408806701c414e8033015e15dc133815480670a9c206803282ab078c38d4135815e15da037c0150b3e16642c885a3053a1e3c14a815505b603540ec810100de00b424d8134805b00b41dd41358476090417a88310ea61d3c17788f3052501be3c78155002a0a7406a81010b320a540ec82410b22168c038806f005a126c3ac85b30b320a540ce824105ea20c43a984c100e101be120826704d21aaa00ac599002a075c14a401584d2099c026805305b20994416829d002a0a9c2e6806f0bcd00561348267009a0994416836506da0dbc1dd85910b4600542e688990d7a1b0424e82b30a5901c614e81b10da601c40ee8053035501c6369829d00e2014c0ed86cd0a8501c60d8829d10b206ac0b28071053a1694134826701b21b2c08082dd005622f41b6813483570b6406c86ca808f011c3ee415782ce055c03f404f87ee109c0334047862622043f981ab0ede16f4001870512be10241dc80d907d61674001870503561dbc06c88810fe616f44af840907720fac2d2894f09421c8c0af8491002a03040818047009e1d9401784b089431c8c44087f300061c1405f872104861cf2248c16d0b9a096c13980bb08d61fea240c3b907ea1d941f443f582ce0efc02443b785d20fa20d5c75708de06aa06dc25904e2062c0c289231002295c0018a6d03e2036a0d5c78505621c8a091c4810356048a1dac3bd08850af615e870e87630ef42b3408f811e1c421b4c23b0bfd0d060cc87f4863f1e5438f82b30ea50afe03c8496857b0ab438542a7863e05a4181424b858a00c2116c29903622052108c3b3064d07ee3ac82ad0f0d07d629384f682c7032419282150d0e189a094c03b0459049e1de815f081a110a07ac2b71251036e19181628133034405f815b01b601fa010c021003e09e204ac0c1017e1ac2033c1f114da179c48385eb10e617241be805104e1009e3be8067004e1f7408e87df012a1cdc11582fd13260be440182bd030e060c04c81470721026604a8737004a009c3ee84d91192200c0c1818704560be415e825b03ea264c40682fd0132020c321883d0b9a287405286670c7e161a04cc325096e02942488396812b137c04a86fd01320adc15c876703620a741b486cb0d42167c13480d50d920edc108409985f2200c111818100621d9c0d8829d0b0a0774029804d1026214a04ac1bf004e1f744ca880304d6060404582b7057602543ec8a1d0ff6213428880f50a0a162c1f44095819a10ec4e083248117173412d82a705f20bec401880d04d607ec0b8843b003a2012013c08b004e11bc3b380950dfa177c3a780990b2a0e1c39b4095812a1cdc3a780998186096c12580990a4e04a204cc099001a229a045c1270fbe030c23787670e9e092c20082bf011617541d986e081171654045824a857f030c2a38211078215f43a785950ad9025612981b1053a168c04a86d0824f17342a88025057e17cc093874e8273181c1e08764825323243ec40a18a7e27c4045c43102b1019e04585510efa096c03382731326200c46481830b9a21343fd837f02560d7c20b851d05e61acc33481e880cf022c3be825b004a1cdc05087d908da09cc401801d030a019c3d981290272201c3ef41398e6e02843ec85ed09ca295c03141298efa096c0128643014a17342c340678efa1d3c12284f100ce1bf404383410fbd019e278877d0e9e09142a880e300ce16542b8841f07420ed4241814b08b2128437040a1814204e41d8874f0a4e107c0948027804e1f7a1d8c1390e36028427686fd00b20ec43ef82bf07ea00c43b343f5853a0fd43d281e50d92078c0d680d10fcd0ec637e805909da1c6c1d882b90ece153414e83f503321b240f187208763200c37e805909da06040f0854d033a1fc43b34341900606041d84139814213b412d87b3099209cc401818102721bf41a087df0763153423787668683096c01288068273096c13987b309da1544480874f00ce149c22684250ad20c341d0838106821b84077853f13861f7a050c2450e9d022e3be825b0fba09cc0128803003a173442687fb113204841bf807d0576022c115822f05460cb420a865b0979022e3be87dd098e096c01287fb109a)) (q (ReplayFast.packedGroup 6 0x1c9c11581a1081d045e08b813b8e9e04de1fb8050826b01443a7413187d2046e1fa82e8822f041c3a180010e82092c3858759085e100408b41098a061402083c00108de1d02043c003010d02460c88090820324ac3a780010e8201441eb880081ff0b3c10340ef88c2057c38540db8e9e02961fd805080f70ee430540558a120c62028c055017202cc05d80010e8209642d8805104e2179c0338a6d0b92027407f4051820201541e880ef0e1602cc05d80010e8209641388757084610ac2d8807b0e8617343fd858709fa014203dc0010e8209641388427055e1d1405280db049618743ac816f0bb201ec3f84101884610ac02a80b3017602e4000874104b216c41388a1d01ff10d419480fd82de192406540ef80aa03bc1e8842b084600043a0892300aa02cc05d825901fa225c06c40fd80021d0412c85b10b0e087413881830eaa080a077c0010e82015405d825900ce179c13885c90306027423440d98b92172c1944019803200740e540bd84c62ab202bc057087102de2d884cb104101ee15b83e880ab18f4000c07b0e9e00041f983ff07ee015203dc0010e9e1fa405b827304b601ea05bc0010e9e02e438586ed055e00143a187270b9a1794401818308d5020e13587a880f71d0c157870a800300043ab808300f602963a78745084e1a7c19d875880f7020c3a7807b0e8a109c34f875904861d0c17385d90bed020e3a280010e9e02943a480830dda1d5c34f80670eb20fcc1fb833b01b20ee44f28480814b0fec03340838e8a000c3a7404393b60e42000c07b0e8a26c426c8001039e061c4d481cd041226f413d89a9132e04943a7869f03e2188433c824305a500063a2802500f626a44cb81251362136405b808301fa21e44f68385065a01b431a86451436195400c80ef029e1c4c05e80430002029441c856509f614cc2f784770b0d03f603d8745132e020c4d481251362136413d8101038e082410681c9134e060c07e826b133200fc310869881fb1d1403d89b109b226a44cb8083024a09ec08081c7041207240c189a701fe010c31980fd0c4103fe03d8745136213644d489970106049413d8101038e08240e4820d107203fc32c814e82031d1403d8997010626a4092899310060c9407fc4b701fb07c43a740b780f61d1413d818909a6232405b89b1078a133c1e9899704e226a4010812501061c4c1048385038d02de03d84d3031202dc040807b09a606241e9827907b20f6c03340b7816e01ec2698189090a0cd407e8685148d03f62698104816f01ec3a284d30312000c05b83d313b602041388021080a00fc3d8825d0e2608941b8839110360bea05bc33d00f502b623684a7149e082417c40a9813214e204dc33b09d10266106820105f1025625284a90416068a03dc07b00cb01943a7409384d612d412e8a36812306643554075853a0ccc23c81b1104601d42dc8092810309c4523848f04ba097c010857480f7008c39340738752048a02ac3fb0dda01543a4407181520f22019c5150a360142016c4f100b210342e74023853a03642e1884b00e601ec15b8023081600b401781b1108221641838257009a09cc05784ba805b00cc03d8269053a21040d68071015e06c406c85c3012a0fc421b82b700e616ac016403380f603642e1809507e204f4040829d109600cc1b6844b0d821d1c3b2882d02b602bc406403381b201cc14e804d0066054404c814102021c6c057869f01221c92019c04d00f601cc14e80e3035a0bb410981dd0332021c019409980e6271403d40958b4a163c1e685c3053a0364425859d0b4e21640d68151009a01ec15b807305f60504080871b015e1a7c0198091901a1d1c387402380f6008c0a089c500e5008e03d80d9053a0424011805900a603fc42c81ad0362025403f408180f6170c06c829d0812020407f8859035a06c4048813100fe06ac04ac13d0db10246029816702110206204807b0b86036414e802308fe059c142813080f7170c06c829d1172169403d840901fe0fac011843f02ce135203dc0d9053a0a340d6838f0b860d24425807b0d92054438d407b80f605444af882c80f7257c3874073853a170c06c884b000a01cc03d86c501821c4203dc00500e602fc3884073853a170c06c884b000a01cc362826910820d2404881ad0362102c017807080e700142e180d9053a005c0268101020e0fcc204840b0f161e44040807300f606b409884d504ae084c0ee81e50302066425f879506220a3c13b863b016d020600280d9053a05443884071853a024420480d9079a02640568a79026e10642a58747023501be1e0809a80670a7439280d90b86212c3588095043500b6134802d10a61c94134829d10b20f340d68098805b16bc02980d1053a00b41f08101017e1c92016c053053a020401980d104d20a742de802d052100ce05780bf061d00b615b84ba805701345314015853a099c0d4819112e209441078097048a035409d828d0b120b9423d81f2800b001406c802c800b0054038829d01fa04d400280d90b862164420802f006601bc146884b0b4a0fc4015840905ba0db422540fd81b2055414e81ad0bfe042401980fd05aa0b740d685ff03520a7c15a809511fe109c20441558066055400a802b015e06a40c0826904ca21844164155853a22e207ec0fd02aa05ec36480d1006602fc38d417b831e) (q (ReplayFast.packedGroup 6 0x776099871104ca1a7c39282e7000622e437441db8bc2108c21585af0fd209640f8880103b3087434141d788021c62099c2bd0b9a096c099882502d2203405d88030b9a1fec01f846b03061c220eac175079618720e1c4090385074e006853c8257096c3fd85cd109a04ac40141cb8fbe000c3cd81fb12921f7a0adca3304b61734401880d109a04ac3fd40f984d61934056c395144a0362054c6f700061eca051c25b004a161c28382f2812f130c236848d0bd617941bd80d8811306240c2818b08da130c012825f0e26188433a86bb0cc6025c17c82fb149e022452140978fc6025c2534021804a130c52b846d123e221c423827904e2146c010825d01461c4c23486210d76190c04080a9080a02b40ad84a7087a0cdc04982fb01f20e344ed83628057004c01541ad8a7e066c06d856d078217542a8860701420adc17482f905f606ec04483fd00621d6a0d5c75d03431d9c00186ee80570044004850d0da900060158000833f07d4000419b873a00020c9c3870001058e11a800082bb07bc0004149884a000209dc373000104a622680008213057400040ef83d60002075c2390001017e02f800081d307dc000406180c20002072c52b0001036e2908000817b066c00040b7848a0002046c3fb157501ee24c8000807700ec391405d80ba0002038c0470f3100fe14f80008077011c0d48798807307b4000401980f6257c00c85b10342038c05e40198b62132c0d0807b04c2204416682830f3e067c463809f00321c1c20185cd01ca00e4038844f007e178c27d83890076023413e4071816e116406d86a70d4a10a4213807101dd0396072880c807f06840948557074a03a200cc8c7032616c426581a100f6098440882cd056e0a0c0cf88c7013e14bc20180190c1610dc0a4803983420b3422b8377035604ec036832d0cee1a5c1d7803f13bd006603d84030b62068413082830996031440882b7033e231c152809f0a5e042421b85bb0f12183c2cd858b0b3a20d41f881f9011e0cac01783430c2612a426283350b0211d40758019007600e40b1401981f6072c00c81810252126c3f540eb8806050407280eb08a2188c1ef81cb08661f640c08230821301ec20185b10342098440882cd0506067c463814908aa109c2658261102201ec20181ab06ee11542d881a1154e067c04f8421021106ae01d82e304f90426166826105960de41e481088293023c201809f0342132c0a480eb00da073433b82330a62155c2aa800108a60acc3bd8429114904ee0d0812908ae28442ab80e9934e058a05ec80d1006061c0c180bc80f7090c130881103421e7c04f807b10be03a203dc26110220adc463852f0f220a4c03d4127800208dc0ae40e9857221a2073c64f000103261de84eb0ae1031e1f78711024e1e2a05bc7d108ad006607380e5003209f40ff8214813f027c0d084cb04b2248c49485b704e6032406380e701ca03a413e81cb016e04ec2f381ff096e11cc2f2837f064a1ad4094851c83530acc000409f835209640d084cb0b6e09cc04f80b7003211d40fe8642835309640d084cb0b6e09cc04f80b7003228742bd84750c86179c2158468817b02f432141a384521bca050c0a10001066613082b9092504ae214812a832f14a400041938de6000415986e8831f1494224417f86760ee4291417b862a16343d541678b8e14d416383aa80ab149c000401f94da179c2f58907048e17241be801f00a9056e2d786fa82730ef409c415982b200020aac14102ae0bec2a289b282a30d44345414f832600020a6c01300120044183413d832e000209dc5af130504e60ab8048826f0ac40004135928a0002098c7ff0001048e21b83a108bd046e2ec82d70c0d045e1248000814314fc09c80a082270ab400040a18a420282083c11b0c110406120800081df04241a840db88b2104c22b40d7828a05341a640a5841a1e7204bc209034501a62a384df018615a411f82f080cb054c24a405b877a0842000c70b000204043a240378b8e220c28a851b04e223fc2a784870cae0ca2000c0010e8200dc1258758806f00dc3a981070e8600043a082f50bb20194034805b05860b0404b875708c6145c266876d0a5e0e8c2ae4097820e1d0c385813501b61d24034813708061bb403280370ea600043a085b11002247c00e81810faa061427880590c8602f40ce81e1047a025c2bc81128123145c2668a2880d31d3c03281070e86176409a80370ea60fa419d87570a2e13342f2857b0bd60f542464065856e016e00080310e8101462ec833b077204c201bc2f500ca04ec08b81070e861d3c05280510e920fcc02d803711021d6403487a70e1616ec1dc85d902be11841df82e90c1e152403f80d710d901a63a78051027600dc44087590772016c1f980a50e920cfc07740378e9e01441f980a50e9204ec08b80010e8213ac1de80910f4e0c742928355093e01a401b805903021c9c2658931039502463a7813b0121016e3a7813b022e1c2c1c587a700b60246048869f0eb1024619d84aa80b7041c3a1874f00a21c2c02d80a50e9204ec1f98757022e0e2c3d385db11021d640a7841d02a204f419086ab00021d042d881550e4e016404881230bce0d4c0bf84c70af60e6a0aac001065e1d020a8c0a50e9200043a084ef065e1c9a0a7c441077e0eda09ec0010e820d54034803700b2) (ReplayFast.packedGroup 6 0xe7a020c57f0bca21cc12e8a5704d606240c5826f0c9a0c8c2088413008a01d40b3816b00820e12022c57f0bca062428882f5113201c412c8a570bda0cec04484df0186064c0d6819b0ada0ecc357401b804a295c13584e100060bd41388077003615ec2e385cb00ea01142f5836106f6123404884d109860144038819b01361172022c18503120c8a00dca570bce179428d84870cae0d82009c003000a004c07683448027172c01285e7002602d420a839905f20bec113814308760e44513871313a9004e51985cb1132020c02b808b04d60e6413982791002097430e801b01f603dc0a1801305f2089c2034013804a172c44c808300ae09e41358a33011609cc12e861d003603dc062858304ae200400182b70026011404c82090b2e1b9c3b3404581da28cc2e588990106015c04585e50bce10541cc83590006011440085530706071a022c26b004a0e6400180b501e6160c12e8259012623d4318867f06360e443168143071a1a2417e80450ab215542ad833914a903ce012858704e205d430e40ed9466172c44c808b0bce105c1af825b1006203415582bb016a05c40c681e90cd2196a009ca330026022e1cc822b09b226a44cb851f0d3610ec04c82090fee0eb202bc0570456136417e8147028603cc0e781cd135209ac25b82090649015e48085cb0822000c07182f50bca144439b84ef027a127c18e802b0276015c045833101da0b14279807481bb0ee403a408b8e6e1d9c19886de81072174045880305760d7c12d85cd004a179c20b841501ba161c1558175010504be338863e81bb096c05a8272817b067414b40578b1e1624202840307e6015c03a80bd077200bc1f34057898e16bc2e38871110625fc47f8519082604bc02b40bd880a0ffc3c885a9062e02f40898136817b17342f3841d123a01d42f28511098e16bc1ff840307e60ee42dd846f0ece037405e81310b1e0f9c19581331006055623a824c817b0fcc20182f50b4211f418583e7064202f424f83ed068e0552098c3f308060bd41ff81310d92053c24e8497069613bc0aac46107f2049a098c321026104de001877c826709ac01f880d100602d430e412d8812163c2c4843f1129049e396801380061cda004c0130012004401586af060e00b2032c065000902a6054878a804f009c3c8411b811e1cb204dc3bd0135045e19085c081c306440d34075800a01d44704039881612e401c407581c201d400240e18ee2038439f81cb00461c1a089c137000904060af800481df06cc077897081c300143ef8243130d02b60d4800480eb11bc4c3405189861334061803a806f16b412d80368087200c2e685e50a9e02b2020c43b038900fe40181870306264c4ca8042800b001438d40398752016403984650f050016002855100721c9444081330e2100e6002805100721ba41ff80b9007e109c25688650f2e2354384830d0e3e144403d403f80721ba405c880d0e1e1764001871105ae014426f82930c120b7c218812d024d00e6020871100ea1c2407080410e2201d43848051084e00fc42681650bfe1c3c08082e109c600e203ac00500d307c4536809d143a0954194404181c600140f88a6d013a2874194834f008226a426c822b132e12dc0e181c9041209b2020c00503e229b450e809d065205f438f865f0c92038c01280510e12010403a870d04b2247c0bc816f01950106002809d14da07c4012870f036a1734406825b109a00740ea8682800b014439180410e1212cc00287110d3e013c392833b016e01a40c980c30ade14441e087fb05d21c3a002c0510e46010438484b3049e001439284df0186184c29e811b152a15bc288870f02261734170883f078100160208709000a1ba44f580e182d200fa002c00501c100e601c8220800b01043848723049e0144259822d000a06c414c870f0dd2077c0c088ae82271f6c35685d70e3101a619d80c30fb61ab430585d70e3210c40cb83b302b1010639180510082134c26e871f0e2a045c3748055022601a438885c50d3e209439283bd06761b0a020c72300a2055403c800d0082060402a84970b1601a43748117800602e4388880d057901a6391805500a2003408987110d3e013c392833b00d1044e02a805105ea045c0e9872513d605a4084404184e2200c387805104b21c34199857f104a044c388869f0e4a0cec0204155837e1c7c372827104f2291c083c3db10e5029605b841e80a304cc38880030dd201440f885eb0bca10ac2bf80d904e212dc384815502661c4402885e50afe09c40f885eb08560364066865f096e09cc05d818d02de19242d78003019501460528051079e1c3a028c1330e22000c37480a50d3e1c942dd83f307ee0ee448683fb0e2a144402885d90e3e041c19d8723098e146428981f114da0d74194866103861c2409e802307da1c34360825902da05e20e1c22b096e0f8a028c0030dd2121428b80870e46014439240a582661c4400186e90b5e029403388f903e2179c28c8513017615fc2e5827101b210d425b864902de1c24065815580461c32052c5e1014a1c3c211842b0b5e096c13980b301760762052c1db0e1a04cc388869f0e4a0b9c2de85d9084e107400186e903ba0a7438480a50e460cec4a681550c12070c0eb40a58996108c2d781f108561fa410e8427000626a428989970456029423484671379)))) (q (q (ReplayFast.packedGroup 6 0x4c14d408d8026187203bc01300ed01f623c800880f31b3c004406f8dbe002202ec079001101562738008801b00340044047808e0022029c12900110126009836a808713ac00440418026063201bc055001100d6276800880271214004c009008202b40098037122500ce10c8034801302b4019801f001100ce00480130226010c3b94027803e046a004c0ad007a012400980dd0012009c01d80b7004201741f98033019d009e01e807d002500260098049004e00f4004802100fa00ea004c03d00de037420481010012116c20e808c80670ef4075841e801300ec04d8023081203740df810100a6002422d80330ec2030c06281990f4501be06e84090202116c20e891880bb019c211842b03e21fa452b80c1030a10d2004c101081a0022029c0b702020174029806e80fb145c066403381ba020c03e80b1014202aa013c013004e0084078803a804f0124009810510621e6401e83ef00661bcc51d878b09e20ef4052856f01b6065c04b87ad004e035c06f845e80671e6408080c701ca1344188863b078e291c0198311078e042c21583dc820b004c078c5170ff6244a035c09700d5026e04280930161023e20683b48093023c396804900061baa047c08f0026041426980f080d7026c0534049807a046c0808013020e01ac206800900e21bd4066400980420ef402484430146009c06288170012024c0ac40cd85a206140c585eb0bca10ac2e4846880d7041c009873109a20c441fd806b078e042c28a8329148e18ec066410b87f60c44268847109b61232083c013020b06241388279020e1582050c21f014201fa075c8170889018e07580e70146018a07dc0dd129d004e18f801302261e04237876b0486000c38080230e7500ae15c81c1123e00ac05d880c81f3055c2df807e81ef102405184ae81e7163c1e68341061100e608b803881e3000c08240ef800608a2058c0dd010602c2067c90107f61bda040c021010202c2043c0890b36021c042814d021500460088119019d03662b8845f01b2039a076c217076103961f980dd08b5022e288813d092d01d603e808b00e9030613c82710176097421a40bf818202fc36240df81b201fa06bc0d70186117a002c11f000903660a9800481af058400240c587160012061c42f0009017602e800480bf017c00240c18182001205fc0bf000902f60888004816b17b430c40358bda00d203ac60f00e902c630280748157182403a40a78c1601d2051c43100e90286175807481370bb403a409989c601d204bc54500e9024e29f80748123030c03a408b85ce01d2044c4df00e9021e2eb8074810b175403a40838b7601d2040c5bd00e901f62ec807480ef09640bc406d8ba2028a035c42b02f5018e206813880c309d403540578b8e17ca028c14f01dd00562768014808f02dc0a44041810e004a01fc69f002500f600987908057173415c8259004a00ac14080a710dd00ae06f88c4804f100403a40038006004a00fc01307ee109c2f38a3311de241c43985c906fa009c1a882710916007c213804f09ae1b6c1d282f70f6e035a013ca3311de0bec17c81450546013a009c0130081006e0de80e88027044c00d873700260bd43be802708c615440ad401b8026008c24186fd0226006c09e801302960bd4013877d037e00f42d7802b00ea011c12d82fd08ea174c17d8803057605c401f87b309de118c2e68063109a154427a858705e613e420e842d0dc20f0c08682e3086e106a023c77d0036121412d8273016a02c430e8802807f06fc26484630aa213b409a842d061a02141d34013822600f400d8485005601d417a877d004e0cec03885cd098e16bc12d880d0bca144c28c807d0242200c42682bb003a0d840098415082e161c155847503d219ac337865f00da063411789970d1a119c251403d800a0d1400d802b00ea00f417a803f00e205fc519807908de2034095876704a61cda01fc01b004a121417a8551143a044c3be802704b61734401884d0ff6118c28c807d05760d8420a84170b0e0aac0ba812f03d100f600d8079005601d417a858b0baa17642eb80270dc217ec01e84630b2600344818525033a0afc36387b303020e042b5822303a21cdc26e81c8807b00ac03a801b0baa175c370858b007a1ecc0728540807b0bd401580750bb2009c19d80710bf617f400d85d50bae1b843be859f08de1d9c0bb873704560dd412d880d05fa01f405780050282049415d8061071600fc08f8397015602f401e401b800a006c39b87d911920d1200dc01b0dfa008c020c76708de06da00dc01b0fb100ae089811c80430cec03a401b8006009407c801b080a240417a802b0a2e01c401085150a3609ac326827904e2020443986bb01b20ca407884c30082104c17e85f10446026c03a402b81f2006c202802b062e011a015c02b0bca17142e3804582fe01d2020c0990a6d00ae2f2857f04e602c432680968043062417a8127004a122413584870a2a146c288801b12020ef42a881850316062405b84f1014a15ac19d852f00ea171c0b385dd0be623fc2f882c9096a104c25381148037008400d80048043295c00180e305ea15fc12e825904b621cc44c85e500e2144428d804106c21044209804500ea008419d84df0186066c2b683b3150a00ac050815d037501160b582c902ce09e405a826b0c9a0e4421d82fd010a) (ReplayFast.packedGroup 5 0xfc1f78460805300240d2832701d20d9c019401b80060024058804d0052006c0f0402b809e0076056803c800f038c001c0ad001200ac00f8003007a16bc0188007098e07c45368a1d013a0ca40608649003a0fec3f4821d08d21c4c04180dd02de09cc25380cb0a5e068403a86f1109a1734341401d801216bc2638069143a02740058a6d02a1002e0048a6d0652199432f81f1018205542348077017600ea003c0ad0056007c001803d006201c400e800b00ce10ac3f480070dd6157c23485c90bca11ac45d4007804200dc0588053016e00d402381a50ad2016c07481130126025c003401d8062008401b83bd003a010c2b380c3018a024c025403b8c5e0252015c0ad0de600ac01e403981260214040401d804200dc02183bd0156036405180e68027102407b80f8801b002404f852f01ba029a005c901019e1bf2004c0130012002c01180ad007a009c00680710236008c0308a1d14da027403481f10e620d6c1ab832901820fec32d86510fd20104389817102261cac2e68121021e0bca009c0090016008c056801c801702b401e80310012004c01c800d00e200ec01e80cf0152003403884d7037e01bc1958045013a28740f88a6d0fd20304194843502e618d4139844707b60c3400585ea808b00f4001802a807302b401e801f14fa1bca009c0ad007a00c401c800d00e2004c01dc069024e1baa01cc0ad0012007c08d81b100a900c607780ad007a068c015c0b90329004e03980388017144403d40098132002406480ad00260034038803d00d200f439687290e6225cc04e8a6d0015004e0158071007a01a40158071007a009409380cd0e510036006801280570244010803701d9007601f811a8013026401580c9015a00240444013808a162c02e8091004202940434009814201c401e803b00ca01f40df802500ba044c0dd8009002609c4139801d0166027453681d500621d6c50386831099004e3b080130eed0026084877302c6173409680090bc902860488021014100c64b9800b943a135c018835105861ae41c983790a76002a066c259123e07c4400809d14da287400e832901fa11a2044c0ad035609640898088819302b4089803f01921d72015c0ad022600ac0dd81ab011300f449086f300261bc201cc08900ba037419880390371032607f8772817b02f409f4099815a007c01e808b884e245201dc089013200ea03cc7290e5a11bc395403b835e01e201ac035007500260458008807303cc004402b80720022009c0130055031e070800880a3014400440b1827a002203dc07b001102ae0648008802b005400440a5831e0022050c19f0011018603080088137)) (q (ReplayFast.packedGroup 4 0x40405f803900d6003422f4015801202b4001801d00e216bc2e3888311fe29b4080809b0212015c2f880e7056e10dc05e40118032001601580ad000a01c2006c3c10766004403f4005803a000c05b81010211000605680090002001400f8071007e006c00a4001800202bc400827304b61c0a002c001015a16d2000c0ad00e200340008027000a00fc00b801b8006008401b80630155005e0048015805e004e001840901f5001600180ad001201c40068001004e0fbc39680050d8a299c0288157002a0084047802f01ba004a00ac01d0012000c05680710b5e23fc2e38883084610ac084809b0092039c02b85f109fe035415b8437027e044c08682f30ee5001600180ad003a005c080805f000a157c0f88113021a1dcc12d85cd101a0aa415582050f5213fc2f4806c8003000c01a80b700a60a7400a800106090036004801d0b5e006c0138029005a00340fe870304b617344268683101900b6013802d0e5206643014029804e00fc056800900060a84396875d005216dc0808932801b02b4004807100420032016c0ad001201c4010872d0eba003607a800c80330024056872d0eba006448940298812000a013c0ad004d006e00180ad00e200dc01a80b1016e014c015801b060a016c023856b004200a402c840d005a031c0ab810307ca) (q (ReplayFast.packedGroup 3 0x2b403c400f80d20072006c09d0039002643c801c800f131c00440038006008c0df81130006002400e8007000a000426385af037609cc05d864b10f2020c00f80dd081207c404e8a6d143a02340ea8329001605bc324832b01960f9c5038818800b02b400e80050e5a01a40004005800200140068009003a000c0df84c70b5e287404e81010016042419580f702c50036056800500020fbc2a880b50006007400485c70a66131c0808109044625fc0918562800b0074056808a800302b40048005003e0004038803f003600bc00184090106034a002c00107de00140138011015a000c13480d1001e01c400a802101ba) (ReplayFast.packedGroup 1 0x40078005003e00040038025000600240068a1d0016044c19580130021002e005801c8023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478773 : (runProg 6 (evenMask 217) (s2478773,get4 s2478773 0) p2478773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h14 h22 h26 h28 h33 h58 h60 h62 h64 h94 h106 h107 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478773 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1139 7),(R u60 Z2240 60),Z3252⟩,⟨Z334,(R (R Z1364 u28 28) u155 155),(R u121 Z2529 121),Z3635⟩,⟨Z593,(R u94 Z1636 94),(R u37 Z2712 37),Z3954⟩,⟨Z864,(R u101 Z1932 101),(R u57 Z2926 57),Z4059⟩⟩,⟨⟨(R u1 Z45 1),Z1177,(R u62 Z2332 62),Z3319⟩,⟨(R u1 Z392 1),(R (R Z1442 u90 90) u124 124),Z2594,Z3746⟩,⟨(R u7 Z707 7),Z1754,Z2783,(R Z3975 u14 14)⟩,⟨Z926,Z2011,(R u121 Z2942 121),Z4084⟩⟩,⟨⟨(R Z162 u3 3),Z1219,(R u107 Z2414 107),Z3390⟩,⟨Z477,Z1558,Z2648,Z3854⟩,⟨Z758,(R Z1844 u164 164),Z2837,(R Z4000 u22 22)⟩,⟨Z971,Z2057,(R u121 Z3040 121),(R Z4115 u106 106)⟩⟩,⟨⟨Z293,(R u57 Z1248 57),Z2482,Z3495⟩,⟨Z540,Z1589,Z2676,Z3928⟩,⟨Z799,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z2882 u184 184),Z4038⟩,⟨Z1019,(R (R Z2141 u58 58) u170 170),(R u62 Z3166 62),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1146 7),(R u107 Z2256 107),Z3260⟩,⟨(R u7 Z342 7),Z1384,Z2554,Z3651⟩,⟨Z597,(R u101 (R u65 Z1703 65) 101),(R u101 Z2729 101),(R Z3960 u14 14)⟩,⟨(R u26 Z879 26),(R u101 Z1938 101),(R u121 Z2930 121),Z4066⟩⟩,⟨⟨(R u65 Z68 65),Z1199,(R u62 Z2343 62),Z3324⟩,⟨(R u1 Z402 1),(R (R Z1470 u30 30) u157 157),(R Z2618 u179 179),Z3754⟩,⟨(R u7 Z716 7),(R Z1763 u106 106),Z2795,Z3982⟩,⟨Z945,Z2030,(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),Z4094⟩⟩,⟨⟨Z179,Z1223,(R u107 Z2427 107),Z3425⟩,⟨Z499,Z1563,(R u60 Z2655 60),(R Z3898 u14 14)⟩,⟨Z776,Z1852,Z2847,(R Z4005 u22 22)⟩,⟨(R (R Z992 u28 28) u148 148),(R (R Z2086 u33 33) u43 43),(R u62 (R u57 Z3110 57) 62),Z4121⟩⟩,⟨⟨(R u7 Z315 7),(R u121 Z1277 121),Z2486,Z3517⟩,⟨Z550,Z1594,Z2683,(R Z3939 u14 14)⟩,⟨Z803,(R u101 Z1895 101),Z2907,Z4043⟩,⟨(R (R Z1046 u5 5) u22 22),(R u107 Z2218 107),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1161 71),Z2276,Z3298⟩,⟨(R u71 Z365 71),Z1390,(R (R Z2565 u58 58) u178 178),Z3666⟩,⟨Z626,Z1726,Z2753,(R Z3965 u14 14)⟩,⟨Z894,(R u37 (R u7 Z1962 7) 37),(R u121 Z2934 121),(R Z4070 u106 106)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1205 u22 22),Z2370,Z3351⟩,⟨(R u26 Z443 26),(R u94 Z1534 94),Z2639,Z3774⟩,⟨(R u71 Z739 71),(R u107 Z1799 107),Z2807,Z3987⟩,⟨Z952,Z2035,(R u60 (R u57 Z3003 57) 60),Z4104⟩⟩,⟨⟨Z183,Z1227,Z2439,Z3446⟩,⟨Z522,Z1568,(R u60 Z2661 60),Z3908⟩,⟨Z785,Z1868,Z2859,(R Z4010 u22 22)⟩,⟨Z997,Z2124,(R u57 Z3123 57),Z4125⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u57 Z2497 57),Z3525⟩,⟨Z559,Z1600,Z2692,Z3944⟩,⟨(R u1 Z817 1),(R u101 Z1901 101),Z2911,Z4049⟩,⟨Z1067,(R u107 Z2222 107),(R (R Z3232 u64 64) u191 191),Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u71 Z1171 71),(R u101 Z2317 101),(R (R Z3312 u124 124) u126 126)⟩,⟨(R u71 Z370 71),Z1425,Z2590,Z3690⟩,⟨Z638,(R Z1735 u33 33),(R u62 Z2767 62),(R Z3970 u14 14)⟩,⟨Z906,(R u101 (R u71 Z1988 71) 101),(R u121 Z2938 121),Z4075⟩⟩,⟨⟨Z155,Z1212,(R Z2404 u43 43),Z3384⟩,⟨(R u26 Z456 26),Z1554,Z2644,Z3820⟩,⟨(R u71 Z746 71),Z1828,Z2830,Z3992⟩,⟨Z964,Z2051,(R u121 Z3036 121),Z4109⟩⟩,⟨⟨Z187,(R u57 (R u26 Z1239 26) 57),(R (R Z2461 u64 64) u176 176),Z3471⟩,⟨(R u107 Z529 107),Z1584,(R u60 Z2665 60),Z3919⟩,⟨Z794,(R u37 Z1875 37),Z2872,(R Z4016 u22 22)⟩,⟨Z1003,Z2132,(R u121 Z3144 121),(R Z4134 u106 106)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u121 Z2516 121),Z3608⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2700,Z3949⟩,⟨(R Z833 u145 145),(R u37 Z1908 37),(R u57 Z2922 57),Z4054⟩,⟨Z1129,Z2236,(R (R Z3236 u64 64) u191 191),Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u7 Z1141 7),(R u60 Z2242 60),Z3253⟩,⟨(R u7 Z339 7),(R (R Z1365 u28 28) u155 155),(R u121 Z2532 121),Z3641⟩,⟨Z594,Z1657,(R u37 Z2714 37),Z3955⟩,⟨(R u26 Z866 26),(R u101 Z1934 101),(R u57 Z2927 57),Z4060⟩⟩,⟨⟨(R u65 Z63 65),Z1182,(R u62 Z2335 62),Z3321⟩,⟨(R u1 Z395 1),(R (R Z1446 u90 90) u124 124),Z2607,Z3747⟩,⟨(R u7 Z710 7),Z1757,Z2786,(R Z3976 u14 14)⟩,⟨(R Z938 u3 3),Z2025,(R u121 Z2943 121),(R Z4086 u106 106)⟩⟩,⟨⟨(R Z163 u3 3),Z1220,(R u107 Z2415 107),Z3412⟩,⟨(R (R Z491 u90 90) u106 106),Z1559,(R u60 Z2649 60),Z3866⟩,⟨Z764,Z1846,Z2839,(R Z4001 u22 22)⟩,⟨Z973,Z2064,(R u121 (R u107 Z3041 107) 121),Z4118⟩⟩,⟨⟨(R u7 Z304 7),(R u57 Z1251 57),Z2483,Z3500⟩,⟨Z546,Z1590,Z2677,Z3930⟩,⟨Z800,(R u101 Z1889 101),(R (R Z2884 u64 64) u184 184),Z4039⟩,⟨Z1020,(R (R Z2143 u58 58) u170 170),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1148 7),(R u107 Z2258 107),Z3261⟩,⟨(R u7 Z343 7),Z1385,Z2560,Z3661⟩,⟨Z598,(R u101 (R u65 Z1704 65) 101),(R u101 Z2740 101),(R (R Z3961 u14 14) u22 22)⟩,⟨(R u26 Z884 26),(R u101 Z1939 101),(R u121 Z2931 121),Z4067⟩⟩,⟨⟨(R u65 Z69 65),Z1200,(R u62 Z2346 62),Z3325⟩,⟨(R u65 Z424 65),(R (R Z1472 u30 30) u157 157),(R Z2619 u179 179),Z3756⟩,⟨(R u7 Z719 7),Z1765,Z2798,Z3983⟩,⟨Z947,Z2031,Z2999,Z4096⟩⟩,⟨⟨Z180,Z1224,Z2432,Z3427⟩,⟨(R (R Z515 u3 3) u43 43),Z1564,(R u60 Z2656 60),Z3900⟩,⟨Z777,Z1856,Z2850,(R Z4006 u22 22)⟩,⟨(R (R Z994 u28 28) u148 148),(R u121 (R u107 Z2102 107) 121),(R u62 (R u57 Z3111 57) 62),Z4122⟩⟩,⟨⟨(R u7 Z316 7),(R u121 Z1279 121),Z2487,Z3521⟩,⟨Z551,Z1595,Z2685,Z3940⟩,⟨Z804,(R u101 Z1896 101),Z2908,Z4044⟩,⟨Z1050,(R u107 Z2219 107),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1163 71),(R u37 Z2278 37),Z3299⟩,⟨(R u71 Z366 71),Z1391,Z2586,Z3668⟩,⟨Z628,Z1728,(R u62 Z2755 62),(R Z3967 u14 14)⟩,⟨Z897,(R u37 (R u7 Z1971 7) 37),(R u121 Z2935 121),Z4072⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1206 u22 22),(R (R Z2376 u106 106) u126 126),Z3352⟩,⟨(R u26 Z450 26),(R u94 Z1540 94),Z2641,Z3810⟩,⟨(R u71 Z740 71),Z1814,Z2811,Z3988⟩,⟨Z954,Z2048,(R u57 Z3010 57),(R Z4105 u106 106)⟩⟩,⟨⟨Z184,Z1228,(R (R Z2456 u64 64) u176 176),Z3449⟩,⟨(R u107 Z523 107),Z1579,(R u60 Z2662 60),Z3910⟩,⟨Z788,Z1869,Z2860,(R Z4011 u22 22)⟩,⟨Z999,Z2126,(R u57 Z3124 57),Z4130⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u57 Z2499 57),Z3545⟩,⟨Z564,Z1603,(R Z2694 u124 124),Z3945⟩,⟨(R u1 Z819 1),(R u101 (R Z1904 u69 69) 101),(R u57 Z2919 57),Z4050⟩,⟨(R Z1073 u69 69),Z2223,(R (R Z3233 u64 64) u191 191),Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1172 71),Z2325,(R (R Z3316 u124 124) u126 126)⟩,⟨Z386,Z1426,Z2591,Z3691⟩,⟨(R Z649 u69 69),(R Z1737 u33 33),(R u62 Z2770 62),(R (R Z3971 u14 14) u106 106)⟩,⟨Z909,(R u101 (R u71 Z1997 71) 101),(R u121 Z2939 121),Z4078⟩⟩,⟨⟨Z158,Z1213,(R Z2408 u43 43),Z3385⟩,⟨(R u26 Z460 26),Z1555,Z2645,Z3821⟩,⟨(R u71 Z748 71),(R Z1839 u164 164),Z2832,Z3993⟩,⟨Z966,Z2053,(R u121 (R u107 Z3037 107) 121),Z4110⟩⟩,⟨⟨Z189,(R u57 (R u26 Z1242 26) 57),Z2465,Z3488⟩,⟨Z531,Z1585,Z2666,Z3920⟩,⟨Z795,(R u37 Z1879 37),Z2875,Z4034⟩,⟨Z1012,Z2135,(R u121 Z3149 121),(R Z4135 u106 106)⟩⟩,⟨⟨(R u71 Z330 71),Z1341,(R u121 Z2519 121),Z3610⟩,⟨(R (R Z572 u28 28) u140 140),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u37 Z2703 37),Z3950⟩,⟨(R u65 Z840 65),(R u37 Z1910 37),(R u57 Z2923 57),Z4055⟩,⟨(R u7 Z1132 7),(R u60 Z2237 60),Z3239,(R u7 Z1132 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1143 7),(R u60 Z2243 60),Z3258⟩,⟨(R u7 Z340 7),Z1378,Z2541,Z3644⟩,⟨Z595,(R u101 (R u65 Z1692 65) 101),(R u37 Z2716 37),Z3956⟩,⟨(R u26 Z873 26),(R u101 Z1936 101),(R u57 Z2928 57),Z4061⟩⟩,⟨⟨(R u65 Z64 65),Z1187,Z2340,Z3322⟩,⟨(R u1 Z396 1),Z1447,(R Z2615 u179 179),Z3752⟩,⟨(R u7 Z713 7),(R Z1759 u106 106),Z2791,(R Z3979 u14 14)⟩,⟨(R Z943 u3 3),Z2028,(R u121 Z2944 121),Z4090⟩⟩,⟨⟨(R Z164 u3 3),Z1221,Z2418,Z3415⟩,⟨Z493,Z1560,Z2651,Z3868⟩,⟨Z768,Z1847,Z2841,(R Z4002 u22 22)⟩,⟨Z976,(R u57 Z2070 57),Z3105,Z4119⟩⟩,⟨⟨(R u7 Z306 7),(R u121 Z1274 121),Z2484,Z3501⟩,⟨Z547,Z1591,Z2679,Z3932⟩,⟨Z801,(R u101 Z1890 101),(R (R Z2885 u64 64) u184 184),Z4040⟩,⟨Z1021,(R u107 Z2214 107),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1149 7),Z2267,Z3262⟩,⟨(R u7 Z344 7),Z1388,(R (R Z2562 u58 58) u178 178),Z3663⟩,⟨Z599,Z1712,(R u101 Z2742 101),(R Z3963 u14 14)⟩,⟨(R Z887 u22 22),Z1957,(R u121 Z2932 121),Z4068⟩⟩,⟨⟨(R u65 Z70 65),Z1201,(R Z2351 u14 14),Z3327⟩,⟨Z436,(R u94 Z1528 94),(R Z2620 u179 179),Z3757⟩,⟨(R u7 Z722 7),(R (R (R Z1787 u3 3) u33 33) u43 43),(R Z2803 u126 126),Z3984⟩,⟨Z948,Z2033,(R u60 (R u57 Z3000 57) 60),Z4102⟩⟩,⟨⟨Z181,Z1225,Z2435,Z3443⟩,⟨(R (R Z519 u3 3) u43 43),Z1565,(R u60 Z2658 60),(R Z3902 u22 22)⟩,⟨Z778,Z1865,Z2855,(R Z4007 u22 22)⟩,⟨(R (R Z995 u28 28) u148 148),(R u121 (R u107 Z2106 107) 121),(R u62 (R u57 Z3112 57) 62),Z4123⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u121 Z1280 121),(R u57 Z2490 57),Z3522⟩,⟨Z553,Z1597,Z2686,(R Z3941 u22 22)⟩,⟨Z811,(R u101 Z1898 101),Z2909,Z4045⟩,⟨Z1051,(R u107 Z2220 107),Z3211,Z4157⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1165 71),(R u37 Z2281 37),Z3300⟩,⟨(R u71 Z367 71),Z1392,Z2588,Z3670⟩,⟨Z631,Z1729,(R u62 Z2758 62),(R Z3968 u14 14)⟩,⟨Z902,(R u37 (R u7 Z1973 7) 37),(R u121 Z2936 121),Z4073⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1209,(R (R Z2380 u106 106) u126 126),Z3353⟩,⟨(R u26 Z454 26),(R (R u94 (R Z1551 u90 90) 94) u126 126),Z2642,Z3813⟩,⟨(R u71 Z742 71),Z1818,Z2824,Z3989⟩,⟨Z958,Z2049,(R u57 Z3012 57),Z4107⟩⟩,⟨⟨Z185,Z1233,(R (R Z2458 u64 64) u176 176),Z3469⟩,⟨Z525,Z1580,Z2663,Z3914⟩,⟨Z790,Z1870,Z2863,(R Z4012 u22 22)⟩,⟨Z1000,Z2128,(R u121 Z3142 121),Z4131⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u57 Z2503 57),Z3547⟩,⟨(R (R Z569 u28 28) u140 140),Z1606,(R Z2697 u124 124),Z3947⟩,⟨(R u1 Z821 1),Z1905,(R u57 Z2920 57),Z4052⟩,⟨(R Z1075 u69 69),Z2234,(R (R Z3234 u64 64) u191 191),(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1174 71),Z2329,Z3317⟩,⟨Z387,Z1428,Z2592,Z3701⟩,⟨(R Z651 u69 69),Z1750,(R Z2776 u22 22),(R Z3973 u14 14)⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),(R u121 Z2940 121),Z4080⟩⟩,⟨⟨Z160,Z1215,(R u107 Z2409 107),Z3386⟩,⟨(R Z462 u14 14),Z1556,Z2646,Z3823⟩,⟨(R u71 Z751 71),(R Z1842 u164 164),Z2833,Z3995⟩,⟨Z969,Z2054,(R u121 Z3038 121),Z4113⟩⟩,⟨⟨Z287,(R u57 (R u26 Z1244 26) 57),Z2469,Z3489⟩,⟨(R u107 Z535 107),Z1586,(R u60 Z2667 60),(R Z3922 u106 106)⟩,⟨Z796,(R u37 Z1880 37),(R (R Z2880 u64 64) u184 184),Z4035⟩,⟨Z1017,(R (R Z2138 u58 58) u170 170),(R u121 Z3150 121),(R Z4136 u106 106)⟩⟩,⟨⟨(R u71 Z332 71),Z1358,(R u121 Z2523 121),Z3613⟩,⟨Z577,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u37 Z2706 37),(R Z3951 u106 106)⟩,⟨(R u65 Z849 65),(R u37 Z1911 37),(R u57 Z2924 57),(R Z4056 u106 106)⟩,⟨(R u7 Z1135 7),Z2238,Z3241,(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1145 7),(R u107 Z2254 107),Z3259⟩,⟨(R u7 Z341 7),Z1381,Z2548,Z3645⟩,⟨Z596,(R u101 (R u65 Z1698 65) 101),(R u37 Z2719 37),Z3959⟩,⟨(R u26 Z878 26),(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4064⟩⟩,⟨⟨(R u65 Z65 65),Z1191,(R u62 Z2341 62),Z3323⟩,⟨(R u1 Z398 1),(R (R Z1469 u30 30) u157 157),(R Z2616 u179 179),Z3753⟩,⟨(R u7 Z714 7),(R Z1760 u106 106),Z2792,(R Z3980 u22 22)⟩,⟨Z944,Z2029,(R u121 Z2945 121),Z4092⟩⟩,⟨⟨Z178,Z1222,(R u107 Z2420 107),Z3424⟩,⟨Z496,Z1562,(R u60 Z2652 60),Z3896⟩,⟨Z775,Z1850,Z2843,(R Z4004 u22 22)⟩,⟨Z982,(R u57 Z2074 57),(R u62 (R u57 Z3106 57) 62),Z4120⟩⟩,⟨⟨(R u7 Z314 7),(R u121 Z1276 121),Z2485,Z3506⟩,⟨Z548,Z1592,Z2680,Z3938⟩,⟨Z802,(R u101 Z1892 101),Z2906,(R Z4041 u106 106)⟩,⟨Z1022,(R u107 Z2217 107),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1158 71),(R (R Z2275 u106 106) u124 124),Z3263⟩,⟨(R u71 Z364 71),Z1389,(R (R Z2563 u58 58) u178 178),Z3665⟩,⟨(R (R Z621 u5 5) u14 14),Z1723,Z2748,(R Z3964 u14 14)⟩,⟨Z891,Z1958,(R u121 Z2933 121),Z4069⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1202,Z2359,Z3328⟩,⟨Z440,(R u94 Z1529 94),Z2630,Z3773⟩,⟨(R u7 Z725 7),(R (R (R Z1791 u3 3) u33 33) u43 43),Z2806,Z3986⟩,⟨Z950,Z2034,(R u60 (R u57 Z3001 57) 60),Z4103⟩⟩,⟨⟨Z182,Z1226,Z2437,Z3445⟩,⟨Z520,Z1566,Z2660,Z3906⟩,⟨(R Z780 u14 14),Z1867,Z2858,(R (R Z4008 u22 22) u106 106)⟩,⟨(R (R Z996 u28 28) u148 148),(R u121 Z2109 121),(R u57 Z3118 57),Z4124⟩⟩,⟨⟨(R u71 Z319 71),(R u26 Z1296 26),(R u57 Z2493 57),Z3524⟩,⟨Z557,Z1598,Z2689,Z3943⟩,⟨(R u1 Z814 1),(R u101 Z1899 101),Z2910,Z4046⟩,⟨Z1058,(R u107 Z2221 107),Z3226,Z4158⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1167 71),(R u37 Z2285 37),Z3310⟩,⟨(R u71 Z368 71),Z1393,Z2589,Z3689⟩,⟨Z635,(R Z1734 u33 33),(R u62 Z2764 62),(R Z3969 u14 14)⟩,⟨Z903,(R u37 (R u7 Z1974 7) 37),(R u121 Z2937 121),Z4074⟩⟩,⟨⟨Z141,Z1210,Z2382,Z3382⟩,⟨Z455,Z1553,Z2643,Z3816⟩,⟨(R u71 Z745 71),Z1822,Z2829,(R Z3990 u106 106)⟩,⟨Z961,Z2050,(R u57 Z3014 57),Z4108⟩⟩,⟨⟨Z186,Z1235,(R (R Z2460 u64 64) u176 176),Z3470⟩,⟨(R u107 Z526 107),Z1583,(R u60 Z2664 60),Z3916⟩,⟨Z791,(R u37 Z1873 37),Z2869,(R Z4013 u22 22)⟩,⟨Z1002,Z2130,(R u121 Z3143 121),(R Z4133 u106 106)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R Z2511 u33 33),Z3550⟩,⟨(R (R Z570 u28 28) u140 140),Z1614,(R Z2698 u124 124),Z3948⟩,⟨(R u1 Z823 1),(R u37 Z1907 37),(R u57 Z2921 57),Z4053⟩,⟨Z1125,(R u60 Z2235 60),(R (R Z3235 u64 64) u191 191),Z1125⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z1175 71),Z2330,Z3318⟩,⟨(R u1 Z389 1),Z1437,Z2593,Z3706⟩,⟨Z700,Z1751,Z2780,(R Z3974 u14 14)⟩,⟨Z922,(R u101 (R u71 Z2000 71) 101),(R u121 Z2941 121),Z4083⟩⟩,⟨⟨Z161,Z1217,Z2411,Z3388⟩,⟨Z467,Z1557,Z2647,Z3824⟩,⟨Z754,(R Z1843 u164 164),Z2834,Z3998⟩,⟨Z970,Z2055,(R u121 (R u107 Z3039 107) 121),(R Z4114 u106 106)⟩⟩,⟨⟨Z290,(R u57 (R u26 Z1245 26) 57),Z2475,Z3491⟩,⟨(R u107 Z538 107),Z1588,Z2674,Z3926⟩,⟨Z797,(R u37 Z1885 37),(R (R Z2881 u64 64) u184 184),Z4037⟩,⟨Z1018,(R (R Z2140 u58 58) u170 170),(R Z3155 u126 126),(R Z4139 u106 106)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1363 u28 28) u155 155),(R u121 Z2525 121),Z3632⟩,⟨Z579,(R u94 Z1634 94),(R u37 Z2710 37),Z3953⟩,⟨Z859,(R u37 Z1913 37),(R u57 Z2925 57),Z4058⟩,⟨(R u7 Z1137 7),(R u60 Z2239 60),Z3245,(R u7 Z1137 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478773 ok2478773)
