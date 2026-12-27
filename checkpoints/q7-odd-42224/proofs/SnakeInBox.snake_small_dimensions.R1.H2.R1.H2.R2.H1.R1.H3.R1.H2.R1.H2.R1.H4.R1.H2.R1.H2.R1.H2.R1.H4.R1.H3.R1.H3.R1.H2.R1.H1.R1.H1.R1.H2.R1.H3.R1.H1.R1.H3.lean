import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2465584 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 423386199232135190) (lf 688152) (lf 1161964990027055108)) (node (lf 126455515512999) (lf 16175145191) (lf 131954281152576) (lf 126455515512999)) (node (lf 7084346957107568115856) (lf 132507192074417) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 140200551833759) (lf 3195139) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 1433745) (lf 1826911) (lf 11275075624) (lf 1433745)) (node (lf 58827831877675) (lf 7449976939) (lf 16107823216) (lf 58827831877675)) (node (lf 12752183462) (lf 2056419) (lf 12752183462) (lf 12752183462)) (node (lf 55531042086981) (lf 3211543) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 10256777031044749778950) (lf 7181475939) (lf 139649520484396) (lf 10256777031044749778950)) (node (lf 4228243495) (lf 68727060930605) (lf 17046683734) (lf 4228243495)) (node (lf 16980123821) (lf 8389615707) (lf 16980123821) (lf 16980123821)) (node (lf 1794253) (lf 3227975) (lf 1794253) (lf 1794253))) (node (node (lf 53330676293649) (lf 1892455) (lf 12482936890) (lf 53330676293649)) (node (lf 62126769446957) (lf 9298226494919463764140) (lf 62126769446957) (lf 62126769446957)) (node (lf 69823216705583) (lf 8389492828) (lf 69823216705583) (lf 69823216705583)) (node (lf 1712335) (lf 12214255623) (lf 1712335) (lf 1712335)))) (node (node (node (lf 73735) (lf 1794139) (lf 15435874328) (lf 73735)) (node (lf 57727112241161) (lf 15638257833) (lf 688195) (lf 57727112241161)) (node (lf 3691405347) (lf 1085497268139327664) (lf 3691405347) (lf 3691405347)) (node (lf 4362584112) (lf 3326211) (lf 4362584112) (lf 4362584112))) (node (node (lf 113261375897744) (lf 69825498701855) (lf 138549740404776) (lf 113261375897744)) (node (lf 1417261) (lf 15906726115) (lf 704596) (lf 1417261)) (node (lf 12953526441) (lf 16980549861) (lf 12953526441) (lf 12953526441)) (node (lf 15369609413) (lf 3178785) (lf 15369609413) (lf 15369609413))) (node (node (lf 1677901832) (lf 15504023779) (lf 13893025846) (lf 1677901832)) (node (lf 16040468655) (lf 68726792233005) (lf 16912449632) (lf 16040468655)) (node (lf 35738356244535) (lf 8255135803) (lf 35738356244535) (lf 35738356244535)) (node (lf 128657491869900) (lf 3244363) (lf 128657491869900) (lf 128657491869900))) (node (node (lf 15369347241) (lf 4353900032388126785574) (lf 126456320278586) (lf 15369347241)) (node (lf 91882494582086001678942224) (lf 140203907735787) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 96114251527134608856825886) (lf 69826975096895) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 62128917192721) (lf 688135) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 1122313) (lf 53332555817045) (lf 94569274638376) (lf 1122313)) (node (lf 57177356419080) (lf 132506789388457) (lf 1695828) (lf 57177356419080)) (node (lf 65425170161703) (lf 974899) (lf 65425170161703) (lf 65425170161703)) (node (lf 106115691389105) (lf 3244301) (lf 106115691389105) (lf 106115691389105))) (node (node (lf 2214731785) (lf 122610177917086) (lf 105564659515436) (lf 2214731785)) (node (lf 11879686315) (lf 68727060930667) (lf 16107044948) (lf 11879686315)) (node (lf 549471593488007194) (lf 7986798679) (lf 549471593488007194) (lf 549471593488007194)) (node (lf 12027736546106338197510) (lf 3178801) (lf 12027736546106338197510) (lf 12027736546106338197510))) (node (node (lf 4228128799) (lf 59930162520133) (lf 125356540198966) (lf 4228128799)) (node (lf 1450033) (lf 139104396091621) (lf 138553766936676) (lf 1450033)) (node (lf 35738356211759) (lf 17114816747) (lf 35738356211759) (lf 35738356211759)) (node (lf 5167947789) (lf 3277149) (lf 5167947789) (lf 5167947789))) (node (node (lf 30239321546787) (lf 1071984270166769830) (lf 12885450816) (lf 30239321546787)) (node (lf 132504104607919) (lf 9372022478413690945710) (lf 132504104607919) (lf 132504104607919)) (node (lf 106115691372703) (lf 572024230268092478) (lf 106115691372703) (lf 106115691372703)) (node (lf 5839167571) (lf 11274616856) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 11342585993) (lf 68725987057749) (lf 11274936360) (lf 11342585993)) (node (lf 101716705222793) (lf 16175145129) (lf 1695840) (lf 101716705222793)) (node (lf 105015777091751) (lf 679987) (lf 105015777091751) (lf 105015777091751)) (node (lf 581699) (lf 3244303) (lf 581699) (lf 581699))) (node (node (lf 14027202705) (lf 436900847076114464) (lf 11543511084) (lf 14027202705)) (node (lf 4228259887) (lf 68727060930661) (lf 15301640278) (lf 4228259887)) (node (lf 1532077) (lf 16376463544) (lf 1532077) (lf 1532077)) (node (lf 1712325) (lf 3178821) (lf 1712325) (lf 1712325))) (node (node (lf 35736342749209) (lf 59380406698052) (lf 139650191573046) (lf 35736342749209)) (node (lf 35737416605737) (lf 139104396091565) (lf 138554572243056) (lf 35737416605737)) (node (lf 69823350956063) (lf 68727664902236) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906480325) (lf 3252619) (lf 15906480325) (lf 15906480325))) (node (node (lf 88859811120685952352403462) (lf 62129454243881) (lf 12885606464) (lf 88859811120685952352403462)) (node (lf 106114751733905) (lf 508967238280806448) (lf 106114751733905) (lf 106114751733905)) (node (lf 140200551866551) (lf 140204511576254) (lf 140200551866551) (lf 140200551866551)) (node (lf 6174711890) (lf 12885426200) (lf 6174711890) (lf 6174711890))))) (node (node (node (node (lf 872488965) (lf 531476438915366934) (lf 704536) (lf 872488965)) (node (lf 1384489) (lf 16175145191) (lf 138551351017536) (lf 1384489)) (node (lf 450611) (lf 1085498367919587536) (lf 450611) (lf 450611)) (node (lf 7084410014100092207262) (lf 3227907) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 1695889) (lf 53332690034775) (lf 125355600674856) (lf 1695889)) (node (lf 58827831861283) (lf 7449960547) (lf 16912449615) (lf 58827831861283)) (node (lf 106115288719529) (lf 16779215074) (lf 106115288719529) (lf 106115288719529)) (node (lf 46734412128261) (lf 3277079) (lf 46734412128261) (lf 46734412128261))) (node (node (lf 10256777044239291965446) (lf 6778806307) (lf 102266795671606) (lf 10256777044239291965446)) (node (lf 7449468967) (lf 68726792429645) (lf 15301640288) (lf 7449468967)) (node (lf 2072769) (lf 8389615675) (lf 2072769) (lf 2072769)) (node (lf 1794255) (lf 3342663) (lf 1794255) (lf 1794255))) (node (node (lf 10625756967207516225552) (lf 57731273252903) (lf 12482953274) (lf 10625756967207516225552)) (node (lf 35737416572945) (lf 1957999) (lf 35737416572945) (lf 35737416572945)) (node (lf 69823216705567) (lf 16980599021) (lf 69823216705567) (lf 69823216705567)) (node (lf 1695943) (lf 12482723847) (lf 1695943) (lf 1695943)))) (node (node (node (lf 188423) (lf 6241869851) (lf 16107044888) (lf 188423)) (node (lf 57727649128457) (lf 15638257833) (lf 786499) (lf 57727649128457)) (node (lf 3959840803) (lf 1007735) (lf 3959840803) (lf 3959840803)) (node (lf 4362584096) (lf 3350935) (lf 4362584096) (lf 4362584096))) (node (node (lf 1187857) (lf 69825364451415) (lf 139649252048936) (lf 1187857)) (node (lf 26391299309580) (lf 16040943787) (lf 786516) (lf 26391299309580)) (node (lf 105565532897448) (lf 8523800679) (lf 105565532897448) (lf 105565532897448)) (node (lf 15302492357) (lf 3211559) (lf 15302492357) (lf 15302492357))) (node (node (lf 17593863946248) (lf 15772475619) (lf 12214501430) (lf 17593863946248)) (node (lf 16040452267) (lf 132507057873125) (lf 17046683744) (lf 16040452267)) (node (lf 35738356244527) (lf 17114833147) (lf 35738356244527) (lf 35738356244527)) (node (lf 1679437) (lf 3260747) (lf 1679437) (lf 1679437))) (node (node (lf 1409192) (lf 127008828350631) (lf 131953878499386) (lf 1409192)) (node (lf 132503030849709) (lf 140203907735783) (lf 132503030849709) (lf 132503030849709)) (node (lf 96114251522628260181950494) (lf 572024230805094494) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12396716465226540220432) (lf 704519) (lf 12396716465226540220432) (lf 12396716465226540220432)))) (node (node (node (lf 22541666164741) (lf 68725987057755) (lf 100066832859176) (lf 22541666164741)) (node (lf 57177826205704) (lf 1908965) (lf 704591) (lf 57177826205704)) (node (lf 531458844581576742) (lf 1007715) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 12953526449) (lf 3326221) (lf 12953526449) (lf 12953526449))) (node (node (lf 3288473609) (lf 53332690051153) (lf 13892943916) (lf 3288473609)) (node (lf 1450157) (lf 68726792478821) (lf 16912449620) (lf 1450157)) (node (lf 137451705688234) (lf 7986798647) (lf 137451705688234) (lf 137451705688234)) (node (lf 15436726471) (lf 3277119) (lf 15436726471) (lf 15436726471))) (node (node (lf 4228112407) (lf 486445941139456068) (lf 126456051843126) (lf 4228112407)) (node (lf 35737416622125) (lf 132507057823949) (lf 131956831289446) (lf 35737416622125)) (node (lf 35738356211743) (lf 17114816731) (lf 35738356211743) (lf 35738356211743)) (node (lf 7315628109) (lf 3342685) (lf 7315628109) (lf 7315628109))) (node (node (lf 30239724216359) (lf 1908841) (lf 12885549120) (lf 30239724216359)) (node (lf 132503030833321) (lf 1974385) (lf 132503030833321) (lf 132503030833321)) (node (lf 140200686117047) (lf 572022031244836926) (lf 140200686117047) (lf 140200686117047)) (node (lf 6107603027) (lf 11543085080) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 1207006482650996740) (lf 68725987057741) (lf 13892911144) (lf 1207006482650996740)) (node (lf 8560118009301034123400) (lf 16175145129) (lf 15302516836) (lf 8560118009301034123400)) (node (lf 104465954168998) (lf 549504032302579762) (lf 104465954168998) (lf 104465954168998)) (node (lf 680003) (lf 3260687) (lf 680003) (lf 680003))) (node (node (lf 30238650343447) (lf 53332622934048) (lf 125355869110316) (lf 30238650343447)) (node (lf 7449485359) (lf 62129722662989) (lf 15435874390) (lf 7449485359)) (node (lf 16980074669) (lf 2056315) (lf 16980074669) (lf 16980074669)) (node (lf 1044949476048404616) (lf 3195205) (lf 1044949476048404616) (lf 1044949476048404616))) (node (node (lf 35736342700049) (lf 59380608049220) (lf 105565599039546) (lf 35736342700049)) (node (lf 26941055115281) (lf 132507057627309) (lf 139654083887216) (lf 26941055115281)) (node (lf 34638576148527) (lf 8389607532) (lf 34638576148527) (lf 34638576148527)) (node (lf 663631) (lf 3187075) (lf 663631) (lf 663631))) (node (node (lf 127005338443943) (lf 62129454227497) (lf 12885688384) (lf 127005338443943)) (node (lf 132504104607913) (lf 508967238012370992) (lf 132504104607913) (lf 132504104607913)) (node (lf 140200551866543) (lf 140203706269886) (lf 140200551866543) (lf 140200551866543)) (node (lf 5704925252) (lf 548888) (lf 5704925252) (lf 5704925252))))) (node (node (node (node (lf 4630585349) (lf 531472590289027094) (lf 786456) (lf 4630585349)) (node (lf 26940786663433) (lf 132506789404841) (lf 139650862661696) (lf 26940786663433)) (node (lf 483379) (lf 1085498367919587504) (lf 483379) (lf 483379)) (node (lf 1581121) (lf 3252619) (lf 1581121) (lf 1581121))) (node (node (lf 1695903) (lf 69825498701911) (lf 126455112319016) (lf 1695903)) (node (lf 10994736874783114616866) (lf 4501501009324950700074) (lf 16913129596) (lf 10994736874783114616866)) (node (lf 12953526455) (lf 2072821) (lf 12953526455) (lf 12953526455)) (node (lf 55531042021381) (lf 3195163) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 18143619768329) (lf 7181492323) (lf 105565330604086) (lf 18143619768329)) (node (lf 7449600047) (lf 68726792429613) (lf 15435874400) (lf 7449600047)) (node (lf 2072749) (lf 8523833403) (lf 2072749) (lf 2072749)) (node (lf 1925327) (lf 3162443) (lf 1925327) (lf 1925327))) (node (node (lf 6644129827) (lf 56631493189671) (lf 12483035194) (lf 6644129827)) (node (lf 62126769446953) (lf 69826572574823) (lf 62126769446953) (lf 62126769446953)) (node (lf 69823216672815) (lf 139105000128748) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827023) (lf 12885426183) (lf 1827023) (lf 1827023)))) (node (node (node (lf 319495) (lf 6376087579) (lf 16912449560) (lf 319495)) (node (lf 26391030841352) (lf 16175145189) (lf 16912449603) (lf 26391030841352)) (node (lf 1499191) (lf 974947) (lf 1499191) (lf 1499191)) (node (lf 4362469408) (lf 3178761) (lf 4362469408) (lf 4362469408))) (node (node (lf 1140957193) (lf 69825364418591) (lf 100067101294636) (lf 1140957193)) (node (lf 59376849494058) (lf 1941613) (lf 15301640276) (lf 59376849494058)) (node (lf 549473243359494186) (lf 8523800663) (lf 549473243359494186) (lf 549473243359494186)) (node (lf 1630279) (lf 3227943) (lf 1630279) (lf 1630279))) (node (node (lf 2147688456) (lf 128658297356515) (lf 12214517814) (lf 2147688456)) (node (lf 12819226791) (lf 139104396091627) (lf 126459138850916) (lf 12819226791)) (node (lf 35738356244511) (lf 16980599019) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241787981) (lf 3342667) (lf 6241787981) (lf 6241787981))) (node (node (lf 15302230184) (lf 1071984270166999238) (lf 138550948364346) (lf 15302230184)) (node (lf 106114751783081) (lf 140203907735727) (lf 106114751783081) (lf 106114751783081)) (node (lf 140200686117051) (lf 572024230805094462) (lf 140200686117051) (lf 140200686117051)) (node (lf 16174948557) (lf 786439) (lf 16174948557) (lf 16174948557)))) (node (node (node (lf 22541666230281) (lf 68725718605909) (lf 102265856147496) (lf 22541666230281)) (node (lf 11879653543) (lf 15638241449) (lf 1695830) (lf 11879653543)) (node (lf 531458844581576726) (lf 1007699) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 106115624272048) (lf 3162383) (lf 106115624272048) (lf 106115624272048))) (node (node (lf 5435957257) (lf 53332690051105) (lf 11543412780) (lf 5435957257)) (node (lf 1941677) (lf 59930565189677) (lf 17046683732) (lf 1941677)) (node (lf 1581243) (lf 7986667575) (lf 1581243) (lf 1581243)) (node (lf 1630405) (lf 3326271) (lf 1630405) (lf 1630405))) (node (node (lf 6375858207) (lf 59380608049250) (lf 131953610063926) (lf 6375858207)) (node (lf 35737416622121) (lf 132507057823917) (lf 138553901154406) (lf 35737416622121)) (node (lf 69823350956087) (lf 17114816699) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241755149) (lf 3318163) (lf 6241755149) (lf 6241755149))) (node (node (lf 56628540153895) (lf 62129454243941) (lf 13893107776) (lf 56628540153895)) (node (lf 132504104607917) (lf 508967238281003088) (lf 132504104607917) (lf 132504104607917)) (node (lf 140200686117039) (lf 140204511707358) (lf 140200686117039) (lf 140200686117039)) (node (lf 6107619411) (lf 12214255640) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 9961593105864873607174) (lf 68725718556749) (lf 11274977320) (lf 9961593105864873607174)) (node (lf 32438747504683) (lf 1908905) (lf 15436734566) (lf 32438747504683)) (node (lf 12752191671) (lf 2056437) (lf 12752191671) (lf 12752191671)) (node (lf 811075) (lf 3293455) (lf 811075) (lf 811075))) (node (node (lf 47830836387863) (lf 53332622835744) (lf 131952938975276) (lf 47830836387863)) (node (lf 3154468903) (lf 62129722662957) (lf 16107044950) (lf 3154468903)) (node (lf 2072763) (lf 8523849851) (lf 2072763) (lf 2072763)) (node (lf 12175328519692063703106) (lf 3342661) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 53328528744465) (lf 130307497681093) (lf 12482895930) (lf 53328528744465)) (node (lf 62125695672361) (lf 139104127590605) (lf 139654889193596) (lf 62125695672361)) (node (lf 34638576148511) (lf 8389607516) (lf 34638576148511) (lf 34638576148511)) (node (lf 647239) (lf 3219847) (lf 647239) (lf 647239))) (node (node (lf 127005875314855) (lf 132506789404901) (lf 125357211287616) (lf 127005875314855)) (node (lf 132503030800529) (lf 508966138500743216) (lf 132503030800529) (lf 132503030800529)) (node (lf 140200551866527) (lf 1148555359906676926) (lf 140200551866527) (lf 140200551866527)) (node (lf 6174711876) (lf 647192) (lf 6174711876) (lf 6174711876))))) (node (node (node (node (lf 4630618117) (lf 531476438915268630) (lf 15301640216) (lf 4630618117)) (node (lf 57727649128487) (lf 1908967) (lf 1695811) (lf 57727649128487)) (node (lf 3959873587) (lf 1085498367650955440) (lf 3959873587) (lf 3959873587)) (node (lf 35738289045536) (lf 3285391) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 1695919) (lf 53332690001951) (lf 131952670539816) (lf 1695919)) (node (lf 128654538801323) (lf 16040960235) (lf 17047347326) (lf 128654538801323)) (node (lf 12416639145) (lf 2007269) (lf 12416639145) (lf 12416639145)) (node (lf 11953940561512599404548) (lf 3277083) (lf 11953940561512599404548) (lf 11953940561512599404548))) (node (node (lf 2147688470) (lf 6913024035) (lf 12214460470) (lf 2147688470)) (node (lf 12819243183) (lf 59930162339885) (lf 16107044960) (lf 12819243183)) (node (lf 1564735) (lf 8255266875) (lf 1564735) (lf 1564735)) (node (lf 1925339) (lf 3195211) (lf 1925339) (lf 1925339))) (node (node (lf 441380254091886627) (lf 4353927054535982596134) (lf 125356808634426) (lf 441380254091886627)) (node (lf 62126769446929) (lf 132507192090855) (lf 62126769446929) (lf 62126769446929)) (node (lf 69823216672799) (lf 2089087) (lf 69823216672799) (lf 69823216672799)) (node (lf 1958095) (lf 1695751) (lf 1958095) (lf 1958095)))) (node (node (node (lf 581639) (lf 16779034843) (lf 17046683672) (lf 581639)) (node (lf 57177826205734) (lf 16175145189) (lf 688207) (lf 57177826205734)) (node (lf 34638307581975) (lf 974931) (lf 34638307581975) (lf 34638307581975)) (node (lf 12953575609) (lf 3178765) (lf 12953575609) (lf 12953575609))) (node (node (lf 2214731789) (lf 140202699612319) (lf 102266124582956) (lf 2214731789)) (node (lf 59376849494028) (lf 62129722712165) (lf 15435874388) (lf 59376849494028)) (node (lf 549473243359494170) (lf 8523800631) (lf 549473243359494170) (lf 549473243359494170)) (node (lf 12027664488512300269574) (lf 3309867) (lf 12027664488512300269574) (lf 12027664488512300269574))) (node (node (lf 155037179559963) (lf 1876069) (lf 12214599734) (lf 155037179559963)) (node (lf 16040452263) (lf 132507057873069) (lf 131956697071716) (lf 16040452263)) (node (lf 69823350956091) (lf 16980599003) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241755205) (lf 3178833) (lf 6241755205) (lf 6241755205))) (node (node (lf 1368103) (lf 1071984270166999206) (lf 139650460008506) (lf 1368103)) (node (lf 132503030849705) (lf 140203773452463) (lf 132503030849705) (lf 132503030849705)) (node (lf 106115691372719) (lf 572024230804963390) (lf 106115691372719) (lf 106115691372719)) (node (lf 16174948497) (lf 16912449543) (lf 16174948497) (lf 16174948497)))) (node (node (node (lf 9740061023700435124228) (lf 53332555767885) (lf 105564391079976) (lf 9740061023700435124228)) (node (lf 101716705222823) (lf 1974505) (lf 786511) (lf 101716705222823)) (node (lf 531454995955236886) (lf 811091) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 565315) (lf 3211535) (lf 565315) (lf 565315))) (node (node (lf 11879456905) (lf 53332555735073) (lf 11543429164) (lf 11879456905)) (node (lf 3288719399) (lf 68726792478765) (lf 786518) (lf 3288719399)) (node (lf 16980123835) (lf 1908921) (lf 16980123835) (lf 16980123835)) (node (lf 1712327) (lf 3350935) (lf 1712327) (lf 1712327))) (node (node (lf 14966841503) (lf 57181383442500) (lf 138550679928886) (lf 14966841503)) (node (lf 62126769446959) (lf 139104396091597) (lf 139653412798566) (lf 62126769446959)) (node (lf 69823350956079) (lf 2072701) (lf 69823350956079) (lf 69823350956079)) (node (lf 15906513101) (lf 3285391) (lf 15906513101) (lf 15906513101))) (node (node (lf 56628540137507) (lf 57731273498665) (lf 12885590080) (lf 56628540137507)) (node (lf 132503030833297) (lf 508967238281003056) (lf 132503030833297) (lf 132503030833297)) (node (lf 140200686117023) (lf 140204511707326) (lf 140200686117023) (lf 140200686117023)) (node (lf 50583239802948) (lf 12482723864) (lf 50583239802948) (lf 50583239802948)))) (node (node (node (lf 1302673) (lf 12839492374438441861196) (lf 11274993704) (lf 1302673)) (node (lf 32438613270563) (lf 1925227) (lf 16107044943) (lf 32438613270563)) (node (lf 12349530278) (lf 2007267) (lf 12349530278) (lf 12349530278)) (node (lf 1613893) (lf 3326223) (lf 1613893) (lf 1613893))) (node (node (lf 47832447000599) (lf 6913040483) (lf 138550008840236) (lf 47832447000599)) (node (lf 4228243499) (lf 68727060930637) (lf 16912449622) (lf 4228243499)) (node (lf 1581229) (lf 8389615723) (lf 1581229) (lf 1581229)) (node (lf 1695949) (lf 3211591) (lf 1695949) (lf 1695949))) (node (node (lf 53330676293657) (lf 9003074085041039229124) (lf 13893058618) (lf 53330676293657)) (node (lf 35737416605713) (lf 139104127590573) (lf 35737416605713) (lf 35737416605713)) (node (lf 69823216705591) (lf 68727664902236) (lf 69823216705591) (lf 69823216705591)) (node (lf 778319) (lf 196615) (lf 778319) (lf 778319))) (node (node (lf 100067236446375) (lf 15638257893) (lf 126456722931776) (lf 100067236446375)) (node (lf 132504104607889) (lf 132507192107217) (lf 132504104607889) (lf 132504104607889)) (node (lf 140200551833775) (lf 3187075) (lf 140200551833775) (lf 140200551833775)) (node (lf 531476438915366982) (lf 1695768) (lf 531476438915366982) (lf 531476438915366982))))))
set_option maxRecDepth 524288 in
private def p2465584 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x90c12a457b8af6164c27a454180b606321cec315068e0d240e781bc82bb057408a42bb855e150415d839c8b3312940e44597892207222cac32905a20d9216ec2dd0b29036e06d809285bb0b4416e84a103911656267849b05ae07221dcc2d9077110ee21e82d10875059e06e80e5086105960b38165072d0e1e0e783868783053c289404b8016002402543b985be133a1bfc1bd06fe00041dc810b0782069a1e8c1db03be08f2009c0130125073e0fc81cf03f50e1e1c383d1043d164e0cd819703f50ea600a805b0099018e1d480628b1b0d14114858c8a830abc12d81a10739021604284150a8210a22c8c2e304dd150620e83f10286105c20c841f084207c402f853703f60634026818b007a0014019814b002d05860a28410810b1504035845709661034236816109060414251848d07de12fc26481f100be07cc29b856503f607e40c6804d007a085c06a8013010a0e5c1cc8381073a069c12182a38146019a0b0c105094612341f781250992159425f816109ba05cc08e416380be13220b0c1f3068a07c41968573044a07e418d836b02c6058410b82a309e90eb61d68078855f0abc2c7c24104a907ce0f9821103f116360b1836e851f06a4147458b81ca15d4255458981ca15d2035c14500d5161e05780ad003602841bf838e8b0b01bc0904583824a0ce22c0c475039115fe14b846a8afb053c0c5457b80160024024457983f6001c0e8801a8aef06b4171826c8aeb017c0c64573868a143a2b8c1b504bd15be14b83388adb0a4c19c456b8422085c0de4569829e06222b3c0e50311143e196850e8a8315042b384c887130e241dd819884d30ccc03a827704d1159e20684b30ac712fc11ac03f03e206cc11a81f88a8315042b1814308b5159600a805d0099158e2a085630aca159c0a184768acf057c2978147028612141bc8221036611e22b2c143020e14f423c456382860fe22a0c1030a82103423681490a7a12fa2a0c54107ee051421780d9031a017c2324541820605240a28541029214f428984368a83144c1f943a185020ce2020c04f07420102289c0d9031114060af832f020e144c08980730a010f5e29e81b3028e08841bc415b82b60f5a280c0710a810f7615e853e87b70ab412a43d9865e044a1ebc10700e60274089830b02590f5606b82b109e90f1e0bc85008783090c18d43b78206044a0d9c33507ad06c60f181b2833307740cc41af83ba06ba0ccc199036106be0cc81ae80030edc00043b5876e0ed21c9c3b7072500761ea801c875b0f641d643bb87b20f021cec3dd078d0e061ee838087330f741dd439587b60e5200ec39d00390e561ca801c87130e6400e4001871200022a0c00b0a8114fe13b84e8802f002400b4513820e144a03cc00d00f107ae0ed81ea834f065c0d341b1801e06c20d7c00f035d010e00580428083002c020437d82f20df2279c1290a7d08c60f2823085e3079c17840cb864e13ca053c0cb014d0f5e0f8803f04050e6e1cd801c86fb0d541be438187020002075c0f701d600a2116c2e906ed08ae116822b09e90ea600e839507b60ea21cdc3d70735146e175851b0a951586232846f044a118a2afc28305d60c1a2aec1e703c609c22adc3c506b905be0b8816f005114a60f381e50892106c24e837b09e3051c27840f9858a14a2076c0f901d915660bf81810051155e0f881f88aab0b041b042ef83ce0784183420583e2081203dc07b05de09ba2a9c24904d90a3e147825e8aa30c3c0fc454f867a0d72155c2490a95029e15580a68137006404d454d863e0bac141826e8a970bac13643cd89820cd422c41bd879a06f22a4c1f10a85151e13d80928a8b040c08b4543843207e22a0c03b070914fe18e84ea8a7b00fc19a81148a770ae41ad4397872e007208dc07d02350f261e481bc846b08d40234539824e047229bc05f008d14be1a58143090a051429784408a6b08fc15e82548a5f132c297831d0672103c260805f008e00fc22c8127085614c606c818c8a5f132c298852e84af095c18b81fa8a5f0a5c14e852e8a6703840c6453180be103a297c4db085614b6072818c8a57050c24243cb85360c221c3c1bd070e0f2a294c35f06260952293c2c109c91496005800d022d148e12a831306b5148613b851f80ea023a1d9c327051a0ce20b5c01d02d60e6c1eb83b2859b0ba416683028a3b040c08a40ef81de00a228dc32106ed140e1a5850281e303fc07880288a3307bc014435986b20f1618a81f886ff0dfc1e281bc86e30b9411283708a2f0cf41ad437383e2080a1b8c37306160dc228ac3450259144e197815f02290f1e1e381bc82f705ec0be80288a2311f416884808a1f08941b7450d82f20472285c143096505de0ba8177005109a611f82688a1307ec0f884028a0f07641b2450586960d92281c2eb06ed14061aa813289ff0cf427ec2c506b513ee1a1835c81db03b401443a583e207ea1d0c3a107ba0e9227cc1f1063513de07d830689eb00740de839707ba0f1a279c27f06710e7e0aa8188871b040c2784017803a005c1ca83db07190e2e00e838b073d13c61998075022513be02f818a89db03640c344eb85320ce21c2c001003a0e041ee8396870700041c2838289d308fc12a44e7800206f41c183d9079113961a1835a89c70074074839507b60ec2270c335007e081226fc0e10311) (ReplayFast.packedGroup 6 0x1a429d849a80d301a40f0849c80d307940348025012901a6034849a83cb08a40114069804e106c01182c100d1009601281e48457009c20d807d051215720f2c4a7067a008c013841b06b60ae4160849b00d301a4219402583ce07941be8185004902d615f8360804f0ffc01384990892125411a8490804f009c23a8125016a07a60a3811c816b126405a802708ea12542fe8573094a04dc06440b5804e11d425383a70696129405a844902060cec04180230a76126c0f08528804f008c0f281e7004e129c1bd81470acd009e013814f019207a409e84a483d30a1401182e504f2039417d8023045607a424c422b80460a14172851705620afc19e81570656121c1f3836b04561252142c023093a078424d8535094a009c13fc14f079d078613f8284804f159c0114025804e00940f281e706f60e9c1aa81828047008c25081e103ce0a5c18141c581b215d20e1c137094902d60f281e705210256272845e8047025404182ad0942070c0e280b509360b7416a82cb064e0a3427b8027004607840f281e706f60ce41838191020102d604a80b5049e020c03640958942106c04a80f305320bba148c17306f5025604a841a837f037c27a4095837e128414c809505dd0a160f181e70aa506fe25081c5037e0a141708607064e11d41488027004a07940f382ef0c0a1714068844903060e7c22e44f78a2e129a22ec37b094d0a1625081c3038a0b74142849d055a0d8c11f825503c2079c13984f708ea0c9430184eb08920ffc22e8494850b0a142ae460981b202b2302c475004e008c17780d1020213ac224839f0c09181e14880fb05dd18162538355074d0e8e08383a28c07079c0f28375094d180602980468bff12c42e084c68bfb0cf428745fb820614f21ecc3d90bf6133413c84ce8bf709dc13d84d287b3108c213827508490eae185835a8747057c1ec4079875601e20ebc30703ae0c121cdc219073508b61a8822c87370b142ee404387360e8c02145f78bee0d0c230857501b217e609c84348bef122424783e90aea0ea406a80d9086a0acc1ad835d0586084c27a814d02721182165c2d3059616622fac1390191164603785908be70b6c16785988be30c9c2c145ef86aa0d441a985ee86ff065c1bf45bb81ce16ea1c2c59307090bc61d382f088d7077c235422383be088a18cc33506310e0600583808457077c11542ab84fa0aaa2e9c08301090c8e1928322851f0b4c147443b85a2174a1dcc3b9087517be22f81c88bdb08640fb451d829214722f5c0dd011d17a615c82548bcf051421845c3857a13a2152c3270b85028e05182a4879f04f406442f9855a0be20f5c3cf03d507660ec81aa8bcb04d406445e3820a0c6a2f0c1ab0375177e09c83f28bbb0d0c1af417582ea176e176837684530ae42744165865e05941cb822906dd17661928338874f079c0f2837485e305dc0ca42a7854e0bc2027c39b074e13d40278347025d047e03e811e8baf0c541b542b3867e0acc1ad425383f60c5c129438384820e0a2eac0bb016e099a2e9c27d04920b9e194825e84970b9c125826e8ba306b420a45198abe0f5428c45cf806600d417e43d585d60dd402b837687630b0428b40e982a2054c1c5839507620f54109821b0b7606f407485cd867e0adc1ad43d5872a0ec41ae8361067e0d041ea84f5059203a22e5c0e707ab0afc1ea4049807e01222e4c28100ff0bac28d8271019a01fa084c109022d171e0aa832f076d088e113822309e913ae09384ea8193032423045c5864e049c2e1c2950671170610c855a81930324236855b043211922b8c27b0ae116fe10c854e89d309d427445bd84f6023a2d6c2b10b5916ee06b83d509ea16b619f835a8aef0a2413845358572145a235c225044e05aa233c21906c1118e13b823f0b59117608181550a790e3e1ca838f003510be073818c882b07c40ff43e3847e01d41334319807e14f418c820281930c9429a846b0ade118c06481270886119c22d846507ee017c2db40c988ce116c23283f700be14d4235832507c6117420a85bb021a0324297846306ca0ab416c842f01b214dc1d480ad030e00f42b0c0bf02d5032620a80c908d214d4235828108ce116c232836707ee017c23084630ac207c40c685bd06420cec2bb40c98a6a11ac22f85bf069e0d340e482970a6a11ac16b826106ce07b4184830301920bc22dfc41508ce116c23283f700be06342dec46708b614d4235832501b210bc16c83648b77119c09545b9835a081a2dbc03f008d14d629a841508ca0c9414e833907ee118c0938461046a110a2dac289067115fe15e82f68a6b0fdc233845b0b121192233c5b50afe050421785b504e60a1c23482930a6a119a2dac46307ee0c942c1844308c208d423245b3807e1472290c0d90a410c8e1a583228b6314bc2ca459f80be0132067c0cd019e0dda2c7c04d000b00140fd4115865e0452077c0fd01dd0456081815502290ad615a858e870300f41c2410982120e022b8c2b90b3d0aae1248571055515de19681ff0aee0daa2d7c125023916b616282548b570b041ad45a9827e10e22d3c13f086916961a185a384320d722cec4970b39167e072859f05ed0576083803b02b91686174835106e90e0e1e482430705167e1d4835b06c206340c4833f0682087402c80c509e916761f6848b09e9149629283e08b37)) (q (ReplayFast.packedGroup 6 0x7341b583cd00f6009c16e854d012e08ea022c007064a011420f841d085215242104045800e0c74030831f064a0c9c0448045000e0c9404584b109b20784263408b800e0c9c04581c3004e12b42a484b88117001c193832509a204fc071843e81130a04175854b07aa0dd40db82310abe0c0c0e081c701d60b82022c007064a0c9c0448045082d022600383250112109c1cf84208113001c1938325047a125c24583ed095613242618571098d01860038325004a03b2022c48103c6120a003c007008a0bea003c04500c20224003833904e6093c2e08394811300940f44061800e15b2022c007050e0ce2003c30f000e049c02280610a860ac2030c007024e0ac40038129024e07ac15f81cd05ca0d2c0a2813d03ce079414282dd05d6140c1ea80ef0306157c06681b70aed011600381270089001e1878061000e150c0444007800e0ac2044c0070256050c0e64061800e011622583350951001e022832b008a0df402280070097093c2e082fa800f0114003804b06d20bec187824f03f6067c19b81eb00be167c00881b103760bbc1ca8277011613540c3834b0a0a051c17f83768097001c02281eb05e60f641ca4045824a0cdc0f58045082e106420e842100be17040308429084e0b2c1758503036e051c18380d1030d01160038125066e07ac187830d0096164c0fd81cf008a11cc23e81a508f6150c0f98565090614141568145027a095421880c904f6161c1e88480808b012c18781cf03f6164c0fc8007066e07ac18682ab06ae086410a83a70bfe0b2c17581ad096e130c0d281b706060c1c15680d104aa022408c822104020114046806f049604840c0823101d60704170411986ea0dec190811904dd022624b83a9061a0c440268047030e022401e814706ee0d54064814b0b3a0a8c1c043a7861e07e410c81c38386130a155c30f00960aac1d481fb039e164c003833703d60e9c26184c9098e125c0d2834b0a0a140c16c82eb07aa0dd41568179087208c406480d90412161a1d3c3a9061e073c2c9805f0b3e07cc2c783a7059606dc1758303060e0ab40688187028e140c1bb84a306aa0d4c06485f30b0e10fa1d3c30d099e136424f8505055a051409e8255087a032404585868557001c0f580e50aea0c3426184c904f60f6c282404b800e049423b84ad00960e9c255404b824a11dc0f584b30696012c2588503028e05fc255805f030e034411d404b824a162c23b4007800e0cac003804b05550eae2a1848285570c3c12781f90556086417d42ab804a0da42d882908097001c025424f895e0cc4254404b86fa03942ba82fa800f0cdc1878249000e10740fd819f04be012c213843b0852150c210404b855a012c1d584288097049420b82df082203842ba8420800f092419b830f055607ec0cf825f000e0ab41d5400784920cdc18781fb033e097c15681cf049e0494025848305be14440b38431015e001c0d3847b077a15941c9801a8097092419b830f03f6067c025825e87230eb41c8404b855a093c20d804b01b20ffa20dc2ad049e03942ba83ff09920b7c21c43ff87520c3c0e781fb015e001c0d383bd07cf0e4c2bc42ab824a07ac23b82ab06ae049423b8337095608f42ba83d185960bac06881b7060d0ee6175826e855712cc0f584ab0b1212c416882aa80c30c3c02f859f0a6e163c0c58061031a014c05c8016874f017c2fb818a873f0bcc11e4395861a0bbc12a82ad0a0a0a421bec37d024a0afc172437d88f20cc423f437188f60494227436b88a20cd425c436989a60cc425e432b884a0cc420f42fb898a0cc425b42ef89720cc426642bf86660afa172c453066a12ea16ec455066a12f2165c51b05d604641384291852212fa15fc33108990ac625b8335089d0a4619884d4847b08f4136c4290b82107211ec05f047a14b42ff423d8a5a13620f5c025099600940f5826d085507ae01281eb088208f422c8125038a1212142c05f0a6509b609383cc847b009419a84c081db03b426e41eb804a051426e802501db07ac2654023804603b211dc0230a3103be01180ee8393008c0e4416f804605ba115c0230ab105ee011817a82ef008c0bb40eb804603aa078c02301e100a6011802883d7170425a41e989ae0cc426041e7885a0cd421b41e5888a0cd423c41cd88ae0cd425f4025865e0094196844c804b0cb419584bb03ca0094196830f039a12da0f2c32d095100961928025024e16d2012c025065a107a0f1c1c308f907362a184be83870c3413d85e8804b0094196847906560cbc19681c3065a07320f0c2190aa1073618784bf0952150c25b41c389760c9414385830899038e18682bd012b09ec12a4025865a009425b404b877210fc16a84d8804f0c2c29d402580be0634012805f09de0da411d81cd0479009607180e501aa017c02583d109de05641b4839503d608f2011c499004a008c24e822b004e078c0f3857700de070a011c4910046025424a83ff00d21124013812703d1008e011809506e21252034c2250365009624a8027053a0ffc034845f004a129419280950b0611240af85fb0891070e22480950b8e11d204ac025094a129c1a5860280c30184217400180020f0a034c1c3004b009c01284750252078c0f38069093a0a24136831f067101a6013802508ea04a40f282a50935009e013841a804b008c012845f0686) (q (ReplayFast.packedGroup 6 0x108414b85c107da125c24580170ab60ea40c58189042a087402c80d101aa13d414f833f06b6083415684c306120c1417681b903de07b412f822b00520724190805b845e0de201ac18b0312016401a4047802e09342fd84b70087005c2774035816a081c2dd40178082016c00b84dd064a005c020805b09ba04f40a284410082005c237814908b200d402f84ca806b0104299853109b613ac2154017828e010400380470a5e0c9404b837905c6088401a81f101ee014c0cd804300be14dc04080a7015603240a581f90b1e013410b821103fe077428282ad002e021400a8160810b0e2c1c084f502320e7412380a2810300d40208147008e14bc1bc8221000e010c29b803f00be07c40298325088e0204064814b03f2163c02682170a0a051415680170859010e0a3804700b6010c05380ab010903960a8844e802f000c057803301b2005a053c0970276029c1e34043806a07c40038041028e011c29783790442080c01f844e806b00d402f84b6806b0204064814d029603940868041028e011c297837904420c9425b859f0a6e00d410b8505055a051421b84930156000c20f80d9015d00d611c81db006a010a072c081019205242264081827a011a03dc149079d011e003805b01020cec1a9835100f616640a5814d029204140e58457097e07c41d2831b02c607c402d848d09460fbc0a3858f008e0474093842907520e5c1c083990486069a040c05b02c6051c02d814f08ae03941bb82eb023a049c04040e589b2016c0a3818d01ca078a0a7c14f02a3040c1eb414f80b612fa090c2d70a0902ae093829d0bb1020609080cf010101ee1a5835508d9016e020807b0496016c190831d06760d541a98351000e170424b848b07da11940e4814b029a072c11e84c709d612dc21081f10aae0ea42f1821509ea09040da405b828e09bc0f880070b82125c24583ed049e02ac1a1814b0bc607e410a821d074a053c263837705d61314122837f0b3a016c2c740ab8b82092c13781f108ca0a042108007049e0fb42458497021a01041d4816b017202fc0a8855b042a0ea413f81eb072615e40554281824e143213fc0410a62182402c805b0ac109be2e084b683bf077c0ee424f80aa014a028c0510c01092e12581490499092e125824d8b82113a125c0c906aa170408183d7096d08de1a0833f046d053e2d6855b029e087411b40ef81de0f2a0eec1dd082a124a11ec2070b5a02d411bc4f50b76150210fc0a706ed083610382b309ea08741618360840f0d040a742018066138a0fec225063107ee083853c83d70b2415b81bc823f0cbc08f41e9800e02220f3c3450059010600380408347068c0fe4009800e070a001c0090005074e19981d2805b001c2f14003805a000a0cec19d0705074e13b83e2837f001c28e41ad800e151208cc00f023106ae00383b681c30c540704159855209320abc5df019102d610e80b482ab141c0d5414f842a0d7208fc3a30b220db2021c00b008503861c383c48007000c1c74089808211ec23b80890b82120a044c04108f60fe423b80890902053c20b8325023d02260708041029e105c09e845b02be11142e2847d01120af42f34089824e13a4044414f86ae04f42e940e18082038208fc4eb088a08d423c40e188f606b42b984788113047c23f40418082022420084ab096613bc0a780c902ae0564247848907d215d42a7821b042617e42e681be8113010404480e10992079c0aa844f028e074c1d485390841074e2a782150a2e074c0a780c902ae05642ce85cd02a1079e19e836d0316062428b854f0176016c02c81d3054208542ce40e1808202242e084ef028e055422b80e103c714e421440e18b82017c298843f0afa17d2044c0890809010602084ab03c61002020c041028a03840f3843881c3051421c80e1079d079e263813d08ca053c0828345080a0c940978515013a07a40f3842083d313ac22785b3096d079e1f6849706ae03641d4818700b207961c583d3096e07c42ab81cf0416087a020c04103c7017c2be83ce808309fc0a283f3027a0fdc1e083f1064a137c20584eb00820fd20cdc19b032e07ec2444115858a0d82070c0e10ad101061a2850f068a040c0aa8115025e16341b7820d008107860d281fa800300040cc41c38686178a029c053040506d614784c2835b04f422d417f8016003c1034151827210e208cc1dd071103de005800f040a0faa076c325074103361628522811704fc21f406183de157a003c08b000e018406680e382e616ba06bc15101ae0622045c08b000e03361fa83350805025e1a5837680730c0c01c83048117022c0038097024e047a045c08b000e025e20183310811022e143800707f2018404580070616101420685a30801022e003830f064a0d2c19c83fd07f6022c20582eb0a060b2c1ea837502f205fc0db81b5005208c4064823b004e10ec015820901a203dc20082ad080e0fcc28481cf034a161a045c007080a001c1f88401064a03941a5818d0ace051c1bb82e30aa208dc17c8504811316fc2064061800e103c19684028097067c12c404582861372013c2eb05060c0a012c2830a95001e00380250095001e0128007064a0a42012c025008a001c1938325063a0c7c03080890116047c1b5802705b9022e08f81cc80f717042654025808a0a240038327064a0c7418f8025024e) (ReplayFast.packedGroup 6 0x12b400282c5032a001c1f48489028e05b40b98461089602141a1815d035604b41af80bd0426086c027412f820a12cc1a1800701d213f425640e98802046422584a9007e045c0378075025d016e23b805b05be0ab409e80c901d2105c093844507f211e411a800481d310c4044847102ce03a405680a107f2001423c856503e2155c2bc8393023d016e1948365069e0d340e48363064205aa01dc05b0075059602d81ea8243016c273400380b6000a08fc05b0ad5013e02d804e8183016c0b2409780b60aea048c05b0af5023e02d81bc8103016c1c5407f80b60f22039c05b0a0101c61f98017086100ee13b803a80b7123c00381de80ab09dc2914051831601fa024c1ed004d00ce0af811e800b12ac00280a9080a005c2d4847a80630d4c02d402f82ea058c0788188800b10e4002802f098e00c41498032806310e4002802f098e00c4019c4c300aa0482018c005080a113c25580170be211ea017c405005e0ecc0198370805f101414b8121092e0fb426184ab096e005c0f8847b06e204d4232808f040e0e940e781e7034a0672002c439012e00bc2028031000a060c23d812907650016202849707da108425584b7007e07c40248051035a001400a80c100e20e12018c4c3080a04840a380810842118c255800709160fb402884b7007e07c410285b70092078401880728103060c23d812900c703ec0ca402f812e048421c84c7005e130c02ac091095500be20281210582125c24583ed034e108406e80ad015e02fc0408405092e0fb425b84ab036616dc02a802f00c5069e0c180e508f504be09781330319025e04b84048333052c1bb41838082132c0a0c083003904de0a5837480b705dc02d802880730ddc1ba83050072015c0bd80c70456060a090c4ab0242005c20241218992048426584050a5e11ec2558325096e054422783710156160c21081410ade0a4c0a78439098e0f74261412188f612ac0cc84c3080a04dc06484b703e204841928583026e053c064823f03cd066623d813701920a4c2f884b7080a0486090844e82d706a414982e681f304a40b540e582520a92048c4050b860ae42458497002e053c23d8517011e04a4210827b012a037407c80e9056a0c5c2a380e7042a06f400a83e6811f005c23d84cb06720c7425b80e301c900ee03a823f000e06b4134808f007e00ec0d783c30baa024400a838a808f0a6c0f78046804309840104109874204220c6c3b90211047e08f81088237046c08440ed81da0422030c0610211009e0138108804b0094084418b859604220c4c23b021101fe03f8108830f140c08441798aee04220b5c5b50211058e1ea810882c3172408441598abe042203ec07d0211054e1458108829f0a1c084414d84e204220a5c2eb021104ee135810882670924084413184c206c2097c27d0211032e065810982121312090c15f0bf500860f7802105360c1c153803c82330c9c1468582821312bc084847f0286135409a85a508d1042625780170811004e06e801280e7066408c83bf00e6042208ec2190229000600081fe81d3037405740e7858e02bc0e8825a816302c4099408989020a5c1fc8479024208840738477000e11ec240854909060c942ec80890646141408e80e902b21744165412181ce11dc23d84810b421524241832501120484107858081d311140a8847881cf07a424240df83de0c1a02fc1790272017a044c007011214ba06bc04101a712d400b840e814f07040e382e0814b03742de408181ae137c0a9808080bf0d5410f83c6803b00740a280a6803b005c259841d09120fa424780a70152029409384a90066017c00e850d019100760c5801d01a502960538017089612a401f81bf0be901961a1853a803b052c0a681050686001c27d818d01ce00742d6835b075e172c0fa820b038604c403280a481a705340a5818d04020132053c017014e034c055841c81a703a400b841d014e005c06985c509660b1425640d3814e005c259801707d2123c08683670956139406984a8809708fc02581ba81a715d402f800701be034c0c5835b08d605ac18a8052814f005c2258017014e01ec051411d86961652053c0a7002e112a053c0a701d3005c21a40a78066029c070c0170965029e02f818b002e123c1f484890aea037c07440a38bf612a2040c2c106c20d6c11b81d5015d010e26c85c309a100ce25580178082005c02184ca802f00cc00b80810066005c2e080e1014617fc245849707da0c9c02c82b90ae2108409380a7023605e407bc4e50191029e2e080a700b103862e080070066005c05184b7092e0fb419381f100b203840bc80c9038607e40f08215043a0672070c033064e01642e084b703e2005c0518007063a0ddc17182eb098a08fc0e180c90502108413b858504cd0206192808081ab0c9419384d0816b00a40bd85da814f08a426240598b82130a01ec1ef079500d612e81d8806700d4053813d06ae032405581450336001c0ef80f7020a005c02c805f0a6e167c0f98187006602d40f8803d039e013c06980d5082102d621b84ed083d01660cd8017087210841d484ed00b2041405a812d025e02740f240b5868e0d2407040a7802e13bc051c44f012f17ec25b4085820604142214035802e00d4040c4ef0991011e00c81ba806b011c04085ff0b820fb424b848b002e00d2040c5c109d6)))) (q (q (ReplayFast.packedGroup 6 0x66008835502f6066409882f300420224045802d007a0a5c0638009000a04040a08401003206ec04c83b3023a01c200cc19f003100260088009027204bc013835502f602d41bc822f0391009e0648021005a002415682f30112139401e4009805a004414b800505e6008404480270612034401583b30ade01c401e8035047e0324045800903e215d4200402b852e0c24015802d002200141798021005d00d618e817b015100be0688089007a04ac1158575080216940648355015100b614b802d01b602cc184402d80220a5c1a580c700520bcc010808901160b341928505003f0d2c0b182f30042022415682d105ae01c40e4823f041208bc1bc8147030205f405880c90a4200741ef83fb080207c40f0802d068e06ac12c80770145004614b8021002200dc038802f055a007c0ac81310095007e00f802f052e1764192801101fa00d40288323027601ac07a4035826206ec01a8322805f0a5c00f8325069600dc0088027026205540dd401f804200dc038801105e60224045801f052e001401e802f01d605641848131055a06ec02a819f003a0062017c2f300420224002803d006e01c400f8039046200bc023c11d080100be01082f3011201c40a084fd005e0cec09b403d81c2103201cc03700220a5c0e08353014e00e409885e0806f007c14b8327076600dc077830901a20bcc0108089000a04ac282805f019215d4206803b8b4a100201bc005055a0b4401b840d08ce100201bc2f3004202241d98141002e04ac259805f01ed0066206810f0801004617980210112022c02b8297002200dc0ac8309055a00ec169811f05a2072400c80d906a60cc4046809304c600f41108379028e144a01ec1ff082a0c541ad84b28077008403882f30042022429f80198032037a017c07108c6037a010c02f06960614010800501c6011a010c005005e0d54064835306a213cc1a5831d0642008403a803d07d6100c25f81c904320a3c2ee80f3055a00ec024403d805e0d2c18e802106aa0324082800706a60d4419d832103e208d420681c904320a3c203831b03ee09441af402f830a0164171814b005e03fc07d830102ee00142d78021007a0ecc2ec804701e6074c030404786ce0bcc0238456807b064c017c02f00b2052c14b80050042018c1d982f10bb204c401e8075883e152421440638042001401781250252104c030c3f1006308d420f402f800a00bc071818506ce0bcc023814308ad00be010829700b2052c17482e302ea074c017800500c208d40188309055a0b4423384be806307bc0f680310391018620181f10286150c2064059817a0dda007c269001e00ea017c061084600bc203805909a2061c03a806308a101d6092819480b30164010406380ea06b401f84b880c300bc0948194805f05dc0308423025200bc098803c80c305dc030817308a205b4064810709e1015e0e38056808f022408c80e300420864031403d807a0764023411981120464091405786a2015a08cc2190aae1132074c119084d02c6222844b002e0fd2038c4ad01d211f2015c02b00e102a60588070814f02a405340eb81d601c2080c0a9020101b6054806c82730b3c038412f85b601c206dc2d900e102ce0598070802b005406d4119825e120408c8141081504be002812f02861362097c1350192169409140c5818603140d540ab829e160a035c0ab00d504b606e857e81b3034406c8309023f0b5403840bb85fa02ec17a4091823e07cc0d1809082470084258412181ae022208cc4db0082022208bc14500e1043e0f885ec80b7016c2ec40f5831a05840a5856f06420ddc0db8307032204aa079c4b9046a101a078c059095903b609c807081d3005c203408b8806005c25440438252010c0e68457081a00fc259808b044a0dca045c129053a12cc206804308ae137419c831d02a1010e011808b008603a407d833909b2170c06a4043852a0a6402140e9804604d40648195020a0cc40b9833909ba03541a2823f09f212ca011c0230235037e00e83f080a7089c02940cb820e057c28a402f82120c7401740c785da0c1c063837680ff04fc038405785d2015c2d0403982c6052c18280f1007100ce1a2803280af0ddc02b823080fb0cfc1a0807e804701f40a9802280e301c421f80050b8210d204dc075035901c60a180710869008e091817102de008c04d406f80de043c2dc814c8147068409040638aae1302027c5c3029d00ae07983ca80430084092844b005612d4027815f01461002027c13508c1008601584b50042032c07684b301be12b2010c0210802013c20e8063089601d40818007022e00fc25440638042013c20e8119095a04fc21a853f058a142a027c14700c50086200802b096a013c20e80fb0042001425481fd01f6112c0b78194809f013c19284b3064e12b401584b501bf13fc2d3404f852e160c1c6844a805700ac20e804f02e6112c06f82e30296074c256818f0765037e02780bd82ee03fc14b80de809f00ac20e8297017a0d541a98351069611842cb804f03ae03d40978434809f02f41a883530b2e0c74190804f024a112c015841d05c6052c0e9828f095902f602781250896040c015841d000e06641bb82e303a603a4256404f8056107414b833907660c74256819906ee0b8c0e985af089500ae20085a701f613cc09482f100560a5c2ec84b301ca) (ReplayFast.packedGroup 5 0x8601f822503fa00dc0d6400188ee001423c81f10756000423e829300b500061fc800101120ae424182bd022d00060108417011209ec003847107ca14fc04a825b055e166c0028317034a068423c80010aca155c1118233017500a615e82528043001414e802909060fe423c82350042111200fc379003d010e0b9801e800305fc0004037822201ba01ac04308ed00360028043002e003420680370b4a055a006c01700d60fd40068116802f005c021400d806a05240064035801200d2006c0c9027a010c00b80368017002c00681ad07c1010e0028041003e010c00484b10b121002021c41d0282100201ec243013e042c2cd8067010e02b201dc03d090500de01b80398012102a01bc40d05820d8410c8004806b144c26f80e88063024c214402f801203a2016c27b025900ae19284b280531704002402580ba173c0264021824e176200fc0d3090a01fc29584dd0012136c1608485003b13942f24019881a12fc0fd846c801f031417b80b7017206aa004c019026a0324004800f000a049400e82f30246007c0108007028601fc2928025004f1694206402582b6001c0ae85650336020401284dd00e6032c0508090804b07cc10c816506b1008609a81430192169422b401f826a021200ec00f0252049420983f1000a0bcc0188122803300241798120801f003c17980190112048c00285a50bc9003e002800f01aa0ecc17980190112048c00e840705e6006404482970b0612e40348450801f003c17980190112007c2148043097d003e007840d003f0bcc00c81430111003e00e8007001e0c941f7848d097e12cc11281f105e600640448135019204141a281e1063608fc1218000801f007417980190112042411f82970b06048c007844d03e2079c2f2401d85e6006404480090089006600480d6802300fc04d400985e600840448367052e00240f781ed003a00641a583250bb2004402b808b036e051c11580b1066a041c0958141080207c408b85b10a0a01c415682ff003e0dd40148221019e07fc0bc811304ca098c12a401d801207b40f780c90bde05ec008401985e60084044803d000a00240f681ef052e022c0db805703920d4c0088147045602c400c8339025605042e0840080330414010800706860bcc044831f064e0094038823f071a007427c8400802308b41bb837903920bb4117802880130bcc0108089005a00440648005007a00240a0803a80130bcc0108089000a00b401e80090022032406f81c500750046004802d00220a5c179802101120d540bd80b5045a06641bc822f007a072400c8309055a0b4c03880270a7e037a013c00505e600840448141008d)) (q (ReplayFast.packedGroup 4 0x53c00d400b807e000c00382bd021a00a40cb800b001d006615e81f30bd6166c0168097018601e2007c1f304aa0094007809706260302009c00300820004003803f04f609d400c84b30026107200cc003008200fc003827504f609cc00080190037006c2148413024a176200dc1290026008c22b4019802e000c020803f000e09d413d8001046a107c00984be802f01b40018041000200e4009840c800f001c00ac03f09fe000a003c003008202240a18006802704a40234003800601fc00b400780121362001c0170bca00fc0028039003200d400f806504f6037415e8083000e103401e80af015a039c01880a50026005404e8003003605741c8401f8012136400ec5c10961006601a803f002e00640178429057a007200cc035007e00e400b8005007600bc07c813501920064293802a803303e418e80270736006400f811b0442115c0d984be8033051c021801908ad00ee0948016807300fc01d803504ee170c0048038807700fc00480448073033426c40358286005e00080350076005c01c806b07ea01ec26f403b822e00d601a8005007e00ec10c8115043213ec07680c8808f054c2ec40458b8603a201fc03f01e2134201fc14300e100de19f8315000e01f404783bb076a06bc2fd805302d10086003803f044a008410182e30bad) (q (ReplayFast.packedGroup 3 0x37428f85c108950026004801c801b00040a18001000e02ac002800f002a00342e084570ac61032006c007000203e400680090912112c2598401096210742548103058203742d585550a4e0c541a0821b0a7a138405680bf006d003e00a80170b7e115c000814f001e004a00bc00909660ec4258401580fe0002009c0330bc90006006800080070394001400f8266000a005c2930005001e193800380060104000807f002a001400180070082000401f8017001600ac007844b009e160a007c007000600fc2e1814f004212a2005c013000e005c01f800b001e170c12b81970031003e00b80030026002c02080010072) (ReplayFast.packedGroup 1 0x40a18005001a002c0038583000609b4004840d08ae004425f4009801a002c0038583000609b4004827900fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465584 : (runProg 5 (evenMask 217) (s2465584,get4 s2465584 0) p2465584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h58 h60 h64 h74 h82 h94 h100 h108 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u107 := (R u124 (R u108 (R u100 Z2257 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2263 100) 108) 124)
  have u112 := (R u124 (R u108 (R u100 Z2266 100) 108) 124)
  have u76 := (R u124 (R u108 (R u100 Z2269 100) 108) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u73 := (R (R (R (R u74 (R Z490 u66 66) 74) u76 76) u90 90) u106 106)
  have u78 := (R (R (R (R u74 (R Z492 u66 66) 74) u76 76) u90 90) u106 106)
  have u14 := (R u78 Z652 78)
  have u77 := (R u94 (R u78 (R u74 Z684 74) 78) 94)
  have u80 := (R u94 (R u78 (R u74 Z690 74) 78) 94)
  have u110 := (R u94 (R u78 (R u74 Z697 74) 78) 94)
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z387 73)
  have u75 := (R u74 (R u73 (R u65 Z415 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z421 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z422 65) 73) 74)
  have u140 := (R Z3433 u208 208)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2465584 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R (R Z2192 u44 44) u171 171),(R (R Z3951 u76 76) u106 106),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,⟨(R (R Z966 u67 67) u81 81),(R u124 Z2678 124),Z4075,(R (R Z966 u67 67) u81 81)⟩,⟨Z1229,Z2892,Z1229,Z1229⟩,⟨Z1598,Z3319,Z1598,Z1598⟩⟩,⟨⟨(R u71 Z321 71),Z2382,(R Z3992 u112 112),(R u71 Z321 71)⟩,⟨Z1032,(R u37 Z2703 37),Z4125,Z1032⟩,⟨(R (R (R Z1393 u75 75) u89 89) u123 123),(R u121 Z2939 121),(R (R (R Z1393 u75 75) u89 89) u123 123),(R (R (R Z1393 u75 75) u89 89) u123 123)⟩,⟨Z1729,Z3424,Z1729,Z1729⟩⟩,⟨⟨(R Z515 u9 9),(R u57 Z2493 57),Z4016,(R Z515 u9 9)⟩,⟨(R u7 Z1146 7),Z2768,(R Z4146 u107 107),(R u7 Z1146 7)⟩,⟨(R u94 Z1541 94),(R u57 Z3111 57),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u101 Z1891 101),Z3645,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z778,Z2594,(R Z4056 u106 106),Z778⟩,⟨Z1197,Z2804,Z1197,Z1197⟩,⟨Z1568,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z1568,Z1568⟩,⟨(R u101 (R u71 Z1988 71) 101),Z3905,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2276,(R Z3955 u76 76),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,(R u124 Z2682 124),(R Z4085 u106 106),Z980⟩,⟨(R u57 Z1250 57),(R Z2911 u128 128),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3327,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z2392,Z3997,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1076,(R u101 Z2732 101),(R (R Z4132 u106 106) u107 107),Z1076⟩,⟨(R u124 Z1438 124),(R u121 Z2977 121),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u100 Z1750 100),Z3469,(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R u121 Z2516 121),Z4040,(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u71 Z1165 71),Z2773,(R Z4151 u112 112),(R u71 Z1165 71)⟩,⟨Z1554,(R u57 Z3124 57),Z1554,Z1554⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3665,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩,⟨⟨(R u82 Z903 82),(R Z2618 u179 179),Z4060,(R u82 Z903 82)⟩,⟨Z1205,Z2834,Z1205,Z1205⟩,⟨Z1577,Z3230,Z1577,Z1577⟩,⟨Z2031,(R Z3921 u106 106),Z2031,Z2031⟩⟩⟩,⟨⟨⟨Z141,Z2330,Z3980,Z141⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z2686,(R Z4115 u106 106),(R (R (R Z994 u18 18) u28 28) u148 148)⟩,⟨Z1359,(R u57 Z2922 57),Z1359,Z1359⟩,⟨Z1637,Z3375,Z1637,Z1637⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z2430 u107 107) u112 112),Z4002,(R u7 Z339 7)⟩,⟨(R u94 Z1104 94),Z2755,(R Z4136 u106 106),(R u94 Z1104 94)⟩,⟨(R (R Z1472 u30 30) u157 157),(R u57 Z3013 57),(R (R Z1472 u30 30) u157 157),(R (R Z1472 u30 30) u157 157)⟩,⟨(R Z1788 u36 36),Z3545,(R Z1788 u36 36),(R Z1788 u36 36)⟩⟩,⟨⟨(R u7 Z713 7),Z2547,Z4044,(R u7 Z713 7)⟩,⟨Z1182,Z2790,Z4156,Z1182⟩,⟨Z1558,(R u121 Z3142 121),Z1558,Z1558⟩,⟨(R u37 Z1912 37),Z3746,(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩,⟨⟨Z919,(R Z2645 u123 123),Z4065,Z919⟩,⟨Z1217,Z2858,Z1217,Z1217⟩,⟨Z1585,(R (R Z3235 u64 64) u191 191),Z1585,Z1585⟩,⟨(R u57 Z2067 57),(R Z3940 u76 76),(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z2341,Z3988,(R u100 Z186 100)⟩,⟨Z1013,(R u124 Z2691 124),(R Z4119 u112 112),Z1013⟩,⟨Z1372,(R u57 Z2928 57),Z1372,Z1372⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3385,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z2457 u44 44) u176 176),(R Z4010 u112 112),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),Z2764,(R Z4141 u107 107),(R u7 Z1137 7)⟩,⟨(R u94 (R u78 Z1534 78) 94),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R u94 (R u78 Z1534 78) 94),(R u94 (R u78 Z1534 78) 94)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z3632,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩⟩,⟨⟨Z764,(R (R (R Z2566 u18 18) u58 58) u178 178),Z4049,Z764⟩,⟨Z1193,Z2794,Z4163,Z1193⟩,⟨Z1563,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1563,Z1563⟩,⟨(R u101 Z1937 101),Z3854,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z943,Z2654,(R Z4071 u107 107),Z943⟩,⟨Z1225,(R (R Z2883 u64 64) u184 184),Z1225,Z1225⟩,⟨Z1592,(R (R Z3260 u123 123) u128 128),Z1592,Z1592⟩,⟨(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R Z3945 u76 76),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z2193 u44 44) u171 171),(R (R Z3952 u76 76) u107 107),(R u1 Z36 1)⟩,⟨Z970,(R u100 Z2679 100),Z4077,Z970⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z2906 u128 128),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z1600,Z3321,Z1600,Z1600⟩⟩,⟨⟨(R u71 Z322 71),Z2383,Z3993,(R u71 Z322 71)⟩,⟨Z1041,(R u37 Z2712 37),Z4128,Z1041⟩,⟨Z1425,(R (R u121 (R (R Z2945 u89 89) u105 105) 121) u123 123),Z1425,Z1425⟩,⟨Z1730,Z3427,Z1730,Z1730⟩⟩,⟨⟨(R Z519 u9 9),(R u57 Z2497 57),Z4034,(R Z519 u9 9)⟩,⟨(R u7 Z1148 7),Z2770,(R Z4147 u112 112),(R u7 Z1148 7)⟩,⟨(R u94 (R u78 Z1542 78) 94),(R u57 Z3112 57),(R u94 (R u78 Z1542 78) 94),(R u94 (R u78 Z1542 78) 94)⟩,⟨(R u101 Z1895 101),Z3651,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R Z782 u14 14),Z2604,(R Z4057 u107 107),(R Z782 u14 14)⟩,⟨Z1199,Z2806,Z1199,Z1199⟩,⟨Z1569,(R u94 Z3193 94),Z1569,Z1569⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3907,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 Z2285 37),(R Z3956 u76 76),(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,(R u100 Z2683 100),(R Z4089 u112 112),Z989⟩,⟨(R u57 Z1253 57),(R u57 Z2919 57),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3328,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨Z334,Z2394,Z3998,Z334⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),(R u101 Z2742 101),(R (R Z4133 u106 106) u112 112),(R (R (R Z1097 u18 18) u30 30) u150 150)⟩,⟨(R (R Z1441 u76 76) u90 90),(R u57 Z3010 57),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u106 106),Z3500,(R (R (R Z1763 u66 66) u97 97) u106 106),(R (R (R Z1763 u66 66) u97 97) u106 106)⟩⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u121 Z2525 121),(R Z4041 u106 106),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u71 Z1171 71),Z2780,(R Z4152 u112 112),(R u71 Z1171 71)⟩,⟨Z1555,(R u121 Z3132 121),Z1555,Z1555⟩,⟨Z1905,Z3666,Z1905,Z1905⟩⟩,⟨⟨(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90),Z2636,Z4061,(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90)⟩,⟨Z1212,Z2837,Z1212,Z1212⟩,⟨Z1579,(R (R Z3232 u64 64) u191 191),Z1579,Z1579⟩,⟨(R Z2034 u36 36),(R Z3923 u107 107),(R Z2034 u36 36),(R Z2034 u36 36)⟩⟩⟩,⟨⟨⟨Z155,Z2332,Z3982,Z155⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R u124 (R u100 Z2687 100) 124),(R Z4116 u107 107),(R (R (R Z996 u18 18) u28 28) u148 148)⟩,⟨(R (R Z1363 u28 28) u155 155),(R u57 Z2923 57),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u94 Z1643 94),Z3380,(R u94 Z1643 94),(R u94 Z1643 94)⟩⟩,⟨⟨(R u7 Z340 7),Z2437,Z4007,(R u7 Z340 7)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2758,(R Z4138 u106 106),(R u94 (R u82 Z1113 82) 94)⟩,⟨(R (R Z1499 u77 77) u89 89),(R u57 Z3014 57),(R (R Z1499 u77 77) u89 89),(R (R Z1499 u77 77) u89 89)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u107 107),Z3610,(R (R (R Z1817 u67 67) u97 97) u107 107),(R (R (R Z1817 u67 67) u97 97) u107 107)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z2562 u58 58) u178 178),Z4045,(R u7 Z722 7)⟩,⟨Z1184,Z2791,Z4158,Z1184⟩,⟨Z1559,(R u121 Z3143 121),Z1559,Z1559⟩,⟨(R u37 Z1913 37),Z3749,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z922,Z2647,Z4068,Z922⟩,⟨Z1221,Z2859,Z1221,Z1221⟩,⟨Z1586,(R (R Z3236 u64 64) u191 191),Z1586,Z1586⟩,⟨(R u57 Z2070 57),(R Z3941 u76 76),(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z2343,Z3989,(R (R Z269 u5 5) u14 14)⟩,⟨Z1021,(R u100 Z2692 100),Z4121,Z1021⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R (R u57 Z2929 57) u58 58) u185 185),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3386,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z499,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4011,Z499⟩,⟨(R u7 Z1139 7),Z2765,(R Z4142 u107 107),(R u7 Z1139 7)⟩,⟨(R u94 Z1535 94),Z3105,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u100 Z1867 100),Z3633,(R u100 Z1867 100),(R u100 Z1867 100)⟩⟩,⟨⟨Z775,(R (R (R Z2567 u18 18) u58 58) u178 178),Z4050,Z775⟩,⟨Z1194,Z2795,Z4164,Z1194⟩,⟨Z1564,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z1564,Z1564⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3866,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩,⟨⟨Z950,Z2660,(R Z4072 u112 112),Z950⟩,⟨Z1226,(R (R Z2884 u64 64) u184 184),Z1226,Z1226⟩,⟨Z1594,(R (R Z3262 u123 123) u128 128),Z1594,Z1594⟩,⟨(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R Z3946 u76 76),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z2194 u44 44) u171 171),(R (R Z3953 u76 76) u112 112),(R u1 Z39 1)⟩,⟨Z976,Z2680,Z4078,Z976⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z2907 u128 128),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z1606,Z3322,Z1606,Z1606⟩⟩,⟨⟨(R u71 Z331 71),Z2388,Z3994,(R u71 Z331 71)⟩,⟨(R Z1046 u5 5),(R Z2722 u181 181),Z4129,(R Z1046 u5 5)⟩,⟨(R u124 Z1427 124),(R u124 (R u121 Z2973 121) 124),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z1732,Z3443,Z1732,Z1732⟩⟩,⟨⟨Z551,(R u57 Z2499 57),Z4035,Z551⟩,⟨(R u7 Z1149 7),Z2771,(R Z4148 u112 112),(R u7 Z1149 7)⟩,⟨(R u94 (R u78 Z1546 78) 94),(R u57 Z3118 57),(R u94 (R u78 Z1546 78) 94),(R u94 (R u78 Z1546 78) 94)⟩,⟨(R u101 Z1896 101),Z3661,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨(R u1 Z830 1),Z2610,(R Z4058 u112 112),(R u1 Z830 1)⟩,⟨Z1200,Z2811,Z1200,Z1200⟩,⟨Z1571,(R (R Z3205 u110 110) u128 128),Z1571,Z1571⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3909,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 Z2291 37),(R Z3958 u76 76),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),(R u124 Z2684 124),Z4099,(R (R (R Z991 u18 18) u28 28) u148 148)⟩,⟨Z1341,(R u57 Z2920 57),Z1341,Z1341⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3351,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u7 Z335 7),Z2401,Z4000,(R u7 Z335 7)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),Z2753,(R Z4134 u106 106),(R (R (R Z1098 u18 18) u30 30) u150 150)⟩,⟨(R (R Z1469 u30 30) u157 157),(R u57 Z3011 57),(R (R Z1469 u30 30) u157 157),(R (R Z1469 u30 30) u157 157)⟩,⟨Z1765,Z3501,Z1765,Z1765⟩⟩,⟨⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R Z2537 u81 81) u97 97),(R Z4042 u107 107),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u71 Z1172 71),Z2781,Z4153,(R u71 Z1172 71)⟩,⟨Z1556,(R u121 Z3136 121),Z1556,Z1556⟩,⟨(R u37 Z1907 37),Z3670,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R Z2641 u123 123),Z4063,(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨Z1213,Z2841,Z1213,Z1213⟩,⟨Z1583,(R (R Z3233 u64 64) u191 191),Z1583,Z1583⟩,⟨(R u100 Z2049 100),(R Z3925 u112 112),(R u100 Z2049 100),(R u100 Z2049 100)⟩⟩⟩,⟨⟨⟨Z158,Z2335,Z3983,Z158⟩,⟨(R u82 Z997 82),(R u124 Z2688 124),(R Z4117 u107 107),(R u82 Z997 82)⟩,⟨(R (R Z1364 u28 28) u155 155),(R u57 Z2924 57),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R Z1657 u80 80) u128 128),Z3382,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z2439,(R Z4008 u106 106),(R u7 Z341 7)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2760,(R Z4139 u106 106),(R u94 (R u82 Z1120 82) 94)⟩,⟨(R u94 (R u78 Z1529 78) 94),(R u57 Z3015 57),(R u94 (R u78 Z1529 78) 94),(R u94 (R u78 Z1529 78) 94)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z3612,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z2563 u18 18) u58 58) u178 178),Z4046,(R u7 Z725 7)⟩,⟨Z1187,Z2792,Z4160,Z1187⟩,⟨Z1560,(R u121 Z3144 121),Z1560,Z1560⟩,⟨(R u37 Z1914 37),Z3756,(R u37 Z1914 37),(R u37 Z1914 37)⟩⟩,⟨⟨Z926,Z2648,Z4069,Z926⟩,⟨Z1223,(R (R Z2880 u64 64) u184 184),Z1223,Z1223⟩,⟨Z1588,(R (R Z3258 u123 123) u128 128),Z1588,Z1588⟩,⟨(R u57 Z2076 57),(R Z3943 u76 76),(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z2346,(R Z3990 u106 106),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1025,(R u124 (R u100 Z2693 100) 124),Z4123,Z1025⟩,⟨(R (R (R Z1390 u75 75) u89 89) u123 123),(R u121 Z2931 121),(R (R (R Z1390 u75 75) u89 89) u123 123),(R (R (R Z1390 u75 75) u89 89) u123 123)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3388,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z500,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4013,Z500⟩,⟨(R u7 Z1141 7),Z2766,(R Z4143 u107 107),(R u7 Z1141 7)⟩,⟨(R u94 (R u78 Z1536 78) 94),(R u57 Z3106 57),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3641,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z776,Z2573,Z4054,Z776⟩,⟨Z1195,Z2796,Z4167,Z1195⟩,⟨Z1565,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z1565,Z1565⟩,⟨(R u37 (R u7 Z1971 7) 37),Z3868,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩,⟨⟨Z952,Z2674,Z4073,Z952⟩,⟨Z1227,(R (R Z2885 u64 64) u184 184),Z1227,Z1227⟩,⟨Z1595,(R Z3263 u123 123),Z1595,Z1595⟩,⟨(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R Z3949 u76 76),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z2195 u44 44) u171 171),(R Z3954 u76 76),(R u1 Z42 1)⟩,⟨Z977,(R u124 (R u100 Z2681 100) 124),Z4082,Z977⟩,⟨(R u57 Z1248 57),(R Z2910 u128 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z3324,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩⟩,⟨⟨(R u71 Z332 71),Z2389,Z3995,(R u71 Z332 71)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u101 Z2729 101),Z4131,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u124 Z1429 124),(R u124 (R u121 Z2974 121) 124),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z1735 u36 36),Z3446,(R Z1735 u36 36),(R Z1735 u36 36)⟩⟩,⟨⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R u57 Z2503 57),Z4039,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u71 Z1163 71),Z2772,(R Z4149 u112 112),(R u71 Z1163 71)⟩,⟨Z1553,(R u57 Z3123 57),Z1553,Z1553⟩,⟨(R u101 Z1901 101),Z3663,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R (R Z833 u18 18) u145 145),(R Z2616 u179 179),Z4059,(R (R Z833 u18 18) u145 145)⟩,⟨Z1202,Z2833,Z1202,Z1202⟩,⟨Z1572,Z3211,Z1572,Z1572⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3918,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z2325 u77 77) u105 105) u110 110),(R Z3959 u76 76),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),(R u100 Z2685 100),(R Z4114 u106 106),(R (R (R Z992 u18 18) u28 28) u148 148)⟩,⟨Z1358,(R u57 Z2921 57),Z1358,Z1358⟩,⟨(R u94 Z1633 94),Z3372,(R u94 Z1633 94),(R u94 Z1633 94)⟩⟩,⟨⟨(R u7 Z336 7),Z2424,Z4001,(R u7 Z336 7)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),Z2754,(R Z4135 u106 106),(R (R (R Z1102 u18 18) u30 30) u150 150)⟩,⟨(R (R Z1470 u30 30) u157 157),(R u57 Z3012 57),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩,⟨(R Z1787 u36 36),Z3524,(R Z1787 u36 36),(R Z1787 u36 36)⟩⟩,⟨⟨(R (R (R Z621 u5 5) u9 9) u14 14),Z2541,(R Z4043 u112 112),(R (R (R Z621 u5 5) u9 9) u14 14)⟩,⟨(R u71 Z1174 71),Z2783,Z4154,(R u71 Z1174 71)⟩,⟨Z1557,(R u121 Z3137 121),Z1557,Z1557⟩,⟨(R u37 Z1910 37),Z3689,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z917,(R Z2642 u123 123),Z4064,Z917⟩,⟨Z1215,Z2850,Z1215,Z1215⟩,⟨Z1584,(R (R Z3234 u64 64) u191 191),Z1584,Z1584⟩,⟨(R u100 Z2056 100),Z3935,(R u100 Z2056 100),(R u100 Z2056 100)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2340,Z3984,(R Z164 u36 36)⟩,⟨Z1001,(R u124 (R u100 Z2690 100) 124),(R Z4118 u112 112),Z1001⟩,⟨(R (R Z1365 u28 28) u155 155),(R u57 Z2926 57),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3384,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u71 Z366 71),Z2450,(R Z4009 u107 107),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),Z2762,(R (R Z4140 u107 107) u112 112),(R u7 Z1135 7)⟩,⟨(R u94 Z1530 94),(R u124 (R u108 Z3098 108) 124),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z3613,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z2565 u18 18) u58 58) u178 178),Z4048,(R u71 Z751 71)⟩,⟨Z1191,Z2793,Z4161,Z1191⟩,⟨Z1562,Z3158,Z1562,Z1562⟩,⟨(R u101 Z1934 101),Z3823,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z932,Z2651,(R Z4070 u106 106),Z932⟩,⟨Z1224,(R (R Z2881 u64 64) u184 184),Z1224,Z1224⟩,⟨Z1589,(R (R Z3259 u123 123) u128 128),Z1589,Z1589⟩,⟨(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3944 u76 76),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z2353 u14 14),(R Z3991 u107 107),(R u71 Z320 71)⟩,⟨Z1028,Z2700,Z4124,Z1028⟩,⟨(R (R (R Z1391 u75 75) u89 89) u123 123),(R u121 Z2932 121),(R (R (R Z1391 u75 75) u89 89) u123 123),(R (R (R Z1391 u75 75) u89 89) u123 123)⟩,⟨Z1712,Z3390,Z1712,Z1712⟩⟩,⟨⟨Z503,(R u57 Z2490 57),Z4015,Z503⟩,⟨(R u7 Z1143 7),Z2767,(R Z4145 u107 107),(R u7 Z1143 7)⟩,⟨(R u94 (R u78 Z1540 78) 94),(R u57 Z3110 57),(R u94 (R u78 Z1540 78) 94),(R u94 (R u78 Z1540 78) 94)⟩,⟨(R u101 Z1889 101),Z3644,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z777,Z2588,Z4055,Z777⟩,⟨Z1196,Z2797,Z1196,Z1196⟩,⟨Z1566,(R (R (R Z3183 u30 30) u58 58) u190 190),Z1566,Z1566⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z3895 u76 76),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩,⟨⟨(R (R Z964 u67 67) u81 81),(R u124 Z2675 124),Z4074,(R (R Z964 u67 67) u81 81)⟩,⟨Z1228,Z2888,Z1228,Z1228⟩,⟨Z1597,Z3318,Z1597,Z1597⟩,⟨(R (R Z2191 u44 44) u171 171),(R Z3950 u76 76),(R (R Z2191 u44 44) u171 171),(R (R Z2191 u44 44) u171 171)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2465584 ok2465584)
