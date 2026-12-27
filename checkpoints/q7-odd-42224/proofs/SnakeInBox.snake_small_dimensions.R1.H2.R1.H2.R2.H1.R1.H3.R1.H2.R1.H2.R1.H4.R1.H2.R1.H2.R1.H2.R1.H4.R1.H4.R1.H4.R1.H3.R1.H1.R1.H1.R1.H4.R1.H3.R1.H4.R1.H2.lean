import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s2479496 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16107044928) (lf 286739) (lf 286739)) (lf 16040452263) (lf 17248821471) (lf 3416479)) (node (node (lf 1812111379) (lf 139654083887216) (lf 1812111379) (lf 1812111379)) (lf 35738356244511) (lf 15638257893) (lf 3506497)) (node (lf 1302559) (lf 1794253) (lf 140203907735787) (lf 3416479)) (node (lf 10847144907794593103878) (lf 1108007568553951430) (lf 3080296) (lf 11543248940))) (node (node (node (lf 4630683653) (lf 16107044931) (lf 4630683653) (lf 4630683653)) (lf 16174686353) (lf 15504007331) (lf 3293463)) (node (lf 46731190509573) (lf 175926223028272) (lf 16040943843) (lf 3424597)) (node (lf 14966841503) (lf 15906480325) (lf 62129722695729) (lf 442375)) (node (lf 10994736881380318601250) (lf 1794203) (lf 17114816731) (lf 548916))) (node (node (node (lf 95118293082253) (lf 16107044943) (lf 95118293082253) (lf 95118293082253)) (lf 1387137825643986964) (lf 134706081079493) (lf 3227943)) (node (lf 963857191810515078) (lf 11953940565910645915652) (lf 68726792233005) (lf 3457381)) (node (lf 1008894837821505680) (lf 16174948557) (lf 8892402629997261095088) (lf 15033171975)) (node (lf 59926672416781) (lf 16980287693) (lf 69827243663455) (lf 647222))) (node (node (node (lf 1302663) (lf 131955757547606) (lf 1302663) (lf 1302663)) (lf 102816351084699) (lf 131407143297191) (lf 3473717)) (node (lf 18143888236565) (lf 14027382981) (lf 139104127590573) (lf 3359091)) (node (lf 55528894341157) (lf 8043744303020015894674) (lf 2023651) (lf 10469507100)) (node (lf 1433647) (lf 105785658223678075989245982) (lf 141304359002337) (lf 117660227125306)))) (node (node (node (node (lf 1335429) (lf 1597519) (lf 1335429) (lf 1335429)) (lf 35737416622125) (lf 15101206689) (lf 3383707)) (node (lf 10134659219) (lf 69823350956087) (lf 16175145189) (lf 3227973)) (node (lf 6375612447) (lf 1794243) (lf 140203773485287) (lf 3539325)) (node (lf 1035923583015338118) (lf 1108007568553853078) (lf 8389615707) (lf 13892943916))) (node (node (node (lf 13221798021) (lf 17046683715) (lf 13221798021) (lf 13221798021)) (lf 3959857203) (lf 57731139264549) (lf 3326235)) (node (lf 10537312403) (lf 175926222913568) (lf 62129722712165) (lf 3342681)) (node (lf 53330676293663) (lf 1695823) (lf 13577312605488242360368) (lf 524295)) (node (lf 129204227498147) (lf 15101288661) (lf 2072701) (lf 14227767348))) (node (node (node (lf 112711552966797) (lf 17046683727) (lf 112711552966797) (lf 112711552966797)) (lf 1396149973036711958) (lf 8707908163813707907236) (lf 3244331)) (node (lf 1269787) (lf 15369674949) (lf 139104396091627) (lf 3228009)) (node (lf 6644080675) (lf 16174948497) (lf 1007715) (lf 15435874311)) (node (lf 103915728511147) (lf 1135030266031145164) (lf 1720444884026638398) (lf 15033172022))) (node (node (node (lf 1187857) (lf 126458870415456) (lf 1187857) (lf 1187857)) (lf 9224227824150619963546) (lf 8781695141208057757862) (lf 3408183)) (node (lf 1279039888305635340) (lf 15570878660) (lf 9298240007368015970476) (lf 3375481)) (node (lf 11611185315) (lf 1531270608053633044) (lf 2056403) (lf 13892812828)) (node (lf 7449485359) (lf 123710025162911) (lf 141304291885280) (lf 131953878499386)))) (node (node (node (node (lf 1335443) (lf 14362001475) (lf 1335443) (lf 1335443)) (lf 62126769446929) (lf 6913040483) (lf 3260687)) (node (lf 10403111059) (lf 69823216705583) (lf 1925227) (lf 3195211)) (node (lf 6375858207) (lf 1679437) (lf 8855513644349823500462) (lf 3441023)) (node (lf 1908903) (lf 794709) (lf 8523833403) (lf 125355869110316))) (node (node (node (lf 319495) (lf 14362001487) (lf 319495) (lf 319495)) (lf 3691405347) (lf 59930430971941) (lf 3178785)) (node (lf 14295408773) (lf 811075) (lf 68727060930661) (lf 3318163)) (node (lf 10625756950164884652048) (lf 909391) (lf 132507192107185) (lf 1597575)) (node (lf 837765199746654370) (lf 14698586269) (lf 25502392428) (lf 15435874356))) (node (node (node (lf 139271) (lf 125358553464916) (lf 139271) (lf 139271)) (lf 11584834533905444192282) (lf 1892455) (lf 3457325)) (node (lf 10404369013426501148690) (lf 117111747289221) (lf 139104127639725) (lf 3244399)) (node (lf 11476983971) (lf 5839167571) (lf 679987) (lf 16912449543)) (node (lf 130303739125901) (lf 1135026967093543068) (lf 140203773386943) (lf 16912449590))) (node (node (node (lf 5436088337) (lf 126459138850916) (lf 5436088337) (lf 5436088337)) (lf 139100906021037) (lf 1908841) (lf 3359035)) (node (lf 103914386186389) (lf 876621) (lf 69826572574823) (lf 3473785)) (node (lf 15369347237) (lf 1098995421161226388) (lf 1728691) (lf 125354795368476)) (node (lf 7449468967) (lf 8265145767599913156766) (lf 3195139) (lf 1597504)))) (node (node (node (node (lf 1089541) (lf 15301640259) (lf 1089541) (lf 1089541)) (lf 16174686383) (lf 15504023779) (lf 3227925)) (node (lf 1220629) (lf 140200551866527) (lf 7449960491) (lf 3457357)) (node (lf 12819095707) (lf 14027432133) (lf 62129856946281) (lf 11543085063)) (node (lf 1400875) (lf 6376087579) (lf 16980599019) (lf 139649520484396))) (node (node (node (lf 1630343) (lf 15301640271) (lf 1630343) (lf 1630343)) (lf 12550824083) (lf 13134550210374361710628) (lf 3178789)) (node (lf 10256777031044682629126) (lf 1859779) (lf 68727060930605) (lf 3514795)) (node (lf 10805813393) (lf 1958095) (lf 132507057856721) (lf 14227767303)) (node (lf 59926672416811) (lf 15101239453) (lf 16980549869) (lf 12482723894))) (node (node (node (lf 647199) (lf 139652204838996) (lf 647199) (lf 647199)) (lf 105016045559987) (lf 13208364209916567371814) (lf 3326257)) (node (lf 102815008776339) (lf 1630279) (lf 139104396091597) (lf 3408241)) (node (lf 1351717) (lf 14698586323) (lf 2007267) (lf 94568469331996)) (node (lf 8707655931444491223180) (lf 69825498701855) (lf 9445881521099197104318) (lf 13087752250))) (node (node (node (lf 14027202705) (lf 131956831289446) (lf 14027202705) (lf 14027202705)) (lf 138551150084252) (lf 7584161893) (lf 3350935)) (node (lf 12684894365) (lf 876611) (lf 110620845065368920025317422) (lf 3195259)) (node (lf 1368103) (lf 52232641372183) (lf 16443547861) (lf 139648446742556)) (node (lf 11745452199) (lf 6510338081) (lf 3293443) (lf 14362001472))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912449600) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 141302345490641) (lf 3449251)) (node (node (lf 5570207763) (lf 139654889193596) (lf 5570207763) (lf 5570207763)) (lf 69823350956091) (lf 16175145191) (lf 3522881)) (node (lf 2214846491) (lf 1925325) (lf 140203907735783) (lf 3441021)) (node (lf 11745419427) (lf 999917328870719638) (lf 2056315) (lf 11543273516))) (node (node (node (lf 4630814725) (lf 16107724912) (lf 4630814725) (lf 4630814725)) (lf 1080961229026328720) (lf 15772442787) (lf 3195163)) (node (lf 46732801187861) (lf 175926223028256) (lf 16040943787) (lf 3490133)) (node (lf 8191210140627843104918) (lf 13758931085) (lf 13577312605488510992464) (lf 1105974)) (node (lf 102816082665643) (lf 14967070931) (lf 17114816699) (lf 1597492))) (node (node (node (lf 112711552868493) (lf 16107823216) (lf 112711552868493) (lf 112711552868493)) (lf 1387137825643986964) (lf 130307497435301) (lf 3309863)) (node (lf 1237141) (lf 14295867589) (lf 110016382146554406048989228) (lf 3359079)) (node (lf 1335331) (lf 132506252353741) (lf 9445818464107209818288) (lf 15033491552)) (node (lf 11068262641749675245580) (lf 14295867549) (lf 1720444884832075870) (lf 1695798))) (node (node (node (lf 1433759) (lf 138552827412566) (lf 1433759) (lf 1433759)) (lf 7010609527555859234970) (lf 135805189808295) (lf 3506485)) (node (lf 15944730714125) (lf 15638077637) (lf 130307497500845) (lf 3391859)) (node (lf 55528357404677) (lf 1744981) (lf 2023635) (lf 10469531676)) (node (lf 3288719403) (lf 123710025195735) (lf 141304358904033) (lf 123157785346106)))) (node (node (node (node (lf 1597573) (lf 1695939) (lf 1597573) (lf 1597573)) (lf 62126769446959) (lf 17248821409) (lf 3162383)) (node (lf 10403094675) (lf 69823350956079) (lf 16175145189) (lf 3342661)) (node (lf 6375596059) (lf 1925315) (lf 131407411994799) (lf 3359103)) (node (lf 11879637157) (lf 9076798001593970114710) (lf 8389615675) (lf 116559775957036))) (node (node (node (lf 882795696851353733) (lf 17047249022) (lf 882795696851353733) (lf 882795696851353733)) (lf 3557187619) (lf 59930162520133) (lf 3391773)) (node (lf 14295408787) (lf 565315) (lf 68727060930667) (lf 3211615)) (node (lf 35736342732817) (lf 663631) (lf 13577312604388730732592) (lf 1105984)) (node (lf 129205167038635) (lf 16980386011) (lf 208915598884972) (lf 14362001460))) (node (node (node (lf 918820095555379332) (lf 17047347326) (lf 918820095555379332) (lf 918820095555379332)) (lf 1396146124410372118) (lf 9003056068993060733092) (lf 3309867)) (node (lf 32437539397651) (lf 14295801989) (lf 132507057873069) (lf 3244397)) (node (lf 2886000675) (lf 132506252353681) (lf 1007699) (lf 15436144742)) (node (lf 103915460059301) (lf 1008926177527169180) (lf 141304358985967) (lf 15301640246))) (node (node (node (lf 2214731789) (lf 131956428636256) (lf 2214731789) (lf 2214731789)) (lf 9224218816401005428890) (lf 9076843046387410583718) (lf 3424567)) (node (lf 1279038238836817932) (lf 15570960582) (lf 9298226494919463764140) (lf 3408249)) (node (lf 15369281699) (lf 14295916741) (lf 2056371) (lf 116558702215196)) (node (lf 4228243499) (lf 140202833862815) (lf 141304291786976) (lf 138550948364346)))) (node (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (lf 11216124826914795126800) (lf 7181475939) (lf 3293455)) (node (lf 12013723795) (lf 69823216705567) (lf 7315742763) (lf 3244363)) (node (lf 12819112095) (lf 7315529805) (lf 9372026984762365821102) (lf 3539327)) (node (lf 1450149) (lf 189122443133012) (lf 8255135803) (lf 126455380754476))) (node (node (node (lf 581639) (lf 14362992726) (lf 581639) (lf 581639)) (lf 3691405331) (lf 57731139018789) (lf 3211553)) (node (lf 954848892909928580) (lf 1614019) (lf 62129722662989) (lf 3342687)) (node (lf 10805829789) (lf 1712335) (lf 141303419363561) (lf 1695751)) (node (lf 1053937981860438178) (lf 16980336797) (lf 16980599021) (lf 16107044916))) (node (node (node (lf 385041) (lf 126458065109076) (lf 385041) (lf 385041)) (lf 11585104751532957909034) (lf 57731273482279) (lf 3522861)) (node (lf 102815008792731) (lf 125907840311429) (lf 139104396091621) (lf 3285391)) (node (lf 12013854883) (lf 5704933395) (lf 1666398938913718322) (lf 16912539772)) (node (lf 130303739076749) (lf 1135030265628426396) (lf 9445881521099734106334) (lf 17046683702))) (node (node (node (lf 5436219409) (lf 131956697071716) (lf 5436219409) (lf 5436219409)) (lf 139100906021021) (lf 62129454243941) (lf 3391803)) (node (lf 103914386186381) (lf 745551) (lf 62129856897071) (lf 3506553)) (node (lf 15369281669) (lf 1761367) (lf 9224480056518695862450) (lf 126454307012636)) (node (lf 7449600047) (lf 9371954918371161129118) (lf 3227907) (lf 647232)))) (node (node (node (node (lf 2483134469) (lf 15302418532) (lf 2483134469) (lf 2483134469)) (lf 11879686289) (lf 15772459235) (lf 3211543)) (node (lf 29139004465171) (lf 105015844126878) (lf 16040960235) (lf 3539277)) (node (lf 14966579355) (lf 1712333) (lf 62129856946225) (lf 11543830572)) (node (lf 32438613270563) (lf 1827035) (lf 16980599003) (lf 442420))) (node (node (node (lf 1155085) (lf 15302516836) (lf 1155085) (lf 1155085)) (lf 102266595197074) (lf 13134568224772871192612) (lf 3227941)) (node (lf 10671546515) (lf 1613893) (lf 68726792429645) (lf 3539297)) (node (lf 15100813469) (lf 1712209) (lf 141303419347121) (lf 14228185172)) (node (lf 59926403964965) (lf 16980385997) (lf 16980484285) (lf 524342))) (node (node (node (lf 647215) (lf 123159664394326) (lf 647215) (lf 647215)) (lf 105016045559979) (lf 13208337187768711561254) (lf 3375413)) (node (lf 120409073868947) (lf 12027664488512300269574) (lf 139104396091565) (lf 3441009)) (node (lf 29140078338083) (lf 14295916691) (lf 2007251) (lf 10469408796)) (node (lf 8707709976289488486540) (lf 69825364451415) (lf 9445881518900173848766) (lf 12482895930))) (node (node (node (lf 936845490254913676) (lf 138553901154406) (lf 936845490254913676) (lf 936845490254913676)) (lf 1564735) (lf 1621357445551800420) (lf 3375425)) (node (lf 12684861589) (lf 876635) (lf 110621361578709332567638062) (lf 3219847)) (node (lf 56628540137507) (lf 122609976631495) (lf 17114783975) (lf 11543150636)) (node (lf 12819226795) (lf 6510223393) (lf 3318163) (lf 15033172032))))) (node (node (node (node (node (lf 1106053) (lf 17046683712) (lf 1106053) (lf 1106053)) (lf 8781505959783715651750) (lf 141302345490593) (lf 3514795)) (node (lf 1812127763) (lf 35738356211759) (lf 16175145191) (lf 3547567)) (node (lf 2214846487) (lf 1794255) (lf 132507192058031) (lf 3473789)) (node (lf 15503515811) (lf 1108007568553951382) (lf 8523849851) (lf 13087637548))) (node (node (node (lf 13221601413) (lf 16912449603) (lf 13221601413) (lf 13221601413)) (lf 1466419) (lf 1876069) (lf 3244315)) (node (lf 46732801122309) (lf 1441187619047604256) (lf 9224444023324234498218) (lf 3211609)) (node (lf 1318945) (lf 1941709) (lf 13577312605488510992432) (lf 12482723847)) (node (lf 129204361732267) (lf 16846151899) (lf 16846250171) (lf 647220))) (node (node (node (lf 95118293049477) (lf 16912449615) (lf 95118293049477) (lf 95118293049477)) (lf 169328347742228) (lf 9003074085041039229124) (lf 3326247)) (node (lf 1319063) (lf 15369609413) (lf 110016824868412175078228012) (lf 3424615)) (node (lf 2617548835) (lf 16175079633) (lf 9445818464106941382832) (lf 15301640199)) (node (lf 11068532859376786292772) (lf 16980287645) (lf 1720444884832075838) (lf 14227767350))) (node (node (node (lf 1695919) (lf 139652339056726) (lf 1695919) (lf 1695919)) (lf 9224227824150620029098) (lf 9076870068535266394310) (lf 3522869)) (node (lf 18143888187405) (lf 127557309087940) (lf 139104127393965) (lf 3424627)) (node (lf 55528894275589) (lf 5704933397) (lf 2023603) (lf 13087506460)) (node (lf 3288719399) (lf 140202833862875) (lf 141304224686305) (lf 125356808634426)))) (node (node (node (node (lf 1204359) (lf 14227767363) (lf 1204359) (lf 1204359)) (lf 35737416605713) (lf 1153045214564843680) (lf 3211535)) (node (lf 12013707411) (lf 69823350956063) (lf 1908965) (lf 3211591)) (node (lf 4228112407) (lf 1925339) (lf 140203773485231) (lf 3383707)) (node (lf 1368229) (lf 712789) (lf 8523833451) (lf 117659287601196))) (node (node (node (lf 1105927) (lf 14227767375) (lf 1105927) (lf 1105927)) (lf 3557187603) (lf 59930162520101) (lf 3490077)) (node (lf 10537312389) (lf 581699) (lf 68726792478821) (lf 3277151)) (node (lf 53330676293661) (lf 647239) (lf 132507192107241) (lf 548871)) (node (lf 129205167055019) (lf 15101288605) (lf 208915598884972) (lf 15033172020))) (node (node (node (lf 918828892453732493) (lf 117661971955796) (lf 918828892453732493) (lf 918828892453732493)) (lf 1396149973036613654) (lf 9003074083391570215076) (lf 3326251)) (node (lf 50031738724379) (lf 15369543813) (lf 139104127639781) (lf 3309933)) (node (lf 6644097059) (lf 8855446076609906966672) (lf 1007667) (lf 16107044871)) (node (lf 130303739125925) (lf 1135030266031145116) (lf 141304358887647) (lf 15435874358))) (node (node (node (lf 3288473613) (lf 138553498501216) (lf 3288473613) (lf 3288473613)) (lf 9224227823600260169882) (lf 9076870068535266164902) (lf 3473719)) (node (lf 1279039888305586188) (lf 15570960580) (lf 1957999) (lf 3424633)) (node (lf 125905692565667) (lf 16443416773) (lf 1859795) (lf 117658213859356)) (node (lf 7449468971) (lf 140202699612375) (lf 141304157569248) (lf 139650460008506)))) (node (node (node (node (lf 1597603) (lf 15033172035) (lf 1597603) (lf 1597603)) (lf 11879702701) (lf 6778806307) (lf 3326223)) (node (lf 14161207443) (lf 96114251522628260181950494) (lf 7449960547) (lf 3293515)) (node (lf 14966595743) (lf 7315497029) (lf 9372022478413690945710) (lf 10469212167)) (node (lf 1908901) (lf 1794139) (lf 114248139091603012690067514) (lf 131952938975276))) (node (node (node (lf 1237127) (lf 15033172047) (lf 1237127) (lf 1237127)) (lf 3959840803) (lf 13134568226422340206660) (lf 3277089)) (node (lf 1237015) (lf 1630403) (lf 62129722662957) (lf 3408225)) (node (lf 123705863954589) (lf 1695943) (lf 141303419363537) (lf 1105999)) (node (lf 1417261) (lf 15101239501) (lf 17249050869) (lf 16912449588))) (node (node (node (lf 647185) (lf 131955623329876) (lf 647185) (lf 647185)) (lf 11585104751532957909018) (lf 61029942616103) (lf 3178801)) (node (lf 102814874558611) (lf 125908377182341) (lf 132507057823949) (lf 3309935)) (node (lf 12013887651) (lf 102157552558725185994768402) (lf 2023669) (lf 17046683655)) (node (lf 6936768500368374268044) (lf 1826911) (lf 9445881521099734106302) (lf 12482773050))) (node (node (node (lf 10805715085) (lf 138553766936676) (lf 10805715085) (lf 10805715085)) (lf 139100905906333) (lf 7047274597) (lf 3522875)) (node (lf 12684861595) (lf 876623) (lf 69826572574767) (lf 3539321)) (node (lf 125905692565637) (lf 6376054807) (lf 16980549861) (lf 131951865233436)) (node (lf 12819243183) (lf 1843297) (lf 3252619) (lf 1695808)))) (node (node (node (node (lf 4630618117) (lf 15435874371) (lf 4630618117) (lf 4630618117)) (lf 16174686381) (lf 15369789603) (lf 3227927)) (node (lf 46732801122323) (lf 139650795946142) (lf 16846266603) (lf 3342675)) (node (lf 12819095703) (lf 15906513101) (lf 62129856913489) (lf 425991)) (node (lf 58827831877675) (lf 1794259) (lf 16980598971) (lf 12482723892))) (node (node (node (lf 86321394720901) (lf 15435874383) (lf 86321394720901) (lf 86321394720901)) (lf 169328347856932) (lf 13134568226422339960868) (lf 3309861)) (node (lf 14429642899) (lf 55531042086981) (lf 68726792429613) (lf 3391845)) (node (lf 123705863938193) (lf 62128917192781) (lf 9445818464107210014928) (lf 14362001415)) (node (lf 26941055082509) (lf 15101173917) (lf 9445872513900345131196) (lf 548918))) (node (node (node (lf 9961593105864873607174) (lf 125358687682646) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 105015911276699) (lf 13208364209366475784230) (lf 3391797)) (node (lf 981871590655615122) (lf 15503909063) (lf 132507057627309) (lf 3457393)) (node (lf 55528894275619) (lf 14698602707) (lf 2007219) (lf 10469425180)) (node (lf 8707709974640019669132) (lf 69825364418591) (lf 9408965512754617893054) (lf 13893058618))) (node (node (node (lf 1204243) (lf 139653412798566) (lf 1204243) (lf 1204243)) (lf 35738356244535) (lf 132506789404901) (lf 3408193)) (node (lf 12684861581) (lf 12175328519692063703106) (lf 110621361574202983892762670) (lf 3375485)) (node (lf 56628540203047) (lf 122609976533143) (lf 17114783959) (lf 11543167020)) (node (lf 16040452267) (lf 1585320401457250336) (lf 3326211) (lf 15301640256))))) (node (node (node (node (node (lf 1204357) (lf 1695811) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 17248821457) (lf 3547567)) (node (lf 5570224147) (lf 35738356211743) (lf 1908967) (lf 3178821)) (node (lf 4228128799) (lf 1925327) (lf 140203907735727) (lf 3506557)) (node (lf 15503581351) (lf 1108003719927611542) (lf 8389615723) (lf 11543371820))) (node (node (node (lf 13221666949) (lf 16913031292) (lf 13221666949) (lf 13221666949)) (lf 3691421747) (lf 59930430972003) (lf 3277083)) (node (lf 10182981046450943836164) (lf 1441187619047604256) (lf 1941613) (lf 3227993)) (node (lf 35736342749213) (lf 1679501) (lf 13577312605488510795824) (lf 12483354682)) (node (lf 102815948431523) (lf 14967070875) (lf 16846119099) (lf 1695796))) (node (node (node (lf 112710479093893) (lf 16913129596) (lf 112710479093893) (lf 112710479093893)) (lf 1396149973036711974) (lf 9003074085041039229092) (lf 3195179)) (node (lf 10738647188) (lf 13758931077) (lf 132507057873125) (lf 3457383)) (node (lf 2885984291) (lf 15101206673) (lf 9445818463007429755056) (lf 15301927012)) (node (lf 11068532859376786243596) (lf 16980222109) (lf 1720444884831944766) (lf 14362001462))) (node (node (node (lf 927837191354318982) (lf 125359358771296) (lf 927837191354318982) (lf 927837191354318982)) (lf 9224227824150620029082) (lf 9076870068535266394278) (lf 3359031)) (node (lf 1279039888305635348) (lf 127557309087940) (lf 9298240007368016167116) (lf 3252619)) (node (lf 10773348923200854310916) (lf 5704818709) (lf 2056419) (lf 10469629980)) (node (lf 4228259887) (lf 140202833862871) (lf 141304291885296) (lf 126456320278586)))) (node (node (node (node (lf 1335431) (lf 14228676692) (lf 1335431) (lf 1335431)) (lf 62126769446957) (lf 1859683) (lf 3244303)) (node (lf 14161191059) (lf 69823216705591) (lf 1974505) (lf 3227975)) (node (lf 6375596055) (lf 1053962173398220994) (lf 140203773452463) (lf 3408255)) (node (lf 1450151) (lf 794711) (lf 8523833435) (lf 123156845821996))) (node (node (node (lf 188423) (lf 14228774996) (lf 188423) (lf 188423)) (lf 3959873587) (lf 59930430971973) (lf 3522845)) (node (lf 14295474325) (lf 680003) (lf 68726792478765) (lf 3293535)) (node (lf 53330676293649) (lf 778319) (lf 141303419363565) (lf 1105987)) (node (lf 129205167022243) (lf 16980336853) (lf 25502392442) (lf 15301640244))) (node (node (node (lf 918828892453707908) (lf 123159530176596) (lf 918828892453707908) (lf 918828892453707908)) (lf 1531963) (lf 9003074085041038983332) (lf 3391789)) (node (lf 10404368998033204142098) (lf 125908377247941) (lf 130307900350637) (lf 3211631)) (node (lf 11476967587) (lf 1728595) (lf 811059) (lf 16107233392)) (node (lf 103915460059277) (lf 1135030266031079580) (lf 141304358756543) (lf 16107044918))) (node (node (node (lf 3288604689) (lf 139653010145376) (lf 3288604689) (lf 3288604689)) (lf 103916399599773) (lf 9076870067985174806694) (lf 3522871)) (node (lf 10805813403) (lf 647245) (lf 69826572574827) (lf 3449251)) (node (lf 11611185285) (lf 14295802005) (lf 1859763) (lf 123155772080156)) (node (lf 4228243495) (lf 140202699579551) (lf 3162371) (lf 548928)))) (node (node (node (node (lf 873787397950718084) (lf 15033983072) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030849709) (lf 6913024035) (lf 3178773)) (node (lf 7748434236364146507923) (lf 140200551866543) (lf 8255299691) (lf 3342667)) (node (lf 10671579287) (lf 12249124497688531337228) (lf 1974385) (lf 10470088732)) (node (lf 127555161342116) (lf 6376087635) (lf 17114833147) (lf 138550008840236))) (node (node (node (lf 1368199) (lf 15034081376) (lf 1368199) (lf 1368199)) (lf 12550824099) (lf 13134568226422340206628) (lf 3326241)) (node (lf 47832447049751) (lf 1728707) (lf 68727060930637) (lf 3490145)) (node (lf 15100813471) (lf 1827023) (lf 141303419363505) (lf 1695879)) (node (lf 26941055131685) (lf 16980386005) (lf 17249050861) (lf 17046683700))) (node (node (node (lf 385055) (lf 138552693194836) (lf 385055) (lf 385055)) (lf 11585104749883086422042) (lf 13208364209916567371846) (lf 3260721)) (node (lf 120409073885339) (lf 8412670172895966150788) (lf 132507057823917) (lf 3342703)) (node (lf 8338730055520019054755) (lf 14430150867) (lf 2056437) (lf 17046757502)) (node (lf 8707709976289488486564) (lf 69825498701915) (lf 9445881521099733975230) (lf 12482797626))) (node (node (node (lf 11879587985) (lf 139653278580836) (lf 11879587985) (lf 11879587985)) (lf 103916332482716) (lf 7584161895) (lf 3277119)) (node (lf 10805813389) (lf 745539) (lf 69826438291503) (lf 3187075)) (node (lf 1026915284114751620) (lf 47834326425623) (lf 16980549845) (lf 138548935098396)) (node (lf 16040468655) (lf 6510338129) (lf 3260675) (lf 14227767360)))) (node (node (node (node (lf 2483200005) (lf 15436636262) (lf 2483200005) (lf 2483200005)) (lf 132503030833297) (lf 15772475619) (lf 3277079)) (node (lf 29139004465157) (lf 35738356162593) (lf 15906726059) (lf 3391829)) (node (lf 14966579351) (lf 1679557) (lf 62129856913457) (lf 1105972)) (node (lf 10994736874783114616866) (lf 2056411) (lf 17114816747) (lf 524340))) (node (node (node (lf 95117487743109) (lf 15436734566) (lf 95117487743109) (lf 95117487743109)) (lf 169328347856916) (lf 130307497681093) (lf 3211559)) (node (lf 14429708439) (lf 11953868503918561476612) (lf 59930162339885) (lf 3424613)) (node (lf 15100813457) (lf 62128917192721) (lf 9445818464107210014896) (lf 14362402902)) (node (lf 59926672416805) (lf 16980385949) (lf 2089087) (lf 1597494))) (node (node (node (lf 1433745) (lf 126458199326806) (lf 1433745) (lf 1433745)) (lf 105015911211163) (lf 127008828350631) (lf 3424565)) (node (lf 1286173) (lf 8486466157489704943750) (lf 139104127590605) (lf 3482023)) (node (lf 29140078338053) (lf 14430134419) (lf 2056439) (lf 102265050841116)) (node (lf 8707709976289488437388) (lf 105784551419033653416149022) (lf 141304359002353) (lf 116560715481146))) (node (node (node (lf 1543675923) (lf 138554572243056) (lf 1543675923) (lf 1543675923)) (lf 35738356244527) (lf 15638257893) (lf 3440961)) (node (lf 6936696433977169445004) (lf 1695949) (lf 132507192090855) (lf 3391869)) (node (lf 10846928735012479320070) (lf 135804116066455) (lf 16577781975) (lf 102266124582956)) (node (lf 12819226791) (lf 15101321425) (lf 3350935) (lf 15435874368))))))
set_option maxRecDepth 524288 in
private def p2479496 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x118c3bc875d076e1ddc2c2890d094e132c2d586ff0c0219f44de82070ec2271e14482a0937b05dc0cb490d8a7a150420582210432031c05d806691f313fc3b28717002e0614233855f0af61de43ae890d0a7a150425285e5043a06640d787770ec21d643af84bd051208bc4cc89a111f219c2486c4a70992132c3bb87590eb6089c47588df134122b620c8579059222b422241538ede11c43b487650e2e1dcc23b84750eea1dc41a281530eda0b7c1c682e505921daa0a9c76f08ee1dd41a284750ee211c43b487650e2e0bb416282cd02a6156c2b6835d06be0c3c00b84c706ff05ac223415388e21dbc1a282ed059a0b143b28769137a1c5c1bf81530aaa15d43bb875b121a0f8c1e849c58e161c3432d490d868a0e1405a875d044e031420685e313461de43b082890b5e092429dc8c90df90dfe2b0841d0836005c18780bd07c60e120a9c47102a5090e10c806682a71dbc1a282ed059a0b1415d82eb0eca1da44de876b0e2e090c25384d308861ddc1e8839b073e0e844e28017121a0dfc2b98153032e14ec062840c921b1d941a282ed059a1da44de876b057627141c2857d0eba1de42c285ab0dfe180433e80b3018e04944868760938b02f41c28565012e1d7404c875b1387089c4e0c603047d090e3b7834505da0b3416282bb0eca1da44de876b0e2e111c0ac816b002e1d6c05e89c10eee0f441cd83a104860e1404c8565012d27063b783450bca26fe0c98546937b15e416488d91377131c4dcc41b088926ce2c087650e2e0e441c7876b0eda0d5c4d9877308ea1dc44a489b78af20b244dac0b106e126ce1ab84710eca1c5c16e857f12d602f44d880170842061423549b185960ba24b7c59712dd26be2478546935b0d2c20649ab845208f24d4c411086d269e37d85f0934b121c16f49a38bca178c3bb85850ef126862c285ac933f1bbc381499d85ba25ac2b6846a9337046c1d383f29333164412949618a9a171a461c8c304791a8e42a85e5109d1a8628382190a89090e30182430a9a15442d783690e06181637786a08c07197c33186030c0a1c0c3518960932f0a3c1244995859211124c9c2dd07151a4634882fc932308bc13e82548c5b1814316498f852e0a64033498d8ffa134c400498b87221fea4c4c5e1130f0f9c2be85d6930b069c13549838276031a2ffc5ff0d2d260610a806681e30994078826c892702bc06341a18386071c24981a092ff16642cd830e929312344a4497d92161bf24bdc239046e005a4bcc419088925de27084468c571c043154975894e15024b9c4d3088d25c610e84db0a8d25be28185d4839709b40e5826692db0e343d5496b85ba15fc1c349698b0a12f42d64949859215e44a4816b002e259e055835b06e1193e32786ea928b25144a949658d060aa24b1c58b0b5d25861b4854b0b5d257e2af826692bb1b7c382495b92a61ff24acc5790592112a4abc183032d25561c687f892a7104423a843892a3188400b494f8482230c21c494d83ea044c033462f86660cd417546078c0e18ba328c6df0ca1252e0c38066929315e4164892b08951af638086bc8c430acc15a82e88bf717ec310494785d60ba418c82d6925715e42b6841d12560dc24a2c6bd0c021bac499494385ba0baa4a0c57d0709238e30186ed0b011a0e34188e30b0124fe23c85808c47186c37d86228c9f1c04327493d891e08740cb493b8f02087440048ef91de1af249cc57509c216f249bc171091a065a49ac89b0cf9191e37d8646926711d42c0480f901e005a498c34505d524be23b8580925b11c42c0492b8156005a494c35b012d249e164848d05d11afe37786be924b1f64393801692470dd42e3492188aa171248fc7af09121eca48ec11b01b9246e02e82fd0c1a1bec3484919861a0f3a48bc8cb0491245622183709227235415446b98512233415046b78d721ada488c6ff0e021ad2487c357070d243614482a28d8b1bbc362466f8c0e19ba01dc03b03bd242e386870a92131bbc376490788321204233490587aa170a481c35707092406388866b8dde19aa47fc6070cc923f61ab838091f7154c2d786e111f31c3437e48f7827e019a47ac6e10aa523ce2a685ae91e301040ef461580ba17fc30a465d8cba23be30086eb0b0123b6020807a91d7058411e48e982a20622473c179032d2396374858091c7181c37a48e189ae111a46fc8af0e05237630286a291b708a411f48d987520ed418748d78546235633e88d38e021bfa468c5810dd6233e30086ff0b5d1b0e38686c2919b091c465c67b11931c3433348c78dda1bbc33f48c5800601742f886fb0c1917d600185f38bea17ca461c66111831b7c36048bf844e08fa45ec6070d0522ee1d783c1061d22e605a82488d3f1c0434f48b787560eec18748b580060bf42f986e70d2513ae27588b3861a0f42458c67f044e08f4457c6030cbd22b626a84c707520c3a455c34b04421512454c4a70b61229e2c088a58dd6228e30086ff0b6117f600185ff0bf922862c585ac913f16b42c086ff0e021baa44ec6eb11371c0432e4899843a14fa44bc05d0426182c37b8654827b167c2d0830e826b04f409a806686170c2c00b489582fa13cc22c4893909a0e3c42748918f9a11dc3e7488f8f8e0e3c3e4488d911621c423b8872911711e423a887891131f2c23c87ce910f09f4442c20f0541) (q (ReplayFast.packedGroup 6 0x15fc4ce49fd8af6283a224c4810891275626889d4935311d44d449a5856a26924cbc22f132d05fe018817e830300c40c04355855e0d5227dc33109f513e619884f889fb0cc427e43e1865e0f821efc32f07bd0afe15582be85830aac16042db80660b6a05cc02f0171248e24289fc921b15e448648e9866e248a1a6c3330699030601a80c083f307e44744511867214420c4c0370311224e50f889287e70cdc1f94361856e0d82289c3390a250fc619b83f085bf0ad416f4515867214520d9c1fd0365266e19b899a948f15fc16e8464948b0b74174426984d20172521c0b9134f000c4d3861a840b061c10245f18be2000a386c3d50bb919d634286748ce31c34338494d80ee25324c0c21b130129062a784368bdf000c0b385ef0dee18e247ac70d11e9085e10f821700cd28fe0d38264940f169413246258436019a2f9c0030be6189232bc90b0dd118d632b86d30c691bb63768585140d28f61ea838094770e7c1cd85d694171f74505499f8b4a06ac132465f933e197a51cc585113d28de26b844e946b169424d849f0baa159413246378b860f741ed891a8bff0bf42ff86368c6318c402e4a338afa1772518c099018d18c630586f70c6128be26b8171089d28b628485d4941b028c5064a2b89da14a21c4c0bf07d20e0e1c18563071118462bf82dd071109a6369861084c709a42b58262945305640cb4a1f87220f4a4cfc99f12c5286e1cf83a104cd23b61a488ec9383010407f498b8b0a089c506497b9436287a16bc2b305ad1c2e24185030a891bfe1c687c68ccf1404265854288a70b741c0413d8f76114c2c086ed0dde1c0c09e88050a1716142d7413d8b021bb4377870312c61f54374870d0cce142c09e87810e561fd43f885a3131619940518761077a0eb4137830f0dfe06ac4bd804502de0772332c5810dea1a1433288be8dff089c3fa87f10132028c3b083ad04de260c18780b50356092413d82648dc302f41c2450b894e229a224c17108321122229c471027a1e0439587f50fe20e441c687fb0ff2142c3ff847708ea200449d87fd068a05c426b89370a8e15042f182010a2a128438589c0827b04f43f887f50e5620142c285af0dfa1bfc384870d0e021a1433386e10dd619943dd82270b0208fc1c8838d08e202641b280a30ff61fe42a987611306142c05a87ff08a6092a513c31f064a1122504c5851411287e2a28547064a126c18749eb873a0e6c1c0450b8afe0b7446c8a2505d627ac18783ff068e142c50f8388944b0c7c18d82e4944715fc16e841908ca0e24482c4ed120928861c6885c943b14f41ff85d894370acc15a82e48bb70d1c206413d9316286c09e84070bb504f650e898b14360e343fc831b07fe1024199857d0fe21cac40087bb027a12e411383470bae174c2d882030e12019c34280bf0cca031c04c823e943f02fc0334a1d9436176e40084b90b621bfc38086eb0b020e3423884770ff2250c3ff45d98bb6157c2ec4a1b93160d1439587f50bc60e343fc848f07ce1a8447b840c91670c0c4594a19868a0f9c2064a178aaa174a50ac7031151284e19c83330a89113e22785590891284625e84b910e5283e0c3850f08cd0f4e1c6885a879b0f4c18083cc941b282411f49f3883227ca505c72700cd1f662d187d90279282632f8a07933e16ba4e0c72b0fea0e343fc819705da080415d87bb00ce23dc11380bf018e02644e0470b891a111c2bc87f70ab615541a282210a8e15040cb85e309da05e44028585071a1fe43dd82270b5e1bf438686670e16092c2e18a05816a0f541c241b3894606ca501c57502e6111a500c169034e07524ffc1a702ad27f62aa8559030e141423349fb8b0a171a4fcc6f70bde000a344c6e70d1127de0f2824693eb1bb437786da93e715ec281846493e315ec21085728d2f1a5c17e49ef86ae0dc24f6c22704951b06360843693d70b7446c8465083e0c3a4aec22704790e2e05a83d507151b064ae86c08c1b183402e46098cce182433d82a293d3104422b48bb8b2e212c2cc882b116e22ec42c49e7817a025a4f2c47d088d1a4e34982fc93c70e4443749e18ace155c4efc48d088d27762408446916f165c415884b0b320e4445b886e93b705e422d49d9883622da4ebc2cd0895275613881ab03b9274e20c848106fd23de09b88f693a310642bf82dd08fe11aa4e7c20f097227362c5827d0b5a272e46a82a0939300bc018824a937b0e3442f49b38b8e25f42d749a38a9216b235cc2270d7125fe2de831f12fd25260a9889d913a08f233bc3a101b90a5602e82950c221b4c33b4923822a01dc03346178006029c2f786f70c2d243620c82c908fe112a47cc57902e60b5422541538b0226cc0a948ad899213fc29e418f899214f20a9c76f08e2054c0c7876d05ba22b4498877491b30f8c1ae8380915b15fc16e84710ed21d9438b84790ee210642358185030e0bac1748347059a019c00b83e906be0e020c7c15308e21d9438b838d0ed6063c3ba84790ee210642bc82c9129205cc225418f871a1dac0a9876f08e21da43b2818f083e23620c7c76f068a1da41c6876b0eca22b417582ed0596063c46c4601824a0a8a0c7c77109fe23e4300846702f21d740c785450bc6268c3bc8761051224342a085e50c12129c3bb86fd0b592436333870b12460932300c0ab002213fc3b487170af6) (ReplayFast.packedGroup 6 0x123c2a24a0f891e25ea305c285050e182a32ac587095e16b2305c60b0caa16bc2d885870b12283c48d84c104252c563bf84bd0fc92c4e1088a0f896e283a588c8c90d86092c22d80b505b20e1a52bc2dd14ad2c3e2e2890104992976235846502f213b452e8736942b11144578a14961b16242d74b0b896e16c2467c8cf0cd11f6656987d896130a841548ae1050a04bc48d4b07948208f2582c9a308692c062558b009607082c507891b1603161c2d64aff89ea13bc48d4afd914619f257dc9a10512235a57cc2bb08690b5e18f82d695ef299c2a4845695eb163457a4a8382f21ee41448961048d12a62548a8295eb163c48d49b5883e15ca19fc2cb13690cf619f833c95e7151c29e81f70a292bc609683fc95db12d42924ae595da13245724aef84061442576c5bd0b322b963ee83af15c9251e26985bd128e159c2224aeb863e113a574c16d02ea0c2a573c6c308b52b961e08a4c92e7122c4b94ae38f72162c3e84ae1850e2b7e09482a2854b083c25c82a511aa16b2120c165048128fe11b8a3e95bb08e406a8266902f028c40b42438442090a40bc289102d2b6e113828904912b661a282ec95af197411f4ad581260302569c31f0ec92b461448249159f15342e24acd835e055a118c231046617c2565c5790592112c564c5590ada0dc2489c9130b612b1e2d688df04792b1624a88f495870b8429e4ac185ba216a081c28102060a8a323c6470d9e13e2081c10304a92afe43089d110f12af6280859f0ba52aee34984150be91b3614785c48987130c17e86cc957321cc43385e310ed2ade4e48720956b0cac198852293bb10644ee4ab38f0e1c643c1891a956320e440c87451235231e46382a0955f0d742b949938afe264a556c04500552aae25986849553211c00a800b00261b9a38bc82f0e2d298e5518a62954f297c26c8800954b136c2728aa09547134c26f8aa1908600540058013002d298e439883b09b200540058a629523136c5484a9f8f2a134c3c84a9d8eea134c3b84a9b8b32166c5304a998452095254bc12d05452a5654988810bca21ba549c5e10bbe21aa548c4e110e52a3e15b82b90ae52a3640285df100129ee2c8810f14f52a2e08381090b8d170e198832f0b852a2615782b111e92a1e2c883d914f52a162c8829109ea1712541c4b30d252a0614185c694ff0a0c5344a7d89de12a42924a7b8526171a53cc2c508fe111253bc40f086d29d649a823c8e2f002c38b4a5f8fea297a539c8db050629ca525c00b149529ce49a82a294e31a543304a6f85160a342fc4a6d89be1334530c7a714c129ae3e180150016004c3724a698b22299a289c46508d608042894a6789e21712526c00b149929963c4879509b2188e005862294c7004c3634a61802a004c00586de94bf0054009800b0dc5297648085c494b718a43594a5787060e1c2e68a5694b315b41c24a578ada119219ec33d123529561c1838500720d741af8015056d192e001864b033d188e00980150d5d033e06786230171294e16e846514a315b41c04a4f92161712526c01500262492525c01500261b2238bc0150e2d29262bd850908c928c608b80910181288e137804103a9287e433815d1427205441a87411189283e10584ab1235279e0bc824b016a031a478c26f11e1269630a86b2933f142420f84a492bf089c37486f5119223fc39d823f105702d4518482785aa00a427381de9047069c5038014903f08e44cf80129037155c1334817844e1cec11f889b0cd1204e437880f871e2192405c579083615ca184c239046e0c22404c34900f5074605589e6839b07440e6802a8fe308ac11685f48f7f15944af47a384720d6c05d80d9012d1e1611b826a8ecb155c2b483708e77089c1244737844e091a234c4690ac211b2398c0db06111c6e41781a70356002c38bc0130df11c06012804a8c7327e42fa86390d2612ec0b346fb8fea06ac00587f5034e06ac00986e2802f1d3c00b46ef8e861bba373c7530dcd1b9639186e48dc71cac37146df8e3e1b7a37cc73b101d1b7639f86dc8da71d2c36946c98e2e1b22363c7470d8d1ac63ab86b08d5f1c6c35746f7866a2692187c737061d19e639a8678856b00e415a41f9806e07e216fc33505bd1a9e39b86a685b70cb415682da861f1cc41874015802a0c3a005c00b061d004e009830e802f208c00b46ef902e005a373c827002d1b963df80168dc71fc400b46df8f46005a36ec813002d1b4e40f80168d931d9400b46c79036005a358c82b002d1abe3c280168d4f202c00b46799012005a184c309002d0ad615a8016856f0adc00b42b38566005a15cc2b9002d196633c86588c9b19e432646458cf21912314c6790c510bf635882fc80bb1ac402e40038d62000a34ec6b10d5d17de36985f68d371b9c36446918dce1a9a320c6e70c8118ee373863a8c3b1b9c30e46198dce1862347c6e70d1d165637d85948d0b1bec34845f18df617c2305c6f70c15194e34286528aa71bbc2a946138e02184a339c7010ce5183e36f860e8d331b7c36e46958dbe1b1a2cac6f90b29154e37285528c271b8c2a943558d3a0d5218bc69b062d183e34c831685fb1a5417e405d8c260172305c60b00b917e6307805c800717e400145f78bee000a4bfc47f144525ee509897a928f0acc4bf492b857224aa310c621128d276615c89d8933b))) (q (q (ReplayFast.packedGroup 6 0x2d264ca82c915910b460b08798804b0b440124aa588462a9259ac5a30b3e16843d14b03866a0ce4234490584222c0a413c57f12090096012882695ff0cc457f433d86560cf2599c57516650f7615583dc94af15ec52b4823846e208a58ec57916692b462be8b1c93cb10644f24acd8aea25ca552c237159929e620c8a7883a30d7c0e84a65953e2992551c48315a12a7e2688aa4952313345514a4d95222a7a4cfc59f133d292620f8a488c471e2431147a38fba2932380c0ab0f4507fe2d281fe86470c8c38046f780721bda16fc03905bd157e2af856103f6080c2524b4785420aa413f812f0bf12cfe425800b167d2d160d5826a96870b241b846098c121cda5a0c8df0b612cfe425801500261ac259ec12107460fca59dc07100de149a59cc5610aaa111a57cc4a715f12cde2468444966b0b244dcc48d13712cce16a844d08360ebc1e0800a966313342de4b2f897221d2595c571070111ce0b084b508e52c66210818508cd292e1818a4a960b00f407f4ae58baa174c09083f09577056c2fa4aaf89722682482c2dd148e24141c044f7851613dc2e24a83863a0d32525c30d0795282e3fb820f0f1527e63ff820f0f2526ce32c869692bf1c3c46985aa9297185425684bb0d2d2496381896891b3141c2ea4473882211cc21b48ab825e0a7c129814703c623123ecc3e50b42175a393c3d513651c963b48a4a88db15fc24382dd08d907fe2ce85a71551055e0fd81ff02ad1b062d0857d155d1a1e1878013002a0adc15a89250db908ee00a801300160c3c11d8a8e8c6f161c25685ac8827104c55d45f38be60342300c15d02ca026c31c453b8d8225a2215cb0d0d2510a6479823c884f058425e823d0a9a16b21c5c38b0fa90f764fc8687057d0e2e1c587df07ba1f9c23a80a308510f76243838b0fbe028c1c887e3084e08fc44d86eb0b020e3423c87e10fd20b74498438b8fba1c9c39287d70c6e05640b0815d02ca1dfc1ee87e7090e1ee4113838b047e026404d85f50a761f8c09686010b020e3c23c842b0fc21fa41a482dd0afe087447e890f032e047c4a546018f721f7439287db0dd21bd446488bd15c20a8c154827b05120a1410387ed0bf2065c2bd80690422061c4f38a0b0fd2045428187d90bb914ee31b815d02ca05641ee87e70f72089c0b0877f071608fc04c853b0b021ba437a88c9117a2cac300895e8a77121c0ac87dd0e4e11e421887e9043a0d140cb8971030e1fac47b85b10a762a0a1c5c4870f721f74393865b11362324375858108f21fa410e819702f2061c39b82890fda140c46c838b00ce1f8c2f188aa91b3121c5728b1887bb18dc0b2815d02b20f7439287d70fb611d458287e30b021ba437a88c9117a23fc59585810dea22f446c82a096571ee43ee87270e4a1f5c3ed8227050e0a24142823f0fda026404d85f50bf204ac154820704221fa41a2848f0bc6065c35088f713cd2c1631b816502ba056439287d70fb604b449986e90dea232445e88ff05460aa40f38207071e1ee41138ae1047e026c2fa85f70bf2187c10880b90fd2092c4b7c48f11cd18de4b7865d12de0f7406f84790fd211d43f384710cc2230432d890b0fba1c9c39287d70fb62c1458c824307161f8c1a28ad905d60aec16e843b0fc2129c2a385410bca178c27685050fd61fb40338585097612b42e2828b00d218da1c5c65b121623241c787e108560b741a48a0b0f72061c1c54b198cb6232439387b9044e2a0c05580b112a2061458c87e3071e1f8405f899c96330dbc56c4b0588ea1f9c57284790fd211d43f384710fba1c9c1218b05068a2b6447b82bb0a0a25d421d4b058fc605041a4842a95cb04dc08a87e3071e1f8416e857f11f92a0e3dc80c713ce02d4124827b05121fb4281857b08ce11b4590856705ba177458c839b023e0fc24b7c4270479250e32085f8924b0f9c2be838091b3160437486f50d8622f447f82a3024e04ac45685f90bea1fc459548ad83d2079422c4429885213f637a8580885323fc11f8427844e1ee21eec4110fce121c20887e7081e0f743f18391071e1f7c3f0857f05ba11ac48789b1030a02f449244158bbe15ec4b743dd87ba1fa41a2842687bb10a420887e70826153c20787250fae1f6c23c85810dd21bd437888c9121623fc34c8415047a1b440ac842d0a4614ac27681e9040e084452385f909fa065c3f083dd1505109e21387eb08221f9c3ee85e511b2250c4568a4c9287109c1dd87ea91b3109c1d587ea88530cec21387eb08221f9c06f842908e211e43f4842b0fc617944b8827711b21f841c68ae491b31f742bf82dd15a20b9446c831f149910ae1c789430fc110a619d84270fd610443f3854f0b021bd447f823f01461f7c24382eb05ba1f841db838f0fc5109e2a484290b5a109c2158b048853153c384870311fe242411e84290b012c162a785810dea1bac47f86bd11a608f42168b0492e317944b84b2d82ba05943f885f11657026c11f44158a9e105411f809b013e17d221cc23d0a9e10e2594c15d0be92c9e0b08212964b1064591c57508892b4627f841f148d0e2e2bf846908d613b4281856d0fda0a24568838b0b912c8627f841f08cd2c7e4e887e095cb1f7c2bb8ae4928f15d44a349f388fa27ca58ec3e70bc6174a4cac57913292c6e281857b0ba604842ea4b198fba0ed41d48a4c962f) (ReplayFast.packedGroup 6 0xd7c15b4ba78272019a5d2c0810c2d2e8e0058013002a1b1a5d0c1ab133d2e7e13885bc973b02fc14d468780161a1a5cdc0030da92e663c784d1147923b6287846e843f087c09c88ec80f314f403c853e8bff17fc0984b9782e600f4015480b90160b52455c12911552e56469850a9727049417f46f78b2e17842e9446f88de1bdc2334b358a12107c2374b33899a1132581c3c114792a9e1b18307066d29d61d78b3e94ab002c00980150db928f6009800b002a1bba173c9d1006e0b7423f835d06be0adc38b82cd14f20c7417342d585aa0b3c1878a33802600541594a098026005400586d293b30b3c271844e939b214c426885505ba27ca4c7c80109922a9a4c0c84f077e1daa4a6c86f077e1de24a3c3b30e2d24e60b8879291ef140c23348e190ae1e2c3b5859711a309d449c48c58782297a1b5c56d06d61132425c2390ddd211e16e8a3c83a705c420c88e0807700ec0e9478580761e12421c03b1301189601d8624907f00ec599468780761a1a11dc03b047520ee01d8946848700ec121400b8076002a009c03b0025207e01d881e906f00ec52a401580760052419c03b129920be01d898e842f00ec10b47f5807627623eec03b11ed019e01d8066826b00ec09a47c3858e29123dfc3c5060e06ac3ac47a7811a08dc37243a5874a15ca3c4ca0904791da620f85a516991cce16682b28c5f29343cb84d710fd0ce653a82a8866f215c3bb83c307622aa2183c3c5075e0f0439242ff85060a8a01dc03b060d019613e82a080771e9c42187f50dea22f40328847066e0ce417f8577107609ec41787330fba0f141db8769106e04b41548207041e1e2401d85b70bb218ba01dc065108e09c43fa8837025a181c47f88430a2e0cdc19c85bd0bd617743e187bf12ba03240ac803b01d120be03288470b2e167442582830fb90bfe3fa806505fe1ccc3ee81ff105e20cc41d827b107e18be317884a907f0cdc19c8a3290771f0c42187f50dea22f4150820b042223fc37488c912ba2e5c45f4807825e084415447338f861fd437a88ff11b626ac42188bd0dd2232413e82a10422082c5cb406580ca1fd219ac52105410cce2c083298dd60c16469896280cb1f0c3d3884300ca1f742c58305107612c42d6870911fe22f437e86710452201c399832904fa273445f895d02060954108820b003e057404088c4860b0ccc41f87a7066a0ce4240841908ca15ec3e1884b05120c12199c0650fba162c421847711a101963d3806510960ccc317c2890f850cce3d380650f860c1642585850b5e161442186fd0e12232448588bd11fe1cdc2e289c712ba22fc0f88211172d0196199807d00ca210c3e18b0305460c141058211172a0c1e2c084710c5d019642187c316060c141078789041608441038227100e1ccc1948287166a18342bd8307107e1ba437a8477119223fc44e88bf003e01945c985f08667210c3e18b03060a083c3c4820b0422201c399832906661ba437a86eb119223fc469895d117e182c5cb4065803e201c399806500fe17c40a1815d031224dc41d4b97803e201c399832905461cec39b807f020a1a9e0a288c48667210c19a83330b0211c423b883f08f20b944ff883b059a1a9a5cac6e90dd62324469873b020a2e52581c7c30cf619fc4648909060e2cd439b817910861604238847716050c1e421857b125e20fa182c8430b52145c1828307066e0bfc19c82a1055209ec1428287166a17642bd857d0bda20fc41984770b021bac4698b9502561c941dc882e972b210c58088070e660ca430a8b0d16161a5a5c9c14504950af615e8434905f0e344174b7196e209125c8c22f048d210e421862e966b0cdc17f833916692c0e581883e918f231c2c04b8f84fa2a5a421c48f10852946528846e971b04bc30a4b6782de2d9a5bbc22f16ed2e2e03f824a9713083448d4b87844e0a241234b3584f609f459a85dc96df2dbc33048c391fe26aa21bc8c3086d23be23a88ef13512e164e388d513412e0e3398668970311dc477847294030a8446a896883a71e1413781a703a605a419281dc930b24d445f478584de003c0048985034e074c00a8a010f092df609e87f6930309bc0d381d316fa08dc4c080d304d60c940ff4b7f8a9e091a502ca050b8d2df613781a703a605a40ee4823896228e20e9c00f00122614137804903a6208a4ffc18513fd22762c08227113918960d3800f0012261413786251046098c0248a0181a626060078981140118960078b7d03ea2dfc08c862496ff069c0078009130a09bc3c283c30029074e0d3800f0012261413782370092010400a898f08461e142d28119053a055c10181d309492df60d3800f00122614137823702d228045118049002a108c3c281570232019a5bdc22714ea271a5bcc3250b792dde147824696eb226c46988f3047d2466181891896e70ebc1e08a6a96e3027c3f8498584de035c2d3830913092dbe46089a896db06ec2d64b6b82be1fc25b4c1af0f092496457892496cf01140ef4b65835a098a5b1c3910f891e162d2878496c3131c2234b5f95461f325aec3c3076229aa5adc1a303a9281e2d380d704cd127e24f8a0696b313242de4b5787ce1b861af86e096ab21dc14487ca96a712ec2d84b5189aa131c55446318c6204c24ffc237084205a44ff4b4f89ba132c5544b4d8356132c5a5c4ff0949)) (q (ReplayFast.packedGroup 6 0x2d7c444401b819e006c2bb879b0e3e0a242f9875b025a0e3c15187ab0cf619fc1ab88c91216242419f824d0f6224cc3d782c912562cdc1d78a6c8be70f14067401b8be6006c0678363071e1cf440882c1078a0f5a2f9c0cf078a0d5c00d828906c60f5c0968a970c1219ec33e867f00622324485889b1212257445f858102b2026423885f3049a2b2c40e8933103117ce1b982c087af089c38a876302a6252437486f5119223fc5c38adb117e01fc603401b819e0f5c447857706ae0f143ae812d067e006c146828b181209c43be85f30dea16042388b5b01561b9431587cb08ea30ac3e6462b986210744ac45f38e461f043de8721117a23fc154820d041e17e407387cf16e21f2c0ac8acd059224aa1ebc88f019e15dc1ab83c50eba0cfc00d827b051a0a2c604859d07ae02ac3d386e504ca06bc5b943d78eba04b41ab857706e20b245b987cb07ae1bd45ad858087af1d743e087bd0e4222f447f82a9040e039c0348211041a0c8c3e7877d099206ac0ed40e78c1a17e45968b7080372a5c33f89090b0211c45ad8099152e19f444d823f045a08ac0968a73048a1a0435b867f121218ac33d890b0f7a1c844b083d707b203b4073801b0be52d6e1ab857706e20b245b988890f962cf65518b3c92c32fb44b083fd02b208fc19d809905d62b2c16e87cb167b24cc3e640cf819e0e443e287f710ae2bd62c282890d1616ba421cc1500761b8a413c8270ffd1a2e37e8709121622f45f089fa8c1f089c50641bd982a00ec36f40cf87220e3c3fb8b63051220b440687390f520b043b581bd04e6033a160c28901be04b454b86090cf619f433f81791192226c4848adb12ba22fc2c080b500fe056400f8145013211c406385f1032e186c03b80b9020205020dec3910f520e3c3fb8b63051220b440687390ed606f4067c7df019e22ac32d867b0b0226ac17f806508e205641fc820711ce30820dec3910f52224c3fb8b63051220b44068739182a2cf405a873b0cd219b4464866b113619ec38888430f1630644ae8ae105460a840af8161037e06f41fc83fb0412171c30a8af50d160b0430748438b52210c37c8bbf02de011401589d5058e251a59ecc150b3a1ea43fb8289167a214c5ad878b176e1604499892f08e2214442a84d3078e0ecc38b841b159a280c61ec16b0df12ede14486f5186e22f4247888510a92d6e2d4884316b61be433f8175121224cc4284b5b90861be45df800502de01145db80c7024a04cc1538067040e2d6a543c41d159927a623a89e8819f16441138289119219c44858adb04aa2a1c2e380850732033a61dc15912b909060528240987305cc0b5879d182a1b7a197c331065e172261bc2890dd21bd446488bd11fe2e1c150895d02f2081c5144c3182e630c261ac171167130ce10a8b5a986305ac3724c2f8a9217124c5c8030132262a5fdc0ab17f52816464890b140a1cea613c423184d30b612689530ffd30ae2bf8c288f7f09343ff4625982a1894371435984e216742b8835906b61efc06ec26501ba09aa614c421184f08dc5f34c25825a235a126c96b05ba093257fc2cd089d0d4e2e485c70b1e2bfa08cc35106a602e206ec11901b9184e1a78612984702fc1c14c218b222ddc48085c6983f2de42de83b3183b132438b4c0f8b3a09cc054823901aa2b7413581ab0346303c07f80490766004a60dc23901aa2d14009417587660f1c022817513aa002a567c1e503d22b3c1234985814626141514c19825e305e10682a694a3242c46482dd0c22093605a857f049a09240bc854d12c217141ea84ed14a12cf6308896b133615c459e4b2b8aca2caa60ac0a917752c0e1d78b029827028c45f4b8d82522e3246bc8d70a153046017803104992eee11c80bd1775303e089829c981b01c43184c0b89c22e7a604c28905061ee25ddc35f1775301e00f81450c2d3016115822d0c2d2f8e05a8be2955b0b340ba8aac94d31ba44858a68980702ac05886ee980313b42374bff8962227a5fec38f0ff12fee05886e297f30e443fb4beb891e2faa5fbc38f0f552fd61c8885097e70e3c42e44378a9a152421b4bf1883612925e8c41f17a12fbe138877a97db0a8c33d867d1216226c4b0823c97d70d2417548c5875e2312455c6f511fe236c45589aa967b2cf41334bcf81a62f3a5f4c2c909120b921eec48916910c5618a83dc97cf16742bb8572968715e45a14be5859600aa183c3070ed52f8e09280c697c30fe41514935926a0bfa5efc6cf09f52f760a2845a97b7086c0334bd985460a8403782090c612f5e05680a90ddd25f64be89689157007c11482830b221ba437a8671117a095417f88ab05412e9e0998ba68b8315242e0845897ab16445404ae782f22b9a5e9c3b314792e7e2ce8b9e97a306ac2524bcf826603fa5dcc3b317712f3610682a89383003406a89c100cd2f2e26c8a60979311e43d74bc780fe185a5e2c127025617e25b8cb7104792f0e0578bbe978317ac2de4935926a26aa5dfc0a9015a1be2169c2d3005526d62cc89b4977b0e444294bbb81aa025a455c08111552ee61e3800a976f02b409c80c6976b0d243854a2d8b3e28b25d9c5a107da17725d8c5a315b92ebe05f80669133121444c4bad8b420fb42e94aad815a2ab24bbc57502e225da399c48105ba274452b82e9030a02f43994bab850a082c1504ba9859a) (ReplayFast.packedGroup 6 0xebc1b882c305922cfc43b833705a11a2e4378a970cf619f433f88131192226c48483570e76257445f8581016a056404c847112d62b2c43e893310ed18ae00d8521078a2162290c01b13c50dfe163802a809b0a84151873700de0794353401b803601343d641d3972a1c3a026c37f0036013443687fb0f9218ac434868b0cb619ec37486fd12ba271c2c089a108e2148421881bf10d6219c3c7857903a51a2e14488c912161cec4fd80b50d160dd442d468b86ae25aa315c6250cb61ba437e88bf0b02268404c847108ea129c5a488668c4b16140bb84938dda16021bfc01b009a1fec1bf87c887af0a24464890b170e17140bc8c0086ff21b444987ad0b0a0a240d2890b13f60f5452886ed10d205dc2c041a58dfa142a0bbc2891192242c4908b86819f0a241518bd9020a2a2c4808ada809b006c02687ac8167049c073409789e21b0c4858af6809b006c3e487fb044e025c144804d0fc60dfc61b8581019e219c49f847510d621a41e2876f016605dc10e84db160616640d241a982d206140cb41a58e86107c27f84a50a8206640d481a50692266437780670ce202ac05d867b1726031a059c2270aee0a2405882cb067e2b243b2856316062c8426484ff094a05e40cc8b8717062662026c09700361fec3e4859d078a1dbc0598471186e033c433893f08ea21ac434804d02ee136c581841f03562d2a0bbc86705121d0441a878f02c2257432d88af119219fc5c382a1054605e410381e5041a049c0cb85f902ee19040a18180809b16742bb80b105960cfc56482ed0ac60f045818b4d06922c84026818d0055033e23885770592033c4348979099a2c0a067c47710d6134c58e8b028167089c1448581113a1ba437a88c9117a23fc39d8b8705420a8c11f807f028a0794093806f013e284a04bc01b0f5a006c42787fb0f920a2411380b30fc616441bf8c370b02224c04b876f0146205c11f80b50cb623244858b870b8a05e422a8492812f006c42787fb0f9202cc3f1837f186e224c1c68581012e219c49f847510d621a45608a451546033c310437f88e2121c247858110d221ac374890b14fd025e3fd87e30f9215d42468893012e1e3c13a897709c205c431285671781025e2468c370b0215d406f8591044e0a243a18741106a0dfc4ae823f02b202641eb862b10d6134c4b98b390ada15bc20e82b9017a1b844cd80968c57083c23b86b910d205e44e84625891a15d4269897313c22ce420d83b3078e08ea1ebc48d059a0bb45cb844f09a62a0a059c01b0f92089c42787fb0166219c1eb876f0146205c11f80b51126196c44d88c90dd62e1c2c0817908e211d4249c99d10d10f5e00d87fb0f920a243a0883501be0f5c3c7816112ba196c45788c90cfe1cec151810517b10f5e607803b17ae1bbc0b7804513aa00ac067c2c717a502ce3e48227109e1fec1448741106a12341c68893019e1dbc0518817130a08fc05a8125024e196c45780c7119219fc5c382a102f2081c0f28197178a05cc30e80b300fa02e2067c575182a0ecc1e38a3d099a106c067844702d61bba1cbcb7917a50dfe32d88af0ce219fc0818bd886ab106c59940cf883613345014087814618c200dc01b0f76033c3cf8355071e262c4018585044e1fe41ab808704f60a3c3ea837f0ab215e43fe850b0dfa1c0c48589090b0211c423a882686ff0d5c3958371067e0b2416187fd06fe210c1e783a1073e0c240e8826d034e0aca1bfc8030f020a360b08788810f1fe41ab88030b0a021c2ac85550af228143fe86e90b0211c423a87ff05ba2972043c8030ff20d5c4c585850e521fbc1b18371067e0aec16482c30ffa0dfc1cb86250faa258c14686fd02ca0574464890b010e1efa1cbc8030ff2161439487ef079e142c146839b0dfa05940ae8a51010e1ffa1bfc78102c20a321aac01b17fa006c3dd80cf06ae15dc1aa8099015602c406186e3117e226c375896b0b021ffc238847708ea1ff44c6841d06fd0d5600d87bb019e0f141ab8577044e0d8c1b882bb075e0f0452f833f05921ff41aa828f0faa0e5c19b878102c208f4330889b11821bac4a985810ffe11e45518800872f05640c68195047a198446089530ffe15fc16e841f08d50d561b987290fde0a340ac816502ba05843c083370faa16441eb80870ffe15fc16e841f14b9021e11384750822160437488c9121623d439d85c7010e0e5c2fe835487af11c4243848f0b021ffc5348800866f134413881ab13aa075c10d804a851b089c11e865b0cc2232448588c11859006e00d828d111e0a241c7862b10c50b061c78862851b006c14687b515ea1e6a146c0cf00360a341448373066e3094412875105810cde144862b06c60f5c24983570ea60cdc2bc8875127e24cc43f887b05ba25ac4918beb175d124e14486e90dea232445e8adb0546108e05a812509250cde4228751104a0d8c1eb80af06ae0f0c19f8371066e0b2443a84230fd622ac49f893310fe2a8c43d4423977607fc37382370f0a108c2b987970afe058443d85f388ea2272146c3570e461f442f9875d025a142c61287090e061c1c146828b117a23fc48486b705521604238868b0f9615e45a182c9136e02ac4958c3108951a2e09687c10f7a1c84073893300e61f341fe857f108d17ce1ab80af168617ca315c68b0a1517ce3e58b5d0a161c0c48485811266)))) (q (q (ReplayFast.packedGroup 6 0x13b41dd83ab17a21c9204bc05d0c2a09a432186b30c3e025c0c08001071a02e2029c05309ea04c42e285250c66163c55544818b021ba437888c90d320de45d6852a87b7252428b8335010e22421bcc105151615341244353845e16444cb8a85057a29ec32185fb04aa021405c42bd845e16445908b76810f145c44480870cf619f433f88c91216226c484838d0b0211dc23c81091826093638f87af0f561ec44e8824d148a06145d441098a2e0de2064c0c901d1021e28b88890212028c44282a10546049c04387130e2223fc48488bf06f1021e1058211014625241fa851711120cbc043851f0b9217142a6858f047e196c1c688c907be2adc4d240878146145c4448335010e160437a88ff117e1df43de87210f9a02cc18987ca8213145c444833505420a8c1078127057a1c44484858102121dea15ec517066a083c105821112921e6c3bd81090f420cbc1fa85810dd21bac46486bd1822185435980970f620c4c3d783db0b8e17241a985490a360af21edc3d507ea1604374832f1192304430a86b3012e1ec424083db14a21eaa240c32f0c2a1acc5574097919213c404b8a66862712045af410988e211dc23c8b6280e30cbc2788a670a5214944c685c90b1a163c1898071021217fa043c51711121604374890b065e1b0c2788a67010e172401885c0975f2a142e38b3385460a840378b328d4f082435342e786ae0b9a522c48714890e26155838885cf156c1734bad8656303219bc303066d2e4e1478c2088270ac420949c184de2702543c26f150d1a2e1e2868a8f87121c3e145db827e176a211c27108452a0e1378a8286d7156c1b54b578afa2d5a5c4c57518152c0e1db8b0286ab15d41aa4b838afa2eca5b5c57d175928b62bd8a2c966b15ec59a462f884a18ba5a7c4db169d2d462698b5096c71ebc3d88b5f883225da444c33512920a244448891877e1d7204ec09d045a08fa444c2890f360de437a86eb117a23fc34f8b5d014608fc2a882890e421ef43e08a6f07120da21bcc723129216041c68471111222441bc87c696bb0844576c12b05510e265b88aed047d0cd619a887f0f6a2d7442288250ea22524043887b0fa229b41c6838910c529b637486f5119222f447f8adb054622fc536895c87131d4c2c0893f08e221d41bcc9d105ba0bac0c3838912e5021e4a483f509e211dc2c086e90dea242c45e88ff0b8a172415082a30a9a0424108820b010e08fa04bc5c9012e15342c7824906f20f7a5aec2890fa10cd628583350f662084420874d0b0a25241fa86fd0e12242c45e88ff12fe171415082a303d201bc54586310bf2225c5068b6b16e125fe14487ce866b161419a850b0512161437e8703121624242c0838d08e2222444887c7148a27444bf82cd030a02f43724aaf871a0f7a28cc1250676103219acb2d155e16b428c8334955f1bf4384890b117a171428f82a09397083c4e58aae965b16142c086e9121617142c086f5117a2cb444f45198cf619fc48589090b8a14642c04b5b872a0f7a5a6c7f512ed2d2e26d8b9e816722f447f82a10546084410580b29693137c3114b4384be03fa599c1090c612cb628d82a09643094c587c14b03012bde15582b108692bd62d787090e0623fc3028245047e05642a8844b05760da2576c0230fe12a1e1d683bd1507306c2d2801294db04140264a6989722e12529c57f14a5278e1078aec93b704ac60b4931891e24c24cdc2d913b5263615682b108ad262e1c6886292e70d1c03349618b0a19cc4698999037216b24a4c5bf0035248e0f281e9161d2486276897492030b743e3488f85620aac21d8818908f07f428a48138b4e035c18482668f0b07bc22c46a78caa2e22345c59d04e6307a315c59d00761d0c51e8c1b0c0205bc18546018b3a00ec3a18a3d18362754022830a884713440d581d68187106c223401b80361edc315801b100a1f4c06188830d16089c42488290eaa204c1ab86a710ee1efc4238799084609f43f6826f0ef218042c0893308e221f44ff8a4512d602f416586b08c03089c3df86f50dd623fc4698b7512ba16c431b8b0d0c01108e1ab84228d4f15e4353468b8f0a15e443b855b0aae15542ae82270f7e204c3cc88470d16108e39d8423016a19fc4b58909126621f2345c75704f609f43f6826704ca28fc4cd81a30dc20e1435880bf016205bc1658067007e00aa211c68b05461cec2118778908f19a4464889b11a61ba444747858d4e21dc113886f10261efc3cc88470f0a19f433f889b11a62424447c95d0b6210c42c04847844e1efc3cc8357067e09f43f688470dd624cc43e89ff12d602f4358484784fa1fb413d82270f7e1e6442488290eaa226c469895d0b5e16c431b816502ba160c2c48639147e210e03e86b08f0b0d5c19f8a9705461de409280af0786031c05a80bd0e761ac4334878511a6209e4b187ec8f7f23ac25e8b408f4f2b8432a8b8916111a9e3ab881306ae26dc24682c912560dc422580ab02d61ac2026c01f0e7601fc026462b803621bc290c39110b1030e00d80c30f6d0b46058892a8187006c3e988050a42216431587790d16204c13e87ed0aee1d5c1ab833f05a2226c375858108e21a9c0558951018625ac43e8933125e21dc440816b150d1a9e1ab8577075e0dc416182c9167e21dc49f893311022a8c43e42d18aee257445f81590132) (q (ReplayFast.packedGroup 6 0x1c8414585c10a16028c50687090e06154445e88ff0c0a0da41c4805714dd1706144828304f600744a4838d0f721d742a6c48b06a62b6416287c7182a1b9407ac237075a00542d281af04ca03d413645198b0a1c2438989a112421712275ca4f17b10f6e12682a5814a057c122424d8bea1fc40ad823c82630b142e04057978a2f3200ec01d02621dac4a483bf003a215c2c2813110a21ce44168a5112920fd402b87a9054a0cbc2c087c50902226c469824c865f1ba437a890b117a18d202bc01d10ae04c44288739105a29444a483f512d21bf4384890b117a27ec599805717b104c600e8a51129204c4428880d0e7220b4197878b0f520f6c42a84eb0b0229b43e244eb88e20d144b843db88f202cc27e432f90a204c44068739105a0cbc42a87a902c20f6c37a858108e229ac45887c487b722f447f82a105462dc41048bc4865f11e410788c68263037c42888570b0a04c43c582a510aa08743d486ed0b0211c423a885312620b743e289a512ba056421881971342118c22f83d70df90a9623c8b2c8263215c2c28851036a25a437e890b0b8a13b40988a01068a123c1038ad90a820c84275413190ae25a437e890b13f60f543828699097a16142df85e710aa11e4152820f0a3214aa00ec949003a1f2c0988771065e0efc43a432f80a621cc1c6885d12620b7443887af0c4a0692098c053003a21cc3e5883910321d145288949026221d43d78a6d1826160445784710cfe29aa098c5850c1e1eba00ec3db003a2404528894907ea2abc03880530dd21bd4464890b117a304419782a1054601bc09883790a9a27dc3184aaf87b600744808a5112920fd40388a0f8dd223244858c11065e1ba437a88c9121622f4151837917b10f6e00e890114a2014c4a483db141e2abc2c0847108ea0e341a2897105d61e4c16e878c955f1ba437a8a7d9192242c45e8a7c941f0f6c00e8a511292283c1a2848f05d629ac33e889b071a2a3c555c16114f52a3e3d882dd0f5529ae1a285e514d5283e2f284750b021bd445e82a1040e283a535c2a1040e0eac4bd4a67917e269632d88af1192242c33f8a7c87b72944029890107b621e424387b30146205c45f80b50cb60e344648861170e05e44ce43db80a621043a6882108ea160453687b2803b24045288949066a007419a83db134a160423a8a6a87b70fd41ed8a4f972a19f21edc58500a60a8415183db03a604c603785c5151607a409843db85420a8c037896904121bf4464890b18220cbc1ed401d94ce11d454783f505420a8c095812714d61614285801d0dfa07a45274a8f8cfa234c2858a6b90f60e345358862803b142c1c686fd1192242c608832f13f609a400e86ad05ee0f7a53ec32f18220a84151812b024e2b3c44b4a678b021bac469850b134b2094374890b065e23246088a6d0f69240602989490f9e26943ae8901077e1bb43e849a5934a1f44533879a934b26943cd401d8b0a014c2d786ed0dfa160423a80a1003929ee0518244941f0d141d58a0e8c6b171415082a303d201bc5458131842618d40984a5194a20a243e24a5194a20a244a485bf16aa1e6c4488a6780a61f3c0518a670dea2406480858094d70b744984a67868a23fc1228161091e25c43be4a5185121f144a482890b7e0cd45aa87d10b0a1e6c4d285af0eba1c0c1c683ad077a24243e38b3d14d526962c285af01462692480c4750f9a0e344808930934b283438487030aa223fc3028909048a0da42198580829b05840a6498d8a9e10ea444c4a7166d19163c9803b15061b4a319c77d00762a0c37246278ec609bc3c145ff813222fa2fdcc2917ce08e415a45c189aa113a257c4c1095e1a5a28fc1610a3d16360208b431445154e2d382d4860b0c1433e453b8512309228fc4bd0a75146e20d8b6089eb20ac45f449585921234168c95905a22b2a014c0290565120633e86690e1e271c151873700de07941ed435389120b3456c43518b0a0a24113895d141a196c45788c9121619fc39b85c70b8a07c459940eb844e0a242c289a1170a2bec37e870300de2324485873715b60de40f280ea849b2574118c431134105364588884823302c400b410987860ec45414033806600c422d40eb84d2017430f8643023206040a68552814308bc464867112162ddc4cc85c503e2126415e84f90c8a1b5a00ec58512920fd402988d70b5e049c09586fd0e121c0c48588bd0c0e18142e285c7138e07a4134805d0c1a1ab431386d509f20bec24a83df06a223ec119823101a202841b4801d01d5021e0058015151d014e28b888900a6021c33d867f119219c44858909071a1604084893f08ee09345c3817906a6025e3f38b1f0fc9021e029808712920fd428b8889066a0efc04b43db86f218c204bc7670e2a054c3af86e90b22242c5d74053810e145c19a894900a619fc4848071877e054a029c9490a2e0cd41df8517066a222404388850eb2014c23b84790ee60c4c3b8405387b6252428b8889010e054c37488c90eb62e1c39d83f500a60844105817902a61ba448587150ece01c408780b70b921db427684f108da1dca038c90b012d014e1ed89490a2e0cd4444808702a61ba446488850eb21bc434c890b0d861d8c3b383f5054e0de4038877306261dc453e805307ea054c37886990dd21b0c48580710ee623241bc87150b3a12045d684a70a52) (ReplayFast.packedGroup 6 0xd7c05e8386946708a456b464b8496091c08680b8828f07b400f899904aa171424c81470102192a50cc57d07ce09942eb85dd0bc607f2507cbab16162414143897e920b2c045868b0b123624145764a0d88ba08f2500c2cb058628ca0c1c18304c527de24a848d124e23e40b582b493c705e439b49d58a9e08fa366c5910d99072613381c904d9046e41784eb0bae046c13349bf86820bb24d9c8df11d5154e2d28552935f168c13281fd0ba90d261a48544934b16942b942318cb61bf4118823c931b0e6c1f942938512299a085c29304aa042c2e347d98a4a14ac2798bac8def1bdc57787d892ff2c3415082a3024e24124b8c4790962229a4b0c22911d5248609682a88def0f9437b491d897a25a4384870311fe1afc4c6823c9203165c00d414f933e28b40a788f784b607ec0d84291896210da0f6c29104a607b42e24485890a23b62bd88f6886f11e4046c437113d022e045808d00e1073e13681cf04cd1c9e1a58727081923660c388ec91af16bc2d8858b162906e62c586e90dea1bac33888bd11a6094c08182a10b5a078c0dc8896919b043c39d48c7827e006a459c6eb0972228a458c4bd0b61224614282090541205e5cf83af153d1fd60b787f1808a2f92012c26f008a00ac01281ab03a9030e26780c28e5b140438b413582de04d2382c3e107f91ab60b883548d2b051c2fa4635891e05c41648a368c4b09f44b188d5152d18164b188df11b5170e0b0895c8b8305142f7458f897216c22c6c20f13c62cbc292454d8546232c39d454b82ca2ca209ac067026a086c2c64519953e299426487948a230d741f6838489eb079415044eb80ce20bc46c44538ab6155422944a38796134c18f831b137e113a240c349135d117611382290f71110651e84c910d510fe5488a63099221ca089c11305350f5e2f18a18874f14041e38a3c87130efc13b435380160d460b789d4865f1f8c13e87c8861f0b345cb428b84fa1f4211acb790b7a126c11a4269878e08d20fec4a303fa144211ac30f0026021a0ffc777077a21b20decb0d1169055e4188156834b09f43e7419b8972244a0c1c3a71239055e408873d123503ce26085b081d7225c109872d1365033e2e185851089028611a819b133101c62d28b4480af014c4a4801d00ae028424680eb0f6601c45a6879480e3014c420874d00e200744a483f5071a03cc2c087cf1826205c4c2865b115e041409588c9121619fc5c382a102f2079455f8269019e1154356858f07be1722079c8410e9a208453687ce81d7014c4bf40a18aea134c2f2834509121fd42a38193088d01c602b801d129201c424683bf169a1d62038c94900ae01c402b894907ea0284507889081430a24448409780761b4a02bc33500a600744a4805701e6025c3178797043a122c1a289370a8224c43e887b502f213b423082d9170e21ec336866b0d2a1c44617845c812f03cc02b8335003a122c212894907ea0d141eb80eb02ae025c245877b0f3a05c410e822f032e14640bc866f048d025e1c6858500a630dc0d28581119205dc5c380a102f2025a0abc5850e421ee43be821d0a321e6c45e867504520a8415181031332283403781e30c6103ae4a4801d066a015c1eb848b15b20b1449883530b0a03cc02985bf051603ac16e81570306142c37e8a7d0e11060e029894907ea0cbc0a981bd0ef5055e2c28c370c1e06942c0815302ee0eb432240f382ae03cc3f585910ea2211419a801d091625241fa89310fa20e3443182dd10f61ed4067cc370b0205dc32d867b1826033a079c1570f6a055c19a894912621f441c6886305ba21ec00e848b15b20aec61b858101e6028c609865b0cc605dc46e854b06d103ce19a89491262055c3e8838d10c60b7400e848b15b20b140ff83530ea61d44422805707ea1ddc09d8c1512a205ac079867b0cfa232444d84f50e7503ce11b85bf05422f641038101032e060c0fc829d00ce09b413280f31011055e4a4805707ea0f5c0ab838906a21c744a483f500ae0cd41eb815707120d4400e848b15b20b14498838d087e037c28588d7024e1bf4384812b121622f42a6443f87ea283c2c0879d151e08bc21f87130e1e22f44b082a0887f16144fd85c509ee11544668b32871325241fa83d70e421ee43cd8585172a08a433e870f141a0a8c5458bd882af252419a801d0916015c1fa83d707120e3456c82c5087e055c06f85c082af25241fa801d09160f5c21f8351049e24c407583530b7e283c0a98c1518721c7436f8237083a055c14e810109d510fe4a483f5003a122c4988ad9068a0f5c1c685850e421f1c16e87cd0f362e5433e870f054227ec2e284f7040e13b459985410146110421f8af487af16140e985c2871325241fa8057066a0074245838d15b224c4162838901d60d441eb84810b83142c46b81270dfa1c2409588c9121622f4608854d93f60a84104861507a21acc5ad4481941e054a1ebc48b15b20b141a98c1501ea1b7a1a8c5850c1e06944648c11172a1202075c38d0b0a00744a483f505be1cf422884190f560d4407581a507ae05642538b388713122c56c82bb071a16143cd854d0eba142c0518a0d0e061544302836880af0a0c14487b912920cd414487d100ae00742df828b8efa087426b848b068a15044988937040211840c48515007622ca02bc289066a1f043cd85850512))) (q (q (ReplayFast.packedGroup 6 0x1b4c2b7855d02e2275a32ec14710f61ec40248869107a20743a4865d10a6015c051887d16ea178c33e88790f9a283c46f8c128cbb09ec0a3887b009221a441e881d0e921914273c5e309ce21e2322c14710f621f42f3851703d3293c0a3887b0dda160415181e90541060e54583890c8a21e432e86f703060124434814710f61d2c13d8121042e1e2409f83a91412199c43e8a6f0e4d1e260a3887b0e9620bc033887d04061bb449685448def2a2c1c4804910d219141a288788307012443483a91412207c0d581828cbb2a2c1c4804910d2191443c874b0cba0d1420687dd026e0ea40d1881f0cee098a32ec04910d219740a3887b0e9620bc43e86ed0b0211c41a2840d075220cc4bd465d827e26b21c4c04910d21d2c429805710fa0e3442f83e70712261a322c14710f61dcc41e881d0e92139e536858115fe1f3217dc6f50dd623fc35e839e828f051c429805710fa0bec02488690bc216743a5838d10be26241f383898bb620ba17dc04910d20e2417d83b710a6015c43e857d13790e2602488690bc2222a17dc7e709ce012443486f70712197417d864487130124434857507120eec55743898fce139c0da8049071221a237bc7e709ce01244348789122a1bdc32e83bb15b119763d88871111a19744b046f7861a1bda48ac04910d2222e17d887c8f13012443484c909b21e221c4c3890b791e261d58a0889cf139c02488690f261ec41db88530f1228cc05183bf0ee51e26024886908e22d3444644e789ce191643e804910d2165c1db88530a2b0124434874b12860e343ee885f0a0e2b42273c04910d20bee1db8a6a85c7080c28a414794ce01260248bbc819316440a3404985c621c4024887b078a1dcc3ff80c910f21ec449f86f5117a0bec490439f91d6058425a8a4085c7012443d8bbd075e0f0450481cd899a2c72024cbbd0f6201243f389630e1223fc4d581590e0624241714049819221e40248793097216c43818909039a032443c893f07220e3c438885310be0b242bc80af13dd073606488790f2612e42d88709117a07343b942e3819221e43a58644839b032443c87ff13f22482024c5a901920fd43a5801b0f12222c192804912320f3424a84e680930c940da874b04de00ec04b804918662f3c0c48ba700ce03fc10d807b14460e7c0cb82e30399222e3c483f500361ffc0da874b111609bc04b804918662f3c5ed81de91171f342d480c910f20fd441e881d0e961d243b983cd15fe191624a86448f13032443c87b102b205c443884b111160232126c24d14c51ace2a58692812f02a405680968c8b24fc438462d94da1602297c3af0a3108c637482310b010f760ac878884af08a412b43418af20264058824512562852168c2c905a103263ff87cd0f6220743a482270682032433d867d0cfe232444d8909117e25741c8838f0b02026400f815910a611c456588710b8605743c9821d032e05e4123824b050e01fc521434187ea2522064c87d0722214c0648341078a1dca1a0c0c90bbe165c1c88853152e09ec3a5838f10be15f454f848f0bae14041f68a09140226fa064c39110a61ec45708227107a20743a5874910f60f743b98921152e032410687bf0c1621c4384849503a323fc61d40c98e9220f43d8887b12721dcc096838f10be0a1413d87e70b46089c28b87930a5e1acc1a08159112e08f40b7816900da198c369862d047203240e843418f26081c28b83f5107a1d2444b848f00d2065c0fc81d906460bb41a083ce87bb24e43f3839110a61ec4057864507ba24544098870922b122c56543dd8f620e3c42f8357102621c42bc891507b9204e11387be8c8b1e4c0248b0f071e05bc4a5885e80931e4c137874b008a01040248645105e204a587c26f015e1d2c1d88bcf042e077c26e84cb14112bfe37588d30dea22f45074af597562412577c48913292bb62c485aa95b313345044acf871a214a557c59b0b32282254fc57d0ba929ae02b88529297305404b42fb8ffe27e4108820b107a20743a587490722214c17d87cd0b021bd445e88ff15c2039c53588708d67168c2be827b10f20fb45c185d70a6614d42ef887b177a21e413d8b830a0e0e540da857d107a20743a587490a2202fc3e68067050e0a14034821f05da1dcc164812d10e2225c4a589128a5f15f426584dd14120fb45c1852f0bad07a62df801b07ea0a7c0f442fb94da27e20f4c127025616144348471107a1d2c3a488790a161bf448589fb0b8a07a430a86b30dae13e424882fb07be0dcc16f834505ca0ea4500494386c60e3402b885f07ae21f249cc83d0e9219d244fc58b0aa61bd233ac58b0aa6191e38485ae8aa709f411788bd0cde19d403282a3048e094c08181e500de250c587449d845e1ba437a88c90ce222f447f810312ba013411f444d8c8e067a1cfc0d70c890b3e2c185570ace0b3c3f38a8b0aa60e7c238848b113e21e425384b9127211321cfc5570ace1112167c39f059e155c2b383290b0211c4222c32508890e7e24e839f163a282224ec49d073e2822548c36300ad2a2e2d385a5141122ce459858094fb131c26a800a94df21f400d8585076e21ea1eec39107ba214a536c5170e962234535c1710929299e1db8868837b02740de4a658b6212f42d78587161a10c40b2815d0b0218e4375809b16e9298e32a80f3085529462468afe870f) (ReplayFast.packedGroup 6 0xc2c2df801b01ea0fd458142e388a20b8a3c9c451108d07f622881fc80932364024478988a226ba0a7c14f0091121624280488ee723b4024445388a601222fdc5fb00911da652980488eaf2c640244313862601220d4c1a900911d4e61480488e9f26d402447338e6601223a5c90700911d265d080488e8f2ed4024474391320122173c2e700911cfe51680488e6b25e4024472f966a0122395ca45009111be23780488e4f1f0c02446118c220122391c76900911c7e4c980488e1727fc024446d88da012237bc45115e51b4e52e80488d53291c02445138a260122352cb250091199e52b80488cbb2a8c024464593ca012220ac415009118b658d80488bfb27cc024457f958201222bdca79009114564ee80488a1f267c024450d94920122102c205009114264fe80488893112402445058e160122281c9f1009113fe4e9804889cf24340244487933a0122241c9d1009111fe4b58048830f061c024446188c201220c2c18500910b7616e804888fb1414024446b8a1e0122234c5090091119e27f804888431084024446388c60122232c57b0091117e2bf80488897121c024441f88fe012220cc483009107e622881f8831311440c4440388d20122200c46700910f76235804886d71194024430f88a22232181c50300910b7e22f8048859f107c024424d883201220c1c45105bd051e23e8048826b131c5f84061844e23ac0b08b6e8073131c29e4037809a1cec01ac105054500b60778262801f175c29a85dc801b11e4294400580c200e40078005006a003401b802d0dde0e3c39f890f070615f44c6402d806e04d43a9872300721cbc39a802d001e001401a800d0e3e089c0a3858115ae1bd4375809911fe234c063813b0d920e244938746806f04d43a987230072003c0028035001a1be41c68391006e1cfc3a1858107061ba41ea83e712161d5c4fd82890e5504d601c800f000a00d400681830df20e341c8873f0e860e0c1f38757026a1caa0c1c3b700c200e40078005006a0034377838f0e7e243c1c1857d075e0fca0a3c47100720ba416489310e8e11e43a7403788e200e401b8035071a0e4439f874305d626741a2804908ee1d3a09ac00f000a003407ac0570df1012602487fe812f02741264049828e21ec02487e712721f32024c04910d2060c04b887d077229aa078c1611239025e0248869012e060c09d804910d224c41eb82de812f21e40a3887b012e1e4c25c80f104f62bf444240f1828e0124434874910f6060c06f8879012e1e4c4fc81e1111a03d41dc885300ae21f42d180f1130d03d616f885f124e2b3a078c18301e2012443483ad077a2822078c5a310f21d24024814710f6060c06f80970f2627e40f0886908e21d2c07880a901aa305411c898305be09b405d82eb035a25ca078c5a310f21d24024814710f6060c06f80970f2627e40f0886908e203c44c180f5017e0b7c20382ea81e302b43698237035e03c207ac3030b4621e40248183012e1e4c4fc88690f9a04d407a86d283c312e42c086f50de222f434c888505521494295810703e62eb209ac14710f621e406f804910d21d2c3a4813500ce078428682cf08e222340b9841b059a112c176855508061772167c4b90b021bd437888bd0d322214154852b03d30a1c5d6413590f2037c024883d0e9201a409a85810dea22f4442889105520a1c3184135861e223204bc04910d2060c3a5826f012e00ec54386d3008a2f3c1dc83ad077a214c02b8a8b001621f40d581e9080204d413285650bba126c2868bdb03b507a60c1804910d209bc01d8a870da601141de87b10772214c02b887d0f9a0eb400581ab0e9604d451a81dd02b22ba4446889c826b060c024886904de025c01d8a870da601141dc885300ae21f45e7874b052e04d20c1c147030609e43b981e90f9a0b3c0a3887b0f62214c02b860f10fa160c28a42cf828e21ec024886906c60f7443881710916135c1678579146e0dac59c8447075215bc40543dd8f620124434881d0e920f7438488ff117e257404f809b02ba24c42fe82df0d520dcc1c943dd828e21ec0248869107a2074586863712620b7c1b983930d4a2d4c342438994ca25720f4c8790f9a051c43d818304f21dcc3d8883d103a1d240f48aff0c5a214c0518c13130a2dd445781270cfa1c0c57a41e98f620e2433e867f113607a21c4c285050e051c43d87b1107a20743a489050e121c0c47f81e99212304c316885283071dcc3d8814710f6012443481830f2607a4429805710fa168c1c485e310f2163c38488ff18261f320f4c77303061e4c0f487cd028e21ec3d8804910d20ed41d48a09044e1efc438857909ce21e424586450a360f7443e44e78f62051c43d82270f7e21c441e881d0e961d2425c820f0b1e2bfc27389130e1216041428bc511fe11c45b8815905a119162f185010916131c50e41e98f620124434874b04f607a443e882f0f9a089c1da83a914121ec40a3887b009221a43df887109ce21e42f182210a02122c263853e89cf221446a858e83d3051c43d89cb03d1060e3b9818309ce214c02b887d0b4619741c444e780920ed443441838ee62a2c0c1865d09ce21f432282890f99139e02488690cba051c43d883d103a1d24273465d8cba28fc0a3887b0f620124434885300ae028c43e8b750bc60e34375885f0b022d5c50c8471111a)) (q (ReplayFast.packedGroup 6 0x13240d7c501091e14fc03c82430ac2158c38084a5067e06bc3f341c5843a136c28b801b15262c0c280812b891e14fa08dc4110b021ba437a86c3117a23fc08080e704fe22b415040e588ca0c8201bc04d10da053401b886b01ca1f8c08d8313083e09343c7812b0dea09a44ca412b845222f447f8b5d110a040411e88db04fe057c0ad812a823708a44358741102a20d4433884b08f21bd451988bd11fe02cc04d809f16ba04040f5823c81cb00dc43580e50bd62c0c2db811b0e92143c433878f0332212c10784b502c2193c0e2411b859e11942bb84cd083e145435284ff14061434014835b0bf50396435811b03f61e3c13486f5117a039458142699096219c2668b02823721ac2bb8b9f0f1e2c0c072867f1212212c58e886681cb221413d873f003500de08d886b125e11dc07280370f1d04061408127054500de43586f5117a0f143b78b5d11fe2c0c01b87e30f9222fc5d5889d003e026c0ac8337084620fc10a821b143e040403340378dea23fc127803711b507ae13f8a1e81cb21ac49786eb0d7a1bd447f88bd08ee0e7c107888510ce0aa407281c382b21252095c09b14250396083865311fe1d0440a8835048a08f4115822d078a1dbc04f812b01ca17c430681eb0385046e08d886b125e1bd445e84770e82205441a83c50ede1f2404f809b175622740fd878f041e056c15485f5178907ee2688b02829b0f143b7411b90d624bc37a88ff117e1f22026c86d04d2013408d8893094e252443781fb047e198444d88c10dd605343c781b10a2e134c26c844110ce2dac0b089a9060506c6435884b125e0f4a0a6c4e109b6212c433411b823625244378901029a06c42ba8893129221bc1908867082211d40fd823f0cb61b0c247807909da140422b82d913d6188417482c7147906c6480894910de046c0a68321112607ec247823f00f2196c27686c30362219c23a841108ae0b644f58a25074e0f2a0d8c86f091e01e428081b1159a2944227841d05720c7c370839b147906c6437817302e205ac37781b10dc20e6c25141fb844e1f2208dc94910de046c0a6c57d1125046e4358901023616f40fd878f072e09cc0a643978ff621ac42789490e8220d43b78a4b09e60e3444983530afe112c310825f93d6289400541fb90d62e7c0a6c7e3146611dc2da411b90d6213c2ba886704be212c23c878f0dea28cc47f87e3071a216c429827100760ecc1e38c1503f61802026c84f0ff62524437886d04d2240404c80a30ede053402688d104ea219c2de85590aba15541d983c7147a046c435884b08f218ac23941fb82de1bba08dc501157a046c2ea84a5024207ec14d404d909e252443789010f1e01342aa857510ce058412f8321072e1984460836712a50e5e2e187c886430c0c20c807884bf05844358479113a1f22026c78f109e028c3b787fb129221bc48085bd07660f1c51e825f10ce06c4026814f829e14520d8c3c7076628f420d85bd04e6122c56683a70a7e05ac25282190361097e42780a30ede24042de82730fc60f1c1d98a3d02c22584330889b11821bac425889306ce254c32e414d909e028c3b787fb129221bc43682691202097c433885f0fc609cc423878f064216e41cb87c9076628d4220827b02990c862538161064223bc3958892908f211c436485f849e217c3c784db10d6212c23c847290bf129c4a4886f02c22584330889b11821bac4d4884b09b20c0c2648a3d16d6224a425c93f10d5211e26884e517a5097e2698353009b21ac2ba804c8237046c28081390baa2b942528c1504be06bc58286ee80f317542e9853f00f204843e681f5053520f62ba8b3084d309a43fd46578cae24ba399c237109516d623c83d390ce0d4e427838d112615fc22f872b09060e1c16681850ddd09a6427894910de0d4c13488670e660f4a134c84f06a621b44a48a9510de11e42c086f50dd623fc35e883d073e1dbc1e38269108e1e3c01d82390dde0ecc0058b990e9109a64368949152a11e42c086f511fe1bac35e839f0f1e20f43b785b510de119445b84730b6e0ecc3a482688b6b16d4436435390da16d41a948538ede20f660987c888e71bd447f884686a721b44278949152a24bc37586bd0dea23fc23b883d10ce11cc3c78353108f1f8c519803793561bd445e86e911921d0440a88350f920cbc01b43538f9221b4609876f078e00ec1a986ef07662a0a1a9c04507660d4a41ec949152a0136026878f0e82083c49786f10d321bd445e82a9110a041c4278477106a252427987d9094e1dbc1e383b3147a106c3e4889d02b2277a279c92f0dea22f410782a9110a041c47f86e90d8611dc0518c13025628cc56b82950a9e13cc3c2404d909e05c449786f511fe22f437488c908ee1d0440a88350f92304c3b7883d0fc60cbc5198037135500d601a804c907b09c41e383b30c01037600881a700760372419c2370472005a1a0c3c1075e2a82002c00506810b4600282d08237001408d482f800a280240ec005174d00a60028028901700144fb44eb800a13aa043c005010d125600284948e67001439947ff800a2ba2121c00504851cc600287308613001418442b3800a0aca15cc00505711f9e00289508617001418542b7800a0ada3eec00510651f36002882e842f001410b47c3800a23a23d8c0050fb91146002892a80cf001403340f5800a) (ReplayFast.packedGroup 6 0xe3441882dd0a1a1a1a207c0150026002c33c42c7858e003c170844b0f821fcc20e87db04fa103c5c7876707220f14416440f85c219ec46487370e760e3c0bc840e883b0b1c00d883905c210dc49f8841082a10742284437858e003c170801b08ca20e437a86eb0de223fc35e8699086e11444208479073e1e1c0d8838f072220c441682dd0e56114e4f5882e88a310542ef87470f9910de198832b040e00344208415083b0a64121440f816a121c41842c78fe60b1c1db801c87bb117c16e83dc858f0edc416838d10620edc42485e10b2e0b84232844b05ba1cac1f3898913d6143431082c70bb6114c3e6823a88072ad41ebc8e30db50cbe2bc81710a29074e42281d3019d0cb61db800e85c30b84007832f065a104441c85490a9e103c198832b0af20b241eb884108ee24bc37886991112148a1ebcaef083a129c2698159158e2112170c32d082220e41eb82e110810f5e1968411082e15242a78331065611dc3f9892f0dea1bac37888ff11a61a642948523041e0bd4177823d047e007c0b3863b0d9616bc2624389917e08f400f8166865b0cb441c8475042a1b0c472432d865a210423b82150d861ba4497432f872220b2091c0d307de02fc091432d89160b84007839106a620b2170c48b06a60d14175818305c221243f9832980ae20b2170c3450bc61a843d883d6842b0cb4198845683d7282c42a41b189a21d220c8cb7909a229d20c6c6b3098505a61708370821b0b24228408b81161ffc061403784360854033400f801e1fea012c329125d003e00780370b520cbc0868169031a02bc137843702de01140128bcf1866086c033418d806e0434435800f106a20543a0876f12e2219c0b884ff15fe1f220b4c84f021a06c437486f50dd6232447f8741102a00dc086886b0f5a027441a88d316022c3458586930c3a2dd447980a5047a22d40a2838d0c961f22046c4b108f2152c046410d8f5a003c10e832f006e006c0868171091628dc26b82bb02d2213c16687c901fa1dbc01d81150ddd05a600781710929045613788f10f9a2ec2086c01b006e003c10e88670f9204340ac816902de06540c6889d12ba1bbc0f58475115e0c0c24287030806224c0558ac905c225d42d8410d90ce1f2401b801b001e08741978835102a1d04086827b0f9a00d408a8179043e1cdc3b786691136234c1c44035844e160444e8ad70dd21bd446488bd006a0922086c8670f92089c01b801b001e08741978835102a1d0408681150b022b5c37a86eb013223fc46983890ede00ec1378bb10dde01145b38197179e30cc29c8067103a01ea08ac471032d043643387c9044e00dc197801b0b4616fc28b88150e8205e40c8849d08ca0f341818397030e1774086823f0cb6232412584f3016a199c6018892821b219c3a08815006e145c00d85bf0f9205e424e8187001e20d404c810d0cd2226c46983890ede207410f80c7023e019a086c0990e82205401b801b0b7e219c0bc849d030e089c39b824b021a0a1403f84f312ba007c50f806900ce04544f344f382f21cdc14282270496043400781b5106a1d04457867f13ce049440e8115055205040348896893b089c23a84110b02227456b86e90dd6007c0ae88c90d86234c39b824b08b218dc142807f173613ea197c0370fc6162c41a88150e8213cc3d687c9065e1272279c0370fc6162c00788350e8216043e48675125e11d44358867043a24dc0bc88cf09e513fe28b8495036113ce3f187c9065e2e4221bc00f0076042437741dd8356133c0ee400f801e1eb220ec48912b10f36210818509090f2624689d6800b15e4164835700090c8623a84110a3d003e00787c883c312f40b084750119074647f895c812f07cc27d400f83a2078424580970642003c44940fd9826028c301400f909e09ec01b85a9027a0f34197801b0b4615f41d383c907362e0c51d8511001e141c29b80bf05da019c40e82cd10121ccc07e8a06874f0c7c18d82ec8643078419081d109160d4e1648579092a249c0b5817303061f9c1ab80ab06e10c860e881e1091600dc126832110de0c0c232875706a615e447c86ef06b625641648159000b00141b84321812e0a243fd41e18f1e219c409803683a300dc3c7886b097207444338161086d07463c780970ff600dc43584b904f616a441a88150e8217b400d81e1049a107c39f8465147616c451e870903a2289a0f0c20f08ee24bc57f81e0812f089c01b878f074e092439b8179083a1104433832102b2057c251886b09161fec04b82a1040e065a04bc037106a20543a0867d1136234c11f809701322b2c42744a3897222944974321806e1e3c11383a7049220d440a874106422572220c4bd00c1107601b841d09721104239cb4112b911060bc815902c2219c24184e7112510760bc886b0036089c01b8835102a1d041e9886711d60c86457867f0e060c843fd43d3828e09343b943a7919219ec3c780370ff6089c334889b047a234c15081bf0b610e5e23283030ba90e1e2c58b6d04a50c8615082a3112201bc0828615161a12bc2d842a785ba0e1a13fc4d30c8909a618185d2806f00dc3d641fb84160a1415341eb88ea0c0c23641c5899a053620f8734809b16641678467094900de3fd804d10da00dc0a681c50a2e15dc06f81eb04ee006c549859716b22c0a0f5cb030036145c549859d0aee))))) (q (q (q (ReplayFast.packedGroup 6 0x46c007885907d6090a21dc2771076258c42b411b824a04b41a2851f001e0e6c21d41018f52040428b82290e7220344d588db003e026c3528a9705420a8c092806f01c2046c42c859104aa19cc38784f707c62aec29c411b901a1ce43d4811b10a2081c1a2851f001e0f9421d411b88ea046a342c7a90fbe08a439c880d10aa11dc4978ad70dd21bd4338890b117a23fc53f89ab10b21a1434b88510d3a026c352801f05420a8c10580e107c61a5412846a584fa1f1234ec8e1110e1f1234bc8550fbe1ea449786e9045211dc56b86f511fe26ac00f88bd11921ce4406815d0d2e046c343c7df0e72203430b807f0d0d1a5e3ef82110d2701943e246878f8a09f439d46858fbe009442a414f805213340a785bc8bfb0ef438b44af895e16c21efc3030bfa051c561873487330eac1dd8716819b08bc2c882bd04aa190c1cc869d07bd032e06580cd0b6519e618f83d085030a0456f467586061d0a333c45f0caf0b744f54217842e150a329c5e9127d193e26c8c1c8c8b0e3c4264639897a23ba318c34b001d18ae1f3800e8a3f123c28f46218afa0f9c2eb461587d61744306c2430a8910ee26384d50e2d0cf65808aed067910b64ae8661115e230438189a30875020e2a5842d045a23d4041823e8c1702fc033460187560eec04445f9859226ec2f6c3b507522cfa195c35708be0b741c08419065500e6233803884d3119413445b988be0d5c2dc45eb942e16f2215c5f503a1015602a842a831b01540c6403580aa00d208dc0550235154e02a85528bd3015457f45e580aa19d22f1c055113d06f602a81bc8bc3015453144a980aa12a20dcc0550371176e02a89048b6b01544bf44af80aa12ba2d9c055116903ae02a80ea81670154059459b80aa2cca073c05501cd158e02a86a68a73015444b44c380aa1e9a229c05517b1104e02a8412881f01545c6440380aa22aa1f1c05517890e9602a8630874701545a3433180aa2c2217ec0550c150bd602a891a85e7015426142ef80aa0bf2170c0550d090b5602a8696852b015430a421580aa183202ec05500b9074e02a869283a301542fc419580aa18e20abc055162503d602a8294805303d40144087858a2cda014c5b3010e166c2cc85670aea004c00a8029166d03d604385b30ace06541628b22810f021c2cd859914be137c4f040878ace2b3404388bb0b3616642ce857500ae1c5c3ef885509be145432b8a7e8113297c0098015001603d2043c48d0b32166c16a85670b662c8a02dc3a3074901661f3838080ab0cc402a88410112100a02ac087105a0bd417982ef00b6016402a838d0722055c16e8419038b0d1417540cf85ba0b92044c0891062021c29c408988be120c15381850e560b3433c4087819e158c0e281d303a221043d285590ada0dc42b785670ac20b842ed82cf05ba11fc20c839b144a022404341d3838a15843d282e1059e0b7422941c583a620e40e28845042a0f8c4204215842a033c17a82f305de016c02c8055071e055c165848f0f4a0b8422f83dd054e061433c421583a2085442044039072071442283e3896211e42014215819e0bd417982ef00b6016402a838f02ae0854198c2e10f49085620c82dd05d1074e3d282c905c2033c17a82f305de016c02c8055071e1cac0ab40cf819e074c42484850bc9074e0e281d2819f103c2f48839038a211410a847103a211d442083450662119c2a28243043a0fac3c3884912fa033a198c5b5081d0cae1a283e305ba197441782e4842b0cac420840f0bd220e41a285810bc21ba442486c307d608541218504842b104410a432b838a21142f4883906620cac25885e28bd317942078579059212244dd85b5873616d22f0c1c50bc1103e2f485790bca0ed4164848913760ea420745e9838a17a441c8475082208543628711019e21242f283b5068a003c1d4840f0a0217643ee8b168bd3071442285e5076a10641a2800f0752103c4bd84670fba14f42ec84a7109216144af80ce8bcb21040e8c7a5038a211417a82f305de016c02c805505c2179420184791562139c0ac81710f0e163c38481d10f81179617081c5108a0bd417982ef00b6016402a84a709622ac420f824d1329178e1eb85228bc3033c47187108bb70d5c170845f0b730b741c045b5876a103a2bfc57d07ce2af22b1c38f106114e61c6882c8a3f0d142a341c5838a1e9227fc421030a0f7215ec28f057907b62c881ec821716440854379820e0de21acc1b506b113ce2458a2e898b0cb44c043f587ea17a20a0c3f502810f3e1fa83ce87970fd41e5449d87ea17aa206c3f50bd90d361fa834c87e70fd41f943f187ea0fc2007c40d001d04fe09f800e826f04dc00743e387c6003a1d6c3ad001d0eae1d5800e8817102c00743a98752003a203c407001d1026204800e86970d2c0074347868e003a1a2c345001d0ffe1ff800e87d30fa40074405880a003a1f5c3eb001d0f961f2800e87cf0f9c00743438686003a1dac3b5001d0ef61de800e87770eec00744858bc6003a1dcc3b9001d04ee09d800e877f0efc00744518bca003a21bc5e1001d10761928aea876f0b74286418f88ce063a00dc5df0bca006a194c4cd13290b1e1d58391001d0716163857505c209343f98329001e0e4441682c910160f041d781c500250ca620e8849076e0ca220ec2e108960eec1db882d0756) (q (ReplayFast.packedGroup 6 0x1c0401b819702f2061c0338069007e27b439b80b7050a074201fc66911a60e3c1a382eb08c60b7c2fd85b110fd001e238800705960e9c01582ed0eca00fc1a683a908122a8439981ab1462030408e826c821309bc084801d110202a43f3816f015a01145e78c330182207406340a98b4609bc0548add0f9a0a5c14c81391381042611388bf047a02640ac87f10212005a0b6c55d0ae220cc16585ff06e10466238830f01f613fc2b6835d06ae0d7c15b86a90e4e002c00e8469110103ee238830f09fe0b7422f847f070203ec17482cb017a005a07dc85507220f9c00e888081171e5444d86eb039621842c0847101160e4442a835701f60c3c22f82dd08fe0a9c4d880bf002e00dc0d440fb8af20b44164816d02320dc2045c89b0dd616040e588610cb6242c464879501160a2456d8b87016a05e410281170b8a17242c283d510fe18bc07d411782f211c4276845508be118207dc47110c205c44bb8b3914b102461ee861102f202d44f6408b8396218444083e711361bac2c088af0e06196c4648795090e2a54205887f12c616c42d787e9094e160c430857d08e2089c04580b513da09240bc827b0bba024418784690cce0b745128aa081232afc0b881fd14a220cc132826d04de024408b8676811715f423889410a220e0c2ad8357074e0b7406383d115420c3c07d808a890f072c430888107ce15f444d86eb0b0222bc381867f0cb623243ca874d090e21fc4b185af0fd2160c310827b0f9a1cec39b82a1054601a40f281050a71121e440847111760eec1d585d3154211a42508977061d0816238830f090d072e1c7838d10aa0cb443f879506e6226c375838f0b020e3442a86d311021d3445787030cfe196c46489630fd21d0439885a308e2089c38786ef0e1609ec08c81cb040a1d1e4f381968e8328c4399813f0f9a1c3c10247318e62168c10382a1055209ec09281c914621cce06381190e1e1c2a398c55d0ae20cfc41941cb82de20cc0e54205827e04dc033803708d6068c102411981560462387c47106a60c3a377c8af0cfe196c464873b0e6e02dc15082a303ca01bc29c46d3871e196c48588c905122b6c1ba89fb065a21fa365c2270b8608f40e1887288a708fc11e82a10546114c04f815b04121b162fa83e28d67054c35986ed0eed1ace1c7838d09891a961a2853c879305cc1e4469d849a111a34bc01b169518d634b801b171117b61e183b1167d064645d81910b7911861268400885f0f1442c829d87220efa148c01b093903f62d48805110620a43aa829d0f3203f42588881031a10bc42c84330b0211c423a82910bda1a7435844338dea1bac47f81cf91a610a20c6c4bb095a12c421885810dd6234c586818d045a026c56b40fd91061a944b8888102b2220c0da87550c6a123c23a84330fa617943f681cf01fa216214ec161097a1a920e7c21d0e461c2c0cb818708c2137459f81cf05961a14395880e839f169c35883090e6202ac380892900ce0a7406281cf1011118635983f5068a0bac23085408d67061c29f848108c2019c17489b10e020aca31ac7d30b021bac4698b0d0dea23fc3cc88290eaa304c45f889d10b2027c04d863510ee057431b86a7832a16c234ec21d035117b6165868505d20e3c16e8864885f028c5ba82450dd6180c217858085231a9425e87990522220434e88af113619fc38186eb0b0211d441380ab0e461c0440286a7018e02f4432838f0bd91a9e10e8125118e0a8c033827b034611f410246a596821a7611e82270fa51a5e5c4849d06591a561dc8858895f2c34257468787562cfa342c48f068a0bb2327c2e117bd008e011802104890f6e04e83da84a30cb442c410190ca0e3442c40778fbe0404128864f10b209443d486a510aa01dc37a88bd0542282c3e28739101a00d42f2847910ae0c4c428407790aa1ce42c0847108f2214412685090f8a179442b89770f16221433d867d1192226c39b873b1356236c0bc80b502b20264063819700ee088a327c8550fbe1ea400e841f049a164414187390c9e21343e285e50aa6215c38989770b8e1e2c1ba888511962b6a327c24d08be0b7436987c484a31ea439c880d04a2193c42c84030b020e3c238884d003a117c12683dd054e1cac0c28673859a1be2327c7c50606119412887a90e72203413e80350bca11c442b859700f2193c5b5864484a3094442b873907f317943e24251873205de20c8345031d046e12185428203040434287a90fbe08a408d885108ea160456b86e90dea232447f89ab003e057434387a882371dac08d848b0f521ce4406825110b20a0c2c887c5006a05dc32d867b1356236c15082a302b202640928197018e05e405a8b9312460fe42cd42518d4a122c3b587a904a226ac32d88af119219fc15181250ce62f0c0b5819713c61f12339c0c7016a1cec3e2425189161ea439c880d02b2065c0bc87c50e6e19a4464889b0ce6234c33d88db054209444b188e084a3007c11481b702b62e94128469384fa00d221dc8bd0d25046e10c82070f5220743e2827d00ca19ec33e88c911361cec41588da82031a143d487df01be040433e867f1136234c48489ab0b020564238847510a2046c10e843a82371ea408d819702f21f1413e860882031a143ef810111361bac2c0847510a21a54103811b0d4a0a8a34ac92105420aa41a28283024a) (ReplayFast.packedGroup 6 0x16ec194411987560eec1c686230afe1e32043c77d087209f4117867b1192091c485867104ee046404387990d9a07b44cc84ef0296067c32486410579021e13b877d087219fc4848119127e1e4412683050f2e15d413e822f0cf623241238179049202d423284530b02113c2388401010e11a4311445388ca0544227c5110f1a0e3c1c6844d87521e2a08cc2770efa10e4182879704fa08bc33d88c9048e242c3388795089a1e642cb85df060609a4227851907ca2dac08c444d845e1b340f689990932052c226444f8b2e177c07243658fba003a13bc77d04fa08bc21c867b11920c143cb82470cfe2424485824f0b0224bc238847508aa1e543c886cd0f32177c1b2883b0f160e441df827688731dec3be827d08721e5c15181250f061c642f2869308ea11dc23887910f2a0d4c3c5805707220e343cc8485068a18ac3c644398efa10e45c78759078a10e41c8878a887310e410383ab07760cb41df86230f16015c3cc8437089e1e4422987950a3214041a2854288a71df413e87830e3211e401a877a889f10dc2cc824f099a15d413b85bc887301943be434d82d60d32205c4690bb9100e32081d0832b026c0ca43f18efa0264332877a87b70ed41d486228707161c2c481d2846708cc5c5437b868a003a1b2c57709120b241e083af1376188a1b0c3c10c450d7600d868a86b7121428243518be21a3431f82db03e3115c22d81f102fd0d360b986ae862b08f421c8b07045608b4011831486830e343c543298b2e1e542ef852f0b790bfe22584fe85d312141cb4155859e26920a8c4cd169103ee09080fa802316f400883ab0776188a008c5bb0b320c34232873f08d2143c2e9812111ee0554008850302a21cbc1bd80fb065a0d8216fc2cf09490b4624781c483fb1a0c15141f78f52015c3db41a984520a0c2c886e90dea19c448588bd0806171c0f6859a81c31bd447f88bd0dd219c417f81a101c2236a0d2c057109906862c88283153104661c7878c81f70e6c1f8400582322154002887f065a001e003848d01f6001c08c885505a2056444e87ce81f70e3c238800510fe001c08c885510c20d5c2bb833f0682043419440078232215407d88730dea23fc0fe85c30f9d00160028873000e1bd437588ff11a6109c0fe4007800a001c08c885501f716041c7886106ae03ea002c005044e1f3a002c1a1000e046442a823d11361bac2c0838f08e2001443041a182b2046424a8854827f04fc09b8066800f046442a83b9000d05b62c086f511fe06a42144007800e1f3a00bc35b056d001e08c8855000e005c38488ff0d95005e00b81a107ce05b20d0c007023221540d081a5044e07da00bc007044e046442a8017034206940fbc7bf10e5069620f824d115226520d0c007023221540f08183124e21ca00bc0170afa05b62858880802f046442a83570b5206d413c88fd0dc20e1416e80bf03c221cc1d489b7076a19dc550801712c62da43f4411990421d340b6887f066a22040fe839104121604238838d10c215f41f386e103421dd405187cf1826046445786030e060aec2d884a7089e05ac0b98016834305b419a8881072221fc3a6882103fa08241c6886107ce15f42c08471034a196c33088af1192194433f8703161a03cc2f086550d360b5432682df0fd2168c3e781191122109423d82e9016a02fc39d89ed04f60a1c0bc817b0bba158c17a82a900d201ac03381a103ee28a2174c13b0dc20e14063856d0ab602b400b816b1152111a16fc1a5115e1c0c0b6896310fd06961c8816d10fe1d3441081fd013a0f6c2f086fd0e1219c445e82df0fd208a42c58103034a114a16fc16d10fe20840fe874d07b6178438488bd0dfa23241c8813b01be0cd44408209071a21841f3857d0b0211c40da85a30f9e089c45f895d112202640ac89e7032e081c15082a904f60a1c1d285dd00d207dc11142098dea1bac47f820591a60f6c2f041fd800e1f3a0b6c1cb02da2a441c88a9483970d8c45b8029003905b6548839102da22041df838d10c20f9c31081090f9e1f3400381c3836a09da0b6c88110421d340b6838d10c215f41f386210ba609ec3e7849b08d200d42de8575061d05b61dd83ab1541042609f8347001d022e3e68620807f083410481d0800f20843a687950116001c212803f10aa304c3ba81090fd2236c4d58693013a0564238816d10fe15d41e383b301862a820b6c01f044e162c2f7814906ca23ea084c08b007e21546098775000e1e5401d8109066a22040548aad002d042601d8175078e0ecc5418016807f00fc045895c807f070c003c08b0f2a089c410874d10e6001c2c086eb11a61a4c3f4803f10fe1bb411e80351102056413d810910aa05b43ba81a9831a229a0b6c03b04de2ec400b804507860ec455081ab03aa098c06980368213089c11e816502ba18dc586809d0d4d00fe3a68821000e1a4c3f48795021200fc3ba410981161d3441080070d261fa408487950b021bd445e8227182608f401a885502b20a2454a8921040e108c1a041098f2a04243ba8c1310aa15dc40b41098f2a00fe01d83c5003a22040548017076601141e383511541001e1878119000e1fa43a685e510fe21841c7838d065a2152003c11910c20c3c238887301161e5411388210e9a1c2c0848775182622fc11e88550132026c0ac84310a9605b4003801706b6))) (q (q (ReplayFast.packedGroup 6 0x117c2be847503ee0db61a987ae869b04fc00743418b0211c41a084750f5e0d4c3d481f7072212141a2800f0d4204fa1a0c7ab151e1da447e830303ed0b2e2c08471127e24bc3d7845f049a1b841e484ff0dbd0a4e3cf85a90f421c742aa85570ab60a4c28b8341066a1edc1a6836d071a0b2c1c087aa86db083c25c86f50dd61bc445e88d30d32224415082a90caa2c2c586827b050e177417a84ed16750b2e4978a8e85271e7c1db855b0aae15543d982930b020db43d582cb03ee0f9c24285d3070a0424283860a859715e4165436d876e0e343d4836d0d090a4e3d986eb11a60a4c1e7857911621eba1e7c7ab071a1ea2149c79f076e156c2ab8555079e1ebc2bc81f707ce121431085d30a0e0e141498b9c879f1bac46988b0876f0e3c3d583910f5215e43d784bd114a15e41658580872b22441b0c0f309850d361a0839107ce25b21a0c7a9116615e45e442cb8f5e1554238847509fe1cac15382cb0dbd0cf62d787b4865708bc14789988653168c3e685dc860313245e542938aae15542eb82970f9a04fc3184255973e00420f9cbab04ee19ea0d2c12d122505460a885d6820304041c781a483df04a40978214835f07cc3c2417f83de05fa03cc465060601e2050c59104aa0284065418d878a1fda0a6c3c7128e049e2cc883c8247058421e401180221e02045c2c90299021e28b893b025500463be87830e3200443cb808b0f22021c3cc82890b0a048c3bd8227006a08c423a88c91216049c39d89fb06ea1e32093c35708be2812091c0870f32015c3c5408781161e440088797010e1dfc3be87830e32168c18081af071e06343c68287050a048c3ca840d127e12c423c8a9f0dd61bc427688d30d320cf42914123810e1dfc09381af07221e2c3bd838f0f1a0c0406f808b0f221df43c1871905261604332889d0dd2007c0ac815d1192123c30b823302f2065c10c8243103a048a0d7c127035e0ee43c541af8602021c3bf85a301161e440088797071a1e343108485035d0c060088797024e022c3c8827b031a0ee41d683bd0f16188c1c6878d065206be4b88794831b022c3c8877d0f061c641c8838f0f161e343bd803508f20a4c3ca4127831a049c38c877d01161e4400887970f061d643298795035e14ec3cc82930b021bac469816d0ef50a4e2be847108ea0b74153830313621d5c35741af831a049c38c877d01161e4400887970f061d643298795065611d42c086eb11a606bc2858798835f0ca41ed418d824e1c643be808b0f2200443cb87830eb2194c3ca80870efe1e2c1c880570f32052e2d1848507ce06ba093c78d06821e34043877f024e16942d38623071e0ed2093c78d0e321df4045879100221e5c3c187590ca61e54093867d0cfe234c4848581071e11c41a286850752142c2d8882f0f32129c28084850a79049e3ac878d00221e5c38c877d01161e443c18653071e052c15082a300de049c29c81e50ef61bbc39b895d0cd20634451414b8e321df4045879100221e5c3c186530f2a09ec1448799090a0e5c067c18305a1022e180878b071a1e34149814b019e0ef4311808b0652015c3cc4329890a15fa045c14b0526033c1de862300220c043c5838d0f1a1e5419a8799091a022c49783b68117021c3bf80110f2e0c043c5838d0f1a033c60a82930f2a052c1de86230b4a0cd43cc808b091a0bb416686af0dd21bac36188d3069a13fc2d782eb154a11dc2a4899a8117101c1a3808a819f00443cb83010f160e343c6814b0efa1e0c38c875907a219e418d83290f2a17a42c0892f08e2033a194c489074d0c0614983b90eb20b242bc829302960ed431189b902960a4c1da862300221e5c3be87830e32129c26385b10f2a1c242f488ff125e139c61d877a8527052c00883910f1615e41c7878d05920d5c19f8371021a0fc40578471088a0f3a0a5c29307221e2c0a58795071e1e3424483530ccd0a4e0a58795089a021c3bf85a706c6015c1c687990f1a12141f281af8c42054608487cc82970e5418683010022145c274814b02a216044978471049a26543c58335071a1e643c684650cad054600887970efa1e0c38c85e9075a1d620a5c0110f2e1df40a586f50dd622f44698ae11756201c5808b0b1565052e2c0892f072211c412689950f15046624b8ac48023052c1c8877d0296004437a88ff05261dea008c011029604640298799010e1dfc49f892f071a1e443c68575049a05441e483090d8100460a5811900a61e64043877f0b3a06bc21b832911361bac49f892f0f2215d40084329829606bc3bd877d0527304c1df875884ef1b0c464889502fa0a145bf41ed850e09220d7c391029504663ca814b00362a443cc83910231052e3c5814b035e006c3ca41af8f1606bc0a583af078216dc13b41af8f161c643c1877d0f2224fc37a83c5035e1d620a5c577010e1dfc2ce877d0f061c641e28759029607b42de8bef05261e4415ec93f01ce1bd2149c1ed075e0f0413bcb1d0c4507b60a583c50eb21df43c18719075e05443c8893f0dea06be3bd80e791fe22f40598b5d17560a1c073414b8a5e1df40a5879905121e54043877f078a1d642bb859d0f061c642de832d17de0e3c0968a97075e089c3c686090cfa19fc1b0889b12120a4c11e809f013605142f789330cb9052e3ca814b075e0d84043877f0aee16740d7414b8aee) (ReplayFast.packedGroup 6 0x52e1c8875b02961ddc3b0836300ae1de421b875d02a61bd447f822702a21dc423a88eb037215742aa841d070e0bba20ec7630e2a1a4c01a875f04f609c43c442ef843a147a0dcc7610eba054c37a88ff044e05443b888eb08ea052c3bb836300ae1de421b87630e2a06e412a86930ebd06e60a587770882113c1d5872482a31d840a587770eba0d8c02b8779086e054c37a88ff013a257445f80a502a215d40ac88bd03960eac06782d70eea22141c6827b0839054621281530dd223243b187150bde127c0bd875f04fa1cda0a5c14b114a054a0a5c7610e2a052c3af875d066609f4117815308ee06e437a8103041a22f4032414b8ec20e343b6836300ae1de42be839107ce1b8425387630296168c3b88151090a1dd425c84b709561d6c49786f50dd623fc4698b0d05de18f40b88a510eba1b2411381430711052e1b18425096200743ba814b0ef11076310876c858f0b1c3924413891a107452883cb0612286a0a4c149082617ba27cc55d1035043e08783e089e712242bc85f8895f0a1c14282270a7226cc17e41ed8b5e2d4c1c140b7816e07b2207c40f095d0dbe03383eb06990bae08482eb07ce060a0bfc4750b021bd445e8411054207f4456806f164d025e04b817f08b10b5e245851a804f0dbc01382d68683113c18341b5917220da008c3410021053e0da814e842f085c00840a9815200420c8c191002113be3fa801089d318d400844e58d2e0042271c675002107760ee8010836306c400840dd81ba00420e4c1c9002107ae0da81ea806f00dc0084115822a0042197c32f00211126224801089c31c2c00844dd8e46004226dc7430021135e0da88d689a330cc00844cf8d5a0042265c8170021030e0618010898713cc008407180e20042250cb670021127e5c4801086270c4c00844238846004219bc33700210d661ac801089372ab4008417582ea004224cca830021125e4ec8010843f087c008449592ee004201dc03b0021121e5a78010890728fc00844738e360042231c6fb0021118640f8010836706d40d94453926e0042020c0410021013e0da804e835706ac008444f89a20042226c4cf002101160228010834f069c008427584ea0042111c1b5044507660ec801083b7076c008404380860042222c4e300211106272801083af075c00841df83be004221ec4cb002110e626e8010870f136c008435189c20042138c271002105be0b780108437086c008421d843a0042137c26f00210c562ce826485b715e434e41cd8f66001440041a3870e08f2003c0070f6505f60d1801082230444466405588ea160437588d30b6211d42c086eb11a60e440e6863702ca05740ac84410022089c37488c913921bd447f86c3071e12c425d83150c2e124c02a82330d1e020c0be82db0b12193c4f44315855a20840bc893c839b089c23a85810dd223244e481958dd61af437a88ff062902c61c783910f8e1f1439087bd06ae10e40e6833f016226dc2bb87cb0fa20784008819502de1fc43ae41cd88720e443e281cd0879065623a85810dd6234c0f083510c6e2dd42d88b0d02ba05940ca443d86a61f2c23a85810dd6234c3e881e10f7a1c8421e863712c605740b287b9088a1d744538b75161a0652222c3c3076218ca21ec3530f960d443e84353891a0d4a1a8c475086616020e6c43907221f141c78721078a2dcc0e687cb08ea160437a86eb11fe1af418a84750b021ba436184110eba1ef4390815902c205740b28011066e117456b809b06a110e61c887c5071e10843e341d583aa0042210c45f054e0b7422582ff13621f9a156c2ad0562116a1f8c3450912151a086c5790ada0cfc08643df90a20e8e43a83c50ee10a0616e85128417201c14083a3041607421edc3d507f9078e1f383650c41040e117827d0b160c14151806500de0f44129810303c614e21e8c671076f1bf44b141a992661bac35e86f511fe11d40b0831481c303840d4437989ae00421b6c3090ae50d361a2834c8683122c61a433d866611dc2f142cb875a033a15cc0150016004c15a4293897211ca13cc65f135507fe432848310ed07de21082b882e305c400840cf819e0eec0ff40cf95520efc392408b8972149202ec79f03ee0e3c14981b50b52033c3848703117a24241c687a907720ed41d4827914c2017410789cf127e24bc150879d0f5e093413d808b101608e424f405d83ee1e7c067870312120e343d4838f0b0211c41da83a914c206d42d483b904f21c2445e87b3068a01743db84850a0225ec29e820700ca0a843ce827b146901763d981f70f3e033c3818909071a1ea438e838f0dfa242c14983730b0211c416583b50752298424883b90eb61c2445e889111920a242c285c515f6276c1bc805d05a21b540c184f88597129c25e84b90f5e1ecc04582c9068a060c17240cf83ee0e3c1b982930a1616c43db84a7097a12e43d787b3090a033c1ef41f78f3e1eac0fb86f50dd622f446988910b521e8438e850b0b620cf43db84a7097a12e426085830b1215f448f87b3098612141a283e70bae003c3ee854683ef1e7c3d58293059607dc2c08471068211d41b641f78f5207dc1c883e686831e7c14987ab0b020edc1a087b308e20a9c54784ff05a21b7c1c889b10f510d062c08471127e24bc3d7824d079213fc15386de85971eac2c083b705960d043d943b788e2)) (q (ReplayFast.packedGroup 6 0x123c0e2817f0b0211d416e8865071a1a520bfc2270dd21bd446488ff047a22fc4758159013208743a3416781c2003c01cc5170bcd003e0708883001e073401c897110ed00e600788050072093409b8859071a219405dc14b059a1caa01cc1cd0072038444187b70fa6089c4148755125e0d4c23b86e9067a17a442c8ad711921fb400182090132279c24d84530076031c01b80bb0d6104de2bc82c912ce202a01cc42501c2220c06c87d310521d5409d813f000620142f4892f083e061c0ff838d10b20b2420482ec801f03643db80e11106003c09d800301fa21dc09f8137048600e20a9c16b12ad00e624583450d0a147c2a284430402065a007c0d9091e07141a28685001e0c7c1cd897b167e090c1f4811f0306031c01c802682a3234c0d140e181b2054454a81cd01c221dc0a9889b0dd616042388475068a1a140c7831f0d0d054e21780030fa61edc609825082a3038443b80d90fa61edc4148755100a24fc37a80e71299052e22f808c81c303840e6857501b21f4c3db894d065a0eac1dd8859167e028c266841b18262164331889b11ba1bac1c68865091a2cdc1e48447057605ac1b486b1069e02f4497847e81c315d406c801b09a60eac1dd8b3f01b70b5c0c983f081b3036429080e10dea23fc45e80db110615dc3e987b7044e23ac4028291078a06440018271171e1fb2070c581071e11d4210886481b70e4442c880501b61f4c3db80d901fa000c3aa8363015e13bc070847908ea073408187ed09ba17b2070c7d30f6e03f4001822710521d5444e8ad7066605940ae87ed0c2e00ec42140db81b21edc1c7839103c22194210885881b321dc1c8838f10b221941a98420819f0ee400140a7877e000a04bc1990655020e4d588a10862124a00cc9ab0b1616b404181ec802f123c1a44003812e00643b8801700061c540d4875a812f00643b88017082211d43b087630eb6054c37486f50dd61b0c47f88d3019e029c31b80d903da2c345a9864105aa0b8432c86cf0a1623cc2d8823d096205740bf8055012d03660a986eb11a6033c2d880cf00321dc40a986eb11a6129c25887750a161de424282ee819f1d6c3ae8777019e000c3b585770e2a005c00c877108ea1d843b186930ebe0d640a986eb0d7a0dc419f82bb05860ebc4a9872502b20cda067c099014f00643b8801708ea19943ae4049900e0bd2000c1670002029a021c23904ca099c0be80db01b2019c23080370086077a00cc01700060d4c3b5401780061dac3ad8151019e005c0ac816101c1005e3ad814b0092054c37a88ff00061dac3b18715047a0914112822b045a06c43bb83070e9e185c00c8016836310cc0a9414b82a61bac46986f511fe000c3b585770af21ddc2138770819f1d6c0a986eb11a61bd447f80030ed6033c0a585770371052e3ad81530dea23fc06789ab0ebe000c3b581cb0eee052c12084c5060e06c424e41cb8eb6054c37a88ff019e073c37541b988521dda067c0030ed6056406780e189ce1dc2067c0e10ef2072c10b81530dd6234c23c8775019e16c43bb40cf8b2e033a070c1cb042e1d843ad81530dd6234c001876b0ec61c54070875f13421ddc0dc814b0ee211e43ba421788e20564001876b094e10c416d87708397000c3b582170aee072a10bc21703971ddc0e5875c842f1d743ad876100061d8c38a86930ebe085c120829109890906001834104a9085e38a87630d261d7c2d480030ed606c455341cb8eb61d840a986f511fe22fc0ac86eb11a61ba446487630e2a072c01a8771050a05740f686410a96060411941cb82a2054c37588d300061dac2bc824d083e0cbc18980c311f2125c25387770e4a005c51c85ad11421de42c1875f08ca0db20dcc0030ed613a40d8830682a31d843ad81530dea23fc001876b0ec61c540a8877503721d7c4d5815909ce1dc423c86930eb906e6270875b02a61bd447f80030ed61d742e1895d0ee2056427341518eba0f343bc841902a61ba448580030ed6012437686b30eae1ddc3b684ed06ae1b343a9875e829716a426e8aa681cb0d5c23f400380061d6a046c44b05fe0a9c3f3400380061ddc072876302a61bd447f809d0e2a1bac4698b0d16022c2c0e9808d0c76187437488c904121d74113895d071205141c6864a81cb000c3bb814b06c61d8c38a877508321d843ad815300ae0e4437582090ef21214469821d01ca138c1818545094e0d2c45087cd0ebd03962428303072e1cfc2ec85a10e4a0fac21c8343042d000e001875c8093119422f87790d661db2001c1530de21a6437a88ff117a000c0a583630ec61c543b0875b044e01243b885750626015c11e809d054a1de40ac815b08ca14542fa85f1094e2a7426f84cd110a083c3928bab050e0aa40e881ef167601a41f284ed065101263b080030eb6054c37a88ff02960d8c21285c3003a1de423281b1071a01243b640cf80360e1c072404988960b744f58a250e49000e3ad80490296000c3b881c30625000e3af822902961d8c38a800280931d7c0a587630e2a01242ba875b0ee208a4001c76102a61ba437a88c9117a23fc12089ab013a057400186430eba09f412384f5030101263b0836300ae1de40a8814b03960d8c02b877908ca16a45bc80490ba611a4163404982960d8c02b877908ca0e6c1e580cf07ce0fac39f82cf00920a6a0a8c391086d) (ReplayFast.packedGroup 6 0x11dc12681cf109a0e3c300415390ae15d40c787a902a600f40e684770a2a05645bd87c482a71ea442b80cd0fbe16742df880d0e720a4412a85bd04e6000c09689210cfa1a041c7889b0d6e0ff43e2815307b20a242a6895d00fe027c05c815b134d063e42b85bf031e093c428825d0522215c2ba80cd0fbe16742de8273040a259212ec4a709a607341eb852a849f109400e418f90ae03343ef859d007a07343d485810dea1bac37888ff0d7a1a642958529094e13b4278824f10a20e7c0c78600849f215c2ba851502b222743e2418f83560b7a085c37510990336127818d0b7e215c1488857003a093c0c686a3050603343898711117a2424150820f125e0c4a066c01d049e063401e86a3050616445408a7f150a0c4c107818f054208bc33d88c90ce2265c08583750199096e242800e84b315e41d482c9068a12245f489bb076a0ae2128c58b04522a22118c58511ea08c2120c3e7001d089601b84a0843f10fc2de4217872200f2102c12d00050806054800283ff031440441d5887e2d4443f41cf88be0a020e5c0a316e907161d685fc83630ecc001402d805a000a0d6c3b10005066e23c8bfe82ef105c5ee41538f5222fc3e240db868a151201ec3ab01b600f400781770c01036e01e800f08a2054c2ba84d301b618020c9c51f0432090c1f4834c82a700f40078517065a054c0c984c908a20bba0c9c345007a003c228808909b2123c37b41538326003c0c8801d02a61e7a0c9c01d0fed064600e87fc82ef11440bb403d877600f2089c0150016004c15a82d0807b044c19683ab073200540058013071a00f42be86dc82370eac1dd8a5e8227165c228811b0a0213242ec85eb0ba61584252825b0abe044c1bd418d80ee1fda08dc4c90a0211441f583ff0235049e1d583bb14a90306242834502fe1514175850706dd022e44d8204808f1fe41c687f6807b0adc15a838d00b21b72002c2370472001401e83b90df2011c00780570dc5011e11b8005047200f41dc86f9056a0e3436e83e7165500f611c8237000a0acc2b8855d07221be45e18370800b00140c6402d81be0b2a003c79f16fa200a002c03d032200b4056856b0aca001c1dc804703720eb41de800b000a0074007819b0816175c2ee848509da0302002c007075a0ef40058191008e06e42ae8571007a00b4056856b0aca089406f8127001e066c20585d70bba12142768005125e083c23b86e90dea1bc44b288c9117a1a6455b8885011614a408387d103e62eb2093c1ad02e60b5a060c30f000a16044fa858c808f0efc003c047078a011c1d98273078e002c003800f003a0a440934007805a011c1d980ad04e60f1c005803d032215ac2b2819b0362102c2ee85df09da001c10784770b021bc434c8529041e0fec4b24047807a064401680ad0ad615942ae856f0372064c023800f0336175c2ee840d0a6614d41c881cb059a0bb2023c3c9003900f62ae8571067e064401e81b9015a00b40238239038a03040e5c22510ae1efc42840c187220f9c1f580c1018d011e01e818d032206e405685710aba003c0d68193003a05cc02382d70736002a0d6c005067e083c19a818f14d2215a01ec18d0ad615742b7827307660f1c005803d09920f142de85df001e00742458a02807b063413981cd007a003c029800f077e0f1424e814d829a007201ec0ad005a0ecc13983c7001615ac2b7819b036217340d6803d01fe16dc13084a4807b00b401e81cb00cd06b613980ad005a066c1d983c7001606c42e6856b0ade06b42db84a4839702b408f80c6831b1e7c0c688030ae2157419f8b7c831b06341df41b18ad6157451a85bc83371f3412c825d160906461378045015a00b407f8261179e04ee01b816f03a900b640e81b1005a207409d85710aba07140cd81cd0322073c1c881ca839f06e40b081cf0be61f420e7c1e10371064623e81908337071401681b903361eec40187fd02c20a4a0cdc02d037207140928225041e0ce40b0819b10e9072e19f8850838b15742b783c8808f011c169418d87220632016c02d177106e63cd805d0f6906462b2856f030e1064200402d903a15bc0c8802d0aca061c236846e8333083c1878964805b20740d681390332003c3e6802c836309bc02281a382de13420ccc81d035a15ac2b78191094a0c3409d8193033229f400e8bf8833306645fc8335003a215c42a84a308990666266844f099200743fe879f170220020c9c5710aba0cfa0c8c81d035a080c016418f8f761f1402987ce805b03e4016417f868a0d6a0a9c161084a003c1b1801d1002054c0518391071a0d143fc87bb091e059c11382ed08ea104415d894e82a7003c0a9829d0005059e247865d08be0b7412f814a82a710941b1801d027a200a08ec5850c1e1eea07ec13b00050386518826b04c6047456a40af815e000a06cc67f0e0600e65d58b0b0bb60a1c2da400f801e038401c80fd10ee1edc070888301b21f4c11388290eaa0734245817f10b20e340b3886500061a1409d82c5059a063c06380bf017a090c3588153075a050c0b58067167e065c10f849113ce19a444d88d3054a03cc0de418f8f6e038444180d9039a1f4c0bf88590d0a0aec04c89c282ff03640e680fd09e621da0b3c0d9039a038444187b70fa6028c609860305761a1207ec0d90fa61edc070888301fa000c09d8167039a)))) (q (q (ReplayFast.packedGroup 6 0x5cc0b5895d06721be4457820d0dc219fc1f683ef152e0bf442b81d50bbe12042754009819a003c2be8003004a04b43e28059005604c40cb817903f2182413d808f0a0e140404681890e2e0024288804f03fd023e5c181350e2d02362be85070a02019c38b80bf0a2101d62be85a30432090c110829907de045c29b85d6809700943e2805900221bd439c880d0f52000c096858108e224bc0e68709005605c41bc821d08a604c4528817903f218240eb81d904e2012c42b806900ea0bf406182a880231ce44068059004a1f143d48003005622f447f8921152e2b8445f895d040e0a1404d809f02b202340088477039a14e41bc84c300d20c8c22981f903b1023655d803e80231f1401285810dd21b0c3d4800311fe25740ac88bf013e026c45e8a9704f6248439c880d00b2033400785a3005610942f7841702f61164276801110ae0d44138841280231bcc35b86eb11a609ec012812d0f8a00ac066800f101a1ce42f482fd0b62073403984a707fa004438640258f8a023442b87a9004a016401580cd001e203439c808f02e2024c0e68477125e17a401a800304f609bc01d8bb10df201140ee81c4812712141bc82ee811f023442b80cd001e00942d180590056128c0e6848b011d01e600f815b050a01e2047c48505a20d1406081e3030502363d480cd001e009402c802b101a1ce421b803d093e07343e281eb08ee07cc3328965113a007c0ad84c500f3026c362407784de000a012c059019a003c3ef818d090a10dc0e6802510ad016602c8003012a00ac047857510ae033400787390f8a17943ef803b0152126c37c40598056023c2ba88570e7201641fc87de80b3023403c81cd0056107c04a808f0f5215d442b855b0aba01dc12680cd001e203439c850909c2016409f87c5044e0364085866b018e279c05a8a3108a61cec13d81c880b3119416e8058811b00ac066800f08ca0e3c426872b059a023203cc02b083e025403b80cd001e145c1bc89cd012601e204ac02b019a003c23280950e560a9c17f8672812b00ac04787a90aea033400787c5044e107c126850910ae01dc232880d0e722134322813f012a07340f581470e9613b40a680b7029e22bc45f895d013205640ad80c7032e02d4111873b13da01a414284030301053e25c867f0db603641548891175a149a0a6c4b90cda232433586990cf603642938885055222440f441478972089c0c2810b13ce228c334410b81322f0c45f8003115e0362061c2270cf619f4464889b0bfe279a04ac48505d20d1430a826881270e3c242408f829a023c0a38716811f00ac20f808f02e2030a047c02b019a003c049884d011e042c0a7408f805609341e4841f019a003c23284690eae1be43e2850901261ce442b86450bca04fc3ef823902aa025404780c6829b00ac20f857b058a0c741764147819a003c232802b049a0f2403b814706120e742b94147831a1f7c049884d019a003c39c87c50bca215c085c38f086d024e015841f00ee0934066800f08ca0b74354850d07920bfc37c82e70ae608e4049818d0b9a1c7a03bc02b019a003c2ab80290b3e168c2d0818d0e2e172c03b840d07a6051c26a869d0e6a0c640c5854080ef033400785a3031a00ac01488570b3e168438b87df0aae12142bd84a7088a22840f5843b0e1100ae428802b0e7201dc0d487a880ef1ea43e2802b00ee214442b84bd021607340b0842d0576059c322868480ef042c0e680cd001e0c0c2cb85df082a01dc31687cd0486005a085c85100561ea4082c47905f61602021c245180a08f2015c851101a1ce408284750822010c08581cd043a1f142c086eb0d7a1ea434987df029a00ec13786f9178605bc02284a115f200aa0a6c80d0e721a4c3ef85810dd6234c066800f000605b442b8035113a00f42ef838709ca09c413d81590aaa077c51d83270795045e2be806707de0ca2085c851020a1f14021841108ea203439c893f0dea1bac35e87a90d26039c3ef800304de00ec37c8bc302de01145e7802b15f20892021c475008607343e2810b0f51010e23a87c50f52010c0ac889c80870334007880d0e72160434986eb0fbe234c2d180a9000605b442b8035070e09c413d8042820b0414428410b927e1bd4066800f101a1ce434980e704021f7a082c7c50f5204140e6893f0dea11e4066800f101a1ce434980e70fbe000c2708bc3015209bc37c804502de068c5e7837f103a04ec07f80d708e50416066800f043a05fc0b3864482030eb400140cd8f52033440687390f8a01fe2c2864700df0a2445e88ff0cde271c15188bf12ba1cec39b806f00fe007c08281e5028a10aa066c80d0e72215c0a98101007a073406681eb0f5200743e282890d7200d44e3817908e2147423b867b049a232448583dd0e76042c2e440cd822e03343ef885704e20404127885102e2063c300821b099e0c8c0ee411790ae0efc080c0cd0fbe040442b82730b7e0a440a641018006007408089210cf6242c09681530f5225941c783f7109a1f1414486b9022e17220a9c153003a04061038857019a1f7c2ce85bf0aea063c0f5803d09a6122c00d835d0a8e14fc18d83cb061a0e840e7816b02e606cc184826d05c6059c08041cf8aea1674566827f0ade1e4c171826c831f16fc24f817108460a443004153803a063c23888570b7e054c26984cd039a) (q (ReplayFast.packedGroup 6 0x38e14587ea819308e411b86de8143053c0c5409782fa099202ec87500ba218c042838d10ad017605d887480b7156c1af83c9056d00ee4858671051e0322018c01d00761d4441288750f6a061423a8479039a059c431838f00620732026c57703e900ee00e832d003a013401d805d17ee00742bb809706ae0cfc08f85b90152117c18481f700b5025e00e805d0f360a240e2812d08ea07f202ec1c5025a017404b87bd0e42028204bc2890a9a025c0fe40a1838a04b402e80b1051200d42a6809788ea02d4072405d838a0e3c2bb873d10221f1c1448035152e11e433e81cd1136170c272403b97e61ebc00e836307be017409688190e8a1f2c14480350c122a5c22a817b0cf619f4464890b113622fc2e4809b013e04444d3803a809b00742bb8363009a1d1440c87af0fca08a41418591071e0f7c42e812d152e0d5c53989350cf622f404c809f0ce2242c1b881a104a603245ea82bb01c606740dd83f7062e0282026c04d00390226058879a809b30241e083af038a022409682a303fa19ec23a84790ce210840e6838f009a1f8404b87c683eb0f0412a83af089e02220f7ca97054200f410781cc80bb199c08f4031865a0ed41d48aa90f6a07bc238847508ce017410e803083df20943a881858fa20a2401a40b9804e02e412d8345007a0e344318241069a054c2a181f5030902e61b18425007a07ba02ec03d084a017405c81ef029d02e601e805d084a02e40f7c01d100502e6013825b03b1017601e83b507522aa4233805d04b604d4090405d807a200c01e83b507522aa423384190fa20a240188207054219f444d85c30f6900c6013853f080e1502013c013007a00540fc84870a2e02e443a8803091e0d141768027007a1ed43e882890b86196c45788c90cfe2b6c5f182a28027004c0678015094e16142d587031212160437e890b03f20c9412c803108ea1ff427b82590e8a0d8c168818306e60e4c3e5869107c62bea018c259094e16142d586fd119207bc52f87fd087a1eec018805c83df096401e8113087a07bc0dc82bb005e03c4100c81903ff01fc3e54013802a129c2c285ab0e0624242c081f9064a02541c68471068a004c00e819114be1fe423a865c8027131c00941f98752005401e8057000d005612d801502a607e41cd834c83f30054298852d068a096c4bd4015891e0d1412d8545068a096c0e7817f06ca0612009ca7d0572005400982b305c907ce1208131031d048620c8147031e062c1ff81210c1904de09b8135174507be1a2841905d907ae0a38567026e04d415c836a83d315642b3856f0469047e072811f0b7107962bb83c1075e2a6c18085bc83c710641a441d988321a920d3c077034e030406b826a833327bc3fc411f823e0662038c0d500e1075e122823d014a08ac2d941d584820e020e7c243162d070e0a9818a8283054c03340838dea1bac47f88d30105037e06f81c281ff037c0a0400381fe000a0e4c2750005071e1de8002826704cc00140418082000a07bc0f7000503e607c8002808b011400140ad815a000a09cc139000507161e28002836f0f0c00140d781ae000a077c0ef0005034e069800281ab035400141b38b7e12720d1c5bf07e906662df83f2801f1774007418f8ba6003a0c6c5d7001d062e2ea800e830b1764007417f87d6003a0bac469001d05ce14b800e82df0a64007416d87da003a0b5c46b001d05562e7800e82a7141c00741518a02003a0a7c303001d05362e8800e8293177c007414788ca003a09bc5a1001d04d62cf800e826315f400741178b46003a08ac51703310436113838882170ac40a440dd8b0a1712066c5770995005e1108016818308dc06e40b9884a0752054c45f054d0136264804c80af015c0024095800a1fda049c2bb0d0a2002047c803007a0732042c10d026d01d6113815b110a19ec33e88c91136022c1248bc7117d00ae1db858b04fa089c464867100560924042899080d72574457867f17561c0c3308651044e083c44281c706720a1c035840f074900ae01589cf0b81007e0518c13115e180c15580d8800308a445e88ff041608fc11e86190c76007c000405987ca003a027c3b507522aa2025c437001d012604f809b0b6500c60b0892512b900be017803113da1c8201dc38f01722b6a015c27d048d00961c880048023272412381e503dd001639c880d00b21f1400287df031a08bc13e87a90d2611dc0e6801b10ae040c004867b0cfa19c444d81508013162c13e822f07a201944b182530e1206dc46140058f8a016401587a9001200440e68477125e1bd445e80250aea00ec13983c7110a227413d8159000a281c38b841b099a277a01dc03b02ea0ecc1e384990df100963e2802500b224bc37588d30dea22f423b86e904ee203439c885716162c045868ae100910046004802b019a003c008804b06f2087401d826f022a128437c404b80561ea4004804b00221f1442b802500b20334007880d0e721914046804f0056122c098404f80ea122c2d187c5009e07e40cb404f8916239c027408d8cd22324469867b161a0e52027c57d0e6e27b413d80b5011e14443964011804a0044322404b8aea0d72008c009005630540b98c3c80131f143d48227019a003c2d1802500b200ac212880d0e72000c09680110dea1c244978581071e0734238884d0afa012c03a800902b2) (ReplayFast.packedGroup 6 0x31410c87c30709017e3e587af00f622fc02f895c80f7002400b87fd10ea007c439838f10ba04c400086250fca045c3a28819004a198c45786b70cfe1c0c54b892105fa09ec034812f1206003c05f814080bf1ebc000809f013602643fe8009004a1d1440c801710ea1f2c00f8873071e21742108131043a123c31287e5022e17bc03d814300be018c0b9815301fe003c063837d017a26c4363407b82b217bc0cb81430311019608b81730385007e00480250002005c43a88190e8a17a40d08bf28013000c3e587fd0f5e089c00b8875000220643a280091572096c06c801f0bd224bc457866b10a216040a388bf12ba01940c280990136027c3f285ef022e05141258737016a09ec0638405027e05ac0074009802e21d4004885100f601941688685058604dc05681830026064a056c14f024101963d7801710ea089c00088190e8a21cc50880d900ca22bc335885d117e257405b809b013e056c2f885b10e1222f45ae8bab042901ee00b887500f601fe00982ee80f71ebc00b8875044e000440c874510e603642f4892f115e19ac2c08147117e25740c280990136027c3f285ef022e05141258737016a09ec063818b02d604fa004c7af002e21d40008745003e0e34307887310ba160c12081f302a60d32002c17f0699000600080038f961ebc00b887510321d1403f87fc80031ebc3e5801710ea000440c8745000602bc3fe8005071e21740328873091e01e406280010ffa206400b88750e8a0e3c42e806510e61ebc057848f00f204cc09c806702a6090c092835702620e1448783d502da01ec0aa80f901de00242538541067605a41fe84f90d6a234c26b40098f5e005c43a8001036e03e407785b105721c2445e800916ca1f9203dc243091e14fc0e784a7067616c448883fc80f3023411389e7018e02d405f873b04860a140cb815912ba22bc33f8703161a0d82032c01710ea128c2104005819e000e3e587af10a22fd407e8003013202b445f889b0dd616041c6885d0482052c187825b06f5000e3fe88510f5e1f2c113801710ea000440c874501fa0824045838d0b0219f4334885d08e200244f3813104821f940638117016a1cec13d818d157224bc06b856d07b900063d787fd002e21d440c874503fe01ec03c87e50ffa001401283630f5e005c43a87450f9609f4182806500020a8c384800280f7005c43a80790fca055c3fe407980ee01ec09c813300ce05cc03c407b80ee1ff40028025022e069c0d681b7174606ac069821d00f610f40b78173023e076a069c7fd000a009408b81a7035a01dc05781b7174606ac069807b974606ac03b846100f5034e3e581170f5e20643a2827b006a0c3c21080e1018d01e60be80ef04c5001606787fd032201e40028077022e120c03b8101038e2e8c23081ab00f71b1c131804501a604ea03cc079000b1f943e580050f5e005c43a88190e8a006c0ab4079832203f40b781730057019c020821b068e01ea00dc279005602943024017802e006c08a8872802f1f2c2d487fd006222ec03c8025022a04ac06a801701be07d2095c577075e087a00bc7fd022a21cc03c80250b5200c43d781c5025a0e3c42e813106ae123c095827b02de05cc2a68067016a005c0a68384825716a43fe80310262045443988bb031606340a8816d074e2e8a08ac7fd00f200941b185a907be03543fe8079004a04b408a81e880f31f2c05387fd01aa00f4439820f0f5e20643a2807908ee04aa061c14702ea0b3c0c5840104f605cc442813f018504ae3fe85a90062012c45d832d03f200140ba81d480f3259401a866500f2227206ac7fd0376035400d8873025608143f2412b8f961ff40dd802501aa006c43982010ffa06ec01287af03ea0f04096889d12ca056410383af08462e8a06ac7fd037600942d4803101aa21cc52683af07822e8c0a8821d0255035606a87e50ffa06ec102c7cb0f5e009440c87450d26080623b81e988422fca06ac7fd037600942bb85a9006203520ddc1bb007a21cc2d487fd0062012c0fa88bb0f5e028c0f487e5146611dc1c6814710ba07cc0a582dd02ea1c9c4f5800a83d309c43e581f50f5e028c01e88730b521ff4018804b11761994609847108ee196c1c68147119221740f9809105ba27ac0f440d5917609c412a8b7901a907e61d583bb174507d62d487fd014e0e8c01241a7846e069a06ac44f01a907560f98a2083770cb44284091848202420d0c92f0841067613d818c830b162c0818305007211dc2a9870882af1f2c3a2810281af0644002892f07220e3406b885c8253045c0b78184812f045c0b9809681af0b740ea40d5875e2e8a001cb0d025a04a410388190e8a16bc2d885830b16161c0ab87e50722214405780030982158a001c873094e04b4092881900ee06741798483062203540018267008a08e436340d580ee035c06a8ba30d8e06ac02281da833b04b4092850b02de05cc03380411011061603b80d304cd04be039812f07b5047e02080668107061408f81850ffa197404187f910060e3c01e4185830a1ff4233858108e219743fc838f007a06744014185806216040c285a908ce06840d180b1044e0a3421e84da834311c4233819d868a1a1415d80f1087a08742a0418580621d14100411f8dda00c2041c6eb11a61bd447f8083084e13743ea411182fe308a072c2410319))) (q (q (ReplayFast.packedGroup 6 0x20943a88051057a1ed2028c47906c620943a880af0f6a2274332869302b205940ae87eb0c2e000c03e86e7008a2f92020c009004a0062008c019001200040508025008211d423881cd043a0144008879b025a07340a7821d0e3a01cc25384ad0976150419d838f00aa01b43848707117a181c35b8a9715c2017c154406d871e2c3447982d505c218a4355806d0d762bc41f0810f15c20a1c48b406d961a189409688bd0c0e2a5c57082a905fa01b407680e901020342039c1a50b621c2438388bd0c0e1adc54b8ae100bf09ec0f38539025a051c039806d15e203b41ea8099001e2b4c0f540118162073423a814f08e2089c02f84a7095a12ec218854112ba0cec32d8663115e232435b867f0e060e3c0178ae1161a004202fc6250716045c0e6814f028e06942d8838f0dfa1c243838055119222f435b802f152e09ec257800f00e6017a028c475039a014438e879b02061e740db81ad09ba2982028c47508e2024c21880b1043a053c04984a70a820cec25d84ad044e01444ae8b0d0cb6198c45788c90d6e19fc0178ae1071e004602a82e106621aac0088704812702c410e85b100a30d8c37e8709119223fc01788bf12ba0e3c0ac816502ba014430b805588422042028c8e70465010601281cd114e12ec256804100a21e6c09684fd117a0aa454b81e70c0e16043128ae10dd61bcc46986b7161a03ac039806d07fa03b4074838f0102034452d83e080a304b427e88bd05522a5c0f385810dd6234c58680550f7a0b54009865900a2084a02ac4fd11fe160437588d311e608f40ac86e90d8619bc0e6821d1392004c2478197071e05e440882ad02cd010645384a70126160437588d30dea23fc10e896311e608f40ac80550f7201dc05681df0472010202ac8a7094e024c2c086f511fe1bac46988f3047a05644b186e9119202bc1b1821d00aa1f5c313848f03be065c07b89e680ab160437588d311e61ba446489c90dea23fc11e815d02ca2dd40f68617006a1904119828500aa0602049c21d06661e7408b8077036e06b45308151035602a2020c041012502b6001807703be01143724011853e0042050c9710001017e1ea8af0803300040048391012a200c3cf80a1039a00643f78729002611c423a814f00be2ff200cc0a1039a1e7c1c88095015a00642c0838f08ea02ce0b387f8815b24ec0e6811700ee06dc0d68a5f08c610f40a880a983b61294020856f0125006637588d30dea23fc37488030fde1ca400c87d4814325c4401409f8aee16f41d7898e812f053c04680fb031d02360a380a080ff04b44b2407b839216f40d8851880c70e3c0cc405f85ba1aa405489b103ed007e0468000802f04c4072401587161e72006c147026a05d40c5400980120cb4000800d0f3600543e88105039a096c0b0863900f50056006805f0fa100360048001001a06e408281cd04b6005400b8062802b204c000400d803e000402f8751104a1ed400682bd039a096c00a405f8002017c03f8000801b033c004c009007a073400f8001012a012c45d800d026209040c6827b014e025c49f804b048222ec0f98131031a080c27683730dd21b0c084806702220b644f48a8e812f11e405185810cca1bd439087bd016500360008095001200f40e6896d08f20e342c086f511fe1f1c60980a68013002404a8001001a02e401681cc801b000400681b9020a07840b381cc8123096c03d400d800200b40e6825b0019018e1a28062805b04140dc400d868a001416881cf0306053a004c001003e00241208131012a02443a888250fa200b412d81cd127e1bd404b87d1127e1bc434c86f511fe22f423c88250ea21ed404e895d006a2eac2a5827b050e038c0e881170422003c15484ed175a0032016c02d002a0732016c7d1104a1d44120813108f224fc37a802d012f039c3da402d904a1d443da802d006a04d40ce409180fe017e12d805e80ff25c403f81cc80130254004825b039a02444c54009812a00244c54015843a005428f400992e2073404b84750011025e4b881cd043a229c253851e812701dc094809700cd0246048896c805701dc07e8129012e00aa048c4b108f224fc37586bd15ee234c37a88ff0dd22324017809d160e066c585854b0705017e4b881cc803f000400f87bb0f3e089c475889b0dd6017c12d8581011b11e40e6405f8002017c23c8475039a01ee1a2814f00c700140e7405f80021e7c00f805f0f76089c47586611182018c03cc32d1005018e25e89710126048a02fc7bb012a007c000804f100600f40e684b508f2029c3cf81611556018432d8661071a112c46488c10ff229dc048404f827a1e7a00fc01f10060cb404a87bb003e200c025879f014e000401e81cd08f222ec1c687f9026209040f9818d09da080c08d817508220424033811105b2115c5388c12803f000439487ef0f3e007c4b888011276004c12d847108ea053c06d401f819e007a024c14f09b5007e2d480068027160400986eb0866234c0ae8165161a18dc2d98049045a2b5a00bc03d02a2013a009c4bb114d00260a7801303b1001603180048007045c0d3400180061ebc3fe8009004a1d1440c801710ea00043e5801f10e6123c02f838f011a21740988357015a22bc45f895d0132026c04f807b00f102b633f870312422a5c10682fc80f7089c0ac815b0be2186c3258179032e) (ReplayFast.packedGroup 6 0x112c010811700a200ac04881cd0012013c04a80470dfe083c25c8147071a1cf4408806b0116057c33e86d900ea2244154827b050e2eb41d2852700d213b402a402b800600ac2ae823900621f9a000c1470042090416e80010701018e027809500a225b2030c04f00ae0144023405f8722017a011c14702d6008a02fc04f00a2191202ec6930fd5008e0c3802280b709443eb405580ce05fc007400180b60002028c0bb00010026004805c8037002400d404f810a0002026c171000101261898000808711240004041893e0002014c029000100fe00485ee80770774000403187920002016c0090219008e3a5800080430934000401f86aa000200ec49500010066004847a802b106c00040138aea0002008c48d00010026212800180121fbc00040098012022400e4009801200c4008853b0039000600f801d00021e7c39487bb071e1fe40098803002a1f540108475084100562bb801d002a006400440138ff21ca4008800112e2004c400847502cd008600485810dea23fc3748227002a00b44d5401989ca06cc0264011803a00240008019055e0ac43f780310f4200441184019804202540e2803b0002008c01d801d004202540208019007e007400489a10dfa1c24464802f00de02c2020c03b00120064249803b000212c40e684a7086200ec004801d0346005426d84ed071e02cc02081670f8d0106144895d138a037200cc01d004202541c78018807700240188802803f007c00e402187220076010801d012900de02286de803b002401b8021003a013a01bc0090042007401b80a7100500de0048021003a000404a879f023a023c23c85810dea23fc05188bf0012008400e87ba80430084004800108f2208c004803100f100b601d8ad68043073400a80090002087424782d10d0a0b6415d82c3006e008404183a9057100860e68685002a0874247800100420b4416c82bb005a00dc161879b0e3a040c3ce84dd0752298201bc41108ea25142c081590dd22b9c0cb402d8d0a0b0c004879f005a020c1d48a5e805b0004011c4750926002200fc3910129006621087aa802b002400c80150a2e007c00084b51471006600480310f3e00040828015803200543d9803d0371005600a80190046073400480010642020c4b4870911fe2aac04a83b50752044a011c01900430024018808e803300640208023003300840048031000205844008729006e000423a8018802b005401680418b5206e2016c01500470024018879e802b0054000800902c225a438488ff12ba1c8400084bd02c200244b487030d7e223c38488ff01e20914011836700850086004800112d2058438488ff12ba02c200cc0090062006200ac1cd001200c440182170081004611380b0801300840088009000200540168391012a00fe2108bfc805b2e043cf4015839a0084008800900021e7c00a802d100500560e680091176052400a814702ce025a00ac0210f760004004801100421e7c00a81cd029222ec0b0822711d60e441c78661012a1fe44608577013e04c41ab895b01be0cfc15d88c500c6309c055830a806f16041c88194804300540088009000200dc0e68021009100de23c820f00fd00860e68149117600240128001002a004401b81e501be00840a3814f011a01940b7824303c6019a010c79b0e3a0734004802506c6000400a8011025a104423a893303fa259437486eb091e0a141438207041a1b0c35e803f052a1a2436b802102b2058c0df8197086a05e415f845905e213ea010c9330dea181c09688ef128a12fc0e082bf004203b201bc0b102c2052445d895d113a22bc23a867f011a09ec0f7401580a200040048011002a073401b8049804a0d8c0dc80490ea206a40b382c08093204c05840378012200c0008011002a07343cf802d8f7612f40308019871e02ca00ac011005a0002008c0090002004400c8037039a0e1c0a4804900aa009449980cd0dea005445e8b8f011101560e68149117601ec2bb8024806f00240448019001200440008055025a00dc138801504fa11e40fe40378032002402a8011000216a401b893f0dea22f45c7802507821e7402f857711760c3422781ab018216f41c787ab02620d5c19f80c906160c540aa86e080bf0ebc5304037927e1bd445e8b8f025a07ec37488c9044e00bc5ae8ae1057a085417b82f90b2a2a2201ac23900e10066008800900322a340e68387072202544628151010d0066004838f00aa00443cf8035012a15dc00084790fde1ca43fc87bb02620d5c113893f0dd21bd437586710d8623fc35e805f08222254588817b006e1f544d5866502ca026404d83710a96231415d8649092210d40cf84b30952032c00c4037800224fc37488c9006a02541ab80110aee0cfc45d827107821e7c1138357026200dc5fd80c10906309c0b6827b036900de13883570aee0dc41d788c5057603044a286e302b21c0401b842280bf10843fc40558022014601a8041838a025201ac391001100662c982568023006400480010022010402887d1039a087402f80550f6a24cc37486c3119211d420881cd104a1d44113889d0cca00d40ac816502ba026c14285f50bee1b4430f848f032e05e44f6864b08b611641bb811909f5017e10e8363104a1d443da8055126611d4374889d0cca23240ac816502ba185c4b7823280ab108416040518fa2)) (q (ReplayFast.packedGroup 5 0x41c0008009005a28cc11f854f004200cc07a40018002001c01280050032012c0148003041e002c2c086f5117a0a8413d8017003500360038025014e0002001c001000e0094002801900960eec00585810dd61a7c37a88ff014e01041d580030012008c519823f02b21e8c2a8801f0576004a001c007000200941dd83ab14c20054008801c8003001c002800b0b021bd447f88bd0dd21b0c3758019001a000c107888512ca041c0008009006200b45ae8a33047e1d4407a854f006500060068007000a002c2c086f5117a000c442820f12ca1bc434c86e9004a009c083827b041e232400c802f005612e443187d101c609040988001022e003c5d68a2a8007001400585810dea23fc00686eb000600c401687d08007009c0014031839600c2012c04f0049000613b8000806706bc000402d982600c2015c7d90001008e53d8030804300cc000401980a600c2009c3690061002e23b80008013028c0184003800200c400284770b021bd447f800d013a1bac46986e9119200bc00187c710c62044113889d0cca2c2c5868b0103a6029430e85f5028a192a001c031009e001c012804d000a014c12081310dc2002400181c70202004c03b80450076002a004c001001a001c00284770b021ba4464802f0012209402e87d08013013c0008031001a001c00284770b021bd447f845d047e029450680530262009412086e9119200bc04e86eb11a61b0c02d8b0b161a2c0401f810b03a600240a2861d05b2192c1c08ae30c25004e01582b507010036027800100621ed438e8007000a11dc2c086eb11a61bd445e8053004a06e43cd8013009a0cf43ce80770006008401d8035006d001e00c8007014e0004018879f0146001423b800c800b001401181cc804f0e340184023842e00c2002c04f000e00940278057039a096c0028243004e147a003c04f000d00661c8803080271e8438e87b500721e6a006c6650f7500260008b0d03a6190431d809d03ae05dc0de802d014a27540f8400180be0024030804b0776051c014801300460004006829b02fe063c0ba80188003013c04a80010dfe0004027809500360e34024804b089600f40e680290ff2030c093401b809e0f3a00cc3ab0475003602581470052004c0c6800d00b208ea000c2ff00010026031801b0012006402787c5071a01443e340198062304c0218c13115e1c0c05186650c061954586858f01e60064155869b03a5010e45787030146180c2d882bb094e010a018c04f012900ae2b4835f034e0ada010c101038e298200dc05f00c2018c010805101220734004804f012a1bfc027809512aa0e3439e881100361f82010c0630046) (ReplayFast.packedGroup 0 0x1400580070032160437486f50d8622f447f8003041e00345ae82a112ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479496 : (runProg 6 (evenMask 217) (s2479496,get4 s2479496 0) p2479496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h44 h58 h59 h60 h64 h76 h84 h92 h100 h110
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u84 (R u76 Z1428 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1437 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479496 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4075 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1174 71),(R u110 Z2464 110),Z3331⟩,⟨⟨(R u1 Z392 1),Z4164,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1556,(R u84 Z2677 84),Z3618⟩,⟨Z705,(R u101 Z1891 101),Z2834,Z3875⟩,⟨(R Z940 u20 20),(R Z2217 u108 108),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),(R Z4002 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4095,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1227 84),(R u121 Z2529 121),Z3428⟩,⟨Z458,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u101 Z2738 101),Z3710⟩,⟨(R u71 Z751 71),(R u101 Z1937 101),Z2872,(R Z3905 u91 91)⟩,⟨(R Z1049 u5 5),(R u110 (R u101 Z2311 101) 110),(R u121 Z3143 121),(R Z4020 u90 90)⟩⟩,⟨⟨⟨Z287,Z4124,Z287,Z287⟩,(R (R Z1312 u28 28) u58 58),Z2584,Z3501⟩,⟨(R Z545 u91 91),(R Z1736 u36 36),Z2773,Z3780⟩,⟨(R Z808 u96 96),(R u100 Z2049 100),Z2908,Z3925⟩,⟨Z1092,(R u110 Z2372 110),Z3225,(R Z4039 u91 91)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4143,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1490,Z2639,Z3568⟩,⟨Z653,(R u100 Z1845 100),Z2797,Z3833⟩,⟨Z882,Z2112,(R u121 Z2936 121),(R Z3965 u96 96)⟩,⟨Z1129,Z2408,Z3293,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4083,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1184,(R u110 Z2476 110),Z3341⟩,⟨(R u65 Z415 65),Z1560,(R u100 Z2685 100),Z3635⟩,⟨(R u7 Z714 7),(R u101 Z1898 101),Z2843,Z3879⟩,⟨(R Z969 u91 91),(R Z2221 u108 108),(R u57 Z3111 57),Z4007⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4101,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1242 57),Z2545,Z3449⟩,⟨(R u76 Z467 76),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2754,Z3732⟩,⟨Z768,Z1958,(R Z2884 u64 64),(R Z3909 u96 96)⟩,⟨Z1056,(R u110 Z2356 110),Z3158,(R Z4025 u90 90)⟩⟩,⟨⟨⟨Z293,Z4130,Z293,Z293⟩,(R (R Z1364 u28 28) u59 59),Z2590,Z3521⟩,⟨Z599,(R u100 Z1752 100),Z2781,Z3795⟩,⟨(R u1 Z821 1),(R u100 Z2056 100),(R u57 Z2923 57),Z3929⟩,⟨Z1104,(R u110 Z2376 110),(R (R Z3236 u59 59) u64 64),(R Z4043 u91 91)⟩⟩,⟨⟨⟨Z334,Z4148,Z334,Z334⟩,Z1497,Z2643,Z3574⟩,⟨(R (R Z676 u30 30) u46 46),(R (R u100 (R Z1868 u68 68) 100) u108 108),Z2803,Z3858⟩,⟨(R u84 Z891 84),(R (R Z2142 u46 46) u58 58),(R u121 Z2940 121),Z3970⟩,⟨(R u7 Z1139 7),Z2415,(R (R Z3313 u96 96) u124 124),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4087,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1202,(R u57 Z2490 57),Z3386⟩,⟨(R u65 Z424 65),Z1568,Z2700,Z3663⟩,⟨(R u7 Z725 7),Z1905,Z2855,Z3883⟩,⟨(R u92 (R u84 Z1005 84) 92),(R u60 (R u44 Z2235 44) 60),(R u57 Z3118 57),Z4011⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4116,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1250 57),Z2554,Z3469⟩,⟨(R u76 Z481 76),(R u37 (R u1 Z1678 1) 37),Z2764,Z3756⟩,⟨(R Z780 u12 12),(R u37 (R u7 Z1974 7) 37),Z2889,Z3914⟩,⟨(R Z1070 u69 69),(R u110 Z2362 110),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),(R Z4029 u90 90)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4134,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1468 u30 30),Z2594,Z3531⟩,⟨(R Z625 u5 5),Z1756,Z2788,Z3821⟩,⟨(R u65 Z849 65),(R u57 Z2067 57),(R u57 Z2928 57),Z3935⟩,⟨Z1112,(R u110 Z2380 110),Z3257,(R Z4048 u91 91)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4153,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1535,Z2647,Z3589⟩,⟨Z684,(R u37 Z1876 37),Z2811,Z3862⟩,⟨(R u84 Z903 84),(R Z2167 u108 108),(R u121 Z2944 121),Z3974⟩,⟨(R u7 Z1148 7),Z2430,Z3319,(R Z4066 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4091,Z35,Z35⟩,(R u84 Z1215 84),(R u121 Z2516 121),Z3415⟩,⟨Z440,Z1595,(R u37 Z2716 37),Z3675⟩,⟨(R u71 Z745 71),(R u101 Z1932 101),Z2860,Z3901⟩,⟨Z1023,(R u37 Z2291 37),(R u121 Z3136 121),Z4016⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4120,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1280 121),(R Z2565 u58 58),Z3488⟩,⟨(R Z515 u12 12),(R u101 (R u65 Z1704 65) 101),Z2768,Z3763⟩,⟨(R u76 Z795 76),(R u101 (R u71 Z2000 71) 101),Z2897,Z3921⟩,⟨Z1080,(R u110 Z2368 110),(R u110 Z3201 110),(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4139,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1474,(R Z2616 u59 59),Z3551⟩,⟨Z637,Z1765,Z2793,Z3827⟩,⟨Z864,(R u121 Z2096 121),(R u121 Z2932 121),Z3961⟩,⟨Z1125,Z2392,Z3261,Z4052⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4158,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1552 u90 90) u96 96),(R u60 Z2658 60),Z3613⟩,⟨(R u110 Z694 110),(R u37 Z1883 37),Z2829,Z3867⟩,⟨Z917,Z2188,(R u121 Z2980 121),Z3979⟩,⟨(R u71 Z1167 71),(R u44 Z2442 44),Z3325,(R Z4071 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4077 u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1175 71),Z2469,Z3333⟩,⟨⟨(R u1 Z396 1),Z4167,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1557,(R u100 Z2679 100),Z3619⟩,⟨(R u7 Z707 7),(R u101 Z1892 101),Z2837,Z3876⟩,⟨(R u84 Z944 84),(R Z2218 u108 108),Z3105,Z4003⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4096,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1232 u96 96),(R u121 Z2532 121),Z3443⟩,⟨Z459,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u101 Z2742 101),Z3713⟩,⟨Z754,(R u101 Z1938 101),(R Z2880 u64 64),(R Z3906 u91 91)⟩,⟨Z1051,(R u101 Z2313 101),(R u121 Z3144 121),(R Z4021 u90 90)⟩⟩,⟨⟨⟨Z289,Z4125,Z289,Z289⟩,(R (R Z1313 u30 30) u58 58),Z2586,Z3505⟩,⟨(R u92 (R u76 Z575 76) 92),(R u100 Z1749 100),Z2776,Z3784⟩,⟨Z811,Z2051,Z2909,Z3926⟩,⟨(R Z1097 u30 30),(R u110 Z2373 110),(R (R Z3232 u59 59) u64 64),(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4145,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1494,Z2640,Z3569⟩,⟨Z657,(R u100 Z1856 100),Z2798,Z3835⟩,⟨Z883,Z2117,(R u121 Z2937 121),Z3966⟩,⟨(R u7 Z1132 7),Z2409,Z3298,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1191,(R u110 Z2477 110),Z3382⟩,⟨(R u65 Z418 65),Z1562,(R u84 Z2686 84),Z3641⟩,⟨(R u7 Z720 7),(R u101 Z1899 101),Z2845,Z3880⟩,⟨(R u84 Z997 84),Z2222,(R u57 Z3112 57),Z4008⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4102,(R Z87 u68 68),(R Z87 u68 68)⟩,(R u57 Z1244 57),Z2547,Z3452⟩,⟨(R u76 Z470 76),(R u37 (R u1 Z1666 1) 37),Z2755,Z3752⟩,⟨Z772,(R u37 (R u7 Z1962 7) 37),(R Z2885 u64 64),(R Z3910 u96 96)⟩,⟨Z1058,(R u110 Z2358 110),(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z4026 u90 90)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4131,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1365 u28 28) u59 59),Z2591,Z3524⟩,⟨Z605,(R u100 Z1753 100),Z2783,Z3813⟩,⟨(R u1 Z823 1),Z2057,(R u57 Z2924 57),Z3930⟩,⟨Z1107,(R u110 Z2377 110),Z3239,(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4149,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1498,Z2644,Z3575⟩,⟨(R (R Z677 u30 30) u46 46),(R (R u100 (R Z1869 u68 68) 100) u108 108),Z2804,Z3859⟩,⟨(R u84 Z894 84),(R u110 Z2148 110),(R u121 Z2941 121),Z3971⟩,⟨(R u7 Z1143 7),Z2418,(R (R Z3315 u96 96) u124 124),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4088,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1205 u20 20),(R u57 Z2493 57),Z3388⟩,⟨(R u65 Z427 65),Z1569,(R u37 Z2710 37),Z3665⟩,⟨(R u71 Z739 71),(R u37 Z1908 37),Z2856,Z3886⟩,⟨(R u92 (R u84 Z1007 84) 92),(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u57 Z3124 57),Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4117,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1251 57),Z2557,Z3470⟩,⟨(R Z491 u90 90),(R u101 (R u65 Z1692 65) 101),Z2765,Z3757⟩,⟨(R u76 Z785 76),(R u101 (R u71 Z1988 71) 101),Z2890,Z3918⟩,⟨(R Z1072 u69 69),(R u110 Z2365 110),(R u110 Z3192 110),(R Z4030 u90 90)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4135,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1469 u30 30),Z2598,Z3534⟩,⟨Z628,Z1757,Z2790,Z3823⟩,⟨(R u65 Z851 65),(R u57 Z2074 57),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3936⟩,⟨Z1121,(R u110 Z2381 110),Z3258,(R Z4049 u91 91)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4154,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1536,Z2648,Z3591⟩,⟨Z686,(R u37 Z1879 37),Z2813,Z3863⟩,⟨(R u84 Z906 84),Z2170,(R u121 Z2945 121),Z3975⟩,⟨(R u7 Z1149 7),Z2432,Z3321,(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4092,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1220 84),(R u121 Z2519 121),Z3424⟩,⟨Z446,(R (R Z1600 u91 91) u96 96),(R u101 Z2729 101),Z3679⟩,⟨(R u71 Z746 71),(R u110 (R u101 Z1933 101) 110),Z2863,Z3902⟩,⟨Z1028,(R u110 (R u101 Z2304 101) 110),(R u121 Z3137 121),(R (R Z4017 u90 90) u91 91)⟩⟩,⟨⟨⟨Z247,Z4121,Z247,Z247⟩,(R (R Z1282 u90 90) u91 91),(R Z2566 u58 58),Z3491⟩,⟨(R u76 Z520 76),Z1712,Z2770,Z3764⟩,⟨(R u76 Z797 76),Z2011,Z2900,Z3922⟩,⟨Z1083,(R u110 Z2369 110),(R u110 Z3204 110),(R (R Z4035 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4140,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1475,(R Z2618 u59 59),Z3563⟩,⟨Z644,(R Z1787 u36 36),Z2794,Z3828⟩,⟨Z869,(R u121 Z2100 121),(R u121 Z2933 121),(R Z3962 u90 90)⟩,⟨Z1126,Z2394,Z3262,Z4054⟩⟩,⟨⟨⟨(R Z386 u68 68),Z4160,(R Z386 u68 68),(R Z386 u68 68)⟩,Z1553,(R (R Z2670 u20 20) u36 36),Z3614⟩,⟨(R u110 Z697 110),(R u37 Z1885 37),Z2830,Z3868⟩,⟨Z932,Z2207,(R u121 Z3036 121),(R Z3999 u90 90)⟩,⟨(R u71 Z1169 71),(R u44 Z2453 44),Z3326,(R Z4072 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4078 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1177,Z2471,Z3337⟩,⟨(R u1 Z398 1),Z1558,(R u84 Z2680 84),Z3620⟩,⟨(R u7 Z710 7),(R u101 Z1895 101),Z2839,Z3877⟩,⟨(R u84 Z947 84),(R Z2219 u108 108),(R u57 Z3106 57),Z4004⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4099,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1235,Z2541,Z3445⟩,⟨Z460,(R (R Z1630 u30 30) u64 64),Z2748,Z3726⟩,⟨Z758,(R u110 (R u101 Z1939 101) 110),(R Z2881 u64 64),Z3907⟩,⟨Z1053,(R u101 Z2316 101),(R u121 Z3149 121),(R Z4023 u90 90)⟩⟩,⟨⟨⟨Z290,Z4128,Z290,Z290⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2588,Z3506⟩,⟨(R u92 (R u76 Z578 76) 92),(R u100 Z1750 100),Z2778,Z3787⟩,⟨(R u1 Z814 1),(R u100 Z2054 100),Z2910,Z3927⟩,⟨(R Z1098 u30 30),(R u110 Z2374 110),(R (R Z3233 u59 59) u64 64),(R Z4041 u91 91)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4146,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1495,Z2641,Z3570⟩,⟨Z663,(R (R u100 Z1865 100) u108 108),Z2799,Z3837⟩,⟨Z884,(R u44 Z2121 44),(R u121 Z2938 121),Z3967⟩,⟨(R u7 Z1135 7),Z2411,Z3304,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4085,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1196,(R Z2486 u108 108),Z3384⟩,⟨(R u65 Z421 65),Z1563,(R u100 (R u84 Z2689 84) 100),Z3644⟩,⟨(R u7 Z722 7),(R u101 Z1901 101),Z2847,Z3881⟩,⟨(R u92 (R u84 Z998 84) 92),(R u60 (R u44 Z2226 44) 60),(R u57 Z3116 57),Z4009⟩⟩,⟨⟨⟨Z88,Z4114,Z88,Z88⟩,(R u57 Z1245 57),Z2548,Z3456⟩,⟨(R u76 Z477 76),(R u37 (R u1 Z1672 1) 37),Z2758,Z3754⟩,⟨Z774,(R u37 (R u7 Z1971 7) 37),Z2886,Z3911⟩,⟨Z1064,(R u110 Z2359 110),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4027 u90 90)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4132,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1366 u28 28) u59 59),Z2592,Z3525⟩,⟨Z609,(R u100 Z1754 100),Z2784,Z3816⟩,⟨(R u1 Z827 1),Z2061,(R u57 Z2925 57),Z3931⟩,⟨Z1109,(R u110 Z2378 110),Z3245,(R Z4045 u91 91)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4151,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1499,Z2645,Z3577⟩,⟨(R (R Z678 u30 30) u46 46),(R (R u100 (R Z1870 u68 68) 100) u108 108),Z2806,Z3860⟩,⟨Z897,(R u110 Z2160 110),(R u121 Z2942 121),Z3972⟩,⟨(R u7 Z1145 7),Z2420,(R (R Z3316 u96 96) u124 124),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4089,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1209 84),(R u57 Z2497 57),Z3390⟩,⟨(R u65 Z428 65),Z1579,(R u37 Z2712 37),Z3668⟩,⟨(R u71 Z740 71),(R u37 Z1911 37),Z2858,Z3897⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2276,Z3129,Z4013⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4118,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1253 57),(R Z2562 u58 58),Z3472⟩,⟨Z493,(R u101 (R u65 Z1698 65) 101),Z2766,Z3759⟩,⟨Z788,(R u101 (R u71 Z1997 71) 101),Z2893,Z3919⟩,⟨Z1076,(R u110 Z2366 110),(R u110 Z3196 110),(R Z4032 u90 90)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4136,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1470 u30 30),Z2601,Z3545⟩,⟨Z631,Z1758,Z2791,Z3824⟩,⟨(R u65 Z854 65),Z2086,(R u121 Z2930 121),Z3937⟩,⟨Z1123,Z2382,Z3259,(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4156,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1546,(R u60 Z2649 60),Z3596⟩,⟨(R u110 Z688 110),(R u37 Z1880 37),Z2815,Z3864⟩,⟨Z909,(R u44 Z2177 44),(R u121 Z2977 121),Z3976⟩,⟨(R u71 Z1163 71),Z2435,Z3322,(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4093,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z1221 84),(R u121 Z2523 121),Z3425⟩,⟨Z450,(R (R Z1604 u91 91) u96 96),(R u101 Z2734 101),Z3706⟩,⟨(R u71 Z748 71),(R u101 Z1934 101),Z2865,(R Z3903 u90 90)⟩,⟨Z1032,(R u110 (R u101 Z2307 101) 110),(R u121 Z3138 121),(R Z4018 u90 90)⟩⟩,⟨⟨⟨Z284,Z4122,Z284,Z284⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2567 u58 58),Z3495⟩,⟨(R u76 Z523 76),Z1729,Z2771,Z3776⟩,⟨Z799,Z2025,Z2906,Z3923⟩,⟨Z1088,(R u110 Z2370 110),Z3206,(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4141,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1485,(R Z2620 u59 59),Z3564⟩,⟨(R Z647 u69 69),(R u100 Z1799 100),Z2795,Z3829⟩,⟨Z873,(R u121 Z2102 121),(R u121 Z2934 121),(R Z3963 u91 91)⟩,⟨Z1127,Z2401,Z3263,Z4055⟩⟩,⟨⟨⟨Z387,Z4161,Z387,Z387⟩,Z1554,Z2674,Z3615⟩,⟨(R u110 Z698 110),(R u37 (R Z1888 u5 5) 37),Z2832,Z3873⟩,⟨Z935,Z2214,(R u121 Z3037 121),(R Z4000 u91 91)⟩,⟨(R u71 Z1171 71),(R (R Z2459 u46 46) u64 64),Z3327,(R Z4073 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4082,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,(R u110 Z2475 110),Z3339⟩,⟨(R u1 Z402 1),Z1559,(R u100 (R u84 Z2683 84) 100),Z3632⟩,⟨(R u7 Z713 7),(R u101 Z1896 101),Z2841,Z3878⟩,⟨(R u84 Z950 84),(R Z2220 u108 108),(R u57 Z3110 57),Z4006⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4100,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1239 57),Z2542,Z3446⟩,⟨(R Z462 u12 12),(R (R Z1631 u28 28) u64 64),Z2753,Z3727⟩,⟨Z761,(R u110 (R u101 Z1940 101) 110),(R Z2883 u64 64),Z3908⟩,⟨Z1054,(R u101 Z2317 101),(R u121 Z3150 121),(R Z4024 u90 90)⟩⟩,⟨⟨⟨Z291,Z4129,Z291,Z291⟩,(R (R Z1363 u28 28) u59 59),Z2589,Z3519⟩,⟨(R (R u76 (R Z594 u68 68) 76) u108 108),(R u100 Z1751 100),Z2780,Z3789⟩,⟨(R u1 Z817 1),(R u100 Z2055 100),Z2911,Z3928⟩,⟨(R Z1102 u30 30),(R u110 Z2375 110),(R (R Z3234 u59 59) u64 64),(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4147,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1496,Z2642,Z3572⟩,⟨(R (R Z675 u30 30) u46 46),(R u100 (R Z1867 u68 68) 100),Z2800,Z3854⟩,⟨(R Z887 u20 20),(R u44 Z2132 44),(R u121 Z2939 121),Z3969⟩,⟨(R u7 Z1137 7),Z2414,(R (R Z3312 u96 96) u124 124),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4086,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1197,Z2488,Z3385⟩,⟨(R u65 Z422 65),Z1566,(R u100 (R u84 Z2692 84) 100),Z3645⟩,⟨(R u7 Z723 7),(R u101 (R Z1904 u69 69) 101),Z2850,Z3882⟩,⟨(R u92 (R u84 Z1001 84) 92),(R u60 (R u44 Z2229 44) 60),(R u57 Z3117 57),Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4115,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1248 57),Z2553,Z3458⟩,⟨(R u76 Z479 76),(R u37 (R u1 Z1677 1) 37),Z2762,Z3755⟩,⟨Z778,(R u37 (R u7 Z1973 7) 37),Z2887,Z3913⟩,⟨Z1067,(R u110 Z2361 110),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),(R Z4028 u90 90)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4133,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1447,Z2593,Z3528⟩,⟨(R Z621 u5 5),Z1755,Z2786,Z3820⟩,⟨(R u65 Z843 65),Z2064,(R u57 Z2927 57),Z3932⟩,⟨Z1110,(R u110 Z2379 110),Z3247,(R Z4046 u91 91)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4152,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1534,Z2646,Z3579⟩,⟨(R u110 Z682 110),(R u37 Z1873 37),Z2808,Z3861⟩,⟨(R u84 Z902 84),(R u110 Z2161 110),(R u121 Z2943 121),Z3973⟩,⟨(R u7 Z1146 7),Z2427,Z3317,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4090,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1212,(R u57 Z2503 57),Z3412⟩,⟨Z436,Z1594,(R u37 Z2714 37),Z3670⟩,⟨(R u71 Z742 71),(R Z1931 u46 46),Z2859,Z3898⟩,⟨(R u84 (R Z1019 u68 68) 84),(R u37 Z2287 37),(R u121 Z3132 121),Z4015⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4119,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1279 121),(R Z2563 u58 58),Z3475⟩,⟨Z512,(R u101 (R u65 Z1703 65) 101),Z2767,Z3762⟩,⟨(R u76 Z791 76),(R u101 (R u71 Z1999 71) 101),Z2894,Z3920⟩,⟨Z1077,(R u110 Z2367 110),(R u110 Z3198 110),(R Z4033 u90 90)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4138,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1472 u30 30),(R Z2615 u59 59),Z3548⟩,⟨Z635,Z1763,Z2792,Z3825⟩,⟨Z859,(R u121 Z2093 121),(R u121 Z2931 121),Z3938⟩,⟨Z1124,Z2385,Z3260,Z4051⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4157,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1547 u90 90) u96 96),(R u60 Z2652 60),Z3610⟩,⟨(R u110 Z693 110),(R u37 Z1882 37),Z2824,Z3866⟩,⟨(R Z915 u90 90),Z2185,(R u121 Z2978 121),Z3978⟩,⟨(R u71 Z1165 71),(R u44 Z2440 44),Z3323,(R Z4070 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4094,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1224,(R u121 Z2525 121),Z3427⟩,⟨Z457,Z1614,(R u101 Z2736 101),Z3708⟩,⟨(R u71 Z749 71),(R u110 (R u101 Z1936 101) 110),Z2866,(R Z3904 u90 90)⟩,⟨(R Z1046 u5 5),(R u110 (R u101 Z2310 101) 110),(R u121 Z3142 121),(R (R Z4019 u90 90) u96 96)⟩⟩,⟨⟨⟨Z285,Z4123,Z285,Z285⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2573,Z3500⟩,⟨(R u76 Z526 76),(R Z1734 u36 36),Z2772,Z3778⟩,⟨(R u76 Z802 76),Z2031,Z2907,Z3924⟩,⟨Z1089,(R u110 Z2371 110),Z3211,(R Z4037 u91 91)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4142,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1487,Z2636,Z3566⟩,⟨Z652,Z1817,Z2796,Z3830⟩,⟨Z881,(R u121 Z2106 121),(R u121 Z2935 121),Z3964⟩,⟨Z1128,Z2404,Z3292,Z4056⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4163,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1555,(R u100 Z2676 100),Z3616⟩,⟨Z699,(R u101 Z1889 101),Z2833,Z3874⟩,⟨(R Z938 u20 20),Z2216,(R u121 Z3039 121),Z4001⟩,⟨(R u71 Z1172 71),(R u110 Z2463 110),Z3328,(R Z4074 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479496 ok2479496)
