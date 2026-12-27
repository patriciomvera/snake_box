import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s2301389 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (lf 15503581351) (lf 1630279) (lf 68727060930637)) (node (node (lf 5436219409) (lf 117658213859356) (lf 5436219409) (lf 5436219409)) (lf 7449468967) (lf 123709085556881) (lf 2023543)) (node (node (lf 10404369013426501148690) (lf 13893107776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11437512780695877238806) (lf 15101304989) (lf 140204310257855)) (node (lf 10805829789) (lf 69823216705591) (lf 59930162520133) (lf 3408183))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (lf 32438613270563) (lf 745539) (lf 1067481769849749676)) (node (node (lf 10403111059) (lf 123156845821996) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 14765670548) (lf 25233899624)) (node (node (lf 18143888187405) (lf 15301640259) (lf 18143888187405) (lf 18143888187405)) (lf 94905178124557991190806554) (lf 123710025195735) (lf 3195139)) (node (lf 2617548835) (lf 140200551866551) (lf 61029942616103) (lf 3227973))) (node (node (node (lf 1368199) (lf 12483354682) (lf 1368199) (lf 1368199)) (lf 26941055131685) (lf 7315529805) (lf 140203773452463)) (node (node (lf 1286293) (lf 126455917625396) (lf 1286293) (lf 1286293)) (lf 3959857203) (lf 794711) (lf 17114816747)) (node (node (lf 8117414155484147122316) (lf 15435874383) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557187741) (lf 12986944728738600452128) (lf 3326223)) (node (lf 55528894275619) (lf 175926222913568) (lf 1908841) (lf 3211615))) (node (node (node (lf 647215) (lf 15436144742) (lf 647215) (lf 647215)) (lf 130303739076749) (lf 1695823) (lf 974899)) (node (node (lf 14429905047) (lf 139650191573046) (lf 14429905047) (lf 14429905047)) (lf 1482805) (lf 16846119067) (lf 139104127525053)) (node (node (lf 10671579287) (lf 15033303136) (lf 10671579287) (lf 10671579287)) (lf 139100905971869) (lf 6913040483) (lf 3309863)) (node (lf 15369412773) (lf 680003) (lf 16846266603) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 14027382981) (lf 68726792429613)) (node (node (lf 14027071633) (lf 10469900316) (lf 14027071633) (lf 14027071633)) (lf 16040468655) (lf 12470404365078690807826) (lf 974903)) (node (node (lf 102815008776339) (lf 126456722931776) (lf 102815008776339) (lf 102815008776339)) (lf 135802505322647) (lf 16980353229) (lf 9445881521099197104318)) (node (lf 10805813393) (lf 69823216672799) (lf 13134568226422340206628) (lf 3391803))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (lf 102816082665643) (lf 1679555) (lf 62129856929895)) (node (node (lf 1220629) (lf 138550008840236) (lf 1220629) (lf 1220629)) (lf 11215908654132681342992) (lf 1761367) (lf 8389615707)) (node (node (lf 10478164982626875768844) (lf 917571) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 103916399583387) (lf 140202699612375) (lf 3293443)) (node (lf 11208532131) (lf 140200551833759) (lf 108203214755541699262988326) (lf 3293511))) (node (node (node (lf 24740957888517) (lf 1597575) (lf 24740957888517) (lf 24740957888517)) (lf 11068532859376786292772) (lf 6241755149) (lf 62129856946281)) (node (node (lf 99516339626117) (lf 102266795671606) (lf 99516339626117) (lf 99516339626117)) (lf 3691405331) (lf 8255152219) (lf 16846119099)) (node (node (lf 2214846487) (lf 16912449615) (lf 2214846487) (lf 2214846487)) (lf 139100906021045) (lf 141302345490593) (lf 3195163)) (node (lf 55528894275589) (lf 141300197744801) (lf 7584161893) (lf 3342687))) (node (node (node (lf 1433745) (lf 16912539772) (lf 1433745) (lf 1433745)) (lf 8707709976289488486540) (lf 909391) (lf 13651140118577370775602)) (node (node (lf 10805764245) (lf 12482895930) (lf 10805764245) (lf 10805764245)) (lf 1387137825643986964) (lf 68725718605853) (lf 1139548160517701820)) (node (node (lf 14966579351) (lf 15301738596) (lf 14966579351) (lf 14966579351)) (lf 9298010295745849426076) (lf 6913024035) (lf 3391789)) (node (lf 125905692565637) (lf 1728707) (lf 16040943787) (lf 3244399)))) (node (node (node (node (lf 1335431) (lf 3195259) (lf 1335431) (lf 1335431)) (lf 11812520100) (lf 13960265924) (lf 130307900350637)) (node (node (lf 1543675923) (lf 100067101294636) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 14698602707) (lf 7986798647)) (node (node (lf 981871590655615122) (lf 647235) (lf 981871590655615122) (lf 981871590655615122)) (lf 1107989974220161174) (lf 9298167940976811278492) (lf 141304359002305)) (node (lf 123705863938193) (lf 140200686117051) (lf 13134568226422339960868) (lf 3375425))) (node (node (node (lf 13221666949) (lf 10470088732) (lf 13221666949) (lf 13221666949)) (lf 129205167038635) (lf 1925327) (lf 69826572574767)) (node (node (lf 10537312403) (lf 105565196386356) (lf 10537312403) (lf 10537312403)) (lf 12953460911) (lf 6376054807) (lf 8523833403)) (node (node (lf 86322065875085) (lf 17046683715) (lf 86322065875085) (lf 86322065875085)) (lf 7010609527555859234970) (lf 9371950412022486253726) (lf 3449251)) (node (lf 11476983971) (lf 9371806279240076607646) (lf 127008828350631) (lf 3260747))) (node (node (node (lf 95118293049477) (lf 1695879) (lf 95118293049477) (lf 95118293049477)) (lf 97318390292645) (lf 15906513101) (lf 62129722695729)) (node (node (lf 1237015) (lf 12214460470) (lf 1237015) (lf 1237015)) (lf 12148170915) (lf 14967087323) (lf 208915598884972)) (node (node (lf 6375596059) (lf 123159664394326) (lf 6375596059) (lf 6375596059)) (lf 106115557138605) (lf 141302345375905) (lf 3522845)) (node (lf 15369281699) (lf 869299194305052832) (lf 1908965) (lf 3375461))) (node (node (node (lf 1433759) (lf 98966515908636) (lf 1433759) (lf 1433759)) (lf 3288719403) (lf 1958095) (lf 2023603)) (node (node (lf 1228948) (lf 125356808634426) (lf 1228948) (lf 1228948)) (lf 103366241173652) (lf 12839366271999406604316) (lf 14093884496544902529086)) (node (node (lf 53328528793629) (lf 138553901154406) (lf 53328528793629) (lf 53328528793629)) (lf 35738356244527) (lf 15369789603) (lf 3178801)) (node (lf 56628540137507) (lf 1679557) (lf 62129722712165) (lf 3375473)))) (node (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (lf 15570698406) (lf 15570960580) (lf 130307497500845)) (node (node (lf 5570224147) (lf 13087637548) (lf 5570224147) (lf 5570224147)) (lf 1450033) (lf 14832787605) (lf 17114783927)) (node (node (lf 18143888236565) (lf 14362001475) (lf 18143888236565) (lf 18143888236565)) (lf 11584834533905444192282) (lf 69825498701855) (lf 141304291885248)) (node (lf 15101075617) (lf 140200686117039) (lf 1044961022799544484) (lf 3522881))) (node (node (node (lf 188423) (lf 12080701492) (lf 188423) (lf 188423)) (lf 129205167022243) (lf 1053962173398220994) (lf 110621361574202983892762670)) (node (node (lf 10537312403) (lf 13893009460) (lf 10537312403) (lf 10537312403)) (lf 12953460881) (lf 1108007568553951382) (lf 17114833147)) (node (node (lf 6936696433977169445004) (lf 15033172047) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224218816401005428890) (lf 6510338129) (lf 3211535)) (node (lf 8338730055520019054755) (lf 175926223028272) (lf 8781695141208057757862) (lf 3539277))) (node (node (node (lf 918828892453732493) (lf 15033491552) (lf 918828892453732493) (lf 918828892453732493)) (lf 130303739125925) (lf 15906611405) (lf 13577312605488242360368)) (node (node (lf 12282159251) (lf 125356540198966) (lf 12282159251) (lf 12282159251)) (lf 12282388627) (lf 14967070931) (lf 139105067180253)) (node (node (lf 10805829787) (lf 138552827412566) (lf 10805829787) (lf 10805829787)) (lf 139101174472877) (lf 9445746397716005126304) (lf 3195173)) (node (lf 12148121765) (lf 1153027620231053472) (lf 7449960491) (lf 3539301))) (node (node (node (lf 1187857) (lf 10469531676) (lf 1187857) (lf 1187857)) (lf 3154468903) (lf 62127843418129) (lf 1859795)) (node (node (lf 32437673631771) (lf 139650460008506) (lf 32437673631771) (lf 32437673631771)) (lf 1499191) (lf 16980353243) (lf 141304358953183)) (node (node (lf 53330676293661) (lf 139654889193596) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211743) (lf 8634112179769926238370) (lf 3424565)) (node (lf 11745419427) (lf 15369543813) (lf 68726792478765) (lf 3482023))))) (node (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (lf 15503646887) (lf 12027664488512300269574) (lf 68727060930605)) (node (node (lf 10805715085) (lf 123155772080156) (lf 10805715085) (lf 10805715085)) (lf 7449600047) (lf 15101206673) (lf 1040503)) (node (node (lf 102815008792731) (lf 117660629778496) (lf 102815008792731) (lf 102815008792731)) (lf 11437512784544503480342) (lf 139103322218701) (lf 9445881521099734106334)) (node (lf 12953329823) (lf 69823216705583) (lf 59930162520101) (lf 3424567))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (lf 58827831877675) (lf 876611) (lf 1135037413930401964)) (node (node (lf 12013723795) (lf 125355869110316) (lf 12013723795) (lf 12013723795)) (lf 62126769446957) (lf 14094467220) (lf 2056315)) (node (node (lf 51129505521685) (lf 15302418532) (lf 51129505521685) (lf 51129505521685)) (lf 105016045559979) (lf 140202833862875) (lf 3227907)) (node (lf 2885984291) (lf 140200551866543) (lf 61029808365607) (lf 3342661))) (node (node (node (lf 1630343) (lf 12885426183) (lf 1630343) (lf 1630343)) (lf 59926672416811) (lf 6241755205) (lf 1144045712696983758)) (node (node (lf 12147925125) (lf 12080513076) (lf 12147925125) (lf 12147925125)) (lf 3557187619) (lf 1794139) (lf 17114816731)) (node (node (lf 8117414157133615890572) (lf 15436734566) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472891) (lf 123710025212113) (lf 3178773)) (node (lf 29140078338053) (lf 106115691421873) (lf 62129454243941) (lf 3277151))) (node (node (node (lf 9961593105864873607174) (lf 917511) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 6936768500368374268044) (lf 663631) (lf 1007715)) (node (node (lf 118209782145171) (lf 105565599039546) (lf 118209782145171) (lf 118209782145171)) (lf 29140480991253) (lf 9224371956933029675162) (lf 1153060609606910172)) (node (node (lf 12819095707) (lf 138553498501216) (lf 12819095707) (lf 12819095707)) (lf 139100905906333) (lf 7181475939) (lf 3244331)) (node (lf 15369281669) (lf 811075) (lf 15906726059) (lf 3441003)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (lf 15637733541) (lf 15638077639) (lf 68726792233005)) (node (node (lf 14027202705) (lf 138548935098396) (lf 14027202705) (lf 14027202705)) (lf 11745452199) (lf 1761491) (lf 8523800679)) (node (node (lf 120409073901723) (lf 12885819456) (lf 120409073901723) (lf 120409073901723)) (lf 135801968320663) (lf 14832738461) (lf 9445881518900173848766)) (node (lf 12953329821) (lf 106115691405495) (lf 107598382910851810972958756) (lf 3440955))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (lf 129204361732267) (lf 1794253) (lf 69826572574827)) (node (node (lf 29139004465171) (lf 139649520484396) (lf 29139004465171) (lf 29139004465171)) (lf 11216124826914795126800) (lf 6376054867) (lf 8389615675)) (node (node (lf 88521223397525) (lf 1597552) (lf 88521223397525) (lf 88521223397525)) (lf 105015911276699) (lf 140202699579551) (lf 3326211)) (node (lf 11476967587) (lf 7084410014100092207262) (lf 131407277777123) (lf 3342663))) (node (node (node (lf 86321394720901) (lf 647175) (lf 86321394720901) (lf 86321394720901)) (lf 11068532859376786292748) (lf 100344827939109294114897932) (lf 62129856946257)) (node (node (lf 10537312389) (lf 105565330604086) (lf 10537312389) (lf 10537312389)) (lf 3959840803) (lf 6241869851) (lf 2072701)) (node (node (lf 4228128799) (lf 16913129596) (lf 4228128799) (lf 4228128799)) (lf 103916399599773) (lf 141302345474257) (lf 3244315)) (node (lf 10773348923200854310916) (lf 106115557105825) (lf 15638257893) (lf 3490145))) (node (node (node (lf 1695889) (lf 17046683655) (lf 1695889) (lf 1695889)) (lf 8707709974640019669132) (lf 1712335) (lf 2056439)) (node (node (lf 10738647188) (lf 13893058618) (lf 10738647188) (lf 10738647188)) (lf 1387137825643986964) (lf 68725987057741) (lf 1153060608667254972)) (node (node (lf 14966841503) (lf 138553766936676) (lf 14966841503) (lf 14966841503)) (lf 9298023808193998979228) (lf 106993846205060452603936802) (lf 3440941)) (node (lf 125906229436549) (lf 1859779) (lf 15772442795) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 127555161342116) (lf 127557309087940) (lf 139104127639725)) (node (node (lf 1812111379) (lf 102266124582956) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 14430134419) (lf 7986667575)) (node (node (lf 981886983952629915) (lf 1695811) (lf 981886983952629915) (lf 981886983952629915)) (lf 1107986125593821334) (lf 1826911) (lf 141304358772929)) (node (lf 123708011454621) (lf 106115691372719) (lf 1062977070778040516) (lf 3408193))) (node (node (node (lf 13221798021) (lf 11543085063) (lf 13221798021) (lf 13221798021)) (lf 102816082649251) (lf 1794243) (lf 69826438291503)) (node (node (lf 12147925139) (lf 12080144436) (lf 12147925139) (lf 12147925139)) (lf 12953460909) (lf 52232641470487) (lf 8255266875)) (node (node (lf 121506572230805) (lf 17047249022) (lf 121506572230805) (lf 121506572230805)) (lf 9224227824150620029098) (lf 1843297) (lf 3547567)) (node (lf 12013854883) (lf 1581121) (lf 135805189808295) (lf 3293515))) (node (node (node (lf 112711552966797) (lf 14362001415) (lf 112711552966797) (lf 112711552966797)) (lf 103915728511147) (lf 14832738501) (lf 13577312605488510992464)) (node (node (lf 47832447049751) (lf 13893025846) (lf 47832447049751) (lf 47832447049751)) (lf 12148170899) (lf 14832853203) (lf 208915598884956)) (node (node (lf 4228112407) (lf 125358687682646) (lf 4228112407) (lf 4228112407)) (lf 106115557138589) (lf 1153045214564942032) (lf 3178785)) (node (lf 99517413499043) (lf 1153027620231151792) (lf 1925227) (lf 3391845))) (node (node (node (lf 1695903) (lf 100066027552796) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 1712209) (lf 2056419)) (node (node (lf 1310870) (lf 126456320278586) (lf 1310870) (lf 1310870)) (lf 99517749035156) (lf 15101305051) (lf 14093884496544902398014)) (node (node (lf 53330676293663) (lf 139653412798566) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244511) (lf 15772475619) (lf 3326257)) (node (lf 56628540203047) (lf 15369609413) (lf 68727060930667) (lf 3408241)))) (node (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (lf 15570698404) (lf 647245) (lf 139104127393965)) (node (node (lf 10134659219) (lf 11543371820) (lf 10134659219) (lf 10134659219)) (lf 35737416622125) (lf 14161584277) (lf 16577781975)) (node (node (lf 51129505521691) (lf 14362894422) (lf 51129505521691) (lf 51129505521691)) (lf 11585104751532957909034) (lf 69825364451415) (lf 141304291655872)) (node (lf 123708011454609) (lf 140200686117023) (lf 1062975421309026468) (lf 3547567))) (node (node (node (lf 319495) (lf 12214255623) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 1679437) (lf 140203773485287)) (node (node (lf 12147925139) (lf 117659824472116) (lf 12147925139) (lf 12147925139)) (lf 864788446912544912) (lf 1108003719927611542) (lf 16980599019)) (node (node (lf 8117288054694580748428) (lf 15034081376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9224227823600260169882) (lf 6510338081) (lf 3244303)) (node (lf 1351717) (lf 175926223028256) (lf 9076843046387410583718) (lf 3244369))) (node (node (node (lf 918828892453707908) (lf 15301640199) (lf 918828892453707908) (lf 918828892453707908)) (lf 130303739125901) (lf 14832738445) (lf 13577312604388730732592)) (node (node (lf 14429642899) (lf 126456051843126) (lf 14429642899) (lf 14429642899)) (lf 12550824099) (lf 16846151899) (lf 141304224653533)) (node (node (lf 10805829783) (lf 139652339056726) (lf 10805829783) (lf 10805829783)) (lf 139101174472861) (lf 1153045214564843680) (lf 3227941)) (node (lf 11611185285) (lf 1153027620096835744) (lf 109412288176133265261609002) (lf 3359079))) (node (node (node (lf 2214731789) (lf 13087506460) (lf 2214731789) (lf 2214731789)) (lf 4228243499) (lf 62128917192721) (lf 1859763)) (node (node (lf 32437539397651) (lf 12885450816) (lf 32437539397651) (lf 32437539397651)) (lf 11437260579116744491030) (lf 14832853149) (lf 141304358953151)) (node (lf 53330676293649) (lf 69823350956087) (lf 1876069) (lf 3473717)) (node (lf 12282290339) (lf 15369609413) (lf 68727060930661) (lf 3539313))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408249) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298467) (lf 15503909063) (lf 62129722466349)) (node (node (lf 14026940557) (lf 125354795368476) (lf 14026940557) (lf 14026940557)) (lf 11879702699) (lf 1008921229322190992) (lf 974951)) (node (node (lf 102814874558611) (lf 123158187999296) (lf 102814874558611) (lf 102814874558611)) (lf 100617327796375) (lf 123709890863261) (lf 9445881521099734106302)) (node (lf 15100813471) (lf 69823216705567) (lf 59930430971941) (lf 3522871))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (lf 10994736874783114616866) (lf 12175328519692063703106) (lf 1135037413527748780)) (node (node (lf 14161240211) (lf 126455380754476) (lf 14161240211) (lf 14161240211)) (lf 62125695672337) (lf 120960373522580) (lf 8523849851)) (node (node (lf 10478164982626875818004) (lf 15435874371) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 138001528627387) (lf 140202833862871) (lf 3252619)) (node (lf 6644080675) (lf 140200551866527) (lf 108203214782563847118798918) (lf 3211591))) (node (node (node (lf 1155085) (lf 12886007872) (lf 1155085) (lf 1155085)) (lf 59926403964965) (lf 7315497029) (lf 1076488969238724782)) (node (node (lf 1220741) (lf 138550545711156) (lf 1220741) (lf 1220741)) (lf 3557187603) (lf 6376104027) (lf 17114816699)) (node (node (lf 1302559) (lf 917583) (lf 1302559) (lf 1302559)) (lf 103916399665325) (lf 141302345490653) (lf 3227925)) (node (lf 55528894341157) (lf 106115691421857) (lf 7047274597) (lf 3293535))) (node (node (node (lf 1187975) (lf 1106032) (lf 1187975) (lf 1187975)) (lf 8707709976289488486564) (lf 647239) (lf 1007667)) (node (node (lf 118209782210711) (lf 12482797626) (lf 118209782210711) (lf 118209782210711)) (lf 169328347856932) (lf 1810525) (lf 1153060609606910140)) (node (node (lf 14966579355) (lf 139653010145376) (lf 14966579355) (lf 14966579355)) (lf 7084401006900703232156) (lf 6778806307) (lf 3309867)) (node (lf 99517413499013) (lf 1614019) (lf 16040943843) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (lf 15637815463) (lf 15638077637) (lf 110016382146554406048989228)) (node (node (lf 936845490254913676) (lf 139648446742556) (lf 936845490254913676) (lf 936845490254913676)) (lf 12819226795) (lf 1794259) (lf 8523800663)) (node (node (lf 120409073868947) (lf 138551351017536) (lf 120409073868947) (lf 120409073868947)) (lf 855784546461073558) (lf 16980353181) (lf 9408965512754617893054)) (node (lf 15100813469) (lf 106115691405487) (lf 13134550210374361710628) (lf 3522875))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (lf 102815948431523) (lf 1925325) (lf 69826572574823)) (node (node (lf 29139004465157) (lf 100067638165556) (lf 29139004465157) (lf 29139004465157)) (lf 11879702701) (lf 5839151175) (lf 8523833451)) (node (node (lf 88521223397517) (lf 16912449603) (lf 88521223397517) (lf 88521223397517)) (lf 105015911211163) (lf 8265145767599913156766) (lf 3350935)) (node (lf 12013838499) (lf 9371810785588751483038) (lf 131407277777095) (lf 3195211))) (node (node (node (lf 95117487743109) (lf 1695751) (lf 95117487743109) (lf 95117487743109)) (lf 11068532857727317475340) (lf 14027432133) (lf 62129856946225)) (node (node (lf 12147990677) (lf 12214362166) (lf 12147990677) (lf 12147990677)) (lf 12282405043) (lf 6376087635) (lf 68727732019293)) (node (node (lf 6375612447) (lf 17046683727) (lf 6375612447) (lf 6375612447)) (lf 139100906021037) (lf 123709890896033) (lf 3326235)) (node (lf 11611185315) (lf 141300197728417) (lf 15638257893) (lf 3514795))) (node (node (node (lf 1302663) (lf 17046757502) (lf 1302663) (lf 1302663)) (lf 8707709976289488437388) (lf 1695943) (lf 2023651)) (node (node (lf 10738647188) (lf 117660227125306) (lf 10738647188) (lf 10738647188)) (lf 169328347742228) (lf 68725987057693) (lf 2089087)) (node (node (lf 1318945) (lf 139653278580836) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 15504023779) (lf 3457325)) (node (lf 8412526040113556504708) (lf 1613893) (lf 9224444023324234498218) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (lf 127555161342116) (lf 15570878660) (lf 139104127590605)) (node (node (lf 5570207763) (lf 105564659515436) (lf 5570207763) (lf 5570207763)) (lf 16040583343) (lf 14698569875) (lf 17114783975)) (node (node (lf 981886983952621714) (lf 1597519) (lf 981886983952621714) (lf 981886983952621714)) (lf 1107989974220062870) (lf 69825498701915) (lf 141304224555201)) (node (lf 12953329809) (lf 106115691372703) (lf 1062977070778040484) (lf 3440961))) (node (node (node (lf 882795696851353733) (lf 11543830572) (lf 882795696851353733) (lf 882795696851353733)) (lf 129204361715875) (lf 1925315) (lf 110620845065368920025317422)) (node (node (lf 1220755) (lf 13087703092) (lf 1220755) (lf 1220755)) (lf 11879686289) (lf 1108007568553951430) (lf 8255135803)) (node (node (lf 121508719763613) (lf 14362001487) (lf 121508719763613) (lf 121508719763613)) (lf 9224227824150620029082) (lf 6510338141) (lf 3383707)) (node (lf 15235080355) (lf 35738356162593) (lf 9076870068535266394310) (lf 3342667))) (node (node (node (lf 774704907479523460) (lf 14362402902) (lf 774704907479523460) (lf 774704907479523460)) (lf 130304007577771) (lf 15906480325) (lf 13577312605488510992432)) (node (node (lf 10256777031044682629126) (lf 117659958689846) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12550856883) (lf 16846135515) (lf 1711436586065690716)) (node (node (lf 6375596055) (lf 126458199326806) (lf 6375596055) (lf 6375596055)) (lf 139101174472885) (lf 1013431976714698912) (lf 3277089)) (node (lf 125905692565667) (lf 1153027620231151776) (lf 7449976939) (lf 3424613))) (node (node (node (lf 1695919) (lf 102265050841116) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 62128917192781) (lf 2056403)) (node (node (lf 1310868) (lf 12483166266) (lf 1310868) (lf 1310868)) (lf 846776247694688404) (lf 139103322218715) (lf 14093884496544365527102)) (node (node (lf 35736342732817) (lf 16912449648) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956091) (lf 15504007331) (lf 3375413)) (node (lf 10846928735012479320070) (lf 1876165) (lf 62129722712109) (lf 3441009)))) (node (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (lf 1400875) (lf 745551) (lf 1135037413930598604)) (node (node (lf 10403094675) (lf 13892943916) (lf 10403094675) (lf 10403094675)) (lf 62125695688749) (lf 14832672917) (lf 16577781943)) (node (node (lf 15944730714125) (lf 15033172035) (lf 15944730714125) (lf 15944730714125)) (lf 11585104751532957909018) (lf 69825364418591) (lf 141304157438144)) (node (lf 8265006124671624773776) (lf 105015911309487) (lf 1062977070777794724) (lf 3178821))) (node (node (node (lf 581639) (lf 12214919222) (lf 581639) (lf 581639)) (lf 1053944579064422562) (lf 5436448837) (lf 131407411994799)) (node (node (lf 10537312389) (lf 123157382692916) (lf 10537312389) (lf 10537312389)) (lf 1466419) (lf 1108007568553853078) (lf 16980599003)) (node (node (lf 8117414157133615939732) (lf 15301640271) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187765) (lf 6510321697) (lf 3260687)) (node (lf 29140078338083) (lf 1441187619047604256) (lf 9076870068535266164902) (lf 3342675))) (node (node (node (lf 647185) (lf 15301927012) (lf 647185) (lf 647185)) (lf 130304812916909) (lf 15906480269) (lf 1007735)) (node (node (lf 12282224791) (lf 12214730806) (lf 12282224791) (lf 12282224791)) (lf 12550824083) (lf 14967070875) (lf 141304224653501)) (node (node (lf 12819112095) (lf 125359358771296) (lf 12819112095) (lf 12819112095)) (lf 103915996946589) (lf 1153045214430625952) (lf 3211559)) (node (lf 15369347237) (lf 565315) (lf 16040960235) (lf 3408231))) (node (node (node (lf 3288604689) (lf 10469629980) (lf 3288604689) (lf 3288604689)) (lf 7449468971) (lf 12396644407632502292496) (lf 1728691)) (node (node (lf 50031738724379) (lf 13087801408) (lf 50031738724379) (lf 50031738724379)) (lf 11437512784544503578662) (lf 15101305037) (lf 141304358887647)) (node (lf 10625756950164884652048) (lf 69823350956079) (lf 59930430972003) (lf 3522869)) (node (lf 15503515811) (lf 13758931077) (lf 62129722662989) (lf 3359091))))) (node (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 8486466157489704943750) (lf 68726792429645)) (node (node (lf 11879587985) (lf 126454307012636) (lf 11879587985) (lf 11879587985)) (lf 12819243183) (lf 1728595) (lf 974935)) (node (node (lf 120409073885339) (lf 125357211287616) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 139103322218653) (lf 9445881521099733975230)) (node (lf 123708011454623) (lf 69823216672815) (lf 13134568226422340206660) (lf 3359035))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318601250) (lf 1695949) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 11543642156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446929) (lf 14765555860) (lf 8389615723)) (node (node (lf 10478164982626875817996) (lf 15436636262) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 103916399648923) (lf 140202833862815) (lf 3285391)) (node (lf 2886000675) (lf 140200551833775) (lf 108203214782563847118798886) (lf 3227975))) (node (node (node (lf 24740957921293) (lf 1105987) (lf 24740957921293) (lf 24740957921293)) (lf 11068262641749675245580) (lf 7315628109) (lf 1144045712428351662)) (node (node (lf 1482901) (lf 139650057355316) (lf 1482901) (lf 1482901)) (lf 3959873587) (lf 6241869907) (lf 16846250171)) (node (node (lf 2214846491) (lf 1695856) (lf 2214846491) (lf 2214846491)) (lf 103916399665309) (lf 123710025212065) (lf 3211543)) (node (lf 55528357404677) (lf 141300197744817) (lf 7584161895) (lf 3318163))) (node (node (node (lf 1302673) (lf 16912449543) (lf 1302673) (lf 1302673)) (lf 8707655931444491223180) (lf 778319) (lf 811059)) (node (node (lf 7896026205551422750854) (lf 13087752250) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 169328347856916) (lf 68725987057755) (lf 1153060609606779068)) (node (node (lf 12819095703) (lf 126459138850916) (lf 12819095703) (lf 12819095703)) (lf 9298023808194401632412) (lf 7181492323) (lf 3326251)) (node (lf 125906229502117) (lf 1630403) (lf 16846282987) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 15637815461) (lf 127557309087940) (lf 139104127639781)) (node (node (lf 1204243) (lf 98967589650476) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 1728659) (lf 8523800631)) (node (node (lf 837756402579759250) (lf 139650862661696) (lf 837756402579759250) (lf 837756402579759250)) (lf 1107989974220161190) (lf 139103053652125) (lf 141304359002337)) (node (lf 106113677893777) (lf 106115691405471) (lf 13134568224772871192612) (lf 3350935))) (node (node (node (lf 11074183301) (lf 10469212167) (lf 11074183301) (lf 11074183301)) (lf 129204227498147) (lf 1794255) (lf 62129856897071)) (node (node (lf 1243008891726479364) (lf 102266661453876) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 106114751783085) (lf 6376054855) (lf 8523833435)) (node (node (lf 121506840682651) (lf 16913031292) (lf 121506840682651) (lf 121506840682651)) (lf 102816351084699) (lf 9371954918371161129118) (lf 3416479)) (node (lf 15235063971) (lf 9371810785588483047582) (lf 131407143526567) (lf 3244363))) (node (node (node (lf 95118293082253) (lf 1105999) (lf 95118293082253) (lf 95118293082253)) (lf 11068532859376786243596) (lf 14832771277) (lf 62129856913489)) (node (node (lf 12147925125) (lf 13087719478) (lf 12147925125) (lf 12147925125)) (lf 12550840499) (lf 6376087579) (lf 1711436586065690716)) (node (node (lf 2080595991) (lf 17047347326) (lf 2080595991) (lf 2080595991)) (lf 139100906021021) (lf 141302345474209) (lf 3391773)) (node (lf 12148056227) (lf 141300197630113) (lf 1908967) (lf 3342691))) (node (node (node (lf 1433735) (lf 94568469331996) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 1827023) (lf 2023635)) (node (node (lf 10738647188) (lf 123157785346106) (lf 10738647188) (lf 10738647188)) (lf 103366241173668) (lf 68725718491165) (lf 14093884496544902529118)) (node (node (lf 35736342749213) (lf 15435956326) (lf 35736342749213) (lf 35736342749213)) (lf 35738356244535) (lf 15772459235) (lf 3522861)) (node (lf 1368103) (lf 1459208065340948484) (lf 1941613) (lf 3342703)))) (node (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (lf 15570616484) (lf 15570960582) (lf 139104127590573)) (node (node (lf 1812127763) (lf 11543273516) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 14832787653) (lf 17114783959)) (node (node (lf 1286173) (lf 1695939) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 69825498701911) (lf 141304291885280)) (node (lf 15100813457) (lf 140200686117047) (lf 8707908163813707907236) (lf 3506497))) (node (node (node (lf 1105927) (lf 12080021511) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 1925339) (lf 110621361578709332567638062)) (node (node (lf 99516339626131) (lf 12080242740) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766673) (lf 999917328870719638) (lf 114248139091603012690067514)) (node (node (lf 121508719730837) (lf 14362992726) (lf 121508719730837) (lf 121508719730837)) (lf 9224227824150619963546) (lf 53332690051105) (lf 3162383)) (node (lf 15235113123) (lf 1441187619047604256) (lf 9076870068535266394278) (lf 3490125))) (node (node (node (lf 918820095555379332) (lf 15033171975) (lf 918820095555379332) (lf 918820095555379332)) (lf 103915460059301) (lf 13758931085) (lf 13577312605488510795824)) (node (node (lf 10671546515) (lf 123157516910646) (lf 10671546515) (lf 10671546515)) (lf 12282388643) (lf 14832853147) (lf 208915598770268)) (node (node (lf 6375858207) (lf 14362214486) (lf 6375858207) (lf 6375858207)) (lf 106115557073053) (lf 1153045214564941984) (lf 3178789)) (node (lf 125906229436579) (lf 9445602264933595480224) (lf 7315742763) (lf 3457381))) (node (node (node (lf 927837191354318982) (lf 105563585773596) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 53331750395921) (lf 2056371)) (node (node (lf 1269787) (lf 138550948364346) (lf 1269787) (lf 1269787)) (lf 103366241058964) (lf 123709890977949) (lf 14093884494345342271550)) (node (node (lf 53328528777233) (lf 17046683760) (lf 53328528777233) (lf 53328528777233)) (lf 35738356211759) (lf 15772442787) (lf 3391797)) (node (lf 10847144907794593103878) (lf 1613957) (lf 68726792478821) (lf 3457393)))) (node (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (lf 32438747504683) (lf 876623) (lf 1135037413930598572)) (node (node (lf 12013707411) (lf 117659287601196) (lf 12013707411) (lf 12013707411)) (lf 62126769446959) (lf 14765670596) (lf 16577650871)) (node (node (lf 51129237069845) (lf 15033983072) (lf 51129237069845) (lf 51129237069845)) (lf 11585104749883086422042) (lf 105784551419033653416149022) (lf 3162371)) (node (lf 1335331) (lf 105015911309471) (lf 1892455) (lf 3195205))) (node (node (node (lf 1237127) (lf 12482723847) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 6241787981) (lf 140203773485231)) (node (node (lf 12147990677) (lf 125356405981236) (lf 12147990677) (lf 12147990677)) (lf 3691421747) (lf 9076798001593970114710) (lf 16980598971)) (node (node (lf 8117414157133615939724) (lf 15302516836) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187757) (lf 53332555735073) (lf 3293455)) (node (lf 55528357404707) (lf 1441187619047604256) (lf 9076870067985174806694) (lf 3277149))) (node (node (node (lf 647199) (lf 15435874311) (lf 647199) (lf 647199)) (lf 130304812884133) (lf 8707854109071898083468) (lf 974947)) (node (node (lf 14429708439) (lf 138550679928886) (lf 14429708439) (lf 14429708439)) (lf 6863008549520194945170) (lf 14698569883) (lf 141304224522429)) (node (node (lf 14966595743) (lf 126458870415456) (lf 14966595743) (lf 14966595743)) (lf 139100905971885) (lf 1859683) (lf 3227943)) (node (lf 12148056197) (lf 581699) (lf 15906726115) (lf 3424615))) (node (node (node (lf 5436088337) (lf 13892812828) (lf 5436088337) (lf 5436088337)) (lf 4228243495) (lf 15101206733) (lf 1126035161941164210)) (node (node (lf 10404368998033204142098) (lf 12885549120) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437512784544503578646) (lf 16980386013) (lf 141304358756543)) (node (lf 10625756967207516225552) (lf 69823350956063) (lf 57731139264549) (lf 3359031)) (node (lf 12282355879) (lf 15369543813) (lf 62129722662957) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p2301389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27241dc4b53807200ec1804b518b122d3e33186d0969b27041dc4b4b94c22d264ca82e4967713e459d4b4785aa0e2c19a4b45813a2d0e26b81109683065415c83d894830cf45204b3f8d8a19c434a8333066a08c40b286450e112cf60f182168e870014057871f101e1d0a59dc48d09492ce61aa8a18966f0d543734b358ada0fd42e585989667078c58bc3ff0b3129865308b168a431484594c4910969298659485c110f620c444485c9110a15b41fa8a6103c61662598c16d07752cbe1bd83b893db27b43c34b2d93a22c1a595c48d093d2ca644385c711112c9e0e8859490470b9c41188250ee92c962b7859296470fd4590c0c509452c7e1fb8414935b26b458ec3f1093d2c6e20284bc96331a0c3504289810e0a2403b4b178d421a0434286870d12221c4408873162b122c070840509752c4e16082e4962315842c44b0f90261c82586c2a708f6196a585c5cf080d2c2619a84dd0e192c1e35286d0960b27443684b039012206a37bc405152a19e42dd46f58dee197437a4b018d620c6a57fc6610cca1bca57ec9b505c92bee0c5818d12092be61498289043115460ad855095af0acc56b4af78d1e0e0417f4a8183322a0257ac6650da52bce570807702060e7c19a4ae184522b82578c4e509492bbe1fa859295db18b43294aeb8ce61ba250cc71114312ba620284be95cf04143b54ae58ae21652571c7ad08492b861ce833295bf149c3834add9466216256dc3a3074a01da56cc5250d2e1c1a56bc1cd04212b56116833895a703042868ad189161282537c38d14dd2b3e28b86f2959b0564557c335067205745574acb855a01da564c3a106212b1e0ff839d06192b1633c84a0958702dc1784ac186da0ef255fc47f0ab92af635d86bd08712aee06080ea94c317445304ab98de6281440a4ab787320e6c03b47f1843206a410d47db8fe21f6a55ac38b06212ace0fd8312956307fc03b4aaf851a01da556c1d1042d2aae2b6859295530d7c553c1d305e92a9630b85949547074c54d474f90321d3a550c69907520c4254fc45508a61b8a54ec203042d2a6e1af82ee95331ae4371477792ea25dc35c86170dc51cbe176872f0eed0ede1b783b6952f1b1419d42578676095c19a4a95880a1a6c25d4a1193760f02397c72f14212a4e35286090da129861fa8a6103a20064548c0b5091e128a547c769100929465288a748f331e641e04a8d8d561b4a545c66d0b2915462a8819c95130c44543c66b06692a161a882ee95071fe440e4a818e2a0f6a53fc3f50b3129f60fd82d7062529ee0fd821094f31a2415f89dd05d129de15f82e894eb15842e2858c94e70e5c34c870494af295c00c4a71936a163222ec26304ca117402b4a6f871e01da536c1ff14c7298c1c98a6b8ce20c52534c1fb05ae0c32533c28714cb057403b4a6387260c324cbc2b103fe08623a8c46b08da105a399c7330ea11db63fc876c8fa7265c3e94a6187ea28ec2cc4a5f856201da52ec7f314b720643e941ed843608640d481ec94b3073c1774a5787ca0f9c20a4a5585a20bba529c48d094128ee33c85711476128a528c7d30e5e201451f4a4f8d2e12e24e9c5c9077e1e663cc89d30d4129362e486a08e931d1c40987488ed320643b44a4b914e0acc48549db93b61f4a524c1dd0ba20852523c9930f25291605a80f0948707644514a41859e0bba51fc5c50d4128f62e386a0947702d400c476b891e029a2c5c5610bfe170c127876b0b1528e61fa85d108291dae3b587d590121f52473c8e71082006251bc70f120928d6483819912b928ce0cc80f294631c542ae4a2f8b421bc2516c0c701e1168e2d186f09457208c3784a2982ca0442513c0c70ce20bc23f8c8250fe128961c086f29447018c212873910261eb2510c4370a21287e1f684a2943b0eec4e082fe943714343734a198d721b9250bc4ff094128564e483c094271e5c3e5c7cd0f9528463c983c0941f122c25d4a0d902e1fca505ca050fe1282616980bb05e127ce4f988228fbf20243ef4a0787fe12923c2c7330f090116022826c940b20944114a038d7e19fa500c809100d27fe316865493fb144c37749fb891612e24fcc50d0dd127de414878390121e0a4fac48d0cfd27ce412879093e31ccc3be49ef891612d24f6c825102927ae05a848f094127a60dd821a93cf065c03b49e58e6a121c3fec7fd0cd1278e06682f493c3139436b49df868a1d0606382f68e5b018c396874093bb1ddc4edc72f100a1a824ecc1ef0421275e0e282e493ab06c410449d38e6620324e8c7311035273e16082e6939b09b413481ab0479272e1dd89c98f26205e40c8816938f078417949c5937e200a4e1c8250fb527063c889bf904a1dfa4dec3bb1377201c404879493730014031872110261ce2392c0050e471c9439149b78b1226d63bd89b38ff21f5a4d8c2bf05cd26be3998798935b13e428484389357034417f49a989ea140c21c49a7800a109439188010f5d269627f86e293470d5437247318e621de24d0c6ab0da1267e002872d0e552676368899b8d42266640b8997903220124cac805132720643bb499180c60aac4c7c737101e1dc24c6c2030431262e0d5823b086b10d400c498983e618bc2d349878b8e25824c2c3f5093d260e46a84c111ad26064bf89670b8e25a24bfc5c90b8a25ba4bec8d90b9223724bdc2a30771) (ReplayFast.packedGroup 6 0x1ef240cc6bd1621204e2368af68873214421c478f909e1e3a1f3c04307cd204602089d4880f11b420347b990a21ee201ec46507be00f221cc8490871005e00b8438801b003421c4015802a10e200cc92b0031203e48f8018900324bc00c47ff919e00623fcc8fd00311fde45a80188fc7246c00c47e1924e00623e6c87b00311f1e49180188f8b24cc00c47bd913200623dcc91700311e3e48a8018886710cc00c43e787ce00621f4c3e9003110a6214801887cb0f9400c43eb87d600623b9c78f0ee51d9e3c787668e9b1e3c3a644258f8e1092031c7c700c500163e380048f6f1f1c3e247a98f8e1ea23afc8010ebd1d6e400875a8e8b20043a247a790021e9a35bc8130d6d1e7e4098ae28e43204c390479b90261e7a39bc80f0e6d1dbe3cd876e8cd32064334478990321e2239dc7cd0e751ece3fc87f68e7f1fe43f046b790221ada334c7ff0cd1176e3f185da89131ef4244444b8f72112a39dc7b7089510963d9842480c71cfc03147378e6e018a394c73b00c50016394800495bf0e4456f4a5f807e297a579c2d515e51eb623487ac971b0f8c5c64b098d922c22566c073159928ee1f58a3a93530fac4d446f78d361bda544c2d515112f363428a3c947f1a1451f49898d2226225cdc69517992c462468b9a84d7184c1354b0b8b8a2c4257bc3e716152b8616a8ae0958f0b54563455181121542554c2d1155118e61638af683eb00ec0fa41f7807607da244c3e1091118de23486368c6b11a431a451f88d218e2201c4670a3d0fbe1ee83ee807b00f4201447d88c611f206ac03901a90cde235833694570e84515428988e20a22551c2d115451216235848481cf00fc07349d585162752322c4710c89082602082088a5f11bc297464388e2190a323c4710c8d15e61f585788a6311bc298452d88de14b2203c3e7080d2efe1478bbe968b04cc5a24c1f88de11ac60f4c31890601da617c62d0ac2169a616c3970e260f62615c713185314942ab4c278d3610142da4c25880a105239ec73d00c52c3e0028b0f0e8d28ae34c86c50e19209610082968e431c840024649904a19245154c238102263a610c21d0bde099260fc555127530761c8871698372a3407b8821063a1e363cd878c8f0f20943c34a67810e299a565c2b51595306633385888e3f00140e5871f101e1d5a3fec66705d11f3e41287fc8e5711442ae456b800a15ac395878f0f9d305e1168332982b1b1c1994c13845e06e23a5c2b500ed1c8e00287230e951eb621286350f5a204c3f34c11940a200a607c32d04c5303606e80f29817144c25a40e58d3e03941884c0989aa134438345e78bce1c1c0ff8677061d301e0ed8210980b038425b4c03978e01dc16a803f00820c325e3c8eb178d300616a834b16052ffe16a8b038d8e08c4199477996061de25fec6a5163226643674bfb872e0c525fcc0bd01d52fde2e2890697e71b1c2ee85e317e61c125fac1b5036619fa5f9c6710665146e28e851b14452fc631386528ea71d4c0314bef815203b23a9c737101e1d4a5f6c06900ce0ec259fc63b0e092b7e38986c5167e2b7a25ec46f08d6156a25bc4b70cde12f25f5c2e7139e0afc464475990261d6258dc69b16351fae06880ee8e7b1fac39e4337889e1212198c3370cee0cc25b8c68316e12fa60dd821496072c0c5464be789aa135c19a4be58d0e1a2446a4be391de23e428b88ec97c3013c09c4bc98d4a0afc5e44bdf8d4a1b4a3bec6890d4220343cd877d13612f7606d84b88b2f114c22c859695630c4418780dd15612f6e06c80ea978b1a945e244d389a6134425a49fd8c4e27f25ecc0a901e9297e1ea83db02ce297a5ebc395072601da5eac6750e052f4e15c8a5e8bcf1a64384870708e219dc2f3830f040619121d4c3a7075201da385c4830ab51c26385866b0e112e9640d8ba497a308341e84bcf8c12180c4b44bcd840219042db4bcb8ada16d25e4cbc505cd2f1e4208076978b1de458186d297870fb420c4bc181a2144c25c4bbf8bd208ea5dec1e30b292eee0e6822d04c52ee611681b8976f1a943794809901e1c7c00247a190021e82403c80710121fd25dac6950aea19fa5d9c4bb097a12442974bb185660f4a5d7c45b00ad2eb63558bab89da1b4a3dac7b508492ea624584a2974f0b3c1a282f4974b17bc36b4ba38bde1ba25d0c2bf06012e7e337849e973b14342504b9b89f2138a532c31306220a445324b99894619f417a4b978cf216fa5cac2f3172719f42514b918cd60c3a5c7c7d70b112e362b38569134d2e2e15f82e497131b44541ca0d0cb50abe15b82af00ed263e154898f00c51f5e54187d6970f17ec368477f88aa127a39cc73900c51cd63bf87350f220eea5c2c5610b492e0e06384a097030d545bfc0c705e126d64da82ea96fb19d42504b7b818212825bcc0cd05e12dde34486a096eb036c0534b7381c60c4a5b8c68911c11ebe3d7842496df15842c34b6d81c212ea5b5c36d061d2da62e8859487e70fcc2c94abd8c361baa4d6c6b91266253c55e86bb0cea26b25b3c0e115292d960fd830e8f631efc393c4250e4e1ec25b1c97301a22a5258ec675163926a6339856f13521b8a135c34d046209aa5b0c56d0b9a2c9a4f3c18513cd2d7e07080f296bb03841894b5b8546180c5ab4ab98d560e043478ab90da12d662e6821296af1aac1b786d116ab)) (q (ReplayFast.packedGroup 6 0x1a9c36846318c6218ac5114d73805e085a6b8c1db00a209b413185e3047935be24589849adb170c345862d170930be2e18c2e9ad702a42504d698fae1b5a6b3cb0706f6272a6b2c0c71729358e2088bb387da161a0b5cc7b0cc61692072c4b709762ecc33e816b01c92a6e0ec8a9a9ac303d404d80e69707122c5c14d5b8d5a356a652c1ef04062324347837b15fe0bf22f8c5f11949357e06880f29abb122c24f4c778c5a31ec37a86ad18ed356e3578a229ab3034425b4d578ae619fa6aac0c501e1354e27c84a09aa31abc3774d4f87ee2c82638c47b18e135362ff86549a971af427c86e698c3318444947db8fb616926a4c3990c89351e14a86449a8b07141764d43813e19fa6a0c0c5016a239a69fc0bb1a7b033c4734d379a7a31843098d369a7b1b9437586bb1a6f23ac27c8d369a6b0bcc5ca82d305a234d269dc56d0b7534e633e84a09a6f142462f4d3587fe0f92699c33b06660d040884d3186f234be0b983ba9a5b0a4414987049a530a2c6944c1785b6305a695c2dd020a0cd2694c1b10475349e15f837b05fd34961518d2394ba161a690c1d913bd2ad616a8ab49a3f00f43d387ae9a3b27741734b7b8a022dea68dc0a301cd30c62ab855d0a4e30c268cc4f30a46155a68bc92708a62df268ac6650de1344e16683129a231a7c0708a0e9a1f0b5c16c83e49a1b0fd42cc8d0b8cf2128a50aca150dad34261a988749a0f1bbc50586529a0b18fc3824d03960e283650686549a0326cc40e86d08e9b1b44506865281ff0c6c18e85d701fe1d343da4cff90e20d5c4474cfd85e20bdc16982d103ce33ee0f587bc816f0d7405b82f499f30b341794cf7892a0b4c33f4cf1927233c20a3c3730776051c18e4cf584ee1eb266dc46908ca157c2b68cdb128133ce417887914452a162b7859a8fcb079c542460d87021bc2212c60d084a1f92678c857123a288a677c62b0de11ec63d884f099db0d4c1a8886e99d701fc32d4ce985a61ffa673c56d0b961652672c89b1066225c5114ce3927a248442d8a2299c326ec1dc4cdf892219fa574c69b15d133762b8859a99b71a142d24cd99296005c00680151001335e30d8cd299ab1854669c947002e003400a80189133226444a4cd1911e186c3098c74999f1a244564ccd85820c72665c1790775332665682c71199331e1aa836110ed331616682f099871c4438a8964946f28dc4874cc192ee1c3c4b04cbf88c611a432c4cbd86be0d844374cbb87d20fac33f4cb9929a1c4447f4cb78e2a258265ac71112ed32ce30b86e89963052c0a686f2995f11a423386ee995b0f841f187ce99331ac428c8c9899571ac41c186310de12bae575859a9953189c2db4ca783ca0bda652c5fd0f5d328e1ba86f299430dd46404c9f93e60eea64ec7b30ef5326e316868b0ddd32661c286f2992f282c32a4c958d76183c3744c93948e0b9209dc65506da189c3824115822a04ea633c90118cd323e4e78375191d324652383b898bb003462e4c8f948e0eea646c791140a1bd2645c37d06fe1ca2644c6150c1e31d2643c6b106ea2b3a63ac8b918e932164698017001a00543ff4c838b12297652e865499031ac463d4c7f859a0bba63ec6b106ea0ee44f98c7a959f1a345674c7b8d1618b43784c5f801a317a63cc4730cb531de28a851914452e5e5cb84be98cb00346324c75802e005400687f698cf005c00a800d0ff1226637386bd0dd6186c309890118ce005c44c49f793ee1bc2630c8eb18c11fb603187ed0c6931ce16881d305dd31866338c6095870b4c5614c7188ea288a637c4b70972010c2488493002e0fa2636c513080212da635c5d918d300143b2822498cf1b9c37586bb0d7a186c0064be397c62bfa632c015002e1ef23a4c09701fe1d2406a4c638cf212d2630c6e70dd61aec35e861b18bf005c00a88e698bb005c00a87cc843f087c4dc4c5b8d1e0bf262cc6950c7616d262bc1610142039a62ac34b009e098a629c95d0382314648e893910ae26e2627c29f0be6288a3f5c1ef0fd60c02626c6a5100620344028a05135e205c5db83bb07721b4c0a684c5080601f439687c8989718ec2b985ec97df0afc401880d137e27c448f82e701a22fba624c55d0dfe1552601c2b5055a300a623c2d5045a07340fd81b90cda0c4c18780dd073a01dc15a821097b702d45ed4c458716310e19f8c4185660f4261fc3ff006618741364c3d845a305400b4b0385ba2c0c00a4c33986624ea61dc48f093d30e615f891f05ce264c3c04c378d92138a61ac9650982256a619c4c1126d2dd62b7867e952f0b541d08a9696230b7416d843295ef02d45ba4af384b6096401a4ae385860b143924adf88b211542524acd8d92245c19a4a8785aa0e844eac6c5066524ce3388a8682130b7424780d70212029a497c6d70da213a427786a70f5d16f626b86c90b7a24ae16d8338924f19d425149238cfa129248fc2bf05fd246e15f82fc8b7b1b24219891705ba0ce22dcc5b90cda16f248bc10d0865245633e82db11fb0f9425248cf845208b43dc8076916b00b402b475790121c943ab87af0c0e072a44cc0150ff121ee0398ade90930d2c579483180da2b3200cc8650031203e42c880e900321a440047ff907a1ffa3fcc8450ff11fde41c87f68fc721543f147e190c21f823e6c8310f991f1e42e87c68f8b21b43e247bd906a) (ReplayFast.packedGroup 6 0x2ec61ac8bb09bef15d40fe85b681c7124c07184be9beb0d2c08281409be71c8c6c74df18626059c1874def8d8a0e8438245db8c52088c2ed49b58bfe07144da8dbc9bdb07141754deb8cba1b423edc7db0ca537a62478de70cfa0bca6f3c1cf03be0fa26f2c1bb1a0135a625184a107da13946b485869bc700fc02083129bc306ec1794d018bf634046df4ddf83b6086a5b2c2d716c9377633c84a49bb7123c04d84a488270fe42094dd984060c4a613c603160d27f62028c2713fa12d26ebc68b06fa18cc3784dd583c6086a6e9c451090937460e781df0f89340e2e18d029b9f1f8c52cc2d114b1340e2fd8d029b9b0d1c1784dcb83be0bda6e4c9030546227a6e3c909054622923ebc5fb0fae36fa6e2c4a1093e02ec1f24dc3851a08ea6e0c5e3047536fe2fd8dbd8ac2170c2c44dbb8d1630ba6cac68b1b2936e61ae82f69b6711c423787029b2b18b440a89c31afb15842e185a6876b05ec1da831b034609c44dc4d418a461b0c3834d37903a1ecc40a8a050b8618b457685390ddd337e16b82050625329616b83e697571a945d54b7385b22dca62ec56d03c607441f385ba94d721fc62e430d94d60c32627c6bf0d9233625fdc28d052206e25eac6c30d2e337a52ac46d08de11c434b8bd5097d21060eb8a549013005c4044495892a02742714809802a003421c82df19751c8e35385f70da115fe1f684a68a3b1474471857f0d122104464431585720ac45eb807701ba0c522bfc51d11c62024477857f0e4520fe06c8a448aff1474471857f0d4220344f88803138620fc47b82bf05ca06ec0e2889306b20acc69b871111f223d45fd85610c5a27642d34bfb91e6173c10d48418d021a14343868311e623b447c820301c22fea391c841119104063918100907f2024477857f09da23d42fd883f0dad2fbe0e081c901561d5a420c8eb1082130447680e11b6603cc0ca8bd6907f206c500883e94e32e3c549457d8d2a15f2404c8090afe20fe53886a0901320fc47288e9101a20144f88817101223dc60181c103922fbc17380ab0e4a24bc30385f70f5e13a62748d9497df199457a8ae317dd300e17682e5015602b433282c315ea1c945f7c6d109d213bc6be4a81838a182417286650da120262bf851d11c61c544028a5b101a27c43fe8893038a0b941768667015216242f784ff16fa1b8a3fec35905662a022c6c49f09420fb405487fd0b191e76404879d07dd26664cc8b0696631f4c2c4457d8c820e64382451d907e239465281bb0382072428e88f30b9e313c54e88c9057e350417380ab0e4a2cc447781790afa2a74464883f11d220344d78d3107760f041bb8dba966332940e081c90376147447985cf153a23240e288931a82313c2bf86a1101a26bc6018b3117dd35066278993100a15f62bf86a08a3b32940e28893039207040dd851d107e239447486850b8a36f447786a1101a26bc4f88c030d0a1a8440689af0afa0ee2601c8eb10820db46dc88c91a8208441568c0313ce30326a0c8eb108207fc0fd89e71a8203d26dcc83f11ca23a415f837906ee0b9c05587250e5205d46dc83c09b7b32940e481c1107e23944748179147e20344d789f107760f041b68275098223b46d988c9057e34c417380ab0e4a36ee3948db9854e23d26d9c0e101e2291453480c511cd32966d9857f194936de07a815b01e136ce28e883f11ca0b9417682c3058a02b4404879d0afe1984350880514b616346d5c589088a0fba652c99313ba2014538c6851b5623ca3f4c4a1093e02a41f68a7105d916063af87288afb1a143508803101a270c4d789f1077605bc0ba85650e521c945718db28acb09dc13985a68ac7080c28fc69d061d14762b088f30b9e23d42be856111e6158c32f86670abe20fc47288e90b921a84401880d101626fc50289f10f66159417287e90376160c329865b0c4e09dc14c82a7184e1ca428f821511da1474652457d8afa15fe2e488f48afb11cc2be88f70ac223cc32f86670abe1a8440689f105ce0b9405481bb038a224c2e78419082e0fc41fb840511da15fc25084ff098223ba2bfc5cf11d6210433e848f091a295c62f81fd182515f6331857f0da215f42c08db68aff197c3338821103627c450082e50afe1a826dbc56111e6199c6d5880d100a27c452d881705ca160c6d64db58382072457187211b6702ac17345658cce159417380ab015a1c926d8c2e50cce16326d7c1c10e490aae0e282aa9a9313446048d490e0536b66c286d09b571a84627c68911921a1c4768771880a344239bc37706f21cb439b8771189e139c2758d770f6a0aac6d4c6a70bf21b42627c7370ee21b4c36b86a70d52313c511860b0555369e2fd8b069b4b224c30488f08faf1f5c5834da3854e313e3008c4e9b070b9c6c186d29b4326fc4e183010b52034420084ba9b3f0b4416988e6992f325c3784d9d94b6161a691c5fb1a4527de34785bb0b6a07bc31389f71235366e06084a6974b164c3988ba49b3319bc2514d9789ce365635486d29b2713ac6c8c6010dad363e36986d1088e139c3d74d8d8d4a1e043c188171052362e3698537176d36261dc83c11a620ddc0bd8a229b0f296c5d94d858cc6161a6c1c0a909ca12826c0cc1905c92a0e54186d69aff161c33186ce9afb17dc3d74d7b811210426bcc3ed094935d62f98d749aef0a7c6278a231aeb))) (q (q (ReplayFast.packedGroup 6 0x266274cc6030da1074e167842f00e610c45048dcd148204440e98acd06690a76236846f08e20a7274bc46f08e20db41c08e5d129d06c62368471036e06c42df4e459c8a0bb274ac0bf19893a4e23784710d721a643864e9189163a3e06384a29d1b0b1c17e4e8b98661a5c7424e89891e0fa2743c0c305ed3a16236846f13de30ca312c46f084e11c43124e8381b20c4a731c6851cc63a062dc89429cff07645d34e7d86de332a5a2c2cf00ea01cc2188333066a08ec5a281ab05e939ee1a482f09cf339b44694c0588da11bc6024c6398c616fa73bc1bb07da359273ac17b0e5938f60ed8e3c9ce7076c014826c9ce3076417b4e4b858e392a0e9c1d303ca1ee2736c46d08de39b252ac46d08de11c434086830d0a1a24343894f1286234c49b87091b66295433983070b7d39be25e8c329cdb301461944bd833212f2735c02f0f71317e217843108de109c23886ab0d4a317c515894e9cc71a143448e629cd302441804e678542288a732c0c71a69398e4a1820311a5276e2e289da98b70afc1bd8c5a8c4b0db41b786250e193986384894e9cbf0fd42074e439c861dea6d9c6991b65276e4ed8b0a9cb71bb41d74b9786920bba2accb2f13922c1a09fc4e50cca0b9c05484a6819304fc0a1810501921ee214ec69b172d04c648089431cb60a74480834f045a0734159813104ca185c49f429d913a11c42378e5f129e11ac2ac834f14b222e4730834f0d7e074414e85ef0ba22a2a2acc7150326141c2ac4e61913a2aa449f4e5f872239763888708853b24ec2e3829c9cb70d3c4808e5b127e143435f8c23129e171c37486e70bde185c38a889d12760a7658c81d10c5a244c426846105b6200c4058a050f6619543298299054a0a7423a8c7706da174419981b10425396e1a78a59117204c4554889c98471c446d94aa98b8e1a144ed8df8826315842e3868512022134230834f0d7e0b6c11f822d039a305c159833913aa0db41c58bbb04ca253c46981310bde18b455488b9057e1a84401880b137e270c50287b305fe262437a86550ca605546114afd857e2b566fc8acb838a2bf252ecdf1073a01da495cb1912e50c0e52e8dbc84c30d2c008800b15aa08b41308017159624aa17dc3030cc20bea72cc77b0e6226cc40d8b509caf1e541dc42058d3a0814187468d8d1a22ea5e0cbc10de530f64dd8b1884c300440058ad50696014c1308c3c977307f45dc4e5396ee0afc5a4499993322c623a5c22d0022002c56a834b0e9630f419880531597040c0088acb17752fee35f8a1a8817102c2db84068e9700441308e5714ce0a1c5fd81630e952fee116801100162b541a5813f1256142c00b48498c22394a130c22d0022002c56a834b05b6014c027801714de2b6c2bb892b0d8e058c42483af17f60a5413085ec9caf08b4008800b15aa0d2c16d81cd1776315402980170aee24ac5fd816300ed395630d8613002d394e30c80168267127c09984a29ca317ec2c84e4f87e2142c24f4e4d8dca11643734e4b8702316a724c993102e2bd41734a21885a2882723c4f90a123212722c0ad15c52b561a581070d922c4456a49d587222752567cc11159d29763168a5c9c8726cc5854e41847224aa71fcb710d4137b61608dec9c7b01441364ce985a233a271dc38d046e0cca71cc1df0ffd24ae363892a9c6f08a41314e358d92041c19a4c158bc63052025c18f0096050a719c2d105e12f762498bdc9c63181c717c4eb0dad38b66f8830f03720a341d64dcd817e37323a9c75302f92ee616d8575039a2ee2715cd17189d349e3478d26995307bc6544e29820e0502713c6c70bc60cea61bc107186d389668585929c472bbc1fa8d0a9c4307144554d378d1634da61fc3fd187d35263618d489a3f0f7c68f4c478022311a43dc33f10f50436007810c942f122c50b46258d8a1b043618c5e8b7311b423885b88c3f187c21686249aef0a9c6bb49fd8d3627f261fc02d187d352621b8d488c6311a43184c7188c631c228dc4670a3530c625e8c309a3f119c68f4dfd8cf237f23cec3dd0f3935c60058d7099e721f46794c3d85b630f243dc07110f529966f18a6498bb173462e491585ba2452086c6c90219375615a8c06860b19c418244138ba2104a67fc5d11ba92db634f8b6c816f0b4c05b4af789262bda676ccd5114d20c6033883096e71a7c5b940e38d3e038a66bcced19fd33563098cd69987183c66a4a37998628da625c6c1189531662b98c5898cb22746324c5f91d6317a084c0b50211313e3638c4e9b3f0b3c6cf48b588ae22d2409c0431025101e02184069c3f19ac336828d052a17b270ec3b907820dc40bd87289a67253c0068d329c37030c70cc1df05e5385e6aa8e159b6e039a709c2310671384633882f29c1f0fd42514e0d8c261b9239ac7351235382e5d9849e9c13274436b4e0780ce370e07380f28217042c19c4d33929e005c00a87c496f719bc5bd4161867605846994acd871a0ce40d5823a821b043416e8013001210dc5668dc3067138161e883d906861c5a701c2b9042138061c582d5061d347e28b85151a3d2cf62e88b3c9bff17442c94d3b87ea2c962e88b2495d70ffc2cd8aeb0ade13e4284800c8fbf173469d44bf8fbe20a464043058cfa0c1425f439d85aa07fc1ce830e9bfb127c250803101360faa6fdc67d096937e60e285ff1b79) (ReplayFast.packedGroup 6 0x16fa091c40f129e048c4808e8b0e2612f20e9c33d03a5103e20788cf88da11ac2e88e5e881f048c48089470dda1b2c2078717033224fc2e485fb0a66307c2728bfc90a3031c07a440f881e24dc467893f10a222e424586a5128e244c46982bf13321a6c4a18d91101a20144f888171b052666236846f13dd244e2078c05126d214642881e11cc9233e4a385c91d351896352899c881f12a40918e6f1201048e20788d3024624fc4a385fb1226213423085c90d122e544ce880d100a202c33286630d4e1aa44d78a5b102e1ecc2c38d8d0dae110c1bb83791aee288c67583c08247189433686cb0862109c09181e1119e188c5b448cf82463484475875118bd18965e58c5f11d6189420788d28c4b2f2c4a38b77100a205c40689af0d120ecc365846f08e2048c0f089b916ae0a64151889d119e17bc4ce89990dae1a8c4a784e50e06189438e83bb0a6605b460f4b57965e2d5a467c34510a201cc035842704da099473988cf016e015a62fc40f11a6251c5bb8805102e20344d788030f0e1a24489884d08c21aac163836f028e26746c586d29373103c46989471226213423089b911d61aac163836f18be24fc5e5868916ee2674401880d100a18046d6c787135e205c18e83b9028e1b4c2658d769797251c23684710b82171c5e5894298bf26e447586ab081e234c4a385fb0da2206c5008b949373103c46989b90cca197435486a50d4e253c3128c5f127e36364a385fb081e234c489884d08c217245ca8803101a20144df89af14b6205c17f83b9077636b436b8149054e0a7c2218a2298bf048c4e3c2cf138d26e609182cf1372271c49f4b958b922dda4dcc9470bf61b4441089af0246103c4698d21113a0a8c4dc8b57929e18941dc49b9928e0a8c2fd840f0ab2234a207c123059a103c49f875983c21cde06382f2881f317c09189470bf61b4440d87d50b92031c39b840f12861584680858703760fb45ca473782460b3462f89470d3a0bcc6f289428b7306ec67c440f859a11b423882030b7216fc2e0855f1bc21622091c40f1286048c4698569840605f62e785b8824722e44a3812311d61aac0be893f0bf61b4441089f1135e20543c382c112262134230836f16ae26c45c58147063a0a9c14f80230382024c4dc417d881e250c45c846d08e217342b685b91cc616d40f782030d2a234c4a7837b02fa1cd2207c737081e22e409188eb05821aac4a383b30d9611bc23886850b8e26743508803101a20143c389af13e2205c0a389cf05ca1b4c0118d8d06da0dc42b483c10eb21c74384475982da1394235846f0aa915a64a386031226213423082a71b461ce426387590cd215a40e54d8d9172048c47582c10d56251c0a38913109a11846c5c31d0772132c6d14737824623ac35589470bf6170c29bc6d11036280434286a0881f048c47588b9128e253c1ba8ca10a6e327a091c8b90246253c39b837b06fe234c4a78d8b1286251c2078b07103628046c8440f929e251c2078d8d1b23171c58c4d8d8d4a251c489884d08c2200c4068805140a26bc40b8c9b07821b4c2628da2881f0ecc0b6840f1cd91cde45c8123129e1a944a38737193e31ec4a18d8b11a61a3c6b387350bf607bc5bd893e9b17251c23682030d3a1f7c2dc893f0b823a6a646c9af07751cde45c81230a6f05f4469894f0d4a251c39b85fb0a6e24fc5ef8815140a31ec4a1820316f717342dc47378d4a251c5838815140a31ec4a182030b7217044cc453789ca05b44a78947122621342308601183e05cc0bd853709ce368c3188c8d077105f60b6894f0d4a05f439b86d309ca307a39bc68f0d4a251c40a8821137e28144d789f112361bc45978b8b13620a041538eac881f1b2c235846f0e32156a0bec94f0d1e1a946c6891b03de3a044018805140a205c6c5412388de11c451588d30d1211c42378a2b11a6103c0478737024626c43ba8993137e20147524123928e11c42378a2b11a63a9c207808f0e6e0eec6c882a3113a0a7c153812302fa205441089bf13e23ab45c5417d928e234c75383bb1b220a7c1538913109a118436986d70d52368c0b9817d1491048e054816d085e10c421384e5024629ac082834b0279292635087518b821d4239bc94711a63a9c6c882a3113a0a7c1538299057e244c426846106f2189439c86810d2a3a8c4a18803101a171c4df89f11ca626c40118a491d421c82207c94708e211bc51588d31d4e3644151889d053e0a9c14c82bf12262134230842f0862109c754840f1006203440289bf13e2205c5c589b100463ab41bc86250e6e1ce434a893b14920c040d0872101562dea524c0231226213403a80910e42067c0e08209149224fa756c0231226213423083bb123e246c04881491d5706844dc440f928e11b423586a10b82171c4a185c9081e2ee449f83f90f7105f6401880d100a26fc4f88817123e26c40a4817c9d5311c42378a2b0d12234a753c8d30f221e544df8a010d123a8c3128ea5923607bc740c9470d4217042e38e809d47251c3408695147a250a6c8c94707661b2c217843108de109c23883b907820db41bb83790c4a1c2434a871d128614cc2e38b77101a20144f88817136205f40ba8b7b96f629aa0bec9471aea244c42684610e5a1cf43aa817d09d2048c6c887b49d4306841804267805a099a74fc6011d3b13bc36b4e9b8bf6)) (q (ReplayFast.packedGroup 6 0xb6c5da446d819611ae1fe84a688c3143405b823110dd10c62bf858e885f31745ac442783b60852209c34f17f5103e24f803109410ef62fd874c876f022c10c43b19746161a182c09f05b61ffa177c4db0cfd08f65e282e483a71984098cc930781048e1fa84a681c7222c28584fb19b102de28684f90a1229aa03ac375077501ce16a8312808b0114091894b14aa1a0c344894f11a61c3c7364045808a2922035c34d0dd1011640689af128e11ac23780e31202011445c806b0262234c03988eb06de032444e81d3053201d443f8ccb077624ec0b6855480eb0764091894b06be01d405b8d7115461ee20e9c045117220344d780e3120201ac09888d300e6049c47540c98546049a039c1310246252c217807500e6109c62782cf06921ba437381d303b22e9c11e83af06660cd460b825b013a044409580c8847b048c11e894a83a717bc091894b06920b3c213880b0f6610c431081d3129e08f63878e8a83a7251c480889d0546048c2138c4f00ea01cc21886ed075e0ccc6948b7b1286171c4ff41318246252c2188427059a2a6c09888eb189e0d2437482ef03c21882098c9471202048c4a582cd15362274151880d135e200c50283170262074c4a786b91b661c3c49d817910fe0d8474a406b808a22e4071880d135e01aa098c8eb1202251c03a80730dda32841d689430d3a103a093c36f077101ae091894b128e2404213850d09fe21fc49d8179026201ac6278349024d01ae091894b128e01d40358431084e23ac0e98299054622741af81d9139a099402b800b047904c6091894b0a1a21fc48084ff12761b6c09888eb199611bc238836d06ea39820e9c12312960edc1de81d311a504c6091894b0db21b84286887f120213fc49d8179128e049e690889d168a0a8c5604045928e038c480880d135e048c4a5846f08e20c141b683b1026223ac20984e50a1a13fc43f893b02f20f0414c82a3113a011436d8709129e0dec73c40458246252c1a68901127605e439989f108de11c4372871b1d261c344698933171603dc0dd8045024d104e3a8813111d6038c48083050762048c4a58947101a26bc20986e9069e0d3443f889d05460f040b68179183d104e2f78413127604c4475830501c624044a3880b0f66201452d880d13e22c3423686550cb60a0c23a8461119e24fa230c5ef12020ec41b6812312962134230843108de109c238857b0c420d34373871b1d261c34469869506f2250c39c89db0ac21e6c0e483ef0b0d11b648083b106da048c4a5894708de11c4151889d069a1b9c38d8e930e1a234c3378d6b1361104e18280e31202251c40587b31006270c091894b109a1184235846f119e154c49f870f0b92253c1bd837d11a615a44a189db0c5a07046be865503ea0a9c0d8c75f191504c6182836d01c62404091894b02620dd40d888d28763048c4a586b90d7e253c1ba88ea860b038c480880d135e0eec0b6830510fe0c6606080f4860b048c4a583bb02da05e449d84ff183d0a763d3803c82f705ec15383c083a70db41ba81b19d26253a0bec1a3063104c60718901101a27c44e78b13128e26bc40189bf06de0ee4153829f1d59038e091894b01c6253c35c8c230d2e06c461940e382620db44018a05128e01d403986ed02fa24dc07188eb076232044a1820301c20a72071c1310dda05f449b80e311720db440189bf08da11bc1c588d31ab2247a071c123129601d40398431084e0d5452c80e30762313c1678a411a420bc40ef8acd013a1ee2071c12312960d5452c846d08de038c6628e6b18fd05f60be81b1824612f44a5417d895230ca098c17d129e048c4a58131097a39b20bec123129611bc2388e5c8263234c0be8803140a26fc091894b128e04c44758e9708261ac431c8c8103de1bcc0688943053a145a098c66b0ce20ecc091894b128e10bc03a807308620d0c1998335036208ec0098111031604c434d8dc28363048c4a5842f00e631043fe818b022202844dc8c3282fb048c4a580750862109c18281d3122623ac6278343036205f419a833105b62d5c11d417d8246252c1a18427189e10bc039817d06660b6c16e81110f72062c5fc417d82fa048c4a583b3128e10bc03a807308622d5c11d8013026204425abc12312961ff474241b18246252c1a18427189e0ecc4a3842f00ea01cc2188b5718ae0284088818b18822f2c199823b036204c25e5c46d08de37ea5abc12312960d0c2138c4f08da01cc23783350cfa12d468d49b988da11bc25b49138246252c18288d31d2e200c4df89131172247c0688913117220344f889b1015203c24ccc18b1881244e09189131295074e18288d3100626fc0f781d3082623aa489c35514b228243dc85b583be3a1a0e9c803137e0c142da88d303a622e415f81ef08da11bc18080d1096e244a2dac12312960d0c2138c4f08da10bc03a807308e20cc4199867b05b60b7410481110b6a062c5e849138246252c2188d290ffa30ca0e9c123084e313c0e944138246252c1638e9705f90c164a3812312963a4c4a7840f128618b42e38803140a270c20981ef0b4e198c64d812312963a4c4a783050a2f24dc28b893b097b1c5425e430588da11bc07083050621104e207894316ca201452d846d08d60c3c16c82cd0f7222e44898413127d244e4a38df9113a0acc603440f88da11c4101830f0cf6) (ReplayFast.packedGroup 6 0x214c49a880d076a26bc47683bb05aa2daa5b9c29d0d3a39e418582030d3a03042868b9d158a19f45e88df1061e0a5460580768617080c34e80e101ca2dcc6b88a7d17f20f9a14ec4c11d26323414e869f1176255449a8853123222042e281790d4220341da89af11da0eec1e0836d05323a0418582110376255c38d89db1b9217bc6374e819aaa3a02749c29d0d3e101c51c8e6e9d0303c453480b50fc5323614e866f173b03045ce429d968a3a147408c8d168a39e472f85610b8a28fc401880d138626bc260893510a6246444083b502f214741dd82d506da0c3c3a881ef00f216a414e8c8a9d171fc452b4c1f80e6307c1864c8d9d0215ec73c8e73018214346198e61181636dc07a84a116fa2b141fb83f100ee05b433e848d197607fc1ce8751002e38b41b6884d051a0a540dd81ed0bda17042f78c8c9d0b130445d4c8d98660fb42c88c8d0fb13a0673c8b45080e39bc1fcc5d1155a105c20a83f914ae343c06c80f3011219825a2c0e114fa03845228b449cf300fc020806d00de26a403983ac9ce7036405880f09cdf13044a944718cca198c2384e6d869a223a735c3bb0f221e4c502899315fe0b92072c0e101c9250e27c89429cc708740dc4e6181820d8c2868b7d18bd397e2608954876b20344f889cf076a2c4a641c1031905397607080f0888b11143ce4e5987ee00d2564c5e3159139560b680ec9c9f200c4068a05135e1bcc29dc53b07752db633e8adb16d9391662784da948f291c03a4e198fce18da701c1cd04220ab415a80768a37146c64d4c1f82ba307c1d64de583fe08426f0c1cf03be203a6d9c3bb077201f414d87529b2302f4058880e9a23073c0ef87f899bf073c0ef87e2994b02cc06187e2994702f465143b580460b041ba86b1100620343c389af063a01d41da83b891fb0fa447e4ca381d632460c08ca4990f1ac46514c6f8d7e31ba641c1810271317e38d86e697c3003c0828be100ed30de2ba8e1907d5252e1b1894a980b02443a14be584061a742e78a9d043206ec14c82e507720af45b54ba782de05d43944b67869a32ca3d4c7a90ec12cf672282e496531a7466f4b158d7e1b92523ca47162527ce66589f3190d2b9e2468c3695670b5406c8ae695631aec6ab468d8176033c65d465f83a61a3446341d383a62e9c342868911b61a04226c0e11a22291407880c515b62acc3f041d38d12074c22640a7820a029a0e9c20303a61a040708b6683a72c540e986870cba1a044ac82030cbe0e5c6b88b6513520c3c06c80dd18be363433d8b3d0fc60654701898d17a22ac44a9802b0b82189c2fd808d08e61d3258ac689162a113634081d317ca10142e78c2518b2105c2268c850a522ca258ac1d30d721a0458a8711072e15f44d48d591b212c563408b150cbd2d9e189867d16cd2d160708d111aaa0f9a59ec203167a2d1232fc1d30d0e240c4ab865f06da0e8447682030b9e2a7410c81bb05323244589465f8d0e080c0e9865f0d0235c44d4830f16ca036406e867b0fc6317c5e88b3d1baa189c4a98dc9113e17242ff81c519050ed604983b494c702f4103c18901d9074e34386830d022dc4436895b01c236cc0b68207121e080c6b88b73062621344bb82d7085e1f144b681d30422076c45542079ab2081c53147df840630143ef4db38d061a1c4ad8b5f16e11f7e3ef8adb062536466c683d8954303745504d8d84060c5259fc6c1167d362e101831504312e3e5c786d09ae71b1469541e987fe07a42cd4d7184060c326acc195030601da67ac52d0e1133ae06d80f0954b07745524cd986ee0a7c1dc4ca5831201da649c00d002a005c3e34c7f8462312a637c34d0dc931b645086131581317e1018c2300ee19ec623c64117a130ce2868d9a9847378c1d48750955b07ec5564c1f80d206721dac1730769302e0c480f4941b28343684c078d161a3c46d4c0584060c344c68d73109a03aa5fcc0f301e22134017821097af175467a4bd38d721c3c3814bd18b7e204c2db4bcb8c7615cc2df4bc581a231b25dac60f0b352e9e342868712a92e8e3608b7496f717342b68b33168a19fa5abc50915812d161018adb0fbd2c3605b80e296070fb459d41d3838a0a8c0e94af18916393a575c4f91a652b6e16c8ca4959b13f455f4ac9801a005400b87e2958300540068017101d2ade4028817101a27c433a89cf151a02a45784ab18d0e255a557c3ff07f62a8e21c8a6f802a005c1f24a67802a005c532c00d0fc1297e28486151531297620787c494ab0fec30c859c88db142c2364a4985aa2b2250dce5905c927fe27f8d6e93cf0fdc25349cd8d8a0b5433f49b9891a13e44c249b7807e010c25d49a9807e0104186494f8bba10e24a5c9ad1435251e0ee88a4927f0fb449f49438a12319a49fc4e5094d125e33c84970b3524ee16e880e926f101460549138a0235ba022c04514b909860228260920301145e948eb808a3952424c04510911d2e022874a91a701145754315808a0c52404c0451011039602280e4801b01140064015808a0052467c04516050abe02282ae91730114623489d808a31ba00bc045002d21fe0228bd6909b011453343a9808a0ea23fec04515b51ee60228ab68f37011452f4751808a2ac2330c04514c915a602289a88a2f01144f344db808a2aba25ec04514dd01de022807688e326dc172446f8d8a)))) (q (q (q (ReplayFast.packedGroup 6 0x7c0538305130604941bd80c70a7628b45ef803f09ca37a42504305818e122c25184a110a2114c18281350a2213446758bf905a237ec6a783e6860b122c25182f705e2282452c81df0ce226dc1f240a7803e01140538e8513060dec26089590d4a272c357853b12fa2b3c3508b0712a603042e085ef1c4504962608958814f011400f80a7118a3b3445640a7808a007c182837b0952029c4e5892d10ce3b22053c37b014e1a9464f40e381a205b455d40a79292219c49681250182122c57884a11a9e128c07183f512d6029c47b83b5172a25d2053c0a7189e200416d82610aee19fc454869b038a25c45a5c5c51ca527f60ed893780a23962182c48b107a237c182887309da05e45d589cb1042206c40f837f06fa26bc4f88a010f960f0435085c1126e236470783f5164602d451d8ebf0b3124de0bc88d1119a20ec0808a3f0102236c2a0869b126d0c16352848b0182383c46c8305158a366c1fb83f112fa3a5405387ff04c2224454981c50c1220544ce89db140a17044fe88da92fb1a94727853b0d422c1c5ef85850a7a14d4735430589ca2f7c40d8a0112fa1a8200fc01f018e3a8c3cb8045060a0dec51680f501a205b41dd8791137e281417f863917c51e5e063848b094633ac5fc867105a226dc6a783e48e9f26f453043059306122c5168d4f01b633a45fc401f808a007c456883906f60c14438817909820eec45d87910f2a122c4df8a051402353c17d88c1147e22fc1fa8985147637fc27c8c88860b007c5698e84803f0c1400f84c110a624647648125186639841fa889f12a6071472985c912ad0c16569848b003e0dec092817919961cd43c887930f2a00ec4df8a05132628045c589b116ee06ec05485c1060a0bec6868925147e2482182c4a91d91049615f882f10f229845a58803101a26fc4f88c5b1a4e26c40488e92803f0114092898309162b4c43981791a9e007c74a834d11220c1440686a10b823b4405a87ff0e9e23642e28eb711b51d3e75f857114fd0c164d783c105462372092c045130601142458ad310e6353c00f836d06fe0df474a86bf024a02d418287ff066608e47238c5e824b21cc0bc848b09460fd446c8125101a3b44350412590e62344466883b135e27c41e08101054e2372080c7390e5236d459e401f99961e443c98795140a264c50086a10b823b4405482e7003e14d457f401f99961e4c4c982e7058a0b0c0bc8c8f05da1e5c3e5879514021d3c3c88a05119a20ec76785150a3204a4092801f02013b4624584a307ea25f2767ce6b15fe15040dd82e708e602a420b8d0d080a236451f88da9d9b1a941bd8c9f8a761b4c29a853d193e2eda29dc815104228144d7853b176d3b2e2da8a090ffd3b261bd811702f2332c39a87910f261e540f789bf132628046938b8b13622ddc06880910376008c0d080a90b8203b439082150e8e021c06a814503392e162e28b849d8f06ec5c54ec594b228242da87f89d8711a423386f497d30dec401880d137e26bc4f88c5b07722e2c0f7829917d13afe0f18ebe9d83076c0e687fe99d702cc6754e37855a38da73dc349059e296473d8e1b01661ffa71cc1cf1c713afe0e887fe979324340608bc909da21da5e4c0a917912d1605a8b44978326fc5028bc1123d3af62bb86349d771a6c4844eb985f629d44844eb78d361fba75ac2fb12113aa6754874b0ff111861a686bf0cfa12342478eb308c208c4374861b14d53ace1998eb306711fbe2ba863585b6280a23bcc710c6a1eb43f784770e592b3e5308acf1101272e0bc84ed13950bee54a840505f51abe352837b1c9d18c637a86f30d5e18c2759c1630221329e0618ca69d630d841b1888e9a2b0b740828e13002909de13982771a2a0bf2757c2a1077d3ab650289bf080a2c6c17dc0d105f5318e14082fc85f71a6c17d82ff03de199457f86f10a26189c6314dfb8ce237ea754c0b1014d2d5e27c8b569ceb05cc73a49cb93962f7a753c03900760bea598c66316613a9655784a4814f0b740534ea3859e39ea053c0db014d3a8603f87529d2f185c63747ed88d21fb274ac37b06ea2322053c493014d0116022872f18693a4e01181a10e8539560688e549ce7200c5028c80808b0114646c2cd17ca2fe606380f105e6386c01f81cf1bce0f94251432383f62d942b88e2d064606e25f2c0b301cb03640784045808a22f4072869d04062f943508e7317f203646464e739ce632365b58961183f17244ae4be5920a20344d789f117c92fe660f80f281cb01144af80e512c61a946468407147225742e28bf8991b1a7c0708e5d14fa02d4062880e97f33a044b040e5808a257c45e89050e5e101c51c895d0b8a1a844018805140a296c072430b8d420a760dd85c10435039638d8961194237e447788a10d7e31bc1a6861b0c261b9c27c8ac0808b2fe4072869d1cf20c2c022869d0182323406e84c11176173c6058a9d01ea01dc0dd816d073a291c47640e5853a039420384c112b2255451c86a512a617144ab8e818bf62672646c0c101e1039634f80e11cba039453e8a45018a0f9a14ec29d17f31cbc5b9c4c112052d1606287f88e5f1a7c5a2429d96e61cbc14e4b6b84061a742e68c5d15391cbe34e8e790616011626082030d3a220445d817916d61a842e08a9d043206ec14c8a470e5e23b405482d5008a021c07a4b6b9232) (ReplayFast.packedGroup 6 0xeec4d88d5317152d561518b55184d37ee34f8b5c8ad3185c2b48aa4985f194458349838f3e1d740fb47d7935e27c41dc83bb054e0a7c4c141b18b8618b42fd86a5160e1f5c627874d102a0a9c14f84631386281461786f1007606841bd81b09bb71d7c0fa4dd38c2a319255ec5031579321630d8c849b730d8c375414d829a1d4a6dac31b1b07069c0fb450587ba0f8c2c344f7820a04f427b85051a2b345436380149aa7052404c41b1836207d26a6c0df01e5340e1518d4c9953145c07a4c9f8ce615d470d8cba991305d47574c61910a228c022c1d90089317e0eb81eb0031313e3168d02989b145c0754c3583be1f325fdc9a90ea2065c07a4bf794122fbe0ec81cf03be1ef25cbc9bf140a392c65486f095cb075c5724987859e2e5a287c50f130d2fa60ef81cf00312f8e52c82f705e2077c0ec8b6385a61ef2593c6e70d7e318251fc6c9020e2c4419a4a2f8c36319a4c3c6150dd1168e6d48e668adf1e841f744b38c2608c413243058ade1652130c50f01c7186c3744045817e36e200fc01f0966011446383051869011600f890f008a23844b284b312f22534498886b057e098407184ed09d6139c4468c350a7a28bc245896d0b460ddc1b788f9069622ac4eb87310f2a206c59340e384c20afc4a6893110d630d42458a2f12da2f244c388ab01c60dbc47c834b111a2d8c3508a3f0b8225cc5dc8c25152a036c1fb87c496c70afc5e4880d100a27c440b8e4917161b5c39184e917dd038e24580e28b470eec3c88795137e280448f8a3f16c5038e48f80e301a21e5454a8a01147e25ca071c5a30776247c071888c930f1e044df8993102e200c5f4426192ca098427284ed111a03044c34261945e25b415f8965186a2f244558be304c21e4c3ca8993102e28045f4cb8b0dae16143504be3857e2f24455848b1a9e0dbc47c8be3100a28fc4b98bb9152a036c3e24be386de23e41b682bf179222ac4a6893110d6264c40b8b8b1b061b5c39181c903821a8c3548757182e2bc604787c484c3122c6a78ccb077622340b680c115e203b406880db123e1f143c08261102e2a3447c4bc993ae18247044bb58cea1b243638ea4964f34c46d48e671b1128be4368c3509162c8c2e883f51476128c2cc80b503a21f1204cc023123e024404c498795a230d2259c01f0966231c4b284c10f2e256a4beca591412374474387c490b3031451d44b3808a007c470890f12ca12cc44685a3186a0dbc47c888d02f221b42458d4f10b21cc44c98795100a0f045bb82990b8225f405a8e8a92fb122c25183f512da2e544bb4859971626c40dd80a90912128c1f883f51a6625b40928e208b47259466587910f261e5461a89bf13262804245891f171626c45bb80d1037602a42e08a951a1a25cc51f896c8967007c5698c3481330ee41dd891b00fa09cc755401f808a007c482809912c612cc45e830510b2031c6f488d7130e128c1fa82f301ea25740ec816d114218246b344b3803e02644b18905008a235c259895f0b461e444018815165e2ddc583865112c1168e1bd89bf140a247c5db80d10b4612c44a845a389162a52259c857127212cc3ba8803102a26c45bb8b07015217042e285ef1c462572259c6a506f626fc502897d0b46247c5db8dd70d4212cc62645a3857e0dec4df8a050f9e168c62d497d86f626fc5028a2f18b50266022801f11ae25f445e809911de0b1c48280c706f603d4078816d01a228724c3c0c705a60b4470b880e930705bc080416b8c5a270c502816a92fb011400f88d7120a261c477897d17d2260c5bb4acf839a07f410a4abb83fa0f9a4c3c01f120a011446b8abb11062b3c2e08be91307260c2e083f50832261c4af8b351556078c0e88dd30c1e203c0448b57016a376c0764acf857e0dec5bb8e53100620344df89af13e2247c62d83b907760b9c04881a104e605bc03e80ad18a12aee1a7871b17f527de50489b79bc20bda4c1c95d172a25824bec5c10b9e2ddc4af89611006281465046af901e18d616980b305e514ee504880e85f715bc5da409986920b3c52c8a091c36203a00fc099003e029e3cb8b728133011400f88cb11620bec2608bc9057e240c04c836d0702238c2458845094612846a783f507e2139448380a71d52144426b84d516222bdc19d822d07c9029e4868895038a08f204cc90d1206122c5e486a5108623ec25184a11a9e0fb41fa83f109ca241c29d86351d52238c54680a7102a07240e089bf140a026475a4635921a240c352884311f621dc2888bab014e134440a81c903823ab404c89088a7722540e280a685f7007c17d8b72891312346a942fb8916011400f88cb091202a405a80c50ff226c43ba8993137e281440286a10b820bec1c088e30a76085c0fe81b5121229fc5fb453b891607440d789070c6a171475d42fb8b82246c17d81ef1212085c2e281d1120d122600f8ad30916011446584a309420fb427c850918ce1aec6a783f501e236dc48380db022212243fc836d0702238c11c82db067513362b88b26891312a442188fb014e06ec0e481c1038a225409288e30d6214ec04c89090d3610142b989f681330afc2e285610d42200c4df8a050f9e247c3798099099a267c244453b8b82173c35089091ce6242a092c613069a08c41358265056a015a053c2bf05ca1dd43bd89bf140a26cc75c401f808a)) (q (ReplayFast.packedGroup 6 0x74c2e486a1132a273a21cc439002e003400a83e507d2127a50dc489094219bc7744471943611c43338b8e8c1b1ac43064a2f8c2628ba7a5c1bb038a292c10d4253866a094c19d4f49870230e27a3c48d081d2a9e1688aa69e8b027419a4f43868e21da756c6c71d593d0630186d69ddf1a9c2fb86ce8f771e843dd4e898d8e19fa5ebc3ed165510c617682e50152199c218464d8d4a1a0c401880d100a28144d78817176e1bc41dc8b070c9a2f5a739c69b091619fc1688dc49cc715b459a8985166607447444d478eea205473982e482bf154c0af8ef484ef0dec13b451f85aa147a6a0c6991ddd0e16163878d0f0a0bf418d81ef1cc505461c2831d02a21bca5e9cbd31a8e350258ac34316293cfe27483b9077605bc6bb4f3d815a02ac0e985c90bf61a844ce880508e2205c0e08725125d3cee16089d69e7312f460a4f3782f20f025e9c52317a537766ee859a9e6b17247284f1783a60b043558b13139e2eb436881c903821d0c2c18f169b7314346dc4f3384720cca793c7d1140a270c6b684af19350e0e7938f3303a206ec458890703a602a41768993100a0e0a799c02f1e650e0e526890a84fb0e0c18d827d0de13cce05a87f89e5f3cbc3504f31813a027c7094f2f932a0bb2796c42b086e1882795c6bf0dcd3ca63638eb29e4f02ec68843038bfe0c0a792c66f09fe127a791c1fb1c052d463048b509c2b38540784f21807e03c2623c201188d2cc6598899c9e3f1f842e287c69b4b1b4c36b86ab1b49355e3608d569e3b1b0c2714dad8d561a84401880d1b5a2012121c6ab100620344028787135e205c18d81470772090c3684f1b8d561a844ce8803101a1e1c4d7831b028e0ee4121c271048626420aac155123d3c660cb8d59003d3c5e04a87ce85370ddc14d83b88c8b1ae41a6864499ab0d3463786e709f2335278ac2030ac619ec2dd43fd80a20ff477b4e2989f638a2789c34b00a200d461f823104c50c1630883049e23076467c4ef39de60b9a787c1dd05f53c361b78bad1392332a4e8ca8d13a2273a785c1d1042528761638a1c9e1311643114cbb89f6334a287c6b90d320d3c16a83a10a1e325471a8d2b1975363e3d786a91b1d3c1e21f87b09e0b07145c54f0389ca35ba780c3bb1382247a6d7c1c91b5d3bfe424859a9dfb07f40dc40838282020c09e4efb87460ccc147870c9df3124429484b89def076c01a4ef589b214c2779c665170d19161d082d50c893bc615f82c11191330e66189689ddf0e8418745038a06186c54c4eed91de0dbc46b4eeb86de237a322c7050dce302472686e50bba3ba22f4c5e9051e1912774c439002a32ea773cbff0c893b8e49a8ee2945313745144ee58d3228ac5848a289dc724644298a22995f1a645b242cb995e1a944a44221859608845804ee183f206e276fc1cf05e93afe3638ebe9c271b1c7094e45828204f4029804f1c8937d66fa80531a293b763a587e095c71c9457181bd05c9338634185c905463384350427793621dd439889bf140a1e547618ea70d060ee41dd817502de09dc4c84edb8d061724350880d135e27c470781009db3170c7644ed78d7e0d243744dff8bde37fa76ac3f50ba207842cc8d0d0cda19cc2b8868c9da72d5c3734aa3881e127c1f88aa29da322943a58d150fc13b3e448874b1a2a1ffa766c6790aea3712764c62d1a053aee05489b095ff2bfc438834b111d2bfe1a3834510dd146635880f90a322bfc18e47ef8fde3aea75fc5e3067139c633a86bb0d7a39c275dca0305ba0f9a5ebcb0717be111c2628bd69d6b0b3c75a4eb989ce17e630585f90f693ade3638b7494e307145384eb5868e278a607cc0f02713abe364867e9d5b1b245574b978d1e2e5a755c1ef1b7502e605c84a09d53282406788009b8b103c6e240b9893e103c05c83e49b9b0b3c6e649cb86f6272a752c0cf01760062750c0cd05ed29c63048a709d270fd42e8885994fe2164686406b8d7e01aa5b3c6bf16cd3a2e0c28c0c93cf03144f34e8787fe03142534e7b80660f92739c585160d39c6557849e9cdb031400c4e6b818a03d2475c8eb0dd1376628584fb1a2906c634581b083d7030c0f582f2999302cc3e648e591ca1ac466445eb8d3a37622bcc5eb036e15e265dc00d002e32ea6daca590f9932c60a48cb10cca0bfa135c2c70d6236d4725402984d600a40924aa59cf622b22e6c5cd15492d76101869d0ce619dc5ae8bd0829b0eec1dc807d02991ea63d4803c8b470a6c2d1432383a20c8a6c5c69d1b151ace34e86b28bb717d42ed4c238d32308a612c5cf18492f060e98bc088ef11a423b432385ae0c8a716c2d71c59327e3368c9e8607170c181473583a61cd261bc4631d410496216812482d71a2c0b54be186962f825bdc67b186d1f7e34e8b7a8d6717343ef45db8d66176a61cc1d3187113de1a584f693e70dd44f94ca3800e328a701c0111c05363634e8d8c889b1a7c22649db8d0a276a385c1970e1509861b1826089670d342594ab381722aca68ac34b1a29273634c89cc840b0b5c1024e67832a03aa6fec03f1bf9247e0e9891e9237074c48d4b5789fe2d5a524c69914912cfe34a8b3e97971a545e54e6186aa2962727c3511ce133a61668ce89c4317044c68980954b15b45524e17869239b25fbcbf7130d383e1538e0982ea0f026a9c803101a26fc4d789f11a4e) (ReplayFast.packedGroup 6 0x257c29287130d2e21840cc870b1852156c3dc8d49089e150c533424199520d4c1aa853312aa03e44b9869710c2122c06384a1094628843238d49079a03d207cc95519520d44452835512e225bc301833d11e61aac64688db058e0d4c443892510be301c1c080f909da2e3c40a881b0f0e28143ea8519160209f418e86f1044603f423b848b018e128c1f683f512ce26047288241150503e64a0892510be0e0430186ab058e2c1c55c89ed102a208440f80f901f603f43c38a050ede100c580822104fa1f043e187c90446267c3cf873d009213bc15284790e76009c1274e4589ea299a704c6bd0d76299a6f1c2b107a5370e34b87049953282452c85b50fc10946128828504750e561ed83d5072a2402600c48d093630024c1c5ef089b0fb42c8420781b20b641038c22854f24246e382a7053e2504492886110be11344c188db16ee20344d789f11a6204046548966930734146e3478d9282249442f811b8236194635585811019046e355836f058e160441086d30da2111c13c8781137e1e243c8831d06360eec26585d70a7a046c3d842798d561a24350858110421b44369844706de0b1c17e85a30f221e1c18e831b099609e40d385d71305168e1b782c70d120bf417f86ab0da21b4c2238127077609cc328807d029214f44c8875309d2168a2c0c36f058e1a244d787850f1a049c1dd82fd0636051c139807d0b02360a4f6c31d13da1b426bec1071da12ade2fd847089ab19d426a849e928f25bc4bf8e9a89ab10b421588610c8d0fee0e986a30ce60fec4798d771d5a13542e0899d12de17bc30189470b35135633a86731af90fee26a83fb03a619d43398ab70d4217046bec49f1ad711642c944d59ad6135469d8a6689ab19d426a89849ad71a8c33a85ef0bc21b44533882109aa27c46b589ce9aef1b243638a669aa70fd46194835992a0ffc59d800c85f7127c66e82fb091a20d229fc6a110161ecc40288170c0635d44ce86d70cb61aa429f8f0682173ab41ff886103ba0ab415a807702121f842b8822d05b606e410683050b2a2abc12e810a9093212466e4c018cf2123c77f83e894cb1d2c1a583a105aa30046b98e3514c934763698eb90da134164308981195307747494c6b8582074c355899d0c0236b2634c4c70cd130c61bd8d528a17142c1f88d9a98571a546ab4c138b9e085a290c6d70c121b4c35384e903a616140e481c10d421d5c40280ab1c9112460e98491096a1484294801e9797074c16086b10f9d124e24980db09752e3e2768f4095fb0f6c1e981950979087e358831d160203e407d821e959b0b0455dc1d31a3929be08381411c8a0144588415386020bf40a980d48bb309f40118b01063a1bc42ec81a3012631a2517c27d00460e0431c8e4b16021bc404881a118d5288e66c8e9f0fa60de479f47d39aea13a474f8a231aee38222a1c6c10e0e140c2a18c308ecb3bc4172464787ee0fc453745038d823412205ca2906610eae74985d114722ccc0e883e6800b26b4205800509fe1284337870f094e0fc433e8a1b134a177438287030a4e1b9c2f183f7091e2b142818b370692191c1d5806f052223f40e781b88c8f0e9c250866f0cfa378c654450389fe2b14250866f091e129c1fa83f707e219f450d870f134a177432f87050bc61b9c27f84a707ea285c31784890a060fdc1f684a1091e19f456286468cbf17044c08c59157616da323c5ef0d42203440289af14b6191c3fb88bf0b22161c0dd8561037207f4460464786da17bc387864710ba228c661897b120e0e641e28c308c8f16442c381bb038a15843de8efd114918be0e98687117500164d684ff0816129c1f884a10cfa286c1fb83f507da123c5628a1712ee256c4b687c5000a1a1c2e485ad118e1a84406880513e2296c6d881bb038a22ac1178c130bda0a4c0fe86468b5b12842c5c48f092b19f45fc400589fe102c25383f70942123c3e2897710da26b41f8867d1436174c1fa83ed0cde2b1450b85ef0c26178c2ee85ad121e37a4002401d8fa61a82002c8ab033e25b4498886b118e197c002849512e500160e282a31bf2162c3e887d9138627c43b7824913ae3cec6a282c5003a00143b282270c5e09e46be45ad833203d224acefd035306a45e8440b818e26b424a840b118e25dc05484ff0b5a25b44c286790e02183c41ac61508711c061fa81d315de166c2e081bb1e5d16b60e985c90d4220344f889cf11f23514455806b0c3628ba0afc4ff153e2afc23f849f1aba057a205c4ff0e1e26943738503018227ac5668365081610e454f8abf08fe3c946ae81970822106402184070b5a1ff4382440b8e1e183c205816d030a065c074811114922e3c1b687fd107a2114432885d106a1a2415189d2881717742f185df185215742ab848314522a5c5c787010ffa20f443288350082217441c840b15fa2f2c4304b8f8bba1c143388e26959b13fc38789a503322b3421c85dd033213fc615870f0aae149c4f58a731b85140e38784ff0a0628be3098438932b28bc44a47d38fa6161a24ac0a909fe14cc2468985092a3304387896d0b92265406388c6932b127c1f681d30d42203440289f114b6273c2c688f9038a22ac03585ef0b0e199c173449589fe12344c28437085602a44d689a50dce18841af834d129626542918d19103212540c2810e932b25b44bb88c711f2))) (q (q (ReplayFast.packedGroup 6 0x31423544f59d0e27ac3f0440b910e0bec1d98d7709ea102c38c854501f2230417d897103a62504492885f12de3414350873b11b62b847738a2a8a8b03e446082fb12e2074c4a0892510be15141d0896f11b6341439d86a08a8b0bec1d98718881713d417d83b308161bfc38c440b89ea014c4af85451aee218420584dd09b20cd42078b1089eb13d44b7440b94ce233c118840a89eb0bec4b880f9118235dc443805312be074c4a0892510c2217c68286a1101a201439d89af102e236c74f82d515c23cfc28b836d066a2ffc5ed8a67145213cc2ab42fb89ea0bec452834d0d7e014c4af80f91182074c4a0892510be13fc4f5806b19663cac309861b13021c3c533892b12e61234618840f11b622e43f042fb80a6257c07c88c1134a1c3c4b782fb12ce260449589ff901a20144f88a5b08b50bee4d2805312be13fc4f580f9118213d435f8e870fc20b6c2b88d53130a0fd4091848d05f602a40d587010dba3aca4d2c4f50d7e03e44608941124a217c209888713fe25cc4b78a2112ce057e029895f134a183c27f815f15792886670837d144127fe029895f0dda001227ac8f309ea014c4af8b4713fe2d7e2038a38968f03e446081d312ce2604579c9dd1e752af65338569891a261227acabd12e61ae4029895f0e1e229407c88c103a62504492885f12de2bcc30b86130c36259c53384f517a61a64373856911b60d8c350836f110e1f5c4064af3957a25cc35c805312be1c3c4d2456980a6257c2e0856913012af607c88c106ea1ac445282c103a6249442f8d050d422b34401880d0f0e28144f885d98bb22c4a532c90107ad28fe3558e9892ab014c4af871512aa0d6455e8e0894430dfc76d497f86ea0a9a4aac05312be0d645d98abd1c8a1b9a2cec0e116be29b46ac44e78d6228ba185cd5918890a9e35885d880a70c2c4b3805312e228fc286888709ce24244b780f91182074c526880d135e3cdc1538e5e89cf014c4b88a3f09f21424533850d01f22304185896712de074c492886110be29344c08803101a20143c38a0513e2296c22d88a506b20acc3098a19175e25cc47982c10d620b9417381bb0bb209941b6822b1ab20f4222dc9d7038a17fc60c430b80a625c451f84f90a12299c085c60f1a75039624e80f480a703e4460805311e628fc2728a8d104227c458981bb103628040724053947e13944b78053114a180c36b881b1402042c4b780f91182074c52684c112ce25541fa80c11751042e51f84e512de229430186d710362804365853314423c244b780f9118228fc27281d310c2293435080e512ce17040dd83f50f86388a072c96f01f223040e98861149a3a4c4b340538d9628fc29980f91182074c4308053003e0394085845906162884749861c861728fc22c823f10c20d2c3a580b109ce299471b8c830412324403b8139056a023462a8d7d042a1034579410b81ca0c2c2e8821b02161672185c0f91182074c4b78a3f09ca259c12cc5fb0dae206c5008a4c81cb25bc07c88c1037607744b385fb12fe11c2029c96f01f223043658a3f09ca096402981bb03ba076c0e689670fc217ec36b882113e20b9417682bf0152039446d405385660cfc51f853304da014c132845b0a2235dc26b8b471022084212cc2b3067e03e446086cb147e139429985ef08b21b5c6bb825900a6144426b8b4711b60afc185405385660cfc0c589990162014c6074259947e1164299886104b207740ed81cd0c3a16f43f08d1514412ebe1188613056612cc134802b039a2ebc3f08195016a0b7407580a11c25301e1c582d506652ece1ac8e0c80a71d2c4308052974b0d8c4fc4b7997662cea51fca3f0942122c72f4ad986da310255ccdaf0f5d0ade1a18f2a817b0f6c1ea82b7097902c605880bd1db928fe07c88c1147e23cc16080a901f223040e982e71326130440289550d4235bc4c04a3f815228fc46d80f9118225bc0e989b10982264c4aa88051ade29344b34a3f818a02d43f0853301f223044308a2585b6074c0fd8d41003e0e2c53480dd01d224047024a239a0a1a82185c0f91182074c410881b13e2280418582e49423074c4018d470d4121660fd8f0a80a7013c0288053097a1f846bb8d2a8f93062c07a431f85820c7a3e1c0a9018a0bb451d8ba48f830fd442c470b93e23b1a273c8a506962184028804f00a63b443fe8a3e81f31f044b880f90e16257a07cc4e70f8225c41a480f912120b3c3e1817916f2221a3e1c4e70f8225c43e18ed701f2242464688db0f92186c30a896f12ce371c5088b948f931f044b884e70f863b5c3e480c70d7e0b3c50d47c389ce1f044b886bf06920b3c27c85090a1a299c3e180cf01763acc11c87e08f93139c3e089710692323446d868901f2242416786130c1e30544b3836d12de371c4e947c389ce1f0475189708f8325bc07c8909191a236c34484e7059e2504492886110be1f0439d86a11daa26023e0c4e7110e0d1c654473b900a205c40689af144514661b682fe89cf23cc273851912bd1c2e27f8543818e16b228cc0c701f2242464688db0f1a25c427f85ac892b125425044e781f2242464688db11e61e344b8836f098225540638ad30916221c2518ccb07ea1e544b38a01172a25ba23cc6a909ce1b3a23bc6b1144909061c886c50e262b6207cc0f90332214207cc95f0982255407c89730482) (ReplayFast.packedGroup 6 0x2cda007c5c107da161c2e7856100a5001e039806d00860044003803f001e00dc40784c110aa122c50784b7152a1a5c29784d115a235bc05480c71e3e1df441c403782be010443480730d12010c423884f006e0044003803f001e20e415f83fb0d422aec4068805015227c440b80ed031a1f342908a3910b9010627b83b1101a27c4032885d07f60102032c4ff00e6145c091404189ee0ec400284ff10161ecc4028a5b101a27c44018a05137e01cc3448011000e003c29b885500ca2184020854511ce11dc2588638808313fc03985ef00de0fb41f885870abe010425085178152031c28b404180860104337848d129e16fa037c04300822e7c24f84110cf221942398bf10b7d01964018a05101a27c44028a5b0a6e215400284ff10161ecc039806f00da019402185610bb22f1c2a285ef0b0e0fb4208847315da21922a2c6bf0a8a1ba22ecc803140a201416386b108ee12ac334454580e6211c42780370022001c0078ed7068620e461887f88a6f001427f807300de01b40328043007e122c25b8a171aba2a5428980a907da014c23b8561178e161c2f78ed70a2f26c441c43b1900a296c4018a0500e61a24037806d00ca010c0088007007e003c40784c110aa122c50784b7152a19ac34b85130a5e014c436801f09f211dc6ae8d6f178e0fb442e8f1f068615841d844f780e61a2435083fb8b82010c20a83f510ba1724432415f818e3c82039c83d00de01cc18b815f0d3201b41fd83ad13510fee41e815f0d3e13da0afc3fb108a057c27bc855007e130456e43fb907a0ecc73c806500e6010441e803f1a2620e416081d30086308c33d830d1e420db405483fb157617042dd415f800e20f4020803f16da0c4a039c83d00de01b40328bc702be00fc020807282bf20f4036806500de2f1c34e815f06da0e2c3408011001e001c3fc83fb80860044003803f001e03cc0b683bb0f2a28043508a391e3d057e4d4883c81f3171c29b40b192020f62029c05312be02c4484819901ea014c4af80b112120fec38a819909fe155c2898a3108e6255445280f91182074c0548005157e25bc3768e0902be1b8c37389670bde0d0c0e288f305821ac417587750ef628143d986f306da0f6414c89810cb50fee4b7851709ee03e446083fb11b60afc2a28803101a26fc4f889b105ca02a40dd80f911820afc029895f016224240cc81d30fd608422a2c51709ee03e446080b11212014c4af81d30d4217044c0821b147233fc0e884071466036c3f043fb92e2145c27b805312be02c44848199185a25cc4a383fb12cd145e029895f016224240cc8517181a236a28bc51709ca03e4460897110c20afc2a288a51e822f24410896713e20b940dd8e928a8b145c27280f9118225c4058890900a6257c0e98d050d42201440b8a8d17be23cc43d89728a2f03e4460897100a6257c05889090332074c492885f0a2e25cc352854511e60b043c688a51a0a221c46d83811256200c4068787140a27c42ec89ce910f014c4af80b112120664606478d92e2014c4af80b11212066428b878d12e51516029895f016224240cc851712e625c41c78545114a1e363018b071042206c4f88a010f1a3a2c46d478d81f223044308b8b119e24aa2a2c05312be02c448481991885145e38985270aad13de058890910c2240217dc34315fa0f5415c84bc816302c447982fb12e2145c27b89668a2f15ec17d8971016223cc35580f91182074c4b789811d0113de3c688db07f71cbc5af40b192de0bec4b880b1114a0ecc6e3805312be0fec08b80f91182217c27a898112262d7a27ac60303a61a84406880b135e1ecc4bd83c10caa196c0a58283186d02c6029895f07f606341a580b10e9613dc3f080510a02050a1fdc0f905f625c41d9892507f60dac27a836d0a8a236c1d089730c9a145a2a2c3fb07660bec07c836b110e25bc17d854512e1148639184e913622e2c05680ab0a42070427789a689eb25bc4d288db05aa0bec1d980f907f60dac44388b905f625c407c88c11282249442f8517101a20144f888171392139427a89671e7a3bca4e4c81701f2230417d897100a6257c7248bdf015225cc34c8bfa934b0bec4b883b301f20fec1b588870a8b2504492885f0e76145e07c88c103a6288a240c6c50e0a1c1c2408bbf06660cc416e8a288903004c16d840b94520cd21fdc887081622942a283fb11b603e446082fb12e2074c4a0892510c2217c4b7873b0d4217044c084f503a21f021fdc0f91182221c20588a50a8a1204029895f07660bec4b8886105aa26941fd84f506660cd44f582331452145c2ab85e91dca1c624d2c2fb12e203e44608967038a18244c084708a8b120407c88c105f625c4029895f03a6218427284fd1aee151446d82d5066608744b7860305463d04410881b0ede280412486a1119f06ec74989808a8b13944b780f911820bec4b882bf1792259c0e98941124a218442f860305463d0439d8545142a20843508377174e27c42e08b3d09ab06ec3e0448190c20db424089730ffa135427282fb12e225bc2a2c97b13923d0226ac05312be065c2418c4889030bec4b88b5512dd102e07c88c105f625c4029895f03a62494430840b09aa0db427e848112e6193451144818ffa065c2408c4889ab014c4af886109fa135460b846b0fc202d416e8333066a08a40508c4c88d7)) (q (ReplayFast.packedGroup 6 0x8ec185c4c112ad096e5c088c28477122c2b9867e819725d4058897716fe02c460a836d1d7e25bc2f185e1180e237421b85ef1186032c75980c1160e20544df891f01a2399a065c09d0143028473340b185b60b7400c402d847600b44858331071a0314025c92501e900b6485823b016210dc004802d07ee012c08881591e520314065413392c232dc27f8f2a81970cac49186db07a9012e28680cb009500b609983ff006600b430f82b304c504ce2f785e1180e23744ba80c512ee1a94004825b009613943678815137e0c2c33e813286170c2c4618c1512de0db448f80d114c5012e491804b12dd096e21b8b931e5102c611d890b04b602c2185c00b00120b3c75282f518be079430f425b851e3cac12d83c91cd5096e35f828f131a0cca11dc25b0bc60a3c35f800b00120c2c215861b047601c4146846d02220cd44c6c67d081d11ae0e289da8617178c1478f4719a50a3e28484f919a5096e2f1825b051e116465d428f8196178c25383ff08aa187212dc5e30016002412d83ff051e3c24311823b085601c41468111018a2ed44918334851f0ffc2f1861919a61234590425b8bc6187c12a825b187e031477b40b18162334c30e848d164502c622c846a814b242c47a86c50722029405887110e260a3c1858335131719f416d82dd072b353c00c4007800e0e5217dc00705f51676003859c817b001c05e4981800e28923e1c0070f851f0600387c092e7001c6004971800e3c62489c007122525be0038f3892cf001c53748f3800e23ca323c0070c8d257e0038c9092ab001c73d43ab800e0eaa4a7c00715f9143e003850e8173001c05c4887800e221a4a3c0071d2525060038dc490d3001c434492b800e37a21fcc00707f121860038860909f001c4274925800e3562408c00710211ace00386b28d1b001c3464917800e399218ac007062924560038de69203001c687487f800e34d2426c007122d1ff60038b10855f001c15747b9800e24521f2c00707c90fae00383ea8867001c2194751800e295a21ac00708690fa600383e88b7b001c2de4429800e10a2395c00710fd1be6003884c8753001c1d444db800e1ff226ac0070f7112f600387508513001c14443d7800e136a197c00709790ca60038a3a80ef001c03b4327800e262a185c9610bc60c9c18580070032245c00a845908aa30ea193c5e3045a3c243118455098235744ab430b818a0cbc2f1839106161234669845908aa129a185cadf19a618745f38a06851f1c441c886c513aa19c433e82db05ba0064147870d0bba2c8c0628adf0c390a3e4ea82dd05b6006433e8391066205945148133000e032c1ff80330c3e0abc7894241800e2402058c90b07221b145f980b113aa0cc4338867d05b60b74383801914521374065816195be334a058c90b07221b1405887090e0e147c2d540b1800e242c1c880b117e613740b28cd308b2115461d84a7145204ac53240b1800e0e443628933066a1c1416d828f177e09546ac83d6814b001c48588f5068625d419e88c303a60d04444833f0c3e229c1c8816111ba17bc4a2886312520294120896109da1b5c14588210d4227c42e084d51715029648588f5072202941a1833f0d8a255c05884c10e0a25842ee81991e121cac31140a5921623d41c883430d2e255c2608961033202c43378671067e187c68c89851e120294713428b901a20144f88817171626c449781c301562b8a058c7130161029648588f506860cfc30f83910d8a1774052870d0e121a5c3898957016313044b040a591ea0c9c48583410d8a059451480a516ea001c47a890b07221a5c37c852d033202c20b0c90b05aa0a2c185843702c2389a185c343067e1a64311842b02c20c2c54b416185aa1b14194892502c22922492c0a114910a2e145890a861734a4700428b800e0b546a08c15150e34a4145830a91fb001c21a87cd161a030447e45e9800e0ecc34186ed003e10a421984350a66167e5ab84388af3167c2bc451f8b3e17a2029c51f00a5244e73180529213311c02941a98352014a479ce7300a5239e615805291b7304c02948cf9aae014a460cf1500a51fbe3f78052914b2e5c02948879d9a014a43dcdf700a521b65ae805290d3327c02945eb8bd6014a2b1c56300a517362e6805290cb2b3c029486196f6014a42fcb6b00a51dc63b8805290bb2ca402948559562014a427cd8d00a5211e63f8052908b2634029483d9ae2014a41ccb3f00a51f7e3ef8052904b309402948119b16014a359c6b300a51f865e88052840b0814029478d9636014a217c42f00a511be23780528def2ba4029469f9772014a34ecc5d00a515f62be80528d372aac0294695953a014a340cce700a5190e62580528c833164029463d904a014a31dcb9b00a517665b080528b9f2cd402945cb96b2014a2dfc6f700a516ee54a80528403080402941fd83fa014a202c40500a516de32080528b6718ec02945b18c7a014a2bac57500a5080e10180528b5f16cc02945ab8d2a014a2b9c69b00a515b62e780528a8b1a7402945378b96014a290c59f102108262cf82088a2f16fc02944f78b6e014a25bc5bb00a5101e2cf864287f7167c4c043b18b62014a0afc5ab00a501ce2d7805280df15cc029406d8ada014a032c59f080d010e15f89d7038a390a020c099123e00fe0a483ba806f172432c40118e22) (q (ReplayFast.packedGroup 6 0x7ec18a87f084db19d435d8b57093d0286020890512c60d640508b57086219d435e8ac10c36127c159845704da07344f58954886324140508b5706b21ba430d8ac10862076c0e689eb101d10c64b08359196625742e486e90bde0acc0e986a1100a296c595800f043510b62e4872f0ac225447938586884f15d4115c54505ae19fa050c90505660d6421686bb0c262e945d98a37045608c4259826903b60734157880f00ae0ce479880a08457258447786b1045509864a88d3b12ba15841308c9b104e20ac334873f095a35b2130c561095612bc33487dd1ad909263588a05179612ac64d422b8c260d640e9822b1326201451e86a10b9a307a115c2c10566074c58981bb04ca0874115892518820db418d878b140228f43508681183d091e1a789f8834b074c2e289dd1a8905162b081d30d42200c40689c3135e27c430b810106e215941dc40418766258c0208145110614340d284130d7e0d3c38d89f90b56091c450842712ba3254480424792c60d3c35f89f90a1a1a7c13086131b22259c56041a583a601040a288830a1a05f440689f111de0b0417289cf037602a42e7895d084e22840d286130c36294c56041a5828a220c477850d0082074c0be82c1101a27c417281bb0b9e257421388a106c60ecc6dc84970e3505f64e486a112ba17044894145808225840e9814511de05d42e6853700da22840be880d034a2bba0bec2c1135e27c4707897b0c2e0b944e78371038606f41234175858225840e98857123a24e44ae89c90b92203456689af13e21f5c05580ad1c1e185c28782e4828b01044b083b303a605d438d814516ae1b6c21888470c862574450821d13920a8c2ff81c5151e09220a2c96103a605f42168437086225744e485c9084e2284636834d028910c603785ab0c1e14dc340869b0bb22ef43208955091e1fba0bec5ab0d7e05f403588a1084e257429b806d0d362ccc4698aae884f25840e989c90bfe071412ac80d100a27c452d843082fb16ac0ba86bf12c2074c42b891d1272069436e880d100a27c452d817d1202257422d87d711420db430d869f18da1234207884c82bf057c2d5867f16120ccc0398255084d2136157884d0669240635f86150a6e01b45998ac111a70abc4fa417d8ad225820bac6bf12c20ecc0e9817d0bde28c445081a5101a202c4d787b302ea2d5c00f85ab027615a62e085c9122625720d2c9c90d4225742e0860f16ae244a0bec6bf12c2074c63786e311422d5c0ba87951402272469d895c82eb0ecc0e9897b06da20e400f404192c2074c51e880d135e15a44698175110601040b78617078223bc1518c6f114105d62868a99145501060e983b3008231bc4508175003d01064b081d3147a20344d78e0f13e2200c50289c30b8e23bc16089cf19422c4c5158023015601044d6817d0d320db41b8870518a2189c0d081a50b4d234e2b481d312c228f440689f1135e171c1d9871b0d7205d44508ba51106383c0a2834d11de0b044e78b13004602ac0dd861702fa0dc44a38c5282fb20344d786170046383c401878707720eec14f811902fa314230bc37302de0eea0a2c961101a26bc35c8ba51106383c4f886e916ae125c4778231150e235c4d88cd91ca6008c05581bb024a12cc46982ad056a314c0a28076892f1ae43748b5712c220344d78ba51106383c4f88857123a24e418b89cf1626008c05580410376125c4ae87d706e6143e1b88c52892f1a6435c86e91e1e234c24b8901174505d60e98961147a201452d880d13e226bc2e3845b054625ec4ae83c102ea09ee0dd8946848f02ac628417582961dbc4f88857123a24e458982ed05ca2e2c47782c3058a235c2878883015a05d409087210e7209ec123450f8a1a143a2b4c1d312c228f44028a5b101a27c42e38a210db6185c450845b12ba183c30a85691581185e2f781d312c228f44028a5b0b8e08fc30b861b12ba31b42b08bd70b0d15e65438579139928862f781d312c228f440587b3100a296c40689f1135e171c51180a914561ae451088ef1626010434c813b1142185c30d895d18da15845bc413b854604ec4bd4a2192c2074c51e8a2b0d7217bc40587b3101a26bc2e38857123a24e42098a211106235c05680ab19b2394c51888a1054606f41e08725174d28c6309834d1da528ae1d98a2583a6007a511c1d312c228f440587b3101a27c42e383b3159a23bc4d888d7003e288634c86451bde228431382a30ca9285e4e4895c940f20144e4ca4d12c126a61b68c3901a20e644d2c92501e526361a1894e92df357c61c43c7878e090449dc0dd06191dfe31681d30c1a0cae6088a3c855f0b6c49d42338ada20420dbc103048106d610188da808320344d78803137e074c42b891d1272235c77680408133037403b403f807e02620b0c0bd129e060c157413385b608cc77040cb85720232052c013045a1d2c759409d88b21dfa016c23f0c3d007647a890b014a00b4065801d0cf20a3c79581330d7e02c40da8019013a130457b8956813b0064426809d02c106d60d781b5036e0ccc1e38210803b02944bb88f5121600b4065828f003a330c246898512d10076147868302661afc05885ef003a0c2a12dc0b10d7e0cd44538ced182e213200ec48b0cfe15ec2b98b9f07f615841f6801c819702c42f784370bc2177c0658cc319da04cc12d81c513b6) (ReplayFast.packedGroup 6 0x19ec2b8801f184634b4104453b808223bc1d9813b1272247442b81bb039a07640ed81dd101e22f44ae81d3003e2c4c3ba8731132626fc3ca881b100a1a8425785c511ae16ac101851785b23a0a27ac041170e2582257c5a30d41068e0d1831e88fb0b440e782f2887b10f41f787bb08f912b6313851682eb1724350899d100a198c52d88170b0e162474f892f004e15ba09dc13b117a031c0ba42eb83fa236a0bac8a100820bac4ae860902e90bae09d88bd03c20bcc33d82eb0933174458b41b7832a03d20bac13b117a05d446b8689036e281a189c19509a906de40b80411256278425041758276323445e40438086078435740eb94da2494075413b914201040e981b711ae04ec4b2801f09320c4c4ae8a9302ea20842a2883d13e22ad439588ef1cce02a46f64313836e235c09d81d3003e0c4c0c18c0c862706dc09d85d111ae074c00f84ad06250e4e1fa8d6f091613941c944ad914206dc09d88d712ca074c00f8a450933010406c80dd046605d44ae85d10627090442c8cff101d05d62e2856114e104ee0db88d7114204ec0ba80d90626217c4ae4313808218240e284710b9225820bac13b036e235c34c8499040629f441e8a4906260e5c1d388ef05b2241440781751946220a24cc13b036e1acc46b413b836e235c450849902761674482413b8766010436589610e3a171c09d4499836e235c34c88a10082019424c849d8c1207142e2847089330fe44ae413b8082180c34c80f9077e1a8c355880d101623bc4d787b305aa0e8409d8c231682241224bc9f11715124e14186368863114c2278418885f0fd44a38a3903a2078c0328751091602d425143938f86128a196cbd5155d06de02088a112c2180c0db895d038a172423841b7808225844508603065a0db415f8939123a215c1c98905085e171c1df80f91576201414586ab0152205c44188ef0dae062c1a084e507a206dc09e442f914214dc48980410c06139436b882113e22e2c216c1bb0b9d0e4e02089610c060db417c81d30d9624e448e885707663bb4151837906ee1c7400f86c5085a01b429b88390b560e4c2728c090dae2b04410870b0b2d10b615185c7077e1cec27a439380821b2c1d9871d12c224e448e88570b5605f4382880d10161cec31389af0f66195c61b83c0865b01044508939123a215c1968393085a070c4b0891b03e2074c15f82ff0c06171c1df8abb05163012216c8a107262e2c4c98805078b25841dfc1d314790e4e02081d312c2180c1c98b8b0e62264c40d88050dae1a842728568872706ec0e285cf12b90e360e986a5176e1bc46d48bdf160e131422387ac865b0afc450878113260b940dd89d712ba26fc401896103a628f42e7418f91060cbc0c7838f071a0d043a5804f072604e45f0832d101e076c62a439391061d2c6c8431580da19fa175c2d105a6203a0f5c4050925028633c859a80870b340f54041808222f44b18043120a02841a4835f11de228417581e112ba0c5446b896101920cde4dd8b94862b010445e82eb17ca3782175c041117a1cdc02088bd12c618d4050835f11420d244778043120a0af416682d111ae3bb4407868912c203243c889bf05fe03446aa40a1808222f452c8a09014226da136c29f06ee0efa021c963008222f41aa8e610086028602088bd018614ea021c041117a258c1aa89f68083258c02080a1008613e435e890512c20984374834311de0b0412485c913722572130c42b086e26e431042498862122211bc60f0a6e1a6a115cb571545010e050804112c609b4323826d07da241445086bb008601bc4b0823711ae213c10185451c0223bc160824912ba38840e285ff0b221f644f882eb0152125c115885505b20e4a124c54504061f7c247842e846f25841f6823707ea257211bc2bf038a17242ff8acb0b21010e13688a1046e010c46b42378d760fb4482872f12a2092424e8261062a1b7c51b8cb71a76257411b8df91e4e301c35888ee846f25746fc8f2701ca1ac4492823711dd0c5624e82610d762c5437288ef066e0c521c9c95504210cde397806514710c56397895107da25740e280e514ea24941e2831512ca1ac4793896084c317742f186db0dc2001c6db892504820e4c0ff829684931cbc4a886bb120a258413085ef0c1e17742f1895d0ac237e43e882490dce29cc1a1896511de1ac42164249920a28dc36e8c07049223ba130c6bb120a074c37486e3068628dc47786b105820982021c6bb11422414021833712c21ba43718343146e1dfc47743379142010c257431580e218fc6e18cf484db2284482826d062a2d5c24c88d7066e010c256433791420cdc1b68b5704da126446b89610c861724085895c8c870afc0e986a1100620344df89f112360b940f7850f8376236a19bc26d0932235c15f81d3066e1a8440689f113ae0b9413d895c808717bc307804312b912be5ab84ad9a76257402185ff12c10cde2e08419066e2d0415c80890dbe0f4224cc49916ae128c05a80c5101e15dc16b867f095a0e4c18489a4895b29a406e80e904820f4436f83d88933126424bc0f50cde19f44928195072612f218ac9051142258424b88d7093e19e4337848f091625441d589e7094e25744078b65062a26041cb856d11de25946fc86b11e4d125e24f848f0cf2125c2e483ab12b9125e15f8457894e10c60548aba862b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ec4f78169018e2b44244852f09fd0e162ba81fd070916b64a680c70912190449a84c10b591906202848b0c8219aa2d6c4ff0b5919ae32384a28c87190c00288b706aa18dc32bc22b0ca313fc373463786aa107c20e841b00c2017c02e86368c87001445b8355083e107420d806100be017427a863789823b8c0638b811412122c17b84a3035a2552318c1990ab9139e34784e682eb17ec0ba426b870209aa13ec6b104f9054635881508c1b052c6584461847e1182065c1950195178e347860c88ef1a3c23b45bf89f62b9a2cbc06912e114ce2998716833b14cc0ce45118a6614422b7c5330e35156e299871c890b14cc242452f8a6614ba296c5330a59007e2ad801e8aab155400f45578aae007a2a9c553003d15762ae801e832f065c00f419b8336007a0c2c185003d061e0c3801e8a9f153c00f44f389e6007a0ccc199003d152e2a5801e8a9b153400f44838906007a2a3c547003d15262a4801e8a4f149c00f45238a46007a292c525003d13f627e801e88ff11fc00f45018a02007a0c6c18d003d06460c8801e8a0f141c00f44ff89fe007a2b4c70f003d14ee389801e8327064c00f44f58e2a007a11bc60f15dd0016002817d00da13d41fa83ab0a1213e411b801489eb05f400284d58ada244a1ebc017002a00343c74005800a007c0be856d09aa234427a88ff0a7623a41b783d71cfa21f42608ad312690f5e0be8791137e246c48f84c103de0f5a29dc93d03a614ec002801f09ea05f451285ab127a203440289f114b625142e4845b113605842608935080a2094248864689eb24f40be81d309ea23a41a183b30ada11a423189450b922934401880b140a1ecc65f8653053217fc4c68219113632e41008ec3124a2b6227ac93d03a614ec002801f127a05f42b6880d13e23cec44d82b3098224d410d8573104a07ac432895489ab05f42b68811127a074c26a88e909ea14ee526894489eb05f42b6880d13e22c4c0dd869489ab0014512817d0742126616a856287af03442df89348347201c3294005800a05f42b681a310221c540cc88d1146603d417d80d101523d2447441a391fe001449e817d09fe0f5c33785450942234405482bf1046068a1ebc4ff13ce27ac3c788ff1222106c02f805d1096119c0e989450b922c644018a050c62068c1b68b6511a108ae33a86bb0d7a08aa1e2c25d10c90e162b98405096d0ca60ee8680855f119c23484630d4a341a133c5fb0ac21f6a0bec17d0ac224f42af846908c60fd44a285c7179a202c3d98dff0ca5082658282e4840f078c24c417d83a625142e3817d1386200c51e41a386f63b0a0c7c0f715dd05f623284690b490586309884682b73934373861315d504f61c088a48173143405c413b85b61fe209ccab90849047e19f8160820b0e041c240f787ea0ca2022c2b5055a01da020cde51249007e4b0801f12ba1724020401f8276007c48282b3008707742e8821a808301044b080431106011447786ab003e241409d823f127224740be86a1133a200c40688050bf618042f9878713e2205c36984e90f5e1d6c07b88bd018e393a07bc6ab1626273c056811f0346072a022c01f120a04ec02288bd03b22902022c01f120a04ec19f804501ee0e2c16a8105027201dc25e866b15c104e60ad81591511041600f8195120903de46b8045003e241409d833f05660104365894f030624940ca83c904520cc407b8993100a0f1431e85b70e2d03de09d8229003e241419f82bf00860acc4d882e5015206ec71b845d116a00240888b4309be1292022c01f120a04ec19f82b3129e007c482813b067e0acc1e8801f120a01043658c1c808704ec00f890506ae045c159804115f601144cc88bd06da063c47786ab0582010c0548d91139e07343ba87310f0e206c18d8c211341010e16080410d560db409d8357047e247442b8043009e1354395896511ae0414272813d01ee058c4f6831d00ee17bc3c5828d0e6209940dd8b12820b0b0435581d3151a274411e8815137e1e1c5028a2e80870b0435581430272139460d401f8276010436583b30086081c45e81d3003e1b1410480c1069604140ed80511e26320c71b82b500ed041609d834b0e960abc40781051bb2020e04183d70279082610388bd0082258409d8939123a215c441820912ba08360ee89468413074c2fd85c91e7a26743328aba840f010c690813a807f0afc0e986a11ca62aec401880d137e26bc01f82fe822b03645244043822a201440b8042822b05f429d811482fb074c34286870d1222f44a888d7059a03842f54115928e285a021c0410d9614ec47786ab076624e442b86d10da617bc27289610e3a13d44ae8207008617042e3817d0ca21a5446b40438a76010447786ab0da217bc27a895d040e045402142078d0a1a0208ac13b056a0ab403b82990a7623bc1d986a1101a26bc09383b911ae0db406e830d041a0822021c04111de1aac27a895d0a76086c29b82110d0a25840208a3d101a26bc4018787137e0ecc00f88ef0d5613d44ae8d750da6139436884470bde14ec09d8939123a215c0f7856914f607fc133804300f2019c45e82c1159a31ac0a380a906e21f4c67888830986257c02782070229099e1d98685003e29ec34c813b18460ea433d867705b21c142cd880f0a3e099a2b4c8ef11ae3bb4746420995161a042ca86850ce6) (ReplayFast.packedGroup 6 0xf623dbc5f91c5d1b661668aa0871f155c227801e84a32bb45058c8082b305641c78241129d056616783d307aa090441881590d8e0cc45208a5904a1133e06180f488071cac0cd800681fb0b1c358826b063a1d8426787b7080503ee07d80fd0db11f661e983d5030e09023ebc37519c1175e1cd824086e70dcc697442586de1a2416386ab0f221e4c3ca8787102e280418d84e90da628f45bb85d7088e1714212428d844a1d8c3af8d8282bb057414647398b122c2c2af87388c3b10ac21b861c89a715cc20284d28fa71a0c5db47bb830e066c03b47b58e2a2e523d8c5690ca11c662a287188f5f1a245988b768f5b18244ed4713858e1a24350836f101a26bc09383bb00fa1c4a3cfc99b17590a3614680768f1f35d423c8c708eaf2e2c3bd87311366206c5a7858e847b13b411e40bd867e02f41e9819b065d02560e98daf0b060b143e7809505cd1b2622385d508490cae1958c7a81071b2408380828ea7037c297473f87ea14046cd473d891a13cc4c2473b82d214c239cc2cd0a8a19fa038c1111d6601c46e0458b8ae6122c2c5472d86aa0bda394c4eb0a7f0fbc3d083f280231ae40084283910e23ca0a5c3c10296180c402880b102e1ecc6f586550a7e0a0c38747278c26321238ecad113d6385238dc72507791c6606c8d12800b00146c74139800a04e208dc005023500fe002803e895f00142574175800a05d20a2c00502891c5e0028d1c8b0300142c04715800a1cea13cc00504f114fe002853e8517001414545a3800a168a2f8c0050be1087e002821e8e27001478d4243800a090a387c0050fa51c2e0028f3e8ddf00146d645f9800a17e236cc005134d1abe00287d6829b00140a64101800a0402339c005132119760028db28c8300146ad45ad800a39d21dac0050769166e0028ba68b2700143a94519800a263a270c0051c39137e0028df289b3001460144bb800a31da24bc0051b1103fe00280fe88d300146454425800a1092233c0050f611196002872688c700143cf441f800a1ed220ec0050e59106e002873c87ff001439c4063800a018a1f9c0050f5d0ef60028728865b00143ab42ef800a368a165c005125d0abe0028b8c827b04f440142678ba20fca0f3c509094907766338015002e00342f441a38ba21aec35e8aaf0ce6164c36c8e7082fb136417740bb89be138433f406183c2290a02fc19901e60f6406f824080bb078431a4005883e107420d806100be017400286850d0e1a24771877111a1001605d85ad03ce001433c866d034622dc0be857500de10142dd832d1bf9068e1fb83bc800b0b2c49e8005129202ec20f841d0836018402f805d03ce25142fd85c903460abc13384c1116e253477183f703ba16ac5ea848b119e191a1dec1dd19d62fe2196c4d30c8d079e4a282cb127a00144a485fb0b92068c0f388b685970b2c45b83f502fa02ec20f841d0836018402f805d0982209477142cb87ea079e05d841f083a106c030805f00ba13047488ee283bb0b4c168878e817700144a4841f083a106c030805f00ba119c234846308ca02ec29d894d128a1a9434182cb03ba125c683882b116e17bc30185fb0e7e226c6718cdb0fca079c16982d10b360ffc3c740bb800a252420f841d0836018402f805d08d2118c25d894d128a077445b84970a32197434286870d123b8c468848b059a02ec19683bd12790cb624588e700da0cb228cc945092e1a844a281dd116e107c20e841b00c2017c02e880b0f6614642f08ce28a3300144a4846908c617ec2e486528977001423286ed0e3111962328497128911964a28465097600144a48641127a11a423185fb0a3119ae0638643833203d2320c94503ba190225dc41f083a106c030805f00ba1a0c34384bb1299190645b85e183c2245a232c0051292251423285e1126a1a1c24b81dd116e11a423186a11006202c4e187b319b6194c2f786031136079c5b445e1927a00144a489450bf6125c232893508d2118c34385198ca61fd450086a0892f125c2e4893c892f171c0ee88b707af07842e741dd800a252420f841d0836018402f805d02fa19040d185c10b92338c26a806d0b9e2bbc59984e509fa13cc0dd81dd03a20f5c44d878f0bc23d0424787df1042125c46841a388d2118c0d185188c8305f40028949083e107420d806100be01742f785fb19c618de29b855380da2bba28cc1d30d41119628c894484cf00144a4846908ca118c13340bb8946127c06780bb09fa13cc3c783d705a2239a28cc0051292122c23384690a32253435286830dde20a45008b19147a154c2b984b48b17101425a45198d2e27bc28c88b702fa101228cc69713de154c2458a4f01a200144a480c701c22b4446884e509fa13cc3448b7707ae200c40286c1137e205c3838af50a31154e2e384048113155c0448552800b00140be88b70c6e162c27f8b828c6f00140be88b70c8218dc47f46418b1600140be88b7083e107420d806100be0174233846315a6031c3978cf315a22344751817909ca23a42a08a131cf916b626089348b1724d4260800502fa22dc27f85428977149477140058976001445b44bb8b1615b425d458b8cde15cc49a80c70942130427f44bb8b5a12ec49a80c70c8623fc244841f083a106c030805f00ba162c5ce84a10946353c67984ff0c8e27cc6cf8854897716b437684050916)) (q (ReplayFast.packedGroup 6 0xb8411f836b057e24a443180df12ae1fb44bb84b9023616ac47a898b0d8a3bec193800192d22f3c5e489d7038a0b2c277877b0e621d5c3d0841f0eda1e541f7876705360004010822704990c9e29b873d0b9e01b4577867f0bde123c36b8eb309ca279c19344b9801212740328a3912d1037e24580df0d2e15cc4bb849d17be208c4b440df89160ecc36582e1047e0dac4f78bdd0972101406f849d12d2261439e8b2309ca13f45a18cd300322a3472088f48a9b0e8471a43fd890601da1e2c9690912201c2538ac5094217bc1f68a9f0cde123c2c88b0b19a616cc1fb865e842b273c6a288f5069a229a058c1970906007a004c00901622e2a004c27b0162229c15f892910c61a244b480090d421f9447a821512ea217c4d882e5007e25dc05481bb038207241b6825711120ec609c884c84af1d2c1a58d73003201441fe8e2919a608c413183310206011210ac863125200243f288f50162229c10a88890d7e0d343658ba50a1a19340608966842b02c4431892900121f9447a8215114e1a24350880d135e0afc4d882e5007e02a40dd837b19823cdc14c84b3051e2b4418542158d7e3354453400987f6136c00488f501622c4c0dd89cf015224a4431811b12ea0dbc4ab85c1114e0afc3448257042a07bc17e87810f061e2441484c1114e24a443182a70789095e14c804504ae03b40688b4d123d095e26081848013136c4ab83fb0b8225a405888a7057e24a443182f90d3e168c44489b105ca02a405581bb0b0a36bc4c580090032123c0848045042a07bc100807700f2095c427891b01a60ddc1de425792521e0440b84c10906105c2d783b10fde0b2c4ba40098b8200244f383f7086200d420c8927009a1214279854d19a6095c1188c5701ce059c19d45a39316168a31ec48f07ee0fa22d1c34b057e26c417280a9037624dc00c8dd9010637d226dc48b0b820fec1c284050b7610541fb80db003102c645386891326201405889570d42170424584db07f615cc20285bb03d62c7c06f8019008a219226dc7c107ea075445e84a284ef07bc129c0d1109d02c64c988050982229c34486a104ee0f144ba82f9114e12a44c9880509821a24350827712ee218c398881b0f2a1dd44df89290b4623d426d82530d8a170415f88b50eee1a7c1b688bd016218f43f5821489b7315c12b819709b622d431e425393161b1414c83b907820db40b6825318ae095e07688bd116a1a7a058c1db0162095a31ec197030a01dc02285b7045218f245ec0b51cd922d62e0842f07f51dde39887950eea26fc48f891b01a60ee41dd827300fa19ca1e2c5c10d96330427f874f04561ddc37386e313ce00641fd83c484ef13043ba8a05137e229c344837b1a4e12c45db847712ea23d427f827700d51fb61bd87ed065e22940608840914b0afc45247ed86f60afc4948863007e1fb40548841114b3c14172827b12d121063ba8731137e1e5448f8e5507751fb615f837b0d1230e417380d309621dd439889bf140a1e5448d86f30dea322435685a105021fb213bcced091a294c5ce80a904ee0cba2cdc7250b3519366618f0519d918362e88d0c865f130419788710c1a193443b8a61100620344df8787140a26bc42088a50e9e30d2452c37b105e261c43a8e4b08ee178c140814c90830dec41781cf14b2261c65e88750cba1ac416381468e9f13fc4f5464d865e21c4306863386aa282473087cd186a030c396460d9116298440288170d4a0cbc2608b070c1a21dc4448871170e180c4428cd719fa21040618cc88c1b298440689af100628144df86a5105e21e4344837b0c9a2cbc3a786f10c66183403e8592865f20bc43c84c114c22294445832f10be21da197c1990d1229844018787140a20344f88805102e22d415f82e7160e02a445b886f05660cfc1e881b7065d22de3018888916b0afc417887910ea0e0458989cf13422c0412282a6914b22243658a61100a296c40689af1006281426086ed09fe27ac452887706f625ec43788b5105601ac23088850bde103c24f85c911fa0fb45b7869e916b21dc1bd882f10ea33640a68476914b066427a855705f6144c23b88749143228419e8f4291433424471489b8562249241ac0cf106901c600a801700e1221e06880f09107027c7a2487d930e21f44718e610e5a282469e459580da165243ec34906aa238a42fc803140a26fc352868306f6316c378864d0b4200fa201c4f5080511c6304847090b32764180485794b636c20adc9ad02b61b92238c1c508e1213e0e98ba088b7172422d484d83a61a844ce88050cca198c52d88171576161c36b80ab08861e72425c80d100a27c440b84d88273181c2fb85fb03a616143508805102e13a409c82c501562aea423c1d3126205d44bb48398b922ada418c5d114fd1a762a282030fbe14dc247869d042d20ae74b8b670ade13fa3ecc0131281100e20187d8904f07841fa806d0b31208e27289848c9711cc3258d6281af323406b481188c6386206bc8e116e2208c48785e112da20446e8897d018e24c44358a2d01ae27ac07a81350b2e22340ce84ff12f21ed44bb4823818e20446e88a2d01b603d44ad84c103312046063892b0c6a0bcc1688d4f0f890096013802505d9203e0e28db0900f13fc37146b38d66036442f47e586de00fa0a2c5c50289052e350880d135e052c1dc47db8332) (ReplayFast.packedGroup 6 0x16c0af800909821f8a004c007037608cc0e6821306da0e2c05d821f1cde00242ff82378982227a10fcb0b12da25a412888f081771f4450284c10175084e0ca8b4107a22d9429986df173d057e39584850852113c5cf8b64819708cc2ce8065082220fc0cc848308fe1cac0af854b173e2d9421a84330871016e1cb8699061a2d9406e8435086610a41f482130872128c38880c10a2100ce41f85d10b3a001c105820f0b820fb44aa840d07e2067c0d581cd0066016c1cb8cae80b71674119800703760be402d8195124a1cac13782970c4e39bc342856114ea1f444e185a50b4e07d426087a880b732342ce823301ea02a4060805b01961cac0af83d10a660d0c00484c11176254c44f88ed042b0b044da4033846606643218c0d01ca03042ae855500b614ec29880cb086e1cac03b8407052d00be0328033005e279c32181b70822113c24242138d320e5c2f383d90a5a0662075c0d9016a03aa020c435086610a42888438800f010400380f2831f02d40c741398442087a003c00703fe04e4109400782720104003821104820f0c49d421381ba0c1c5a080768083226c020415f87b230341204139827207fc10a80dd00ee057c06c821303f608cc06284a900ca0f9420884c10905085609c81ff1349084e09c81ff02be24940fd80f301b203840c7c0c50fc5057e49281b7013203ba09cc3c70421048e26084f48177255c4ad8c8111d901e6268852c80c703144004009898216744ab4001800225d403c874f00c6237405d800909fe074c4f3801905ae048c4b48f3b1326201435082150152057a091c4ff13ce15ec091873d01ee330c054870080c702ec1b78009000225d403c84ff00c62b4424489570fda21044bb8cc10c9a2a62031c0bb058200241b7886312521f942e081d30152030445e89cf1112067c3ba8731137e1e5417e8617077232240f7827300c60a643b0821303ee07441fd40bb801200044ba807909fe24a443188f50d7e02ec4038cc102720dec3f6803f12ae170426d8ad1099a22f209cc8f511ba0b54000897500f21afc05d88070ad213fc37483b3027202a425084a70cde123c1f68215101a20144f88a5b031e3a1c1918018831f00240e98969038a203c528818e842b00044ba807909fe074c350812307f6063e71085630df203d209cc8f511ba0b54000897500f213fc35f80bb0dd2074c4f38139101a1a842e0818f02bf00244b483fb1a8a38842b1873105320db472b413993e208541938968817700044ba8079017625a439e8cc2817717bc00089750d7e002411f807909fe074c2bd81c513b6095435085c10176237416a85450406037c310847f07e2106206fc06f0bba08ec3f040bb8af6074c000897500f213fc00485ef038a095435085c113b61afc11f8f0509b61dec4ab89b30fda25dc660874f13ce16ac1e2801908de21ec24d85dd083211fc31040098012237445380df00f2002446e88a7000225d427f81d30d4202ec47a86bf069a01ac16a80e30c26286c45c88bc817720344f88803140a1e1c000897500f213fc0e9892910c60b0458989cf015212245be8ced100e25fc660407980f2174405d80790f8206ec7298392817713042e0800112ea01e44ab848b130a353c14780f7046d01e60e983c112d200044ba83b310c6203440289f114b601e411f81c51e76275c78288f5057a199c16182c511ba1afc05d8889069e104c123856f0bde0e842c78c15004a188421d879c817725a440689f100f23c1446e89d7058a0b0c3338d45038a201452d89af1252218c79b80ad0532267c3d18e211b56203a03cc80d135e00044ba83b3114e002446e813919960db403c88f50d7e0d3416a833519aa2ffc2b7828f0d321ba4676825b091a02ec584857902bd01e640689af0272332c79b82750532002446e89f11252218c1da8617162625dc33981bb14f601e4611867d05b20e5209cc00911ba229c40689f1000225d41d9892910c622241b18257076a273c4bb80a90d7204e212bc50d114e0d8c47a8b270d7e091c16a8ced0a9a15ba09cc9f9091233b2000c92910c6000413d896907de203440289f1102e0ec454086650d4a1aac453800905ca0b9c4bb88f511ba06ec05483a104ae222427681390dad0fbe13d800103a60f0635084c109b6255a1d8c8631252000413d89691502137c36986d1114e00243d084eb11ba0ec406f81d30d42200c402809510ad0ec601283ee84f709ec15f8393864e237213dc27b0002074c1728993100a1a8426085c10726255a041c34b010508360cb818500ed00060008021831a0c62000c00111ba0084106832712d22f3c549849d134225dc10188f50742014a193c72f049b28e403286b2841b008400088dd111224a443188a701be09341068968849b074c350880d13e213640e481c10761089e45e8d0a8043000446e888903a6206c50086a10042037c4534121891e0fa206fc5c1116a1a5441f81db039a0062010c1d31036280435085c110421dbc4f889af116a080c3598695043225a45e781bb053235141278121078100060048001104227c4452400180120084000852512ee2a4c5ef8f0312d1000601083b30d960b84004823f06d62224494886312ae12e43f6811b12ee23d42d5898b0d8a000403683270cfe0e8c247840a800336a427482bf12520002010c0091b52222427483b30d96))) (q (q (ReplayFast.packedGroup 6 0x19d435d86bd0c8e079c632425589fe250411dc63d094d08ce27f880714a633b20ebc1d719f5087e2b68384842f15c44184213991a223a0d8c4050b7606c44f7420f80de3a22105c48f17dd06c60b4852e8357183c6e941a58d4e18a4506413989f22caa024c2c10b92225c4198b191576200c4068805137e1e1c50289f114b6360400384e71121011e0248047058e04e20cbc53b0f760f620aecd951b4d03ae03785ec81d30fdc6bd8e6a819732f4445409989fe021625383ed14a101661018545006a12a461183a90cf60c34484809880170c9c45f8145006a12a400580c5016a1fdc04280dd01d23c8c44780eb02ba15842e280cb032e2d9434c88c700b2231427f8b9f07da230c2ff862d1a49065e24188bf0b8a1584032888f118617fc20883ed01ca161c2aa855d0faa1bfc3fa8ec9118d032e01a84a902ba0194075800b016a032a0aec0eb0016031405a87f7010a0374791888f03f6051419388bf006a12a42a285750fc2230c31385c90bfe340c3f98a5b090615b446d841903761132075c08501ba002c06280b50fee07ec01a84a900ee03ac2a28575040a0a543f040eb828a00d419388bf0016031405a87f7010a037479180c109520b5c61188c700ee03ac02c88c509fe170407481fb000e05741ce84bd115e0d941b68287042206ec0cb83ed093e19d477a86e90aaa17bc461847304a1065e45786b1034a22fa0aec145064e22fc00580c5016a1fdc04280dd1e46223c16b8c23118e01dc0758059118a13fc0fd866d06122e7c1f6815d04220a140dc415d8b8206ec0d5820f14ea0a5c3ea86270fea340c46140858016031405a87f703f60b5c0a28327117e02140798661061a2174611818502ba19b44638f230372223c0dd88c305460c0a005c145064e22fc01a84a9000e03c46db80f501b2065c03b81ff00161fdc16b8c23118e03ac02c88c509fe129c2508ac507da19bc0af839d1c5a0a5445781bb0fc21ac40d2ca751e4e230a02cc56d0362230a005c1451b6e03d40cb807703fe03c406c8327117e00d4254800b00b206ec4aa81db1b32342c253888f073a139427f84fd09e622bc462800d0d56182436a881b0faa2c2c2d887e080b305146db80f5032e01dc0ff818d0066084437c815f081e13f402c8e5882bf19f433784bc828b130401a40eb83fe00d42548af9042e08640dd8299008a0a1c461888f060615143f0867b0ac5032e58f84170fee07ec1db40bb937a1a82042c19701e500d639780eb12a6021405d803503f60b5c6a088ed028a227c4ab82131176073c045c0c719f1021601a82d703f6051444f80bb0d322d940758953000e240c2ba8957054617241194035806a20fc1fb83e4806b255c075895302be204c05d80cb113e17fc10f823b1846022c0fd820b08d622ec5f284110fc602140d2803484770b3416a88bb042623b2045c0bb0d32145c0af80eb043e032c44f881312a6308c6a088ed042622ec66f82110116104210fc0070196372444f890301d6254c0af85c101761a641018517043e158c6a088ed046621a445d862f15e508ce1b687e10c4e340c3fd89af0771087e101867b059a0b543f088bb11da189c79d8c9d1a05032e05d86990196080c28b81450cf60b5c48487e31baa0ea403b80dd1079051605d86990a2e308c6f88dd51e461f8a065c0bb019622ec36c8f23194a3c4208cc19701e9032e08c8685000e240c51e880d13e2057c40985c1017610442418c23057a2aec17280a9037636dc065411982be204c2088119110203042858c0b09090466003890301d6254c3428a3d101a26bc0bd80bb0d3224644298117028a05d447689591492191408c855101e9084e1608ad4834b02a406181a51175057e05d821318460b6416b87e302be308c33d8007040618ec46d884503b60aea109c15f04060edc20c415f80ca1052075c0bb0d321acc03283f88177057c0038903191a22ec05d85c9000102ee0758881000e240c4ad80c1191a22ec341891910a61a844068805029a27c452d88ed0176227c0e284711b02256471585ef048d053616083750d621a0c401880d0f0e28144d783b50de609f40a640bb818202ec559834b0e9603743f1804500a211b40ed8e3d04c638a456440eb81d6323445d40eb81d6057e193895281d7001c481895b0d06246442980010b9203ac3508203101a01d435788ed06da014a08cc2d5000e240c05480c7031e030445d81fb117222046a0889f12b6046402986b306da000467089528233001c48180eb034a1704556895281772924563895b0d0603c40c78a69073e02ec03b40eb907e256c0e986a100ea23b440689af01d6037408c818f01ea05b42cb879900ee0a640ff839d042225546cc411983a61a8403a88ed101a27c44018a051232214c00388b9113e04643cc8dc9000104660cf816d01ea02a417382ed0cca0b140e18dd70b3501d640689f1135e200c3c3807500b604644e740eb81d629a41b683bb02da03ca075c18f01e1032e00380f502da065c3cc80770066372205dc59701e5016e3588375199900ce1568de4805f2c6440587b3101a26bc4018a050c5a1a144bd82a306fa0dfc32c87990caa110403f85f50c82146a004c9dd13ad001e00382330e5e01940758997124a2c7c606875104821fc2003c233000e1704107820b0b3a1744032802f107e00cc20884730196) (ReplayFast.packedGroup 6 0x22440308895136202a40f38ad1113e130427a88070466195c2f783430092224a05fc17702e21462050c03711220afc34480bf114603fc58c8625101a20142f789f1102e0b945ef81bb09ca0fd4050849e81ff02fc451803711220afc2e0842f01ef01b42e78aef037617bc59682e4817f00dc44882bf0d12225c419827b017328443528b190c4a203440285f70c0e27c440b82e517be02542c18c6907e5018601b88910d12225c41980b91152018445180bf11560dec35280f7057e00fc50885c5137e281407f891f176e12c444f40ff891615cc5e040bf80c2228c05c88a901fe224c01b889107661a2444b88330d8a04cc05f84c1021a227c1bc8377114e156c52685fb0b92370c402880b0c4e205c3d9878f0ca502fe05c88a9017e0184451803711221a242808d9b07da229c0a7ca4d0bf61724402899d14b63612099c36d021b02fc03088a301fe224c01b8891112e20cc1b8827b007d03de05f80ff06e2224a05fc833006e224403088a3017222a444b886f0f6a229a030c0bf0e7e21bc030898513d619e41d5406187ea02fc03084fd18ca2c9427280b9115200dc4488689112e20cc2f786d7114e208438a89f10d4228f41be85cf1d8e223a05fc0610172130444f83f5091635bc6a784a301ee0c1c06085c11ad61442030c8a7098610dc21580b9006e2244344862300c2043405f80b9115203fc44980371122225c419871510be21bc45585230b7d043605c88a9006e2244086880d100a26bc40b8d3119b205ec6ba8d9319c9043601b88910d1202fe3508bcd0b82154a030c437085602e4311857b115203fc449803711221a2444b8833111e02fc57f8715147a018205fc0ff11260b3c21b842b0172188c454803711221a2444b8833021a075c17a81330e2a02fc43741338d4228f42e0859482370ddc63140df86f20bfa05cc8a701fe224c35f80b901be223c70b811b0dd206ac30a810d106a075c10b87bc8237053c27c85090db6098206fc14f006e224444b883301be00fc2e085c700da2bbc36d84d481bf053c01b889101fe224c1b6837b115615a435f84c1113e0fd424586971ade2c8c251832d0dbe220c3de40b9829e00dc44888971066228c5ca880d02361b6c05c862108aa037c44781011b3621ba06fc0ff1126053c08d86dd17ed02e608d814f006e22444518b95101a03fc44988971066091c447810110de037c33e82db0171037e4198897006e22444518b95101a03fc449814f0236091c447810110de177c36d86dd0bde201452d89f1100626fc2e486bf182a3afc1b68163123607bc09980df0ac2161c1f68c328267053c07f8893006e0ecc33786fb075e163405c81bb0265091e21b86db0dba0b3c60a8ebf02c6091c3ec811117de3ad2123c48f122a278c088411b81fe224c4198897006e22444518b95101a1afc123811b10dd053e07f88930d7e00dc44888971066104c43788a7029e1b9470b8267114609ae5ca81011019099e07f88930d7e053c37184f90a12098669d8c64829f229c07f8893082621bc01b8891112e20cc13081ab11462e54406811b8202223c70b8bf6820327c44d786af1c1e33641bc810081ff00dc448811b06de0b1c3448791137e0bf4502878701fe229c0a788ab0bc609f4580862b034e08943b1875f04d5053e07f80371122046c3ca8a01114e2e54451806d1066225c04b88a906de0b1c3448791137e0bf40f782ff01a216ac13c86a1029e170427b82670b66319213cc5ab0356053e77c889f09821cf207fc0371122046c344879514020dfa04bc68906de0b1c3c889bf05fe1e545008793102e1e1c3558279063a1b44369814f012e1094265844701fd0e4e355836f058e1a24389899d0c021bba08dc0371122046c447836f07760ab60b68850823700dc44882ad1152225c419811b0fca0d962e388a6855b00dc448889710660d9473e886f055a1f946a9838b84f6228a156c88f019a3ac4156436589fe0d921bfca3d114d0df62e485c707ae228a1b2c8a7006e224444b883306ca223c3f285c90b8e13544514365818e1d3c24a42ad855a0d9417a411583a20452156c88f15860ab21b8cdcd111d0d965cc82d105a60fdc3de431983160c62196c57105b619fa191c2d116c50c26055832c860f00dc44880a9018e1df444742d78d4e1aa41f942c9859239a214bc655052e194a030c0610d010aee0d186e6855b2fbc44741b1891606c214bc0810a310a1627a865085031c441a18e4c84b717bc4028817101a27c458989cf151a06ec05484e51bb900de0038036849b1c843d2875d007a084e2d285a9050207d20f1c1bb0b2900de01a84a9006e0934451411583c61ef201bc25b05aa225401b82030ada158c6a0821906da22ac14c88a70772172461e4037912a084c0e982f91066171408a88ab0d42200c40688051016270c4d789f114b61ecc14288a71b7618b401281bb0382084414c8799077200dc03f837d1bb611a2012c2e51b62360416182c5004a1112142c1ef1b76229a08ac0350952019412d82d50d3204541d08c2316ca03a43de425b84b622a4142832711450a1644986ab0426074c13d899d0bf6229a13dc5c9114d096e01a84c104b509d61b8810084b708ac10982e1112622540e9825b1156229c010886f00ea1a8451e85c90d3a228a12dc5690ca200841b24257891e0b3448a873683cf)) (q (ReplayFast.packedGroup 6 0x1a84528880d100a07144f88a5b0022161c2f7806b17d50ea6260839f11a9098e1318010873f10142b9856d043e07ac58f8750872b0f94251438b806a232a1c2c6ad19dd0dce2fd8723029e2e1c0ba86d708861aa4233435f81521df204dc0f3013603d2154c849002106c64a9896b15a62212040c5610c5a1a3c401880b138628143d98d6d131206c401e80810f561e9c3b985f10ca6195423d82a8853f26fc5028e4b0de207bc256427586be00420bdc17b06e6138414f83bc84e30a8c2e487988487185c13a4147858e0dbc35580970776049c03e8243070a0c6c0a382710ce50e16344878b0f0e1e0c40a84ae847308e4759414d80ea05321bfc4ff06e2038c2f7861303ba161c1f6813886fb1a0c1bd832a85031ff433f40718686286435f83910e220a042408bf31e5619c449984f900e10dc627f86e886d71a145c24365801622b20bfc41b0eaa05fa19fc2bf04790cb61c086d7102a20843c3876f008e093a104c603041107560ea80108647005c006801507cd0c863bc8b12862736a4189431d8aea0faa189c7170d521edc24b43078d22368217dc6030ca90a86638865284cf159c2ed41978a76065c1338706851b066429d83d8850f0ee41508da90cba107427485f91d3a107a103c8b1040e1304344823f0d960a1c410881b135e2804146850109fa13cc1b58c7511860a8c5ad8a4d147a0ee445788bf00da0db431b83ab05ba3052146c68905f50a1e344828d050e1b5c27282fb9186293451e84d5117d0a36146880b0f6620343b788b10d120c1c17d843f0c16110c22488c30546196c0a7824f0b8e10b445f430789920a1c36842fb916220dc4598207118636a423287bf09821c542784207916222ec1038805102e0a342728689116620dc46182a3029617246b788be851b1b5c143c6031185081e34488bb0d420a1c46186a10b82293451e88bf00da081c1c281eb0fed0a1e2e085730b8a10bc45f427f894612841f684e51afd02f605e8010806f0d0c01b427b867e004213cc4e50aad099e293824084c331bc0084217842e24941cc8de2848f0f541ed8bed02ce0a1c03b423786b22b54008423386b20042110cb7f1412031c1688c3505ed069e0d3888b0d5622145c3881b140229820d3c8850766298440689f1034e331c1ac88711e7600420d3c1a71109085e1ea85d707b5069e530880d13e2200c50281a7111a1c4431988711e7600441598bb106260f6a0d3c1a7000e21cc197888107021bb418b84771902144c27a819907aa2fb43cd878c834f001c4398381065e1ac416386890c6621c43bf8a61100620344df8787140a27c431c891b08ee326465585e31e76145431587490642069c14641f5867e0d6447b41e791be075e55288c8836314546a841ab84fe07d20c3c6b1063a088407d41058d6204120bbc1e110fd05c610680f482d7122c4814165806a2352067c5c9019d04ce33a86bb0d7a191c25240ff83a2085a040c62d007a1eac3d380ff15da19540408475083a0e2425d40ff8bea181468f8d5107e5033e0e2859081431b1c16d8f3280c3226c17d40558b8e28144df862d0d120cac332816b05fe2f1437a404b84020862024c48f0916039a008c011114d00de27a8656802301244478061112a031c3218037112200444558061112a0124447804b16fe0cf44498381170222a4352831910de031c2608bab113e20545688a0518f6134c07f40118092223c03088950022012c5bf83cd10a1012e33e81328023018444a8011073201244478061112a031c025401180221b0c3608c650092223c0638d168023012444780110d2e122c6e181710e0e179429486471d1d0046024888f00c22254008823706fa0154050863f0f76033a050c061112a01244478011046e0154050837d0e12151c067c30701e9028605085030c7e19b433785ed046a250202ac061112a0154246852309e6294c3ec85570e123c7406681870512043c19e83d280ab018444a8c650c8e13f423f80a1094e117c03480cd019e0152086c4dd02ca14b2008c049111e004430f810d1e120fd424f867d0eb10436024888f0022187c2ee87050ce21d62008c061112a0d540088b390d72393427c8c650bbe04340b8c697091619fc099c323022b0fdc06784a2821b018444a83550d7208dc32840a18f76155c2ae852707f9012602488ab006e224415f8061112a1a2405088a90e2204341fa8a5f022a1a843be880d015227c459d82e5035631940dd8a84822b0fd435c85c106ca1a6c2d585cf00da06ac08a848d1a862cea086c8a304f6018444a803711220afc34486a10efa200c40680a9137e27c417281bb1b6e03c412080d110b1028601b88910d120284451827b0d421df440280a9102e229c2fd814f127e1b5a050c03711220afc34483f5014206ec17287311326206c40286a10b82043427286d70bde1f0c712410d930a123c08a40a1806e224430680a90efa17043e04049814222a402485c106ca0e2c1fa869b03561cf427c84c11ade227a07fc5730361012605088a9006e224415f8061112a1a2444b8833009213e427f850918ca130435d889f0d421df42458803101a02a44df8787140a27c46a782e509ce06dc4498db700ee03c41a18e3b01b60b6c3de4049806e224415f80ff101a27c44d882e5009202a40dd860c81ff00dc5bb88908093228c05088a9006e) (ReplayFast.packedGroup 6 0x2a6c00842b393be0042157cc4100210a3e45c8010851b2eec008428b95ae0042134c45d002107b611f81ec809f013c008404d809a0042118c231002108be117801084cb08fc311425d84ba004212fc613002108f63088010845b08fc310405180a20042113c22d0021083e1b1801083cb0acc00841e384d200420edc6190021076630d8010839b099400841bf847e0d9a0d9c23f06d106b612f8010832f0d34008417f868a00420bbc1db002105660e68010825307940084123856a004207bc1d9002103961ab801081730d2c00840a386ba0042023c3510021010e35f833280330e842b1400180320e7c18580011186011c00c80a31216010c4bb85ab059e031c49584a30942083c279864680870004461804312ea011c69080c70022271c64680f5179e23740b68d66814700044618047067a0ea200ec33d02b1000600c80470002242c00e897501461b141c880b900320f1205cc5ab0a7615f40cb40a392ee0004485800711ba0afc05180b9160e20844f882e501ca17040008f4b12d1039605185c1003203da05cc0011216001c46e82bf0146170400c80f70002242c00388dd057e006402380e5111225a45e78585002208f434f88bd0c85028e35281d3003224a443186a1133a02e440685ef12d227c429b81e305c9010e05180468033011c00c89750086230c051c3490751010e00c8975003b0004485804700c2048c4ab834302aa1afc18b801d00261ba200cc8b50032230c000890b000e237409480e51112010c342892910c6017614586a08087006446180011216011c0088a4b023e010c00c88c30002242c07288891252218c4b483fb0612028c29d89768033011c11c805d02fe05dc00c417f808e0b3c70d405d811e01744b483fb01ca222409486851252218c35087ad100a071c0df88170e4a0b2a0bbc047059e073c39b4129808e17bc09488c3059e05dc0088bcf00ba386c00c85d115c905de6908046825322d4000890b008e0394444892910c6028c4bb8391025218241848a4b051904a61d8896881470004485800711ba0afc07288890d0a218c3528b190efa200c40280a9015602b440b84e917be139427784a1055e2792023c3b7025205fc0bb88c303a6011c47a80e5111222d4051879f12e9028e0bf88b502ee230c47a82c103a6028c4bb86a11576200c05489bf110e18e2051c8b5076e05541ac80110d7205dc46180a3008e23d426083b112ae25a42458697038a3cec2b0867f0ef61fa44d9828f14ea15dc1f6822682ff0f1402341778146011c1db88f501ca22241d482c906a225d40088bad10361f5406382f3037607844b48bcf161621442b689250796012a051c17f02ee028c522417f835a06cc02383b7042209040c184c106d505de1de867d0032045416f4047876e011c094c00711b9011e1e088c3018e0f0446183b7078e0bcc0dd847d12560b244ba83a906a200440bb8bcf12d223d435582c70d120ecc07288891252218c4a084a309ca13cc32386d5102a208440d8787140a1ccc3ea8b0b11ce25dc1c083c3008e0cb40a8827d025201f40bf43c78782230c23e892b05a6045400c41778782230c0bb83c1018e230a1e1c3c3076d0f061db83c1078702a432143c191ea039416383b705ce1dd44df8199078225dc6af863887830b841e089a905190f0629d821703320acc12083690a4e13fc2ab43bd800e0ede48580e511120ef40bc88f507820f0c46e868906de0edc1e2c4c1073e255a1e1c001191a230a1e0c90b0002178446143bd9216000446183bd075316d41d443bd9216000446188f501ca24a443180c7191a24ac46e84a109fe25d41b3823f028d0ede1fd80ba876b2f3c58343af9186000448540e5818203921b5cd4d12ad091e030824701e503961d788c31256128c25080e5026a0dac75043af80021f2448543a994b2282400c436b94122fa2164ce6106aa28247528be90e5908e66908010846b12fc6dd41f98aee07e411a81b88027143427c850909fe1afc1a182c900260b6c11c80168593122c16484a31a9e03c406d83e4859312a401a80a9018e031405a88bd0ffe0f9c3fb82c913de1d4c50742c98ae6171c3be4229830603d20f9c2290021055e2458d5d13d6103c1f2406180c226320aac711042d00f60ab8154800b2d2c0e485c503a61a84402881714b6158439180050dae161c23c85050e5100162e281d30d42201440b8b4b0e4607240e082bf100626fc5a9880d13e2270c26085fb0c0e24a43a180b9000a0b243d3809503e600f4354881106d509364028a5b101a27c40124083898223542458d4f0752233441d81d3049a237c1d888d90b8a127435080111006203440289f1102e0ed418488730182142c69c8f171192020c767430983a617143508805102e127427683af1dde392436b84e90382072418443b583a60ec446c85c50d42201440b88df093a233441d84e5076a3bbc54681c1039223241db8873109a39242748308876f142c27d8ece876b074c1d888d90b8a1a8440689f111be1274466883b075e21cc28584fb1d9e1d921d8c5d1085d0ebe0e985c510961a82126c3a90982235441d81d315a60ebc723810b11b21714350880d100a27c452d802503a6171435088031386158443988cd107606ec0e281c1039200440928ef1157602ac12643af83a635bc6ae8ad111b20fb405485c50ac2)))) (q (q (q (ReplayFast.packedGroup 6 0x221440b80df14b620344f888030032171427280850d9a0254012408580b22214530880514b600642b085c50afe161a00dc059110a21c45308805102e0044391802914b600642b085c510f2006c04285870dae110c2334085802201641fe8884803705845308805102e016444280190ac21a1435486d309ca131c33482e301090046438802910ee29844028a5b00b2221400c85610b8a21e4417888b024a004443a814d111a1ae400d85ef03b2097c2c38b0314d500460cb832d0d7e1ec4008412590e20494439888b00b200640bf8197069a0cb42bc856e82ff21dc4388889024a21cc0148a61101a27c44d788031386016444280190ac217143428879105e21d45668b1302f6008c0e0875f0e4a084c047840101ea36dc0ce83a901d223f2092c88b005220bc00c8059110a171443b88790fca21d41a68a61100a296c2518d4f07da0fc42448a7514d606ec092402994c2201452d880d13e2016444280190ac2171405489cf10ea05844458197069a0cb435f80110af221cc53b81bb005202dc1924011900a296c02c8885003215842e2888d0ade00420b0ca61100a205c02c88850032171455d8665170e2222057cb070d4a1bc43e984c50d91000e0e58003015d052e34285c702470a8c0a540598762006200dc569100d006600c887103c2016400d81bb038a048a00dc87114c2201452d880d13e2006c442845b1111006e4388a61101a27c4589887502c2222c35f82e5058a0b0c15e82ed02fe21e441783150242006c3a1416194c220344f882e50cca201440b88b70da101661108885003221c4530880d13e20164589887502fe201452d826511160d3419688890b920a0417480a905b213fc05b81610add0b66035898309490a0615e866710aa162458685ef00d509961108885003221c402c88391111088600c887114c220344f88059162621d40bf81e1100a205c036822111160b9417682bd0cca2bd405486d109ca2ed42f7867f03d2048202cc1bb00b2048e2e7888480b301642e4888880b306ec00c887114c220344f88123057a016444582e704ca008c14040598246078443b801910e2298443c882f065221cc10182d505b221d43e6814d111a0b7c02c4329803221c4091867d03c221dc43c882f0fca21d416e87cd06520cb42b783f8865b065c13083c11e550ca641788790fca21d43658161161a103a091c12310e605fc43b801910e221e4417832d11160d644428329080d0cb600c887114c220344f889b1004606ec1328281910a0a044444123911206ec43b801910e2099444281c9037605fc5308879105e0a041948875029a048c446417f8a8a05fa194c88b069a29844028a5b10aa280c05b855f064b01ac182c5ef1c150a065308805102e074c43c85fb170e1c8c0a786d70d52110c29f426583c200644388a61100a205c0e9806d0a6e0ca41ac830516660cb42f7888b14d6048431286d11342223435188750b560a02110c3d106ba058405b41e190ee00644388a61101a27c443c882f1112078443a8b130376173c44285c90fca06d443941e191120f0c16d8877003221c4530880d135e25ec1b689f10ac621cc7828b8b085a22120bfc40d10e5006600c888882cf122c2dd4019844221dc43c882f064a059c00c80f702fe21d41c9808b10e500660b386cb064a088443b8879105e06fc151801910e61a240a5416783c2221419288770442222c06583490bfe0a8c43a825d10e6151416685630406059c3fa86550c4e031c38c8dfb10c21f820b3c2cd0bd6059c3ea82570d720eb414a886c84bb0cdc09341e190ee08840f0825d1116032c4c381a3054621d434e8873024e26ec530425d83c214dc2ca8325044221dc43c882f0d9609940bf825d10ea172c1c9820310e509960f0853700da16642ca8455044206fc13282cf0032271c439849b081a3ada192c5c10b92209c442401984420d2444582390c060b3c00c8563111a0c94613869d103622143ea85c904ad0ef61c8853b077910462b6821f03d61d42206c5ab0ae6223419788808247080c6118123042104f619788810ae61ac40d38a6100da14dc09e440b81ee18d41e68db4880f1f9443a43fd8bf6222216bc8a104410aa60ea82a881bf137c71882d681a7034c06f43138b5a0c4a155c1d30b8a1a8440689af0ac20ee405d856500fa0aaa0d5c4930356169a117c577045e17b21fcc3f709fe127a12bc545059a095c21387390d1a16e21f9c0c319d10da61b48a09079a1f1a1e5c3cb130904a61b4812905e908ee11d84a08783097c05b4129825204821bfc6bb078108fe4d5889c80230dfc0084071847e01c21f7cddf00210fae11f8f2c83eb07d40084033806600421f3ce7f00210f5e393801081c7038c00841e983d200420adc15b00210f4e4fe801087a320ac008416182c2004208fc11f00210f366538010814b02940084045808a0042194c32900210f2e4b98010878f31cc00843c590ca00421e1c69f00210f065d98010877b08fc24043b7847e36921d4cf2300210dae475801086d32a9c00843679e2200421b1cef700210c161828010805300a4008435d96ce0042035c06b00210d662e6801086af3b04008435189660042092c12500210d3623080108697380c008434592960042196ca5500210c5e3a580108617393c0084309982e004216fcdd500210b265d88010856b) (ReplayFast.packedGroup 6 0x1c20dbc8bf000e236405b8bcf03a6216c490805d09820fec0aac39f12a5012602485b502aa02cc52c87c682ab0ecc08fca3501e901261d98a35000e012407886ed12d613d412340f186320014024801392d2001c46c88bf0dda0ecc00980f1146a249419f82b113d103c600388d9057e03d404d80a9018a1f1c17387f10e62079440d83b4809301c418c800711b222fc10b89690a7605544b581d3000a13b402488f10f3e27442e080a901e1012610b853b000e236445f8969009203c405480c5016a1df43e383fb0982087c4a940f181ea03c41e7892501a208640f78201109e27141df4049800a085c29d800711b222fc0aa896b12d20afc0e985c103d21a84054880d100a03d40db80f11b6e27c440b83cf124a01241728b8f03e6353c0dd8268802722fc00388d90ada07a40548643179a201440b807109821dfc4a988f101ea047c009896a83d322fc2e080070efa2362020c6430f9203c406d804112d639840ed872c80831b2c245811508fa01020f0c0f1137e094a0edc1df19d61f1a0eac6771721004e0098ad08253128469c81288287050c00241d185aa3aba0e5c4fb0009054633786790d620a7a08fc1990316047a07ec3810c72392c0a8827d0bc611dc25885a101f906ae2e48e80834f172426a896a834713cc5294193915a081c462418d83a6333a0bfc2a307f61e620b7c3ed03763cd2066c0cd000905863c089bf102e1e4414d83bb02de0a1a0adc00711bd04fe0c68004827b026c703412583ca08cc1ed411f97560012085cd370d9d040627284ed094e0396060800481bf09bc0fb40d78f2a206c04cccd91d3e1c3c1bc870a812b0394002407181ae231c0388979012a074c498800100da25b45268805102e0dca036c3b100da0fd454883aa80e3000404c896d012a01c406b88c7057e13fc3a789ad13ce1f1406f890f146e0a140148199046608dc1f5855701e60e7c39d40df8b9201c406b88c7126221ac5ca87e5101a23e44f881011e0a0c5c0024099812a026430786150e7a34ca04cc10b0132000404a807101ae231c15f874f1d0e1f140e885d919ba171c1248aae819715cc208409989fe025604c8094816f0c640024099813220344f889af016e25e403880d7118e0afc4eb80cb121e15bc1a2815b000a065c73e88f8813301c417c8e3f0982171404c40cb816e25e403880d7118e0afc0e981e50466056c65a8a4d0b92200c4068abb137e27c405482e5037603c413b8210816f035c4638095108e001406080b70f92243a05bc0b701ae231c04a8847000a03041e9808500e2035c4638847000a0afc498886b1ca62aec1c981c9038223e43a1831715e102de04a80d7118e130424e8099873e256a04ac96d0982256c1d8839e80e301c40a288e080e32384193896d00e2264c40280d7118e074c35080858b920002038c0d7118e25b4470808500e223e44e78b13015206ec019817080e3021403886bf032e13fc071806b04be34cc24688e1051e1d3c52e408581ae231c79d88f91a8a02a406b88c7038a238403880d7118e074c04c81710a8a0e72038c0d7118e25e4038896d108e0086010800480e30c9c47040598a020012012c44908cd006616086ab041100460c98005804a21c44448019000a0ecc0084025911200644428a61101a27c440189bf000a069c43a800710e6009478281e504f6047c02c82af0332249429981f30d8a275419883090ce20b7451487cd0e1a05dc149821080b30db41e48d5f123d0096002800710e6222400c81a710ea22142e48a61100a296c40689f106861afc0aa8285111a0cbc440848b002616340ab81c50786222400c88850b92298400283b310f220bc19780808033298440689f1004a006444580050766331c438807110ea0b0417281bb05ce02a4306402580e221d400c888b00b202dc01281a314c2202c3d98803140a28040028879105e0a1415d86e90e2217bc30a8889111a29ac3418c991956130c04285c70c5a099c150408580b2006444581a3016e1ba430a8a6b091a001415d8711111a22240388875027a1f7c43940718032222c02c80b7004a0014038888d000e21cc1978d6f1101016600c810b111500a627a880680330064012c3f500520094251401994c2201440b88b7134221d402c8019000a1b5c58384e5111a0ef4337898480b329844028817000a0ecc02c8047114228fc444405987ea21c45308805102e001402c827b10ea096c4d0405990e229844028817101a27c445b86d1027e1b5a014c679091a123c15487cd03d2076c11e8a6a804b00142f0887107ea298440689f10152031405a89cf0f9a21d40ea82a9044e09ec2de83ca8033298440284c111020fd42f0848b1ade128c43884e501523922008c1a705ad00160088059110a0014530880514b600642b085c508d616242c38e7710e100460028059110a17fc444400580220014065840a8023001402c888500321a1400884e5018e00940dd820b1af22942012c005018e006402c88850b8a21dc43c882f056633e443a839310e5006e063836680230014063800514c2201440b86d30d560f9c43a400580b2221400c85610b8a1a1443b887910e22984401880d100a270c4f88817005200440b087230036037c6cb8e310ebe107c23187730fce00945ef8af50dae0b942fd81c1055600140d54025905e21e4530880500b2)) (q (ReplayFast.packedGroup 6 0x1e4c0658787140a264c4a9805b01de0e1458989cf012612ac0e18237179501d61d983af09fe1a0c03a885b124222fc47883750d620534160874f13ce088435085e90b8205641e28695053223641dc85810f2220b44df878701f901d61d983af0d0617243508803101a28144d78075115e0dd465084ff0e9e279c3fb83b9053215b41e24075845613fc3a789e70bd2035403a851c81ab0394107848906d500f6094811d007a059c74284a902fa00d406a417d8916353c0c8858b03d615cc3fe831d02f903560b388ad06f60ecc06a81790d06171405d4167876603540bc84c1030e059c12280351076088a122c0351199059e341837b1e02059c05d4223876603540bc818701060dec01f8f0102cf17140688166830f0ecc26088531232051446a837b050600fa01ec03d1cdd035635f8317062a098201ec129117e0ecc25481b1064605e4490885b006a23641bd803f0e6a332c2d081f10f221e4c4df8a05132626c437a80ab015a00f458780d4823b04a434182f110b6248445f88f105820dd435884c10362254c0bc8ccb0916323c5238791135e02a40568787140a2b44251805b06360a9c07784e507da047411182450a72112c0c34323832210142b9849085e305141788303810622b2178c2f10d060ecc260830301ca2b444768853123222ec186c14d149a0eba181c4c11d2a1a0c0bc83bb01761e443c985c5137e1e1c50288e513260e7c75388ed11762c4c4e782c11e760a9a178ce950d060ecc18b817901760a0e2e483ae84c30b6437342578d76097c1b841e78d7e038c1308d4b04be0772094cc8d05e2095c09485c505c20a0c1bd837503cd0a0e341830c825304a434188d906f613044a9828302f2031c7518a2d11e2034450e4283862e033456842578252095c0aac4c102a9095e341885104ae05b413a82710001095e52c8a09018e372c2f441d7818e1d3c70a41298252000411584ff0d06075c1a4827511e20a8c1ba86b118fa0ee4141879112a626fc50286f3096218e412acc8d11b1075e06384ff04aa34e476f41298d0600042e486a110161ecc4028a5b101a26bc11582e102521f5c76c82a30bfe2cbc12b81d6825313fc13a80c702510bc61818683055a02ec1bd8c8d11bd0586167816105e10c3615680ba860702144b5429386f600fa143c675049e092c19181e9049212d210ac247065d07ee2798017818e003400b801507d20e520e8c293050e01da0c8c1670322162a0c5c18b07b506fe2a281d081ff0e0c5a280dd168a07ec06388b1070603fc0da8211120e0a640e2890b060606fc1238b64837f031c4588b45070602a407f81b5120e08540e28303037d03760fd834b0422037460686f9061904ee12481e913f5027e3dc809f02750d0628980d10ded0cfe072805909410cee0728ad08397072c529433782220cea197c26505750cb60728059094d0b1613282c50a3e0cca195c0b9044e0294083833886530a644ec42c5847a0994038419182d20b12046c1910906013c046432785420b0a192c0cd01462f8a0dfc26511c5045e08b81be833b045c0ce41b3822e14420a0c1170365015e08b80568223045c0884113822e044a087c117021d00160a080048147028c002420f841e00120c8c19100090c66283800483030604002404f809e001209ac135000901460288004825704ac0024137826e00120c4c1890009062e0c58004862f14340024315869e0012189c34100090ba61b0800485c70d6c00242df86a60012083c107000904be09780048207040c002412d825a001216cc6ed0add0b5e3768532858b1bb429740718e1a01c2161c70300e10af6383807085771c1403842b38e1201c2158c52700e10aae29d8070855316cc03842a18c7e01c214fc3a300e10a6e1d2807085270e6c0384287873201c2142c3a700e10a06294807084fb14ac03842778b6e01c2139c39100e109be1cb807084d31bfc03842678dfa01c2132c3a100e1096e388807084a716ac038424f8d8601c2125c6c100e1092634b8070848f1a64038423d8d8a01c20d7c64f0c9504163478104834b17cc0d241a9835e06a20d3c5c7034d08de1f1856a84431a2c1954209858e0822069c69301a5087e1ee853e819f17fc067421d8a8a230210bc68514a103ae36380ea814b0b6c052404d809a0d8a0f5c57303d505ee08d88ac82630afc0e981bd12f61e443c989bf13260bfc60289b080f72e2c398879519b2206c3bd876d057e0a8c4bd824f02620de403d83130b25000e16089af13e205ec17382e50e8a1d6c01180028427148c03840e38a12038a01dc56900e100e601c803b109e20ea06ac4c101aa349a104c36f05f903be3418c868183008c0de83770156166a05cc0b90009009630182bf03a607bc104836d018203bc3f58c570f021e0c19d8769102e035c10e8d750da21b5c12586a90049030605480c11362001439880d684170afc0e987910f2626fc4c98ebb0fd508264bd89c1123505861a380048293114420c411b8b92074c4ff86a0815f1a94341837b00fa20844168b070da61bc43e98447015e1754262811b0a6a0584233411b8d4a1a0c1bd86f1057e246c08d85a1071901f61bd89af13e21e1459783bb13622e2c48f891b00fa0244011814904e6068438d420786f61a943418b2f0ab219243c840eb846203aa0fbc1d30d4a1f3c50841e98a4a) (ReplayFast.packedGroup 6 0x25ac02080f08057039407a40298b8e094c2ab855d0576084c23f8112804725a401186cb009200ac0148907008222fc01181d302f205fc0aa40238056010445f8029120e25a402d88f10582008c46c80670b82171c0da81bb05ca1cc43ca897b06da158c10e84ff13ce2b6a033c029120e010445f805b11e200ac4b482a303a61e64566816d17b1008e02d88f10052241c020802b12d20a8c45f81d31242216c3f2812706de171c3c88793137e264c104891f13622e2c0d080d10152008c04880ed0e4208343ae80de80b71b2c0148907004e00ec4d6805b00de236412382d504ca085425e8563057a059c033851f0426036419b406f80b600a44838041005625a415186cb004e00ec4d688bf1242216c04e85c10b8e01bc40383eb045a191c0a4406f84a60aa403782bb09ee0db414f897b041a082a04ec1d30f3200fc3be80c11ca5016e01489070d96009c18c803b135a016a015c029120e02744b4802b02a623c2015c029120e02743658027135a065c01588d9048e00d416a826509520cd42b1810d058900ae04e8969021e00a44838041013a22fc01582bf0d96009c4d6819701c605e40e98abb1ca61e6405481bb053212241a88c9282a7054c0c2c14511b1054e02088bf1242216c3f2810f8b8e055204ec02b0d9600a44838027135a00ec27f874f0ca2201c0cb825f03b2324c246821309c601562ab8185021d00ae365802b009313040d8402b841e1b2c0148907004e00ec09f83190dd6097c0ec8c930426155a014c041117e074c490885b005213d44b480490056001c46c82bf0982254c0c88803101a26fc4f8815305c900ae014896909ea096c02088bf000e23642608953005623c43bf839e805700a412d84f5000e23642608953046601244b4885b0d7e0644071880310161ecc1cf81e50766171c316805506da0e241c382af052e065449285ef03e600aa030c2db06550126014818709e900a602481b900c223c426089530052067c4b44029809200a4260895309160274119825f1a96324a0dcc049030f130436581b0809301241a188f1030e010445f8007033223641c08bd912dd061e01480490dc2001c0cc874f0aae07a41588e07048207441ec4029962a23c40c386bb0dca0b8c1bf802912d239bc0cfc00711b2010445f82c103a6248442d84a90322200c40689bf13e22c4c0a9c9b10376008c0de80a901561c841148747048227640a94191979a0e7a0c3c1871926142458e86e2830f1af427c86e28117011c19e83b68083061c0458907018e13040208952830f031c045811e82e708f41598333057a147c12941138552324a07cc23d05660aec124810c816725a45e780f88117150c05984ff12d6139404589690546180c1568a148167044c059825482cf091c13283108167031c05984c11e1a254c47882cf05e6073c0ed4113818e02cc4b580271d4623c408988d9058e0dbc3448e7d0f2226fc17f80d11459044e27c85091926031c75189ad12560b3467c8cc5048e19fc0b386df0bca03643b582bb02c6044a059c0b3019a24ac179833f039e13040ed895282cf077c0e787c681fb0a1418740b3819a0b4416987c703be0bdc26781351a71022e63080f701661b2c42d823911e2059c04580fc82cf08e447880b31242216c00d88d901331aac0a380970132171c2c0882081d308f414d8102818708f414f80e8816725ac13a8167018602cc1e387c682cf25ac13a8368829b14f46cb81731242216c36b82ef12d1040e05c81030669013e0278076825300d446c402b83c607340158056823b3bac47b40bb8d1202ea07ec96b12420e4c46c40ef85ba0b6c3fb40e983e60cca025c04b1249024e52c8ea880ff074c4b586a1101a27c4013890d00fe024c172407f921a01fc049c2bf02b501fe48681c503ca06ec0e986a1101a27c417380a9121a24b4433821b000e15b446f864312ea13040404065940a1e1c1c082a6804f1a0c094802710ce24b44b588c500fe23dc07786a10526237c01a84a901fa024c0328867049a06ec0e2883f00660a3c03188011b6e03a403b40fd918a219c49680ef0526237c34186a1017605b45ed824d01ea06ec0e280dd00c503be1d9828281270db41bd849911bd01fe462892d10ce1a0c1d9830c80eb0c5c02dc3150dcd00f60cb81e6805f13fc06a8675067d009e0948683076600f427f822b075e016c013874f13ce17a416d80750236216c490807f0d420a4c40688d9135e25ec1b68035005e158a03fc4ff0456279c3a785e900ea0fec04980a900fd024e27f89e70e9e17a41fd85c109121284253866f0c8e21ec2d8817080ff046c151807f0e621e544bd8b2f06da081446c407f93620bb446c81bb036901d6341819700d60dac18485ef091a122409c836d01520fb403a807f07f60f0a03fc77d157623643328221084d01d62e486a1157620143338d9c804f016c1d983af045613fc34188bf0b921a844018805137e296c013819700d6095c07185ef03ba123409c83f907da1ff42c385910abe199c2b081bb037e22b41bd82fd03de1d3c3fb82270371009e34185c90d42202c3d9880514b6200c50282a30bfe196c239807513a605b403f85550a261bcc33185870b12009c21e407586f60d9202dc3b3075e01d402d88bf0fae22ba02dc2a309fe1a0c08d885b11e21d3c4f3837518fa17a44bd819f0f22))) (q (q (ReplayFast.packedGroup 6 0x155c15881e900a5007e04280028023002400380030012007c015803f00220aac0cc83d907aa090400082b110a2237c4628141057e2b5411e802080230aac00883d907aa0904158803a807f00ac00482ab00a900ae00482ab03a200ac0f480b0805700ac0e8401f8002007c00482ab000600fc02780550332000c2e4801f00120aac1ec83d5053209040a082b10566189c17d87f3102e09e4045405583ca1f6a027c03f0556013c3ed823d055617ec2e4829904820ac415982bd0c4e094c17d8a0d00b606943f986a914b6205c6df8e9f038e087a027c1e5017900fe2fd85c905560044027829903ca090415882b3007e189c17d83d50fe60b7c52d881713422d440e288ae809f00441ec40418a3a22ba00fc041001207440cd826f0556000c00085c90bf600ac1248089071e007c27284730dae20743d986530c4e0a1c1614041801207440f4826f005500fe155823d06260af43388172807703d409b85568057066c09e402184a60af2004c003001200844d6803b100e17bc01f802b0002046c27f874f00820d94063849480830a8c2e48689172a09c4405816d0f6631e42ae402b935a00ec40381d904be00ac02a403f800226b401d8651041e01d417482a3023622bc12e83648053053c1ee81748047031c6624021801200a401f83650046000c02088df00420004123892d10ce1724350880d135e27c43578e0f06da2d9412188f7073a0b540b3817101b2018a010c0e500b205c469c80208083000c000802d8b92053c0d5825907da199427284568053031c49584a101ea00a4106854f0a8e092c15082b305861be41488e1f144e084401681ac807f0be4001805f0012000c0208867125a231401f826b000100fe004892d10ce0be407280591a7200040d3803f06da013c08e4041801201040018067116620dc3da800080cf000c00086890b92053c12c835f127d0106344804080ab01542cf4061917609d41e68a091b9d017e0c9805d8236000202dca0d0cc6348a029cd6101e5013e11e8103009201140464049817203a40618076804b210c02988b08043091c02740098012091c07f817100d207fc14281d5097a34e407a85470a9e0af2004c033004a23ec001800909520084024803b121a05d400040498042012445880c703ae2144762871d022e08340148547053e0a8415940499086012402d890c8093232c15f84ff0e9e00044f3871d0ff22b541c182ea8013232c01980250006240c12481e9073e2f742e280091a220172004c8b1057e0022012c049121a00ec4d68025100e00ac4ca80558426206427f874f00a9012602480f700bb031c31a8c8d1c2224ac17984a10cee385407a802903d205c42a783268093000c42188b10092016e48580538bf6172441c81c103922132027c1ff01f9012645881d30083000c196800107da053a019c6870d120e2a015c23d032e1942014c4fd03f500964d6803b041e1942011c62f0056063200cc23d00c1004e07480c3009e050a001c0190026008c4b58041036e0104011896b117e000c00980f109da074c0f2827b11e21e7c14e83208033004c0a2890711b225a40098003004625ac490885b0e2a064473740138026001c0128013120e0064011896b0d4a25a40598b5504060db41ba805311e10096019801380322364012802312d601040098002804b008c4b58041117e074c490885b120e217c350807d00b6081c4108c2e803300a40128029009225a4011896b008222fc490885b0296080c0da81bb003223c41328052809300a4019c83f0092037401987c7018a05c2024c15902ee1f1a014c8d90092010445f802312d6000c0e9892110b62f3c02e83fb04a623640248029120e0aac011896b0082000c0788a3501e6050404d823d04e6017c15e82b101cd012602088bf0052012415f8abb0b820fec48381e5146a08641f7809b03fa1f1a024c0a9023d00a602088bf057e008c4b5800303a6248442d804912d2035c38a8bcd0e621e0c350825313622e2c0148099015202ac05688f10e3e08f40d08301123603441b680ed0a92083413b807080930124014c041117e008c4b582bf0006248442d8969179e035c01487310f06254c4d88b8b01a602ac05681bd0e4a1c841658821135e383c66c83fe8093010445f802312d60afc00181d31242216c4b480d70e2a2f3439887830d42094c4d88b8b013202a405580ad11e21c7c11e81a10602246c068836d01da0aec13b820c8057038409d4025800e241a001c021028a000c46c8025016e010445f802312d6248442d890706f62d5402d4025800602dc48380250982254c4b48029804625ac490885b02960e7a012c9690006236405b8907004625ac07280591a722df4562832d027e010445f81d31242216c151860300f62d6c0a58123038623c412985c1073e04c4012836d0fc212dc014826708121552001c041117e0124010802312d6248442d80030056061402dc0af052500ae0c2802312d61a941be81548007016c01080e50006130472e8952800700ac47880490082008445f802312d6248442d88d906de025c0938003077620840a6405b804625ac01588f100920084490885b0982051c094402b809200841d98023017200ac0c4818100ee0a7c0f9805b06620a242ad80f880b708f418481f301860cc416e812f025a04ac491895504c5012648380950046) (ReplayFast.packedGroup 6 0xc4029405580860154001800102f6001c00280270002000c48684ff01fe1cbc0d181710232129c11d84a11a720fb432384870cde057c06781f9073a0a543e888e3035215845e5405580060714002801f0d060afc5a486a08087010c02a804900bf001c4564043800a13040138001003e000c0218837116622ec1cf80811631016e00280010c5a007c34180030bfe1ac41c082350652325a018c825019600c40144055800a009c02188b0808f0014352800100062e1c40d87d50bfe18b42b085c31a02313c3a68587038e0a9421e4021880a0082006c0cd12560032010ca05137e0e0423b863902a20d02004c6cb028a064a002c02100120014019c0470065014605a80c50fed002602a80510d96008400280090006016c0f2805f008209cc13d82af124a060c06181f301de0b741988177022218740e6405f80a2000c00480050042016c00085fb003e001c0c688ad03ca20dc27683b30d562eb440a881b103e13044e187d50f9622ec124839f0ac234044c481bb042207bc2d485a7080206bc4f78a830a2602fc2a0405b89da000402cc1d304b10146010805900a20014023809306150166002802100a2000c02c81bb03ca016c02ec56d0435016e46281bb000e237c0f285c503a608444ba81ef149a1df440180a903c1016602888c5000a001c46f80550006074c0108975003e293453c880d100a02a44f88a5b162607d40208273055e249401480c314ea19f450f4055816e0012028c021000a096c09282c9032a0742027c09503ca062a010c0050042013c0638028809f00240218021009b1304025c39f1175010e02e8002805315b407a8db70482012a010c0030012001405b8001004200a402181bb018e24ac6b2863508fa04541f240438bfe36f43ea84c110362e3c3cb89588053001412d89ad13462cdc1aa8e6108b216d4504843504590086001800115521a1400280b7004200a44624021800600240008aa9002606ec74289ad000a09242458d4f004208445fa802b8fee036c5224021849226b412d82b9048207440104013800600042ff89da800b004c00280090006000400a8019873e2dca00acaa9014e22c2009c0010032004c0028009000600542ad802b04a615b40638851191a0e7c6db871d0862385403c819d0366021c1278cf7043201cc16140158032000400980050012010c129856d018e3234516839f125612246db871d0862385468d88550029010e001802b82f21a14138402184fa0af200cc013000a002400180010b920a8c01040138032013c009401980261b2c00c82e9019a38cc17b8a0903be23f200cc013000a000c18b80e5067618bc000811b054629341b2880d135e03244578315094e08ec00c83b906da028200cc0e50396191a009c0130001005e260838a8027002400280030bfe004c08d82a30016033400b816111ee09740264017819a24ac001801710a2353c2508ce9026a2dfa00bc5c90d121ebc73b814e8017002c0c94013800624340728011116224ac76284a1026a03d2008c5c908e10036428813509410016000802b00320024002800d01ee09d415a83f305ed00360248364800b00ac0048019000600140bc800d04ea065c020836f0b9202ea006c02b0012001400c80030d9600345ca880d135e39f44028a5b0b9226b40718033115e00442b08017002631d4374848d0609005e01989ad086e097c11880a50dca130403082490916353c0778435008609a45ee4011806626b407186cb001a2e5440689af1cfa004400b403381ee1d0200bcb95002620344d78e7d115e0f0c0ab84c100c1004e27c801718e900464d6825f0552004c11780411a7e2f8a006cb95101a26bc73e817904da200c4df868905f20afc01c8e0f1a6209ac1ff842108461adc6564005801a000c2e185610032083c17c89ad062e039437485ef172a201452d80050b0e19bc6bc400d80320be41298005841e26b418b86e904be038c19280e5000a1224404400581ca0014008800d0f7100160838011000a01443fe402b800200242608055003200b445880330006172447d884312060e2c124848b057e2934401880d100a1e1c4e189f114b601642b08989060e07c402d88e316261df40e480a901562b442518daf12860fb43b185d30b0e08942fe85f101f600aa02dc0030066293440189bf091600646a789ad032e038c01688b1057e122c124803300b62d1405283091d7a0a041b6823e80b7065c2458ad1094612244a183ed014a085c3fc81bb021201141a84059873e240a02ac019009f002418b833b16e500b613a8ec480571ad418f401384be004a00cc02b0012000c0168001003201360a288de80331724496886716ee20344d7801904d639f4462823911ed00662e4892d10ce0c9407288c51ca61df43f281bb0392070447b87430032023c40080511cb100b601680008093130401a808280770e7c48c402d80560024001802d0b9217ec01d84ed04b21a143438689073e059201dc325116620dc1b2839316ee22bc4028a5b102e00ea016c1d3005900ae0018009005603dc06382f30c6a24ac01fc2d11a9e1fe2015c001121a00940198a4d100a0394015403b8032039413f867d024201241fb804c8057205c52d85fb0b9213040b5827e804305e43cc86850c5e1dc40c64013855203aa008c01303120122004c01100120aac003819909fe)) (q (ReplayFast.packedGroup 5 0x24019800b0982004200dc00b000a000c00686a509da006c00085fb0215006e00480330021006600580050d060034001817d0042010200ac2d90079003600580050006005400c83e107c623ec013800d116607dc15f80488033006401780190062002417c801a8063005400488b101ee033405182cd05e900be17c8049001500b6260800a8037006c1b24019802a002c004800500321b2c1078317004e0b6444c40198062000c00c85c50ac20054016800b000a1a0c3508bfd0202361c4024019802a00b40058031005e00640058005160e205441089bf007201f40244031802a00b400185fb000100be0058009064a0132016c005004e2432011c00b098200ea00ec0810001005600a800901ca0c5c09980d5047500560058009000a0b5c0274011806222ea006c0090649002e00080050006172474d8003000a002c2e48009004e003448684ff0e9e08ac4f387f9005e056400888e301ba1fe4465877d0efe2c64054831d101a34e40824011801200140358197013e089c184828f03b20ce40b180451cb60a3403480568017066407a80a9013619ac004800500061724008801500a2002c14581ef02b9005600286a500061724003800903ca2e1c3be881506ae270c02e8eab042100460048011000a2c64401880d13e226fc0028683001201fc11984f5080613fc6a58039056e2c9c3758ef10eca23941eb801380ca2aea008c8c5046613d427f8d4b19a21baa006c90d005a22c2005c1fd05150026004800b018e004c000801f000617fc49580290ac235a2005c0090016066400280130d4a000400f80030bfe03d404d80c5170e011c40d856d0faa1d440f681fd0532236c5c481bb08e62f0c79a400b800a004c3528003000217fc26080b7171e13b469b8059009500260058009000a004c35280010006031c49580f5094608341f68b87008e206c10087d50a1e3cd2005c0030002004c365811b001622c2004c0130006000400880090bfe0014063800d1d8a008c50482f70546156471c400d8006000400980050d4a1b2c0088009018e24ac0068b87022e206c16787d5094605bc1794013802a004c3358036802b005401b8005004e3234465401585f200dc0028027121a004c27f80c70e39004e0028027002600540ad890c802b004c01b801506aa39840038eca802700540218037000a13044ac82d70062007400988f70376016a021c037002a0d5450480050982009c73085b50fc6032c00981bb00b621f200ac0050982009c0008003120600541cf4037800a009c02a88b10086000400f80030bfe017c45888c5006e22bc27f84f507020be40cc863101e6155c239816904a2) (q (ReplayFast.packedGroup 3 0x2c0018001001e210c46584c11206004c486800911c600442e2839e8013002c00480150009004e170800d00060094485400f8002002c04180010016001434180030982003c2e286a1100626fc01c801c801f001400086830006003400f86a1100626fc01c8011001e1472008c0050d061a8440689f110060afc00480131625003e00286830016007c3508803001e130400483c3031e00a2007c2e10031000600580010982240c24588b1018e002407b8635007e0bca000c0050006002c00480330982079445d848b0036231411980010022353c01581590fe20a2c0f78dbb0fba296c29081cd0bde334400781388023) (ReplayFast.packedGroup 2 0x1b4003800107be00143418003001217143508803138635b44944009800e008c0004007805a00d4003800b06060014006800b004e00b400388d509161b2c0638b83022a128c67484530366135c57b8bf8800f0014013800d1396002a000c00b00020be400b80070003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2301389 : (runProg 6 (evenMask 217) (s2301389,get4 s2301389 0) p2301389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h30 h44 h58 h60 h64 h76 h84 h92 h100 h106 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2301389 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z950 84),Z1765,Z2767⟩,⟨⟨(R u7 Z344 7),Z3972,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1148 7),Z2052,Z2999⟩,⟨⟨(R Z625 u5 5),Z4069,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1365 u28 28),(R u106 Z2368 106),Z3256⟩,⟨(R u76 Z785 76),Z1566,Z2547,Z3574⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1028,(R u37 Z1882 37),(R Z2802 u120 120)⟩,⟨⟨(R u65 Z424 65),Z4010,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1196,(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨Z663,Z4091,Z663,Z663⟩,Z1473,Z2409,Z3319⟩,⟨(R u1 Z814 1),Z1592,Z2601,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3908,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1077,(R u37 Z1908 37),Z2850⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4029,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,(R u57 Z1242 57),(R u60 (R u44 Z2229 44) 60),(R u121 Z3142 121)⟩,⟨⟨Z703,Z4122,Z703,Z703⟩,Z1529,(R Z2459 u64 64),Z3390⟩,⟨Z873,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2647,Z3752⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3930,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1121,Z1958,(R u57 Z2922 57)⟩,⟨⟨(R u76 Z529 76),Z4049,(R u76 Z529 76),(R u76 Z529 76)⟩,Z1288,(R u101 Z2322 101),Z3204⟩,⟨⟨(R u71 Z742 71),(R Z4149 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1545,(R u57 Z2490 57),Z3505⟩,⟨(R u84 Z905 84),(R u37 (R u1 Z1677 1) 37),(R u101 Z2734 101),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R u100 Z1845 100),Z2771⟩,⟨⟨(R u71 Z369 71),(R Z3976 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1165 71),(R Z2086 u42 42),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z637,Z4074,Z637,Z637⟩,Z1386,(R u106 Z2372 106),Z3261⟩,⟨(R u76 Z795 76),Z1572,(R Z2563 u58 58),Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1051,(R u101 Z1890 101),Z2807⟩,⟨⟨Z440,Z4015,Z440,Z440⟩,(R Z1203 u20 20),Z2170,(R u57 Z3111 57)⟩,⟨⟨(R Z678 u30 30),(R Z4095 u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1481,Z2420,Z3325⟩,⟨(R u65 Z840 65),Z1598,Z2618,Z3649⟩⟩,⟨⟨⟨Z264,Z3914,Z264,Z264⟩,(R Z1098 u30 30),(R u37 Z1914 37),Z2860⟩,⟨⟨Z483,Z4034,Z483,Z483⟩,(R u57 Z1251 57),(R u37 Z2284 37),(R u121 Z3150 121)⟩,⟨⟨(R u7 Z710 7),Z4128,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1533,Z2471,Z3443⟩,⟨Z884,Z1642,(R u60 Z2658 60),Z3757⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3936,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1126,(R u37 (R u7 Z1974 7) 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u76 Z573 76),Z4054,(R u76 Z573 76),(R u76 Z573 76)⟩,(R (R Z1312 u28 28) u58 58),Z2339,(R Z3209 u122 122)⟩,⟨⟨(R u71 Z749 71),(R Z4154 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1551,(R u57 Z2503 57),Z3528⟩,⟨Z909,(R u101 (R u65 Z1703 65) 101),(R u101 Z2742 101),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3867,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u100 (R Z1866 u68 68) 100) u108 108),Z2786⟩,⟨⟨(R u1 Z389 1),Z4000,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1172 71),(R u121 Z2102 121),(R u57 Z3014 57)⟩,⟨⟨(R Z647 u69 69),Z4081,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1390 u92 92),Z2379,Z3294⟩,⟨Z799,Z1583,(R Z2567 u58 58),Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3898,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1058,(R u101 Z1896 101),Z2815⟩,⟨⟨(R u76 Z467 76),Z4019,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u84 Z1213 84),(R u44 Z2177 44),(R u57 Z3118 57)⟩,⟨⟨Z683,Z4101,Z683,Z683⟩,Z1494,Z2434,Z3333⟩,⟨(R u65 Z849 65),Z1605,Z2636,Z3666⟩⟩,⟨⟨⟨Z290,Z3920,Z290,Z290⟩,Z1103,(R u101 Z1934 101),Z2872⟩,⟨⟨Z493,Z4039,Z493,Z493⟩,(R u121 Z1270 121),(R u101 Z2304 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z720 7),Z4140,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1537,Z2481,Z3458⟩,⟨(R u84 Z894 84),(R Z1653 u92 92),(R u100 (R u84 Z2689 84) 100),Z3775⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3962,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1132 7),(R u101 (R u71 Z2000 71) 101),(R u121 Z2938 121)⟩,⟨⟨(R (R (R u76 (R Z596 u68 68) 76) u92 92) u108 108),Z4059,(R (R (R u76 (R Z596 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z596 u68 68) 76) u92 92) u108 108)⟩,(R (R Z1337 u92 92) u122 122),(R Z2351 u42 42),(R Z3233 u64 64)⟩,⟨⟨Z762,Z4160,Z762,Z762⟩,Z1555,(R u121 Z2523 121),Z3545⟩,⟨Z932,(R u106 (R u100 Z1749 100) 106),Z2754,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R u84 (R Z1021 u68 68) 84) u92 92),(R (R u100 (R Z1870 u68 68) 100) u108 108),Z2798⟩,⟨⟨(R u1 Z402 1),Z4004,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1182,(R u106 Z2150 106),(R u121 Z3038 121)⟩,⟨⟨Z653,Z4087,Z653,Z653⟩,(R Z1468 u30 30),Z2392,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u76 Z803 76),Z1588,(R Z2591 u122 122),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3904,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1067,(R u101 (R Z1904 u69 69) 101),Z2832⟩,⟨⟨(R u106 Z473 106),Z4024,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u84 Z1225 84),(R Z2219 u108 108),(R u121 Z3132 121)⟩,⟨⟨Z699,Z4118,Z699,Z699⟩,Z1498,(R u44 Z2440 44),Z3384⟩,⟨Z859,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2643,Z3679⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3926,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1109,(R u101 Z1939 101),(R Z2884 u64 64)⟩,⟨⟨(R u76 Z522 76),Z4044,(R u76 Z522 76),(R u76 Z522 76)⟩,(R u121 Z1277 121),(R u101 Z2313 101),Z3192⟩,⟨⟨(R u71 Z733 71),Z4145,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1541,Z2485,Z3489⟩,⟨(R u84 Z901 84),(R Z1657 u92 92),(R u37 Z2716 37),Z3783⟩⟩,⟨⟨⟨Z334,Z3966,Z334,Z334⟩,(R u7 Z1141 7),Z2027,(R u121 Z2942 121)⟩,⟨⟨Z602,Z4064,Z602,Z602⟩,Z1341,(R u106 Z2361 106),Z3243⟩,⟨⟨Z774,Z4167,Z774,Z774⟩,Z1559,Z2537,Z3566⟩,⟨(R u84 Z944 84),(R u100 Z1754 100),Z2762,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z952 84),(R Z1787 u36 36),Z2768⟩,⟨⟨(R u71 Z362 71),Z3973,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1149 7),(R u100 Z2055 100),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z628,Z4071,Z628,Z628⟩,(R Z1366 u28 28),Z2369,Z3258⟩,⟨(R u76 Z790 76),Z1568,Z2548,Z3575⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1032,(R u37 Z1883 37),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z427 65),Z4011,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1197,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3105⟩,⟨⟨Z665,Z4092,Z665,Z665⟩,Z1475,Z2411,Z3321⟩,⟨(R u1 Z817 1),Z1594,Z2607,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3909,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1080,(R u37 Z1910 37),(R Z2853 u120 120)⟩,⟨⟨(R u76 Z480 76),(R Z4030 u120 120),(R u76 Z480 76),(R u76 Z480 76)⟩,(R u57 Z1244 57),Z2276,(R u121 Z3143 121)⟩,⟨⟨Z704,Z4123,Z704,Z704⟩,Z1530,Z2463,Z3412⟩,⟨Z881,Z1634,Z2648,Z3754⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3931 u120 120),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1123,(R u37 (R u7 Z1962 7) 37),(R u57 Z2923 57)⟩,⟨⟨Z535,Z4050,Z535,Z535⟩,Z1296,Z2325,(R Z3205 u122 122)⟩,⟨⟨(R u71 Z745 71),Z4151,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1546,(R u57 Z2493 57),Z3521⟩,⟨(R u84 Z906 84),(R u37 (R u1 Z1678 1) 37),(R u101 Z2736 101),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z1000 84),(R u100 Z1850 100),Z2773⟩,⟨⟨(R u71 Z370 71),Z3978,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1167 71),(R u121 (R u106 Z2093 106) 121),(R u57 Z3010 57)⟩,⟨⟨Z641,(R Z4075 u120 120),Z641,Z641⟩,Z1387,(R u106 Z2373 106),Z3262⟩,⟨(R u76 Z796 76),Z1580,Z2564,Z3593⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1053,(R u101 Z1891 101),Z2808⟩,⟨⟨Z446,Z4016,Z446,Z446⟩,(R Z1205 u20 20),(R u44 Z2171 44),(R u57 Z3112 57)⟩,⟨⟨Z679,(R Z4096 u120 120),Z679,Z679⟩,Z1485,Z2427,Z3327⟩,⟨(R u65 Z843 65),Z1600,Z2621,Z3651⟩⟩,⟨⟨⟨Z284,Z3917,Z284,Z284⟩,(R Z1100 u30 30),Z1931,Z2862⟩,⟨⟨(R u106 Z484 106),Z4035,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u57 Z1253 57),(R u37 Z2285 37),Z3158⟩,⟨⟨(R u7 Z713 7),Z4129,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1534,Z2475,Z3445⟩,⟨(R Z887 u20 20),Z1646,(R u100 Z2676 100),Z3762⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3937,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1127,(R u101 (R u71 Z1988 71) 101),(R u121 Z2935 121)⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z4055,(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,(R (R Z1313 u30 30) u58 58),Z2343,(R Z3210 u122 122)⟩,⟨⟨(R u71 Z751 71),Z4156,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1552,Z2511,Z3530⟩,⟨Z910,(R u101 (R u65 Z1704 65) 101),(R u101 Z2745 101),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u84 Z1018 84) u92 92),(R u100 (R Z1867 u68 68) 100),Z2788⟩,⟨⟨(R u1 Z392 1),Z4001,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1174 71),(R u121 Z2106 121),(R u57 Z3015 57)⟩,⟨⟨(R Z649 u69 69),Z4082,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1391 u92 92),Z2382,Z3300⟩,⟨Z800,Z1584,(R Z2588 u122 122),Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3901,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1060,(R u101 Z1898 101),Z2824⟩,⟨⟨(R u76 Z469 76),Z4020,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u84 Z1219 84),Z2183,(R u57 Z3123 57)⟩,⟨⟨Z685,Z4102,Z685,Z685⟩,Z1495,Z2435,Z3339⟩,⟨(R u65 Z851 65),Z1606,Z2640,Z3668⟩⟩,⟨⟨⟨Z293,Z3923,Z293,Z293⟩,Z1104,(R u101 Z1936 101),(R Z2880 u64 64)⟩,⟨⟨Z512,Z4040,Z512,Z512⟩,(R u121 Z1271 121),(R u101 Z2307 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z722 7),Z4141,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1538,(R Z2482 u108 108),Z3469⟩,⟨Z895,(R Z1654 u92 92),Z2700,Z3776⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3963,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1135 7),Z2011,(R u121 Z2939 121)⟩,⟨⟨(R (R (R u76 (R Z597 u68 68) 76) u92 92) u108 108),Z4060,(R (R (R u76 (R Z597 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z597 u68 68) 76) u92 92) u108 108)⟩,(R (R Z1338 u92 92) u122 122),(R u106 Z2356 106),(R Z3234 u64 64)⟩,⟨⟨Z768,Z4161,Z768,Z768⟩,Z1556,(R u121 Z2525 121),Z3551⟩,⟨Z935,(R u100 Z1750 100),Z2755,Z3827⟩⟩⟩,⟨⟨⟨⟨Z35,Z3876,Z35,Z35⟩,(R (R u84 (R Z1022 u68 68) 84) u92 92),(R u37 Z1873 37),Z2799⟩,⟨⟨(R u65 Z415 65),Z4006,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1184,(R u106 Z2152 106),(R u121 Z3039 121)⟩,⟨⟨Z656,Z4088,Z656,Z656⟩,(R Z1469 u30 30),Z2394,(R (R Z3315 u120 120) u124 124)⟩,⟨Z804,Z1589,(R Z2592 u122 122),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3905,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1072 u69 69),Z1905,Z2843⟩,⟨⟨(R u106 Z476 106),Z4026,(R u106 Z476 106),(R u106 Z476 106)⟩,(R Z1232 u120 120),(R Z2220 u108 108),(R u121 Z3136 121)⟩,⟨⟨Z700,Z4119,Z700,Z700⟩,Z1499,(R u44 Z2442 44),Z3385⟩,⟨Z864,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2644,Z3691⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3927,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1112,(R u101 Z1940 101),(R Z2885 u64 64)⟩,⟨⟨(R u76 Z523 76),Z4045,(R u76 Z523 76),(R u76 Z523 76)⟩,(R u121 Z1279 121),(R u101 Z2316 101),Z3198⟩,⟨⟨(R u71 Z736 71),Z4146,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1542,(R Z2486 u108 108),Z3491⟩,⟨(R u84 Z902 84),(R Z1658 u92 92),Z2722,Z3784⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3967,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1143 7),Z2031,(R u121 Z2943 121)⟩,⟨⟨Z605,Z4065,Z605,Z605⟩,(R Z1362 u28 28),(R u106 Z2362 106),Z3244⟩,⟨Z778,Z1560,Z2541,Z3568⟩,⟨(R u84 Z945 84),(R u106 Z1755 106),Z2764,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3859,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z958,(R u100 Z1799 100),Z2769⟩,⟨⟨(R u71 Z364 71),Z3974,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1158 71),(R Z2061 u120 120),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z631,Z4072,Z631,Z631⟩,Z1381,Z2370,Z3259⟩,⟨(R u76 Z791 76),Z1569,Z2554,Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1046 u5 5),(R u37 (R Z1888 u5 5) 37),(R Z2805 u120 120)⟩,⟨⟨(R u65 Z431 65),Z4012,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1198,(R (R u106 Z2168 106) u122 122),(R u57 Z3106 57)⟩,⟨⟨(R Z675 u30 30),Z4093,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1477,Z2414,Z3322⟩,⟨(R u1 Z821 1),Z1595,Z2615,Z3644⟩⟩,⟨⟨⟨Z247,Z3910,Z247,Z247⟩,Z1083,(R u37 Z1911 37),(R Z2855 u120 120)⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4032,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,(R u57 Z1245 57),(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨⟨Z705,(R Z4124 u120 120),Z705,Z705⟩,Z1531,Z2464,Z3415⟩,⟨Z882,Z1635,(R u60 Z2649 60),Z3755⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z3932 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1124,(R u37 (R u7 Z1971 7) 37),(R u57 Z2925 57)⟩,⟨⟨Z538,Z4051,Z538,Z538⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2329,(R Z3206 u122 122)⟩,⟨⟨(R u71 Z746 71),Z4152,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1547,(R u57 Z2497 57),Z3524⟩,⟨Z907,(R u101 (R u65 Z1692 65) 101),(R u101 Z2738 101),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z1003 84),(R u100 Z1856 100),Z2776⟩,⟨⟨(R Z386 u68 68),Z3979,(R Z386 u68 68),(R Z386 u68 68)⟩,(R u71 Z1169 71),(R u121 (R u106 Z2096 106) 121),(R u57 Z3011 57)⟩,⟨⟨Z644,Z4077,Z644,Z644⟩,(R Z1388 u92 92),(R u106 Z2374 106),Z3263⟩,⟨(R u76 Z797 76),Z1581,(R Z2565 u58 58),Z3596⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1054,(R u101 Z1892 101),Z2811⟩,⟨⟨Z457,Z4017,Z457,Z457⟩,(R u84 Z1209 84),(R u44 Z2172 44),(R u57 Z3116 57)⟩,⟨⟨Z680,Z4099,Z680,Z680⟩,Z1487,Z2430,Z3328⟩,⟨(R u65 Z845 65),Z1603,Z2626,Z3663⟩⟩,⟨⟨⟨Z285,Z3918,Z285,Z285⟩,(R Z1101 u30 30),(R u101 Z1932 101),Z2863⟩,⟨⟨(R u106 Z485 106),Z4036,(R u106 Z485 106),(R u106 Z485 106)⟩,(R u121 Z1265 121),(R u37 Z2287 37),Z3166⟩,⟨⟨(R u7 Z714 7),Z4130,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1535,Z2476,Z3449⟩,⟨(R u84 Z891 84),Z1648,(R u84 Z2677 84),Z3763⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3938,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1128,(R u101 (R u71 Z1997 71) 101),(R u121 Z2936 121)⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u108 108),Z4057,(R (R u76 (R Z594 u68 68) 76) u108 108),(R (R u76 (R Z594 u68 68) 76) u108 108)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2345,Z3211⟩,⟨⟨Z758,Z4157,Z758,Z758⟩,Z1553,(R u121 Z2516 121),Z3531⟩,⟨Z915,Z1712,Z2748,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 (R Z1019 u68 68) 84),(R (R u100 (R Z1868 u68 68) 100) u108 108),Z2796⟩,⟨⟨(R u1 Z396 1),Z4002,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1175 71),(R u121 Z2109 121),(R u121 Z3036 121)⟩,⟨⟨(R Z651 u69 69),Z4083,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1392 u92 92),Z2385,Z3306⟩,⟨(R u76 Z801 76),Z1585,(R Z2589 u122 122),Z3616⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3902,(R Z87 u68 68),(R Z87 u68 68)⟩,Z1062,(R u101 Z1899 101),Z2829⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4021,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,(R u84 Z1220 84),(R Z2217 u108 108),(R u57 Z3124 57)⟩,⟨⟨Z694,Z4116,Z694,Z694⟩,Z1496,(R u44 Z2436 44),Z3341⟩,⟨(R u65 Z853 65),Z1614,Z2641,Z3670⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3924,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1106,(R u101 Z1937 101),(R Z2881 u64 64)⟩,⟨⟨(R Z515 u12 12),Z4042,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u121 Z1274 121),(R u101 Z2310 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u7 Z723 7),Z4142,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1539,(R Z2483 u108 108),Z3472⟩,⟨Z897,(R Z1655 u92 92),(R u37 Z2703 37),Z3778⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3964,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1137 7),Z2025,(R u121 Z2940 121)⟩,⟨⟨(R (R (R u76 (R Z598 u68 68) 76) u92 92) u108 108),(R Z4061 u120 120),(R (R (R u76 (R Z598 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z598 u68 68) 76) u92 92) u108 108)⟩,(R Z1339 u122 122),Z2358,(R Z3235 u64 64)⟩,⟨⟨Z772,(R Z4163 u120 120),Z772,Z772⟩,Z1557,(R u121 Z2529 121),Z3563⟩,⟨(R Z938 u20 20),(R u106 (R u100 Z1752 100) 106),Z2757,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1023,(R u37 Z1879 37),(R Z2800 u120 120)⟩,⟨⟨(R u65 Z418 65),Z4007,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1186,(R u106 Z2161 106),(R u121 Z3040 121)⟩,⟨⟨Z657,Z4089,Z657,Z657⟩,(R Z1470 u30 30),Z2401,(R (R Z3316 u120 120) u124 124)⟩,⟨Z808,Z1590,(R Z2593 u122 122),Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3906,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1075 u69 69),(R u37 Z1906 37),Z2845⟩,⟨⟨(R u76 Z477 76),Z4027,(R u76 Z477 76),(R u76 Z477 76)⟩,Z1235,(R Z2221 u108 108),(R u121 Z3137 121)⟩,⟨⟨Z701,Z4120,Z701,Z701⟩,Z1527,(R u44 Z2448 44),Z3386⟩,⟨Z869,(R (R Z1630 u30 30) u64 64),Z2645,Z3706⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3928,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1117,(R u101 Z1941 101),(R u57 Z2919 57)⟩,⟨⟨(R u76 Z525 76),(R Z4046 u120 120),(R u76 Z525 76),(R u76 Z525 76)⟩,(R u121 Z1280 121),(R u101 Z2317 101),Z3199⟩,⟨⟨(R u71 Z739 71),Z4147,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1543,(R Z2487 u108 108),Z3500⟩,⟨(R u84 Z903 84),(R u37 (R u1 Z1666 1) 37),(R u101 Z2729 101),Z3786⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3969,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1145 7),(R Z2033 u36 36),(R u121 Z2944 121)⟩,⟨⟨Z609,Z4066,Z609,Z609⟩,(R Z1363 u28 28),(R u106 Z2366 106),Z3245⟩,⟨(R Z780 u12 12),Z1562,Z2542,Z3570⟩,⟨(R u84 Z947 84),(R u106 Z1756 106),Z2765,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,Z961,Z1817,Z2770⟩,⟨⟨(R u71 Z368 71),Z3975,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1163 71),Z2064,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z635,Z4073,Z635,Z635⟩,Z1384,Z2371,Z3260⟩,⟨Z794,Z1571,(R Z2562 u58 58),Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1049 u5 5),(R u101 Z1889 101),Z2806⟩,⟨⟨Z436,(R Z4013 u120 120),Z436,Z436⟩,Z1202,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 Z3110 57)⟩,⟨⟨(R Z676 u30 30),Z4094,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1479,Z2418,Z3324⟩,⟨(R u1 Z823 1),Z1597,Z2616,Z3645⟩⟩,⟨⟨⟨Z261,Z3913,Z261,Z261⟩,(R Z1097 u30 30),(R u37 Z1913 37),(R Z2857 u120 120)⟩,⟨⟨(R u106 (R u76 Z482 76) 106),Z4033,(R u106 (R u76 Z482 76) 106),(R u106 (R u76 Z482 76) 106)⟩,(R u57 Z1248 57),(R u37 Z2281 37),(R u121 Z3149 121)⟩,⟨⟨(R u7 Z707 7),(R Z4125 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1532,Z2465,Z3424⟩,⟨Z883,Z1641,(R u60 Z2652 60),Z3756⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3935,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1125,(R u37 (R u7 Z1973 7) 37),(R u57 Z2927 57)⟩,⟨⟨Z545,Z4052,Z545,Z545⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2332,(R Z3207 u122 122)⟩,⟨⟨(R u71 Z748 71),Z4153,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1550,(R u57 Z2499 57),Z3525⟩,⟨Z908,(R u101 (R u65 Z1698 65) 101),(R u101 Z2740 101),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1009 84),(R (R u100 Z1865 100) u108 108),Z2784⟩,⟨⟨Z387,Z3999,Z387,Z387⟩,(R u71 Z1171 71),(R u121 (R u106 Z2100 106) 121),(R u57 Z3012 57)⟩,⟨⟨(R Z646 u69 69),Z4078,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1389 u92 92),Z2375,Z3293⟩,⟨Z798,Z1582,(R Z2566 u58 58),Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3897,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1056,(R u101 Z1895 101),Z2813⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4018,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,Z1210,(R u44 Z2175 44),(R u57 Z3117 57)⟩,⟨⟨Z682,Z4100,Z682,Z682⟩,Z1490,Z2432,Z3331⟩,⟨(R u65 Z847 65),Z1604,Z2633,Z3665⟩⟩,⟨⟨⟨Z287,Z3919,Z287,Z287⟩,(R Z1102 u30 30),(R u101 Z1933 101),Z2865⟩,⟨⟨(R u106 Z486 106),Z4037,(R u106 Z486 106),(R u106 Z486 106)⟩,(R u121 Z1268 121),(R u37 Z2291 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z716 7),Z4131,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1536,Z2477,Z3452⟩,⟨(R u84 Z892 84),Z1652,(R u100 (R u84 Z2683 84) 100),Z3774⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3961,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1129,(R u101 (R u71 Z1999 71) 101),(R u121 Z2937 121)⟩,⟨⟨(R (R (R u76 Z595 76) u92 92) u108 108),Z4058,(R (R (R u76 Z595 76) u92 92) u108 108),(R (R (R u76 Z595 76) u92 92) u108 108)⟩,(R (R Z1336 u92 92) u122 122),Z2349,(R Z3232 u64 64)⟩,⟨⟨Z761,(R Z4158 u120 120),Z761,Z761⟩,Z1554,(R u121 Z2519 121),Z3534⟩,⟨Z917,(R (R Z1734 u36 36) u42 42),Z2753,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R u84 (R Z1020 u68 68) 84) u92 92),(R (R u100 (R Z1869 u68 68) 100) u108 108),Z2797⟩,⟨⟨(R u1 Z398 1),Z4003,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1177,(R u106 Z2148 106),(R u121 Z3037 121)⟩,⟨⟨Z652,Z4084,Z652,Z652⟩,Z1447,Z2388,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u76 Z802 76),Z1586,Z2590,Z3618⟩⟩,⟨⟨⟨Z88,Z3903,Z88,Z88⟩,Z1064,(R u101 Z1901 101),Z2830⟩,⟨⟨Z472,Z4023,Z472,Z472⟩,Z1222,(R Z2218 u108 108),Z3129⟩,⟨⟨Z697,Z4117,Z697,Z697⟩,Z1497,Z2439,Z3382⟩,⟨(R u65 Z856 65),(R (R Z1627 u28 28) u30 30),Z2642,Z3677⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3925,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1107,(R u101 Z1938 101),(R Z2883 u64 64)⟩,⟨⟨(R u76 Z520 76),Z4043,(R u76 Z520 76),(R u76 Z520 76)⟩,(R u121 Z1276 121),(R u101 Z2311 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z725 7),(R Z4143 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1540,(R Z2484 u108 108),Z3488⟩,⟨Z899,Z1656,(R u37 Z2710 37),Z3780⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3965,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1139 7),Z2026,(R u121 Z2941 121)⟩,⟨⟨Z599,Z4063,Z599,Z599⟩,(R (R Z1340 u92 92) u122 122),Z2359,(R Z3236 u64 64)⟩,⟨⟨Z773,(R Z4164 u120 120),Z773,Z773⟩,Z1558,(R u121 Z2532 121),Z3564⟩,⟨(R Z940 u20 20),(R u106 (R u100 Z1753 100) 106),Z2758,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1025,(R u37 Z1880 37),(R Z2801 u120 120)⟩,⟨⟨(R u65 Z421 65),Z4009,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1191,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3041 121)⟩,⟨⟨Z659,Z4090,Z659,Z659⟩,(R Z1472 u30 30),Z2404,Z3317⟩,⟨Z811,Z1591,Z2594,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3907,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1076,(R u37 Z1907 37),Z2847⟩,⟨⟨(R u76 Z478 76),Z4028,(R u76 Z478 76),(R u76 Z478 76)⟩,(R u57 Z1239 57),Z2222,(R u121 Z3138 121)⟩,⟨⟨Z702,Z4121,Z702,Z702⟩,Z1528,Z2450,Z3388⟩,⟨Z871,(R (R Z1631 u28 28) u64 64),Z2646,Z3746⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3929,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1120,Z1957,(R u57 Z2920 57)⟩,⟨⟨(R u76 Z526 76),Z4048,(R u76 Z526 76),(R u76 Z526 76)⟩,Z1282,(R u101 Z2320 101),Z3200⟩,⟨⟨(R u71 Z740 71),Z4148,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1544,Z2488,Z3501⟩,⟨(R u84 Z904 84),(R u37 (R u1 Z1672 1) 37),(R u101 Z2732 101),Z3787⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3970,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1146 7),(R u100 Z2048 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z621 u5 5),Z4068,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1364 u28 28),(R u106 Z2367 106),Z3247⟩,⟨(R Z783 u12 12),Z1563,Z2545,Z3572⟩,⟨(R u84 Z948 84),(R u106 Z1758 106),Z2766,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2301389 ok2301389)
